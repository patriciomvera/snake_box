import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s32561 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195173) (lf 990906276760911886) (lf 90117)) (node (lf 7046766631) (lf 1144016568389681157) (lf 1044956072580546622) (lf 7046766631)) (node (lf 12249124496039062568972) (lf 126450682937388) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132506789404901) (lf 9372026978707803340900) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7379454317793767374980) (lf 3375457) (lf 7969732112650693017622) (lf 7379454317793767374980)) (node (lf 12148170915) (lf 1035951066443415557) (lf 12148170915) (lf 12148170915)) (node (lf 6107586579) (lf 8043600170231632674868) (lf 6107586579) (lf 6107586579)) (node (lf 17114734831) (lf 1022435872735952918) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403094675) (lf 1089614) (lf 8191147090228696973344) (lf 10403094675)) (node (lf 12416622745) (lf 112162266251316) (lf 12416622745) (lf 12416622745)) (node (lf 12765696389844702937114) (lf 9371981917422762115126) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16980549861) (lf 1022421581366280248) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805797005) (lf 102263507337262) (lf 8191246172719034187814) (lf 10805797005)) (node (lf 97926681079912863791333380) (lf 138552827412566) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345490641) (lf 1008926169741606990) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304358887615) (lf 990879888347234316) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1597575) (lf 3424567) (lf 7969669061156398088212) (lf 1597575)) (node (lf 15637881001) (lf 1135019265344110668) (lf 999920076709412932) (lf 15637881001)) (node (lf 8707800064226900869260) (lf 1035947767908483116) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1007727) (lf 1022425976460066828) (lf 1007727) (lf 1007727))) (node (node (lf 11476885643) (lf 3359083) (lf 8560172038198548529174) (lf 11476885643)) (node (lf 101716973740197) (lf 1135032459349426276) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775721031) (lf 981883680853704756) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507057856689) (lf 1022407286104293408) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12147957909) (lf 16912523388) (lf 990900780410650656) (lf 12147957909)) (node (lf 3959857197) (lf 119858981978166) (lf 3959857197) (lf 3959857197)) (node (lf 9224371956382669815962) (lf 1144016568389845050) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17114783927) (lf 124809335308356) (lf 17114783927) (lf 17114783927))) (node (node (lf 6509830169) (lf 98965106835508) (lf 1153025970023153712) (lf 6509830169)) (node (lf 1035937878814244998) (lf 139653278580836) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9445746397716005126304) (lf 1026938369496236116) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 17248952545) (lf 1153025967607234572) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1105927) (lf 3342663) (lf 990883187419037716) (lf 1105927)) (node (lf 3288703013) (lf 119855827861588) (lf 8191327260602071187536) (lf 3288703013)) (node (lf 53331750412365) (lf 1144013269854748718) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056395) (lf 1022425976594284558) (lf 2056395) (lf 2056395))) (node (node (lf 9961593089371192508422) (lf 3449251) (lf 7231844337501482516506) (lf 9961593089371192508422)) (node (lf 31339772698647) (lf 1144052852743716988) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881943) (lf 8412724202890844700724) (lf 122610110881943) (lf 122610110881943)) (node (lf 958547) (lf 1022418281489170468) (lf 958547) (lf 958547))) (node (node (lf 3825410071) (lf 5234851845) (lf 7010555471708161441828) (lf 3825410071)) (node (lf 69823216705583) (lf 139650460008506) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701911) (lf 8412724206189379584058) (lf 69825498701911) (lf 69825498701911)) (node (lf 17248886969) (lf 140751447810128) (lf 17248886969) (lf 17248886969))) (node (node (lf 55528894308389) (lf 1080962874132037639) (lf 1153035865627951152) (lf 55528894308389)) (node (lf 14027399367) (lf 837768490630152236) (lf 14027399367) (lf 14027399367)) (node (lf 130307766132901) (lf 9298140915524447191126) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178765) (lf 7969669057857863204878) (lf 3178765) (lf 3178765)))) (node (node (node (lf 79791760605869320014184452) (lf 3424597) (lf 1153049057888632852) (lf 79791760605869320014184452)) (node (lf 7583703085) (lf 1026938371845161046) (lf 7583703085) (lf 7583703085)) (node (lf 132505178579145) (lf 131948912214062) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175177933) (lf 1022425976996937748) (lf 16175177933) (lf 16175177933))) (node (node (lf 9731956877) (lf 9060057093) (lf 1153049058291286042) (lf 9731956877)) (node (lf 135801968320663) (lf 16912449580) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777753) (lf 918834385179476022) (lf 1777753) (lf 1777753)) (node (lf 2056403) (lf 124809335062566) (lf 2056403) (lf 2056403))) (node (node (lf 14564139161) (lf 126450682658821) (lf 1153035864822644772) (lf 14564139161)) (node (lf 466977) (lf 16107044942) (lf 466977) (lf 466977)) (node (lf 139652943790294) (lf 8855419052257054507084) (lf 139652943790294) (lf 139652943790294)) (node (lf 2056411) (lf 5903597691702104670220) (lf 2056411) (lf 2056411))) (node (node (lf 30239724199971) (lf 1135007170581987382) (lf 1153035866164822072) (lf 30239724199971)) (node (lf 13758980291) (lf 981886979388424236) (lf 13758980291) (lf 13758980291)) (node (lf 135805189808295) (lf 8486529214475047567450) (lf 135805189808295) (lf 135805189808295)) (node (lf 3326229) (lf 8191102044336818536462) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155659) (lf 3162407) (lf 8191327224318187470862) (lf 155659)) (node (lf 3825606697) (lf 112155823800325) (lf 7674737355146901635140) (lf 3825606697)) (node (lf 112713566560397) (lf 117653516222508) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789404841) (lf 9372081028500401651824) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2885787659) (lf 3514795) (lf 8191102048734865047574) (lf 2885787659)) (node (lf 12282388627) (lf 1080987063388209159) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 837768491972378676) (lf 14698569923) (lf 14698569923)) (node (lf 62129454063665) (lf 1044959918186889238) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013723795) (lf 14362386518) (lf 7674674284960909033504) (lf 12013723795)) (node (lf 3959840795) (lf 119858847760436) (lf 3959840795) (lf 3959840795)) (node (lf 122610379350219) (lf 918836584202731578) (lf 122610379350219) (lf 122610379350219)) (node (lf 8523800679) (lf 1044959920468590648) (lf 8523800679) (lf 8523800679))) (node (node (lf 14832328845) (lf 117656804573230) (lf 990910676418101286) (lf 14832328845)) (node (lf 918844288368394372) (lf 126458467762266) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 141302345474265) (lf 1144034160575987790) (lf 141302345474265) (lf 141302345474265)) (node (lf 9445881521099734106334) (lf 8191093036038052151308) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1335443) (lf 3473723) (lf 6051252713483388846100) (lf 1335443)) (node (lf 3959791659) (lf 119855827861582) (lf 8191291226307494019142) (lf 3959791659)) (node (lf 52232238784587) (lf 1035951066443415596) (lf 52232238784587) (lf 52232238784587)) (node (lf 109412288176133264657432618) (lf 1022439170599796748) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 42334217707533) (lf 3285391) (lf 8191291199919214952470) (lf 42334217707533)) (node (lf 134702591025317) (lf 1080990361923141637) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232641470487) (lf 1135006070466002996) (lf 52232641470487) (lf 52232641470487)) (node (lf 141303419314385) (lf 1022421579755667488) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10256777027746147745798) (lf 8925855788) (lf 8191291205416773091360) (lf 10256777027746147745798)) (node (lf 1024053) (lf 138550679928886) (lf 1024053) (lf 1024053)) (node (lf 14832853197) (lf 1135009369000935482) (lf 14832853197) (lf 14832853197)) (node (lf 17249001689) (lf 140754334285892) (lf 17249001689) (lf 17249001689))) (node (node (lf 15100813457) (lf 963869285364187188) (lf 8191237171017337569328) (lf 15100813457)) (node (lf 1646665) (lf 138554572243056) (lf 1646665) (lf 1646665)) (node (lf 843875) (lf 1135026961187029076) (lf 843875) (lf 843875)) (node (lf 3227907) (lf 1153035863212032012) (lf 3227907) (lf 3227907)))) (node (node (node (lf 581639) (lf 3457357) (lf 990888684977258516) (lf 581639)) (node (lf 7315234829) (lf 125351037140999) (lf 140752254009424) (lf 7315234829)) (node (lf 53331750412305) (lf 1008908577555300398) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584194661) (lf 1022439170734014478) (lf 7584194661) (lf 7584194661))) (node (node (lf 9597698182) (lf 3391869) (lf 7231916395095520575514) (lf 9597698182)) (node (lf 105015777091763) (lf 12080021548) (lf 105015777091763) (lf 105015777091763)) (node (lf 122609976631447) (lf 9371954894725486215220) (lf 122609976631447) (lf 122609976631447)) (node (lf 811091) (lf 1022431475628900388) (lf 811091) (lf 811091))) (node (node (lf 5972893717) (lf 5637505029) (lf 990888686051000356) (lf 5972893717)) (node (lf 139650796044470) (lf 119860458373196) (lf 139650796044470) (lf 139650796044470)) (node (lf 69825364451407) (lf 8855464078357723643962) (lf 69825364451407) (lf 69825364451407)) (node (lf 1153056760913526968) (lf 1022439175700070488) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 88255274414891845003001860) (lf 1144013270325116980) (lf 1153040263674527792) (lf 88255274414891845003001860)) (node (lf 14564270277) (lf 963869282075574316) (lf 14564270277) (lf 14564270277)) (node (lf 9003056068993060733092) (lf 9298167937122211463254) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293453) (lf 5903651735997144842254) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1384583) (lf 3178841) (lf 6051252714582900473878) (lf 1384583)) (node (lf 131953274978448) (lf 1144031962157006934) (lf 131953274978448) (lf 131953274978448)) (node (lf 132506252353681) (lf 1080983764853276718) (lf 132506252353681) (lf 132506252353681)) (node (lf 1957999) (lf 1022439171136667668) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 117656804573189) (lf 990882088712699936) (lf 10805715085)) (node (lf 9076626847213796245654) (lf 13690830894) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691760790363645214744) (lf 1008906378532208694) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1728691) (lf 1022418282294476848) (lf 1728691) (lf 1728691))) (node (node (lf 1270046982567772170) (lf 131950455947308) (lf 6789194543922755797030) (lf 1270046982567772170)) (node (lf 1597507) (lf 14630469716) (lf 1597507) (lf 1597507)) (node (lf 53332689952801) (lf 9371954907919625748556) (lf 53332689952801) (lf 53332689952801)) (node (lf 9445872513900345131228) (lf 5903624713299868942348) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88859811120682653817520134) (lf 918836583665713157) (lf 1153043562746331192) (lf 88859811120682653817520134)) (node (lf 14698504331) (lf 112155421147180) (lf 14698504331) (lf 14698504331)) (node (lf 9076870067985174806694) (lf 9372026973210245202010) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277079) (lf 8191147080333092323342) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548883) (lf 3457325) (lf 140752253468686) (lf 548883)) (node (lf 11879653543) (lf 1026932871938015237) (lf 1153030369411907652) (lf 11879653543)) (node (lf 114912724033677) (lf 138546787287084) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175145161) (lf 1022401787203895308) (lf 16175145161) (lf 16175145161))) (node (node (lf 5033385995) (lf 3457381) (lf 7674674279463350894614) (lf 5033385995)) (node (lf 1482805) (lf 1144037459110920197) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 9297996781644673400884) (lf 48933972254741) (lf 48933972254741)) (node (lf 13577312605488242360368) (lf 1022413882771505178) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7748434236364146507923) (lf 15033475168) (lf 1153022670414479392) (lf 7748434236364146507923)) (node (lf 1126004372998078634) (lf 131953475846196) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 122610245066955) (lf 8855355991966666555450) (lf 122610245066955) (lf 122610245066955)) (node (lf 7986798647) (lf 1022435875420307518) (lf 7986798647) (lf 7986798647))) (node (node (lf 14832279693) (lf 138547391594542) (lf 7674674293757002055728) (lf 14832279693)) (node (lf 1026932878649892996) (lf 125359358771296) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 141302345474209) (lf 1135030259721961550) (lf 141302345474209) (lf 141302345474209)) (node (lf 17249067261) (lf 7231916387398939181068) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 106501) (lf 3195205) (lf 7969714097152671875092) (lf 106501)) (node (lf 3959775267) (lf 126450682937349) (lf 8191327255104513048646) (lf 3959775267)) (node (lf 61029271347279) (lf 1135032458745249836) (lf 61029271347279) (lf 61029271347279)) (node (lf 1941707) (lf 1022398488803180558) (lf 1941707) (lf 1941707))) (node (node (lf 9887797121270128132100) (lf 3457393) (lf 1153040261929697302) (lf 9887797121270128132100)) (node (lf 1098979476296319124) (lf 1135033558256893959) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 103367511432038939215151174) (lf 1026919677798547508) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445818464107210014928) (lf 1022435873407041568) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 118209782145171) (lf 100064484048940) (lf 8560262115688654241824) (lf 118209782145171)) (node (lf 4228341815) (lf 12482936890) (lf 4228341815) (lf 4228341815)) (node (lf 16980386013) (lf 8412679170193105797178) (lf 16980386013) (lf 16980386013)) (node (lf 16577667257) (lf 1022439174492110918) (lf 16577667257) (lf 16577667257))) (node (node (lf 11476967587) (lf 1026919680013271092) (lf 7969885249331675054128) (lf 11476967587)) (node (lf 7047028807) (lf 112155286683692) (lf 7047028807) (lf 7047028807)) (node (lf 1859779) (lf 1144037459110920276) (lf 1859779) (lf 1859779)) (node (lf 3547567) (lf 8191020979543525720078) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1630343) (lf 3457359) (lf 1153025968144105492) (lf 1630343)) (node (lf 26941189316623) (lf 131948912214021) (lf 999920078051590232) (lf 26941189316623)) (node (lf 62128917192781) (lf 1008918473160097838) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389501029) (lf 1022401787740766228) (lf 8389501029) (lf 8389501029))) (node (node (lf 3288473615) (lf 3506557) (lf 8560172040397571784730) (lf 3288473615)) (node (lf 135802505339063) (lf 639020) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804653068439) (lf 9371981916323250487348) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007267) (lf 140752723410980) (lf 2007267) (lf 2007267))) (node (node (lf 10805780631) (lf 117656804573228) (lf 8560118002699601379364) (lf 10805780631)) (node (lf 139650796044470) (lf 131955086458956) (lf 139650796044470) (lf 139650796044470)) (node (lf 140202833862875) (lf 9372080998813587701818) (lf 140202833862875) (lf 140202833862875)) (node (lf 1153055660596461752) (lf 124809469722718) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 125906229436579) (lf 918834388602028086) (lf 1153043562209460272) (lf 125906229436579)) (node (lf 15638143177) (lf 1135006070465789996) (lf 15638143177) (lf 15638143177)) (node (lf 57731273252903) (lf 8855473100950141190230) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244303) (lf 7305631307199385174030) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1384581) (lf 3342681) (lf 7231844335302459260950) (lf 1384581)) (node (lf 1466419) (lf 1035947767908483077) (lf 1466419) (lf 1466419)) (node (lf 1080987069898653840) (lf 1144037459110920238) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 7584210991) (lf 1022405086409916438) (lf 7584210991) (lf 7584210991))) (node (node (lf 14027071633) (lf 1089582) (lf 7969741125347505913888) (lf 14027071633)) (node (lf 3825655861) (lf 14630469678) (lf 3825655861) (lf 3825655861)) (node (lf 14564384969) (lf 1144014369366638646) (lf 14564384969) (lf 14564384969)) (node (lf 8389566549) (lf 1022431476434206768) (lf 8389566549) (lf 8389566549))) (node (node (lf 14698111123) (lf 139646432804869) (lf 7674674288259443916838) (lf 14698111123)) (node (lf 14161584323) (lf 16107044948) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457250336) (lf 9372026965513663807564) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 1139548161054703836) (lf 7674512144379207122956) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1035920284480454790) (lf 102263507550266) (lf 1153029269497610302) (lf 1035920284480454790)) (node (lf 44535388921869) (lf 1008918473160097836) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454243913) (lf 9371972933313251541088) (lf 62129454243913) (lf 62129454243913)) (node (lf 3244315) (lf 1153025967741452302) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1335429) (lf 3522863) (lf 5903633724897170210836) (lf 1335429)) (node (lf 12416524453) (lf 1035940073407561804) (lf 8560226106682844512324) (lf 12416524453)) (node (lf 130305886822541) (lf 1080981565829988396) (lf 130305886822541) (lf 130305886822541)) (node (lf 893027) (lf 1022413881831981068) (lf 893027) (lf 893027))) (node (node (lf 13624254603) (lf 3457383) (lf 990896381692985366) (lf 13624254603)) (node (lf 3825639445) (lf 1035953267681312868) (lf 3825639445) (lf 3825639445)) (node (lf 12544308436063486623764) (lf 8265060178308352278580) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 141303419363537) (lf 1022431474957811738) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10182981044251920580612) (lf 15436128358) (lf 990899680899006496) (lf 10182981044251920580612)) (node (lf 9224227823600260169882) (lf 112162400469046) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675210) (lf 1008908577555464250) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023639) (lf 140754334236734) (lf 2023639) (lf 2023639))) (node (node (lf 120957017735308) (lf 819754097288069172) (lf 1153022671488221232) (lf 120957017735308)) (node (lf 98531217785703672605851654) (lf 139653010145376) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141302345375905) (lf 1135033558256894030) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304358904033) (lf 8191147079233580695564) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1155205) (lf 3162439) (lf 1153009475469443092) (lf 1155205)) (node (lf 26941055131685) (lf 138547525812302) (lf 8560289158177139441734) (lf 26941055131685)) (node (lf 52232104501263) (lf 1144046255204073516) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958091) (lf 1022408384407977998) (lf 1958091) (lf 1958091))) (node (node (lf 13758505101) (lf 3391859) (lf 8560289131788860375062) (lf 13758505101)) (node (lf 1499191) (lf 1135039056419192944) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 8265123228703135580212) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445818464106941382832) (lf 140752723378208) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 963870386017198214) (lf 102263641554988) (lf 1153043561135718432) (lf 963870386017198214)) (node (lf 8523341879) (lf 125356808634426) (lf 8523341879) (lf 8523341879)) (node (lf 53332690034775) (lf 8412697184591615311930) (lf 53332690034775) (lf 53332690034775)) (node (lf 16443580633) (lf 1022435876628267088) (lf 16443580633) (lf 16443580633))) (node (node (lf 12013887651) (lf 1035926879268028468) (lf 7969930285327948841008) (lf 12013887651)) (node (lf 5973352521) (lf 119852807602220) (lf 5973352521) (lf 5973352521)) (node (lf 107598678076773038304280644) (lf 1144046255204073556) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227913) (lf 6124994650483552600078) (lf 3227913) (lf 3227913)))) (node (node (node (lf 204817) (lf 3244369) (lf 1153035863748902932) (lf 204817)) (node (lf 91277957943850287122169870) (lf 139646433132549) (lf 140752388325470) (lf 91277957943850287122169870)) (node (lf 101553310987325458780586000) (lf 131948912164910) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8389500973) (lf 1022418280415428628) (lf 8389500973) (lf 8389500973))) (node (node (lf 5435957261) (lf 3441023) (lf 1153035864151556122) (lf 5435957261)) (node (lf 105015642841239) (lf 15033172012) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061571222) (lf 837769591484006454) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023651) (lf 1022424878693253158) (lf 2023651) (lf 2023651))) (node (node (lf 12416393365) (lf 123154228576300) (lf 990899681167441956) (lf 12416393365)) (node (lf 4228325425) (lf 14362001486) (lf 4228325425) (lf 4228325425)) (node (lf 123160269373654) (lf 1080976068271833164) (lf 123160269373654) (lf 123160269373654)) (node (lf 1007707) (lf 140752723886174) (lf 1007707) (lf 1007707))) (node (node (lf 1026919682161262724) (lf 1008906381149601846) (lf 8560145035292481929272) (lf 1026919682161262724)) (node (lf 6107537483) (lf 1144014369366392876) (lf 6107537483) (lf 6107537483)) (node (lf 108203214782563847118798886) (lf 8486511200076538052698) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195157) (lf 1153009475066789902) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1646737) (lf 3473755) (lf 8560009908611962896406) (lf 1646737)) (node (lf 3959873587) (lf 1135026961925505114) (lf 3959873587) (lf 3959873587)) (node (lf 5839167571) (lf 1144052852273938478) (lf 5839167571) (lf 5839167571)) (node (lf 8523735119) (lf 1022418280549646358) (lf 8523735119) (lf 8523735119))) (node (node (lf 1543675923) (lf 12214919222) (lf 7305703374689027883040) (lf 1543675923)) (node (lf 12416639157) (lf 16107044910) (lf 12416639157) (lf 12416639157)) (node (lf 1008925627905540248) (lf 8486484158687564480566) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7852433461) (lf 140749300326448) (lf 7852433461) (lf 7852433461))) (node (node (lf 120409073868947) (lf 98964972404782) (lf 8191210143922015158310) (lf 120409073868947)) (node (lf 8338874188302428700867) (lf 123159664394326) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025212065) (lf 981902372551442510) (lf 123710025212065) (lf 123710025212065)) (node (lf 14093884496544902398014) (lf 6493974566855176880140) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1384489) (lf 1080966174076698682) (lf 1153035866567475262) (lf 1384489)) (node (lf 59928820162573) (lf 1144026463994478636) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807456308923179341512744) (lf 9372026976508780085344) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3244321) (lf 8191237152325639897102) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 90119) (lf 3227941) (lf 8560226076996030562318) (lf 90119)) (node (lf 3288670245) (lf 1144016568860000314) (lf 140752253861950) (lf 3288670245)) (node (lf 12249124497688531337228) (lf 131948912164908) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 15638257893) (lf 9372081021903331885156) (lf 15638257893) (lf 15638257893))) (node (node (lf 1138699) (lf 3408225) (lf 8191093041535610290198) (lf 1138699)) (node (lf 12148170899) (lf 1035951066443415559) (lf 12148170899) (lf 12148170899)) (node (lf 14698602707) (lf 8264961099116549947444) (lf 14698602707) (lf 14698602707)) (node (lf 17114718439) (lf 124809334931478) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013707411) (lf 1105998) (lf 8560081971703559094304) (lf 12013707411)) (node (lf 833265998702641304) (lf 12080234548) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 12765696388194831515674) (lf 9372026953419035902006) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16980549813) (lf 1022424879901212728) (lf 16980549813) (lf 16980549813))) (node (node (lf 14832378011) (lf 112159112134702) (lf 1153030367398641702) (lf 14832378011)) (node (lf 97926681115941660810297348) (lf 139652339056726) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025113761) (lf 1026940568519524430) (lf 123710025113761) (lf 123710025113761)) (node (lf 141304358756543) (lf 6493992581253686394892) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1204363) (lf 3473719) (lf 8559964871516177481748) (lf 1204363)) (node (lf 1400875) (lf 1144026464598868044) (lf 1044956072983199812) (lf 1400875)) (node (lf 8707854109071898132620) (lf 1080983764853276716) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909387) (lf 1022431474018287628) (lf 909387) (lf 909387))) (node (node (lf 13624369291) (lf 3391851) (lf 7969885235038023893014) (lf 13624369291)) (node (lf 101716973740181) (lf 1135032459483644004) (lf 101716973740181) (lf 101716973740181)) (node (lf 65427317923927) (lf 1008905279020580916) (lf 65427317923927) (lf 65427317923927)) (node (lf 141303419347153) (lf 1022408385615937568) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 810731505810817156) (lf 16912539772) (lf 8560181050895361425440) (lf 810731505810817156)) (node (lf 8389091381) (lf 123157516910646) (lf 8389091381) (lf 8389091381)) (node (lf 123709890977997) (lf 1008908577555513402) (lf 123709890977997) (lf 123709890977997)) (node (lf 16577781975) (lf 1022439174357893188) (lf 16577781975) (lf 16577781975))) (node (node (lf 6509830161) (lf 98964972666932) (lf 7674728336952530599984) (lf 6509830161)) (node (lf 8486466154191170060422) (lf 131956831289446) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9445746397715736690848) (lf 1035945568885194836) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 1157564759124345056) (lf 990899679556829196) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 122887) (lf 3375437) (lf 6789194534027151147028) (lf 122887)) (node (lf 26941055082509) (lf 123154362794068) (lf 8560262142076933308496) (lf 26941055082509)) (node (lf 62127843434573) (lf 918834384642424878) (lf 62127843434573) (lf 62127843434573)) (node (lf 1663147) (lf 1022431474152505358) (lf 1663147) (lf 1663147))) (node (node (lf 81605370723237347941498886) (lf 3187075) (lf 8560009910810986151962) (lf 81605370723237347941498886)) (node (lf 30239992635415) (lf 1144052852273938439) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415303) (lf 8486511179185817124916) (lf 135804250415303) (lf 135804250415303)) (node (lf 958515) (lf 1022424878559035428) (lf 958515) (lf 958515))) (node (node (lf 5972893719) (lf 8926117932) (lf 7231916400593078714404) (lf 5972893719)) (node (lf 69823216672815) (lf 13690847308) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825498701903) (lf 8855446063959214129210) (lf 69825498701903) (lf 69825498701903)) (node (lf 17248755897) (lf 140752723771472) (lf 17248755897) (lf 17248755897))) (node (node (lf 55528894341157) (lf 1080962875676033076) (lf 990910677089189936) (lf 55528894341157)) (node (lf 14564270279) (lf 918833285130780716) (lf 14564270279) (lf 14564270279)) (node (lf 128108474179749) (lf 9371927891819419615318) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195149) (lf 990874390923231246) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1106053) (lf 3473749) (lf 6051225692985136201750) (lf 1106053)) (node (lf 91882494582086001678942224) (lf 1035945571099918422) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132506252353741) (lf 139646433132590) (lf 132506252353741) (lf 132506252353741)) (node (lf 16980484325) (lf 1022431474555158548) (lf 16980484325) (lf 16980484325))) (node (node (lf 10805715087) (lf 98965106622469) (lf 6789140497428692369440) (lf 10805715087)) (node (lf 7010591510958326464662) (lf 17046683692) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348821) (lf 100061195911222) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056371) (lf 1044959919260631078) (lf 2056371) (lf 2056371))) (node (node (lf 1269787) (lf 131948911886341) (lf 999920074561929252) (lf 1269787)) (node (lf 401441) (lf 16912449614) (lf 401441) (lf 401441)) (node (lf 1843297) (lf 9371927886321861476428) (lf 1843297) (lf 1843297)) (node (lf 2056379) (lf 6493893502061884063756) (lf 2056379) (lf 2056379))) (node (node (lf 56628540203047) (lf 1135007170716205110) (lf 999920075904106552) (lf 56628540203047)) (node (lf 14698520779) (lf 1026922976333217836) (lf 14698520779) (lf 14698520779)) (node (lf 9076870068535266394310) (lf 8855464095949909688410) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162391) (lf 1153012773601722382) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 286731) (lf 3211559) (lf 8560262105793049591822) (lf 286731)) (node (lf 7046832169) (lf 963882479503720524) (lf 990900782826569796) (lf 7046832169)) (node (lf 121509793849485) (lf 123151745450028) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175145189) (lf 1022395190134030348) (lf 16175145189) (lf 16175145189))) (node (node (lf 1812062219) (lf 3375461) (lf 990888685111476246) (lf 1812062219)) (node (lf 12550824099) (lf 1080987064931844192) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 8043618184630142189620) (lf 14698569875) (lf 14698569875)) (node (lf 13577312605488510992464) (lf 140754333909014) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161207443) (lf 14362402902) (lf 990893083829141536) (lf 14161207443)) (node (lf 94905178124557991190806554) (lf 123157382692916) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610379350171) (lf 8043699252721969889338) (lf 122610379350171) (lf 122610379350171)) (node (lf 8523800663) (lf 140752723574840) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805747853) (lf 126452897726510) (lf 140752253665318) (lf 10805747853)) (node (lf 8412634141899923931268) (lf 131956025983066) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709890961569) (lf 1026943867054456910) (lf 123709890961569) (lf 123709890961569)) (node (lf 9445881521099734106302) (lf 1153011673955860492) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1597587) (lf 3350935) (lf 6493974571253223391252) (lf 1597587)) (node (lf 3154468899) (lf 123154362794062) (lf 8560226107782356140102) (lf 3154468899)) (node (lf 44535523139599) (lf 1080987063388209196) (lf 44535523139599) (lf 44535523139599)) (node (lf 1958125) (lf 1044959917515800588) (lf 1958125) (lf 1958125))) (node (node (lf 9887652990688889487364) (lf 3375473) (lf 8560226081394077073430) (lf 9887652990688889487364)) (node (lf 134702591025301) (lf 1080990363466727526) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232641372183) (lf 1144013269854961716) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303419314353) (lf 1022424878290599968) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 84023517546404981246148614) (lf 9060073516) (lf 8560226086891635212320) (lf 84023517546404981246148614)) (node (lf 1024045) (lf 139650191573046) (lf 1024045) (lf 1024045)) (node (lf 16980353243) (lf 1144016568389894202) (lf 16980353243) (lf 16980353243)) (node (lf 17249001657) (lf 1022431477910601798) (lf 17249001657) (lf 17249001657))) (node (node (lf 123156108083344) (lf 981883683873701940) (lf 8560172052492199690288) (lf 123156108083344)) (node (lf 4899528773) (lf 139654083887216) (lf 4899528773) (lf 4899528773)) (node (lf 811075) (lf 1144034160575987796) (lf 811075) (lf 811075)) (node (lf 3260675) (lf 990910674673270796) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1171591) (lf 3490125) (lf 1153018271562596372) (lf 1171591)) (node (lf 90673421184014633310388236) (lf 125353386082388) (lf 8560289163674697580624) (lf 90673421184014633310388236)) (node (lf 62127843434513) (lf 1135009369000722478) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389533805) (lf 1044959917650018318) (lf 8389533805) (lf 8389533805))) (node (node (lf 1187857) (lf 3416479) (lf 8560081968405024210970) (lf 1187857)) (node (lf 101717107957911) (lf 12214255660) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211661586583) (lf 8855464075059188760628) (lf 118211661586583) (lf 118211661586583)) (node (lf 111830139851395718072385586) (lf 1022435873675477028) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825475609) (lf 8926167084) (lf 8191147092427720228900) (lf 3825475609)) (node (lf 139650796044470) (lf 123158993305676) (lf 139650796044470) (lf 139650796044470)) (node (lf 69825364418639) (lf 9298185936127558189114) (lf 69825364418639) (lf 69825364418639)) (node (lf 1153056760913395896) (lf 1044959922616074328) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 88255274414894044026257412) (lf 1144013269854748679) (lf 999920075367235632) (lf 88255274414894044026257412)) (node (lf 15638012101) (lf 981883680853491756) (lf 15638012101) (lf 15638012101)) (node (lf 9003074083391570215076) (lf 9371954913417183887446) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326221) (lf 8559982882616152113166) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1646727) (lf 3211609) (lf 6125039690877872898070) (lf 1646727)) (node (lf 16107577488) (lf 1008926172358901850) (lf 16107577488) (lf 16107577488)) (node (lf 1080987069898653896) (lf 1144034160575987758) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 7584211047) (lf 1044959918052671508) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879456909) (lf 126452897726469) (lf 8560027928508030550048) (lf 11879456909)) (node (lf 9076653869361651826838) (lf 639022) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691792317210438467608) (lf 1135007169977630774) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9224480056518695862450) (lf 855780692867924016) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1270064574753816586) (lf 138547391594540) (lf 990888686185218086) (lf 1270064574753816586)) (node (lf 4765294659) (lf 15033172052) (lf 4765294659) (lf 4765294659)) (node (lf 53332287299617) (lf 8486529206778466173004) (lf 53332287299617) (lf 53332287299617)) (node (lf 1153060609606975724) (lf 6051198665889813790732) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 88859811120685952419553286) (lf 918836587491065914) (lf 7674728344649111994430) (lf 88859811120685952419553286)) (node (lf 981896882577490058) (lf 112155823800364) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1908841) (lf 9372081016405773746266) (lf 1908841) (lf 1908841)) (node (lf 3326231) (lf 1153018271159943182) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359023) (lf 8560289127390813863950) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 1026932871938015239) (lf 7969930296323065118788) (lf 12416524455)) (node (lf 121510062301325) (lf 139646433132588) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175145129) (lf 1022405085738827788) (lf 16175145129) (lf 16175145129))) (node (node (lf 9597722763) (lf 3506533) (lf 8191183113528157863958) (lf 9597722763)) (node (lf 3557187605) (lf 1144037459110920199) (lf 3557187605) (lf 3557187605)) (node (lf 64327135043605) (lf 9371783757939645825076) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312604388730732592) (lf 1022421579353014298) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1220629) (lf 15033491552) (lf 7674701306558673305632) (lf 1220629)) (node (lf 1126004372998078618) (lf 138550545711156) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122610245066907) (lf 9298077849736501100602) (lf 122610245066907) (lf 122610245066907)) (node (lf 7986667575) (lf 1022439173955239998) (lf 7986667575) (lf 7986667575))) (node (node (lf 87971266199692) (lf 138547525812270) (lf 990893084902883376) (lf 87971266199692)) (node (lf 1630279) (lf 126458870415456) (lf 1630279) (lf 1630279)) (node (lf 141302345441489) (lf 1144037459110920270) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304359002353) (lf 7674638245168773726220) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 172037) (lf 3260741) (lf 990879888884105236) (lf 172037)) (node (lf 12550758563) (lf 126452897726542) (lf 999920076843630662) (lf 12550758563)) (node (lf 52232238784527) (lf 1144039658134208556) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941675) (lf 1022399588314824718) (lf 1941675) (lf 1941675))) (node (node (lf 9887797121270329483268) (lf 3482023) (lf 999920073622405142) (lf 9887797121270329483268)) (node (lf 9002839869819446395028) (lf 1135033558995271782) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151126) (lf 1144013269855010868) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445818464107210014896) (lf 124809335013408) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 819738705199775878) (lf 100064618266668) (lf 999920074293493792) (lf 819738705199775878)) (node (lf 4228341807) (lf 117660227125306) (lf 4228341807) (lf 4228341807)) (node (lf 16980353229) (lf 9298122885732774887482) (lf 16980353229) (lf 16980353229)) (node (lf 17248985321) (lf 1044959921408114758) (lf 17248985321) (lf 17248985321))) (node (node (lf 12013838499) (lf 1026919677798285319) (lf 990900781484392496) (lf 12013838499)) (node (lf 5436416069) (lf 5234868268) (lf 5436416069) (lf 5436416069)) (node (lf 1859747) (lf 1144039658134208596) (lf 1859747) (lf 1859747)) (node (lf 3383707) (lf 1153002877996924942) (lf 3383707) (lf 3383707)))) (node (node (node (lf 204807) (lf 3490127) (lf 990899680093700116) (lf 204807)) (node (lf 34637904994319) (lf 131950455947348) (lf 140752254074968) (lf 34637904994319)) (node (lf 62127843418129) (lf 1080976068271767598) (lf 62127843418129) (lf 62127843418129)) (node (lf 7315693645) (lf 1022405086275698708) (lf 7315693645) (lf 7315693645))) (node (node (lf 5435957263) (lf 3359103) (lf 7969885237237047148570) (lf 5435957263)) (node (lf 101717107859607) (lf 688172) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 9372026952319524274228) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007251) (lf 140754334023716) (lf 2007251) (lf 2007251))) (node (node (lf 12416393367) (lf 119852807585797) (lf 7674701308757696561188) (lf 12416393367)) (node (lf 516153) (lf 138552156323916) (lf 516153) (lf 516153)) (node (lf 140202833862871) (lf 1008918473160114252) (lf 140202833862871) (lf 140202833862871)) (node (lf 2056315) (lf 127558584336488) (lf 2056315) (lf 2056315))) (node (node (lf 810740302977712260) (lf 100064618463286) (lf 1153049059767681072) (lf 810740302977712260)) (node (lf 8560262142083443769540) (lf 1144013269854748716) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 61029808136231) (lf 9298194958719975735382) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260687) (lf 7674566188674247294990) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1646725) (lf 3359067) (lf 7969714098252183502870) (lf 1646725)) (node (lf 3691421747) (lf 1035947770123173978) (lf 3691421747) (lf 3691421747)) (node (lf 1080987069898621072) (lf 1144039658134208558) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 8523735143) (lf 1022407285433204758) (lf 8523735143) (lf 8523735143))) (node (node (lf 14027202705) (lf 1105966) (lf 6789194540624220913696) (lf 14027202705)) (node (lf 31339772813353) (lf 15033172014) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564384921) (lf 8265105215404137693238) (lf 14564384921) (lf 14564384921)) (node (lf 8389566517) (lf 1022435874480783408) (lf 8389566517) (lf 8389566517))) (node (node (lf 12550627467) (lf 139646903238700) (lf 8560118003799113007142) (lf 12550627467)) (node (lf 13624729795) (lf 16912449620) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212121) (lf 9372081008709192351820) (lf 123710025212121) (lf 123710025212121)) (node (lf 2089087) (lf 5903633720499123699724) (lf 2089087) (lf 2089087))) (node (node (lf 8486322021408760414342) (lf 1026922978548154426) (lf 990900782423916606) (lf 8486322021408760414342)) (node (lf 42336231399437) (lf 1035940071326973996) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454243881) (lf 8855473106447699329120) (lf 62129454243881) (lf 62129454243881)) (node (lf 3277083) (lf 7305793436785970806798) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1138823) (lf 3211569) (lf 6051207677487115059220) (lf 1138823)) (node (lf 15637749925) (lf 1080976068271767559) (lf 1153035866970128452) (lf 15637749925)) (node (lf 130306960629901) (lf 1135024762163740716) (lf 130306960629901) (lf 130306960629901)) (node (lf 893003) (lf 1022418279878557708) (lf 893003) (lf 893003))) (node (node (lf 10403045515) (lf 3228009) (lf 8191210135125922136086) (lf 10403045515)) (node (lf 31339638464533) (lf 1080989262411497477) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308434414017740820) (lf 8412634130898297126964) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141303419363505) (lf 1022435873004388378) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 83418980840614172431630340) (lf 15436144742) (lf 8560172043696106668064) (lf 83418980840614172431630340)) (node (lf 483381) (lf 12214452278) (lf 483381) (lf 483381)) (node (lf 9224371956933029675162) (lf 1026922976333381690) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023607) (lf 1022425980218163268) (lf 2023607) (lf 2023607))) (node (node (lf 120956615032972) (lf 837768495663366196) (lf 7231979457584931782704) (lf 120956615032972)) (node (lf 98531217821732469624815622) (lf 126459138850916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9445746397716005191888) (lf 1144046255204073550) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 17249050865) (lf 1153018271025725452) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1220741) (lf 3227975) (lf 6493992585651732906004) (lf 1220741)) (node (lf 26941055131661) (lf 139647037456462) (lf 1153043563685855302) (lf 26941055131661)) (node (lf 100949364644900102929465414) (lf 1144052852273938476) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958059) (lf 1022413881966198798) (lf 1958059) (lf 1958059))) (node (node (lf 918813498284261508) (lf 3424627) (lf 1153043560464629782) (lf 918813498284261508)) (node (lf 31339772796967) (lf 1135039056553410672) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748119) (lf 8412697181293080428596) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445818463007429755056) (lf 140754333990944) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 963870385950048390) (lf 112155286667269) (lf 1153049058693939232) (lf 963870385950048390)) (node (lf 8523341871) (lf 126456320278586) (lf 8523341871) (lf 8523341871)) (node (lf 53332690034767) (lf 8855419042361449857082) (lf 53332690034767) (lf 53332690034767)) (node (lf 16443580601) (lf 124809335406672) (lf 16443580601) (lf 16443580601))) (node (node (lf 8338730055520019054755) (lf 1035926877187244039) (lf 990906279042613296) (lf 8338730055520019054755)) (node (lf 7047094345) (lf 123151745138732) (lf 7047094345) (lf 7047094345)) (node (lf 107598678076773038304280612) (lf 1144052852273938516) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260681) (lf 7231799294908138962958) (lf 3260681) (lf 3260681)))) (node (node (node (lf 335889) (lf 3260753) (lf 1153040261795479572) (lf 335889)) (node (lf 3288719405) (lf 139647037456468) (lf 140753059414120) (lf 3288719405)) (node (lf 101553901283135817486237712) (lf 138546787237934) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7315497005) (lf 1022421578950361108) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288604689) (lf 3473791) (lf 8560262112390119358490) (lf 3288604689)) (node (lf 100617327796375) (lf 15301640236) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076770979996205891734) (lf 8264979114614571089974) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023635) (lf 1022425978204897318) (lf 2023635) (lf 2023635))) (node (node (lf 14563877013) (lf 123154362794028) (lf 1153029267752779812) (lf 14563877013)) (node (lf 4228325409) (lf 14630469710) (lf 4228325409) (lf 4228325409)) (node (lf 1144037465621479638) (lf 1144026463994544204) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1007675) (lf 140754334498910) (lf 1007675) (lf 1007675))) (node (node (lf 1026919682362613892) (lf 1035927978779656246) (lf 8191246182614638837816) (lf 1026919682362613892)) (node (lf 6107553867) (lf 918836583665713196) (lf 6107553867) (lf 6107553867)) (node (lf 108203214782563297027211302) (lf 8855446081551400173658) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227925) (lf 1153011674090078222) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1384601) (lf 3490139) (lf 1153009475603660822) (lf 1384601)) (node (lf 3691405347) (lf 1144034161180262490) (lf 3691405347) (lf 3691405347)) (node (lf 6107603027) (lf 7527091336166825705524) (lf 6107603027) (lf 6107603027)) (node (lf 8523735087) (lf 1022424877619511318) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812111379) (lf 12483354682) (lf 7674638256163890004000) (lf 1812111379)) (node (lf 12416639145) (lf 16912449582) (lf 12416639145) (lf 12416639145)) (node (lf 1794139) (lf 9371927874227233570870) (lf 1794139) (lf 1794139)) (node (lf 2072821) (lf 140752723509296) (lf 2072821) (lf 2072821))) (node (node (lf 120409073868939) (lf 98965106622510) (lf 1153025969352065062) (lf 120409073868939)) (node (lf 1613893) (lf 125358687682646) (lf 1613893) (lf 1613893)) (node (lf 123710025179345) (lf 1008923970718318670) (lf 123710025179345) (lf 123710025179345)) (node (lf 14093884496544365527102) (lf 7305631306099873546252) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2751782949) (lf 1080966174210916410) (lf 990910678028714046) (lf 2751782949)) (node (lf 12249124497688531386436) (lf 5637783596) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13282128667113555558440) (lf 9372081019704308629600) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3277089) (lf 1153029266276384782) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 155655) (lf 3260709) (lf 1153035863346249742) (lf 155655)) (node (lf 3825541157) (lf 1144016568389681159) (lf 1153043563148984382) (lf 3825541157)) (node (lf 121510062301387) (lf 138546787237932) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175145191) (lf 9372026979807314968678) (lf 16175145191) (lf 16175145191))) (node (node (lf 1006739467) (lf 3473761) (lf 7305658333195195957270) (lf 1006739467)) (node (lf 12550856883) (lf 1035951068658057312) (lf 12550856883) (lf 12550856883)) (node (lf 14430134467) (lf 9371765743541136310324) (lf 14430134467) (lf 14430134467)) (node (lf 1974385) (lf 1022439171270885398) (lf 1974385) (lf 1974385))) (node (node (lf 14161191059) (lf 1089620) (lf 1153018272367902752) (lf 14161191059)) (node (lf 1531963) (lf 12080283700) (lf 1531963) (lf 1531963)) (node (lf 104576584825607806998102042) (lf 9372080996614564446262) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16443547829) (lf 1022431476971077688) (lf 16443547829) (lf 16443547829))) (node (node (lf 10403094669) (lf 9060335662) (lf 8191291208715307974694) (lf 10403094669)) (node (lf 125907571876035) (lf 123159932829786) (lf 125907571876035) (lf 125907571876035)) (node (lf 141302345490593) (lf 1035947767908483150) (lf 141302345490593) (lf 141302345490593)) (node (lf 140204310257855) (lf 7010501415318493364236) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1335435) (lf 3178809) (lf 6051225691885624573972) (lf 1335435)) (node (lf 3154485291) (lf 9060384846) (lf 140752253911108) (lf 3154485291)) (node (lf 8707854107422429315212) (lf 1135026961187029036) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811083) (lf 1022435872064864268) (lf 811083) (lf 811083))) (node (node (lf 7453250302387237781643) (lf 3457387) (lf 990900779739562006) (lf 7453250302387237781643)) (node (lf 99517816152213) (lf 1144039658134208517) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775720983) (lf 1035926877187457076) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303419347121) (lf 1022413883174158368) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1237015) (lf 17046741118) (lf 1153030366995988512) (lf 1237015)) (node (lf 8389091373) (lf 125356540198966) (lf 8389091373) (lf 8389091373)) (node (lf 15101305051) (lf 1026922976333430842) (lf 15101305051) (lf 15101305051)) (node (lf 16577781943) (lf 1044959921273897028) (lf 16577781943) (lf 16577781943))) (node (node (lf 1297089471455625232) (lf 98961684070407) (lf 7969876242132420296752) (lf 1297089471455625232)) (node (lf 1035945575462789254) (lf 138553901154406) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9445746396616225063072) (lf 1080981565829988436) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3187075) (lf 7969885229540465754124) (lf 3187075) (lf 3187075)))) (node (node (node (lf 188423) (lf 3391821) (lf 7231916391796985692180) (lf 188423)) (node (lf 3288702989) (lf 125351037140997) (lf 1153040265822011472) (lf 3288702989)) (node (lf 62127843434569) (lf 981884780365135918) (lf 62127843434569) (lf 62127843434569)) (node (lf 9224444023323630321834) (lf 1022435872199081998) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 79174434898054) (lf 3219847) (lf 6493992588950267789338) (lf 79174434898054)) (node (lf 34638307581975) (lf 1144052852877934716) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441649815) (lf 8855446060660679245876) (lf 119311441649815) (lf 119311441649815)) (node (lf 974947) (lf 1130511269615927332) (lf 974947) (lf 974947))) (node (node (lf 2214797333) (lf 5234851847) (lf 7674638258362913259556) (lf 2214797333)) (node (lf 140200551866551) (lf 13690896460) (lf 140200551866551) (lf 140200551866551)) (node (lf 52232909938767) (lf 9298167921729048674362) (lf 52232909938767) (lf 52232909938767)) (node (lf 15638143161) (lf 140754334384208) (lf 15638143161) (lf 15638143161))) (node (node (lf 88253503491431971867082756) (lf 1135006071070359604) (lf 8191327243009885143088) (lf 88253503491431971867082756)) (node (lf 15638012103) (lf 98961281417260) (lf 15638012103) (lf 15638012103)) (node (lf 9003074085041039229124) (lf 8412724221582542372950) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244301) (lf 8191029986742780477454) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1187975) (lf 3490133) (lf 7231817313704694988822) (lf 1187975)) (node (lf 11879645328) (lf 1080981567373705302) (lf 11879645328) (lf 11879645328)) (node (lf 132505178579089) (lf 1080981565829988398) (lf 132505178579089) (lf 132505178579089)) (node (lf 15906676941) (lf 1022435872601735188) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456911) (lf 100064618266629) (lf 7305649331493499338784) (lf 11879456911)) (node (lf 9076653869361651925158) (lf 12214255662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332377) (lf 963870381587415094) (lf 53332287332377) (lf 53332287332377)) (node (lf 1859795) (lf 140752723427366) (lf 1859795) (lf 1859795))) (node (node (lf 50031738707987) (lf 131950321729580) (lf 140752253648932) (lf 50031738707987)) (node (lf 3825606689) (lf 17046683726) (lf 3825606689) (lf 3825606689)) (node (lf 53332690018385) (lf 8412724216084984234060) (lf 53332690018385) (lf 53332690018385)) (node (lf 2072701) (lf 7674485122781442850828) (lf 2072701) (lf 2072701))) (node (node (lf 88858040197222780681601030) (lf 1144014369836744758) (lf 140752253812792) (lf 88858040197222780681601030)) (node (lf 13758980235) (lf 1080966172666970156) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266394278) (lf 9371972930014716657754) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211543) (lf 7674638246268285353998) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 548875) (lf 3227943) (lf 1153040261392826382) (lf 548875)) (node (lf 7046897705) (lf 981896878013235276) (lf 8191246189211708604484) (lf 7046897705)) (node (lf 121510062301381) (lf 126450682986540) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638241481) (lf 1022398488668962828) (lf 15638241481) (lf 15638241481))) (node (node (lf 2885804043) (lf 3391845) (lf 8191147084731138834454) (lf 2885804043)) (node (lf 12550824083) (lf 1135030260326170720) (lf 12550824083) (lf 12550824083)) (node (lf 981902380672499858) (lf 8264979113515059462196) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13577312605488510992432) (lf 1022405086678351898) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013756563) (lf 14630821978) (lf 8191183119025716002848) (lf 12013756563)) (node (lf 105015911276699) (lf 125356405981236) (lf 105015911276699) (lf 105015911276699)) (node (lf 121510733439179) (lf 8265060181606887161914) (lf 121510733439179) (lf 121510733439179)) (node (lf 8523800631) (lf 140754334187576) (lf 8523800631) (lf 8523800631))) (node (node (lf 14832378005) (lf 131950321729582) (lf 1153043561538371622) (lf 14832378005)) (node (lf 1026930679425286276) (lf 138553095848026) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 141302345474257) (lf 1035951066443415630) (lf 141302345474257) (lf 141302345474257)) (node (lf 9445881521099733975230) (lf 6789194529629104635916) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1597603) (lf 3522881) (lf 6789122476433113088020) (lf 1597603)) (node (lf 3959808043) (lf 125351037091845) (lf 1153035867104346182) (lf 3959808043)) (node (lf 52232238784583) (lf 1135030259721961516) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941731) (lf 140752723214348) (lf 1941731) (lf 1941731))) (node (node (lf 9887797105876965343236) (lf 3408241) (lf 1153035863883120662) (lf 9887797105876965343236)) (node (lf 828761849185206420) (lf 1135033558256893957) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 65427317907479) (lf 963869282075836468) (lf 65427317907479) (lf 65427317907479)) (node (lf 132506789224625) (lf 1022425977802244128) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10256777044238889312262) (lf 98964972404780) (lf 1153035864554209312) (lf 10256777044238889312262)) (node (lf 8389042221) (lf 112162668904506) (lf 8389042221) (lf 8389042221)) (node (lf 139103322218701) (lf 8043744288718243676218) (lf 139103322218701) (lf 139103322218701)) (node (lf 16577798361) (lf 1022435875957178438) (lf 16577798361) (lf 16577798361))) (node (node (lf 2617548835) (lf 1008905281503756340) (lf 1153029268558086192) (lf 2617548835)) (node (lf 5436416071) (lf 139654889193596) (lf 5436416071) (lf 5436416071)) (node (lf 1876195) (lf 1080987063388209236) (lf 1876195) (lf 1876195)) (node (lf 3416479) (lf 140752253452300) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1237127) (lf 3408207) (lf 990896381558767636) (lf 1237127)) (node (lf 26941189349391) (lf 126450682986501) (lf 1153043564356943952) (lf 26941189349391)) (node (lf 53331750395977) (lf 1144016568389681198) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584194637) (lf 140752723230734) (lf 7584194637) (lf 7584194637))) (node (node (lf 1140973581) (lf 3441021) (lf 1153018271965249562) (lf 1140973581)) (node (lf 105015777091751) (lf 12482723884) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653068487) (lf 9298185932829023305780) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023669) (lf 124809335046180) (lf 2023669) (lf 2023669))) (node (node (lf 5972959257) (lf 9060384812) (lf 8560081973902582349860) (lf 5972959257)) (node (lf 17047216314) (lf 125358016593996) (lf 17047216314) (lf 17047216314)) (node (lf 12913288357932668993614) (lf 9371972912422530613306) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 1108019664322756792) (lf 140752723837016) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 88255274414894044227608580) (lf 1144013270459334708) (lf 1044956071641022512) (lf 88255274414894044227608580)) (node (lf 14564335817) (lf 1008905279020367916) (lf 14564335817) (lf 14564335817)) (node (lf 1892455) (lf 8486529212276024311894) (lf 1892455) (lf 1892455)) (node (lf 3162383) (lf 1153006176531857422) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1187973) (lf 3227993) (lf 6493974572352735019030) (lf 1187973)) (node (lf 131953274978448) (lf 1026940570734198874) (lf 131953274978448) (lf 131953274978448)) (node (lf 1008921229187940496) (lf 1080987063388209198) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523751535) (lf 140752723279892) (lf 8523751535) (lf 8523751535))) (node (node (lf 14026940557) (lf 1089580) (lf 7305658338692754096160) (lf 14026940557)) (node (lf 9076653868811560468630) (lf 688174) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691792317210304249880) (lf 963870381587464246) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2007157) (lf 1022424879364341808) (lf 2007157) (lf 2007157))) (node (node (lf 10404369013426299748362) (lf 138546786959367) (lf 8560081975002093977638) (lf 10404369013426299748362)) (node (lf 97322144410151951708749891) (lf 15301640276) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1585320401457315920) (lf 9371972922318135263308) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1153060609606975708) (lf 6493920523659648335884) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 127005875298467) (lf 102263507501114) (lf 990899682912272446) (lf 127005875298467)) (node (lf 1679437) (lf 963882476215304236) (lf 1679437) (lf 1679437)) (node (lf 62129454243941) (lf 8855464099248444571744) (lf 62129454243941) (lf 62129454243941)) (node (lf 3162395) (lf 1153022669206519822) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1138821) (lf 3408175) (lf 1153043559927758862) (lf 1138821)) (node (lf 15637749927) (lf 1026932874287022156) (lf 990906280384790596) (lf 15637749927)) (node (lf 130306155323533) (lf 981902372551442476) (lf 130306155323533) (lf 130306155323533)) (node (lf 8855486620552901755048) (lf 1022407284762116108) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10403029131) (lf 3408231) (lf 1153022669743390742) (lf 10403029131)) (node (lf 29140480991253) (lf 1144037459715145824) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308436063486623812) (lf 918833285265195060) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 132507192074449) (lf 1022424877887946778) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 46732801122323) (lf 15301910628) (lf 990896382364074016) (lf 46732801122323)) (node (lf 1126004372998013082) (lf 139650057355316) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 122610245001371) (lf 9371864826031473524794) (lf 122610245001371) (lf 122610245001371)) (node (lf 2089207) (lf 1044959920871243838) (lf 2089207) (lf 2089207))) (node (node (lf 990879889287708812) (lf 139647037456430) (lf 8191183127821809025072) (lf 990879889287708812)) (node (lf 56630687948871) (lf 131956428636256) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709622460577) (lf 1035953265466703950) (lf 123709622460577) (lf 123709622460577)) (node (lf 17249067249) (lf 7969786150348663422988) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 303109) (lf 3293509) (lf 8191075026037589147668) (lf 303109)) (node (lf 12550758539) (lf 131950455947342) (lf 1044956073117417542) (lf 12550758539)) (node (lf 43435743043599) (lf 1144040757645852716) (lf 43435743043599) (lf 43435743043599)) (node (lf 1958115) (lf 1022405085873045518) (lf 1958115) (lf 1958115))) (node (node (lf 9731940491) (lf 3506545) (lf 1044956069896192022) (lf 9731940491)) (node (lf 1098977826827436180) (lf 1144040758115811430) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103367511432038389123694614) (lf 8265105214304626065460) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8892402629997261095088) (lf 1022439171941974048) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 963853893275631750) (lf 102258474057733) (lf 1044956070567280672) (lf 963853893275631750)) (node (lf 8523341883) (lf 119859250413626) (lf 8523341883) (lf 8523341883)) (node (lf 1135030266232520908) (lf 9371909862027747311674) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 17248985305) (lf 140752723689542) (lf 17248985305) (lf 17248985305))) (node (node (lf 11476983971) (lf 1026919680147488820) (lf 8191246178216592326704) (lf 11476983971)) (node (lf 5973286981) (lf 5637521452) (lf 5973286981) (lf 5973286981)) (node (lf 1876069) (lf 1135033558256894036) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 5682272792713718054926) (lf 3178761) (lf 3178761)))) (node (node (node (lf 335879) (lf 3178833) (lf 8191246162823429537812) (lf 335879)) (node (lf 34637770711055) (lf 138547391594580) (lf 1153043564893814872) (lf 34637770711055)) (node (lf 62128917192777) (lf 123151745400878) (lf 62128917192777) (lf 62128917192777)) (node (lf 7315693613) (lf 1022407285298987028) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214731789) (lf 3383707) (lf 990906277566218266) (lf 2214731789)) (node (lf 135802102669463) (lf 14362001452) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571270) (lf 9372080995515052818484) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007219) (lf 1022418281623388198) (lf 2007219) (lf 2007219))) (node (node (lf 14563877015) (lf 119855693643820) (lf 990896382632509476) (lf 14563877015)) (node (lf 516145) (lf 139651667968076) (lf 516145) (lf 516145)) (node (lf 140202699612375) (lf 1135019264605536332) (lf 140202699612375) (lf 140202699612375)) (node (lf 1024123) (lf 17181728988) (lf 1024123) (lf 1024123))) (node (node (lf 1026913085091496068) (lf 100064618512438) (lf 7674701319752812838968) (lf 1026913085091496068)) (node (lf 5302231115) (lf 918834384642424876) (lf 5302231115) (lf 5302231115)) (node (lf 65427854647335) (lf 9372081014206750490710) (lf 65427854647335) (lf 65427854647335)) (node (lf 3326223) (lf 990879888481452046) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1253521) (lf 3391835) (lf 990879889018322966) (lf 1253521)) (node (lf 3959857203) (lf 1080983766396960858) (lf 3959857203) (lf 3959857203)) (node (lf 8855446076609772716176) (lf 1135039055815114798) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7449927759) (lf 1022408384944848918) (lf 7449927759) (lf 7449927759))) (node (node (lf 7674638256168252850316) (lf 12080685108) (lf 7010555469509138186272) (lf 7674638256168252850316)) (node (lf 11511025036863824265240) (lf 15301640238) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101272265) (lf 8486466144289054965814) (lf 15101272265) (lf 15101272265)) (node (lf 7852564565) (lf 124809335144496) (lf 7852564565) (lf 7852564565))) (node (node (lf 14698111115) (lf 139646432804871) (lf 7674701309857208188966) (lf 14698111115)) (node (lf 14161600707) (lf 17046683732) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212113) (lf 119852807913550) (lf 123710025212113) (lf 123710025212113)) (node (lf 14093884496544902529118) (lf 8191029985643268849676) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1035927981128999046) (lf 1035930177802911802) (lf 1153030369009254462) (lf 1035927981128999046)) (node (lf 59928820162629) (lf 1080976068271767596) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129454227529) (lf 9371981940512506298464) (lf 62129454227529) (lf 62129454227529)) (node (lf 3178785) (lf 7674728318260832927758) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1204359) (lf 3309873) (lf 6789077440436839301140) (lf 1204359)) (node (lf 12416589993) (lf 1080976069815566412) (lf 990910678431367236) (lf 12416589993)) (node (lf 8707854109071898132676) (lf 1144031961552699436) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 892971) (lf 1022424876948422668) (lf 892971) (lf 892971))) (node (node (lf 11476787339) (lf 3260777) (lf 1153025968278323222) (lf 11476787339)) (node (lf 3557072917) (lf 1080989262411497479) (lf 3557072917) (lf 3557072917)) (node (lf 12544308436063486509076) (lf 8855355988668131672116) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 132507191877809) (lf 124809334964250) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10182981059645284720644) (lf 16107233392) (lf 7674737335355692335136) (lf 10182981059645284720644)) (node (lf 483373) (lf 12214501430) (lf 483373) (lf 483373)) (node (lf 9224371956933029609626) (lf 1080966172667134010) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17114783975) (lf 1022431477776384068) (lf 17114783975) (lf 17114783975))) (node (node (lf 120957017686156) (lf 918833288956182580) (lf 7674701315354766327856) (lf 120957017686156)) (node (lf 127008023060679) (lf 131956697071716) (lf 127008023060679) (lf 127008023060679)) (node (lf 8302034753247350751392) (lf 1144052852273938510) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 17249050849) (lf 7010591487311040937996) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1351813) (lf 3260743) (lf 7231862348601457147924) (lf 1351813)) (node (lf 24741897609229) (lf 117653516222469) (lf 1153049061244076102) (lf 24741897609229)) (node (lf 100949364644900102929465358) (lf 1008905279020367918) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1859787) (lf 1022418280012775438) (lf 1859787) (lf 1859787))) (node (node (lf 1171471) (lf 3473779) (lf 6051252716781923729434) (lf 1171471)) (node (lf 34638441930791) (lf 1144046255673950320) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610110881991) (lf 8855419039062914973748) (lf 122610110881991) (lf 122610110881991)) (node (lf 974965) (lf 1022408385884373028) (lf 974965) (lf 974965))) (node (node (lf 1677910037) (lf 112159112134700) (lf 1153012775078117412) (lf 1677910037)) (node (lf 34638576148527) (lf 131953878499386) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701915) (lf 9298140900131284402234) (lf 69825498701915) (lf 69825498701915)) (node (lf 16443449529) (lf 1022439175163199568) (lf 16443449529) (lf 16443449529))) (node (node (lf 1351717) (lf 1035926879402246196) (lf 8191291214212866113584) (lf 1351717)) (node (lf 7047159881) (lf 138546786975788) (lf 7047159881) (lf 7047159881)) (node (lf 107598678076771388835266596) (lf 8265123247394833252438) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293449) (lf 7305586271203111387150) (lf 3293449) (lf 3293449)))) (node (node (node (lf 598033) (lf 3342673) (lf 999920073488187412) (lf 598033)) (node (lf 62125695688749) (lf 981902375571374166) (lf 1153049062854688862) (lf 62125695688749)) (node (lf 101553901350691461298454544) (lf 119852807913518) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175177957) (lf 1022424877485293588) (lf 16175177957) (lf 16175177957))) (node (node (lf 5436088337) (lf 3506559) (lf 999920073890840602) (lf 5436088337)) (node (lf 105015642742935) (lf 15435874348) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061472918) (lf 9371783759039157452854) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023603) (lf 1022431475763118118) (lf 2023603) (lf 2023603))) (node (node (lf 12416458905) (lf 125353251864620) (lf 7969885242734605287460) (lf 12416458905)) (node (lf 4228259873) (lf 15033172046) (lf 4228259873) (lf 4228259873)) (node (lf 139653010940122) (lf 8486466156383682871372) (lf 139653010940122) (lf 139653010940122)) (node (lf 2072827) (lf 140753059471464) (lf 2072827) (lf 2072827))) (node (node (lf 1368103) (lf 1035927978913873974) (lf 990906279579484216) (lf 1368103)) (node (lf 6107521091) (lf 102260219002924) (lf 6107521091) (lf 6107521091)) (node (lf 128108608413863) (lf 9298167939321234718810) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277077) (lf 7305658328797149446158) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1646745) (lf 3162463) (lf 7231862349700968775702) (lf 1646745)) (node (lf 12282405043) (lf 1026943867054456839) (lf 12282405043) (lf 12282405043)) (node (lf 6107619411) (lf 819754093462863924) (lf 6107619411) (lf 6107619411)) (node (lf 7449731119) (lf 1022425977131155478) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812127763) (lf 13691297868) (lf 7969786161343779700768) (lf 1812127763)) (node (lf 12416639129) (lf 17046683694) (lf 12416639129) (lf 12416639129)) (node (lf 12765696389844703002698) (lf 8486529194683838267446) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2007269) (lf 140749300523056) (lf 2007269) (lf 2007269))) (node (node (lf 981886983751221386) (lf 100064484048942) (lf 990899681301659686) (lf 981886983751221386)) (node (lf 55531042086981) (lf 126458199326806) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345490649) (lf 1135024762163740750) (lf 141302345490649) (lf 141302345490649)) (node (lf 115457101795695841518534718) (lf 7674566187574735667212) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3288670247) (lf 1135009369605242938) (lf 8191327250706466537534) (lf 3288670247)) (node (lf 12248998395249496195084) (lf 123151745400876) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13282160193960348811304) (lf 9298194966416557129828) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3326241) (lf 990900779202691086) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 548871) (lf 3309861) (lf 990910674807488526) (lf 548871)) (node (lf 7046766629) (lf 112159246368844) (lf 1153049060707205182) (lf 7046766629)) (node (lf 114912724082829) (lf 139646433083436) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789404873) (lf 9372081023002843512934) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1812045835) (lf 3490145) (lf 7674593214670058078230) (lf 1812045835)) (node (lf 12282388643) (lf 1080987063388209157) (lf 12282388643) (lf 12282388643)) (node (lf 14430134419) (lf 7527109350565335220276) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 1130525562327777302) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10403111059) (lf 1106004) (lf 7010591498306157215776) (lf 10403111059)) (node (lf 4228341787) (lf 117659824472116) (lf 4228341787) (lf 4228341787)) (node (lf 122610379350227) (lf 918836583800078394) (lf 122610379350227) (lf 122610379350227)) (node (lf 2023543) (lf 124809335210040) (lf 2023543) (lf 2023543))) (node (node (lf 14832328853) (lf 8926167086) (lf 1153035864956862502) (lf 14832328853)) (node (lf 125907840311491) (lf 125358956118106) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709890961617) (lf 1135026961187029070) (lf 123709890961617) (lf 123709890961617)) (node (lf 140203773386943) (lf 7231862344203410636812) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1597579) (lf 3277113) (lf 8559982885914686996500) (lf 1597579)) (node (lf 3020251171) (lf 117656804573262) (lf 990906280519008326) (lf 3020251171)) (node (lf 8707854109071898083468) (lf 1144034160575987756) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 614443) (lf 124809334849548) (lf 614443) (lf 614443))) (node (node (lf 1155085) (lf 3506539) (lf 8191246163922941165590) (lf 1155085)) (node (lf 101716973625493) (lf 1144039658738401380) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 1080962874132250676) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507057660081) (lf 1022418281220735008) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10256632912558071889926) (lf 17046757502) (lf 990906277968871456) (lf 10256632912558071889926)) (node (lf 434221) (lf 131953610063926) (lf 434221) (lf 434221)) (node (lf 139103053766861) (lf 1080966172667183162) (lf 139103053766861) (lf 139103053766861)) (node (lf 16577650871) (lf 140752723673156) (lf 16577650871) (lf 16577650871))) (node (node (lf 15100813465) (lf 963869285229969460) (lf 990899681972748336) (lf 15100813465)) (node (lf 1035945575395639430) (lf 139653412798566) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 827491) (lf 1035947767908483156) (lf 827491) (lf 827491)) (node (lf 3195139) (lf 1153030365653811212) (lf 3195139) (lf 3195139)))) (node (node (node (lf 319495) (lf 3440973) (lf 7674638249566820237332) (lf 319495)) (node (lf 3020201997) (lf 125353251864660) (lf 999920077514719312) (lf 3020201997)) (node (lf 62128917192783) (lf 918836583665713198) (lf 62128917192783) (lf 62128917192783)) (node (lf 1941613) (lf 124809334865934) (lf 1941613) (lf 1941613))) (node (node (lf 9664848006) (lf 3375485) (lf 7969732114849716273178) (lf 9664848006)) (node (lf 93696104730989123407855654) (lf 376876) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122609976631495) (lf 9298167918430513791028) (lf 122609976631495) (lf 122609976631495)) (node (lf 974931) (lf 1022425978070679588) (lf 974931) (lf 974931))) (node (node (lf 3825410069) (lf 9060335660) (lf 7969786163542802956324) (lf 3825410069)) (node (lf 12819316918) (lf 117661435084876) (lf 12819316918) (lf 12819316918)) (node (lf 69825364451415) (lf 9371954898024021098554) (lf 69825364451415) (lf 69825364451415)) (node (lf 1153056760913527000) (lf 124809335472216) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 88255274378863047984037892) (lf 1135006071204577332) (lf 8560262124484747264048) (lf 88255274378863047984037892)) (node (lf 14027399365) (lf 98961684070444) (lf 14027399365) (lf 14027399365)) (node (lf 9003074085041039229092) (lf 8855446079352376918102) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260685) (lf 1153003977508569102) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1253511) (lf 3424599) (lf 8559982887014198624278) (lf 1253511)) (node (lf 16107577512) (lf 1135024762902249558) (lf 16107577512) (lf 16107577512)) (node (lf 132506252353737) (lf 1008926169741606958) (lf 132506252353737) (lf 132506252353737)) (node (lf 16980484301) (lf 124809334915092) (lf 16980484301) (lf 16980484301))) (node (node (lf 14026940559) (lf 8926167047) (lf 7969732118148251156512) (lf 14026940559)) (node (lf 9076653869361651925142) (lf 12482723886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103971162662587912732344344) (lf 981884780365332534) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1859763) (lf 140754334040102) (lf 1859763) (lf 1859763))) (node (node (lf 50031738707979) (lf 131948911886343) (lf 1153049058962374692) (lf 50031738707979)) (node (lf 1441185969377509408) (lf 14362001492) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 53332690018337) (lf 8855446073854818779212) (lf 53332690018337) (lf 53332690018337)) (node (lf 1711436586065756268) (lf 1152999579327774732) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 88859811084653856798556166) (lf 1144014369970962486) (lf 8560289150480558047288) (lf 88859811084653856798556166)) (node (lf 14698504387) (lf 1144016568389681196) (lf 14698504387) (lf 14698504387)) (node (lf 9076843046387410583718) (lf 9371981937213971415130) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227927) (lf 990888684574605326) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 286739) (lf 3309863) (lf 999920073085534222) (lf 286739)) (node (lf 11342766245) (lf 1008918475777507404) (lf 8560181070686570725444) (lf 11342766245)) (node (lf 130306155323589) (lf 131948912214060) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638241449) (lf 1022399588180606988) (lf 15638241449) (lf 15638241449))) (node (node (lf 5033287691) (lf 3424613) (lf 1153018271696814102) (lf 5033287691)) (node (lf 6863008549520194945170) (lf 1135030260460388448) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 46734814781461) (lf 8412553066105004310580) (lf 46734814781461) (lf 46734814781461)) (node (lf 13577312605488510795824) (lf 1022407285701640218) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161240211) (lf 14630838362) (lf 8560118000500578123808) (lf 14161240211)) (node (lf 105015911211163) (lf 126455917625396) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510733439131) (lf 8412634134196832010298) (lf 121510733439131) (lf 121510733439131)) (node (lf 7986798679) (lf 1022424880303865918) (lf 7986798679) (lf 7986798679))) (node (node (lf 14832377997) (lf 131950455947310) (lf 7010591507102250238000) (lf 14832377997)) (node (lf 1026932878448541828) (lf 139652607492186) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123709890896033) (lf 1080987063388209230) (lf 123709890896033) (lf 123709890896033)) (node (lf 9408965512754617893054) (lf 7010555458514021908492) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 7158066364012550996100) (lf 3490115) (lf 7674566191972782178324) (lf 7158066364012550996100)) (node (lf 3154468875) (lf 125353386082382) (lf 990910678565584966) (lf 3154468875)) (node (lf 44535523106831) (lf 1144037459110920236) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056429) (lf 140754333827084) (lf 2056429) (lf 2056429))) (node (node (lf 81000834017446539126980612) (lf 3441009) (lf 8560262110191096102934) (lf 81000834017446539126980612)) (node (lf 1098979476296319140) (lf 1135033558861054054) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 65426780905495) (lf 981883680853753908) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419117745) (lf 1022431475360464928) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 118209782161559) (lf 98965106622508) (lf 990910676015448096) (lf 118209782161559)) (node (lf 1564735) (lf 12482887738) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 8265105217603160948794) (lf 15101305037) (lf 15101305037)) (node (lf 16577798329) (lf 124809335324742) (lf 16577798329) (lf 16577798329))) (node (node (lf 11208532131) (lf 1008905281637974068) (lf 7674737344151785357360) (lf 11208532131)) (node (lf 5973286983) (lf 98959536537644) (lf 5973286983) (lf 5973286983)) (node (lf 1892579) (lf 1135030259721961556) (lf 1892579) (lf 1892579)) (node (lf 3514795) (lf 5534689832924518449166) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1368199) (lf 3440975) (lf 8191210134026410508308) (lf 1368199)) (node (lf 34637904994343) (lf 126452897726548) (lf 1153049061915164752) (lf 34637904994343)) (node (lf 62127843418185) (lf 112155421147182) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584194605) (lf 140754333843470) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214731791) (lf 3473789) (lf 1153025968546758682) (lf 2214731791)) (node (lf 105015777091735) (lf 13690830892) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976533143) (lf 9371972909123995729972) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056437) (lf 1044959919126413348) (lf 2056437) (lf 2056437))) (node (node (lf 10268893333) (lf 117656670355500) (lf 1153018272636338212) (lf 10268893333)) (node (lf 17047216310) (lf 126457528238156) (lf 17047216310) (lf 17047216310)) (node (lf 123710025195735) (lf 9372026955618059157562) (lf 123710025195735) (lf 123710025195735)) (node (lf 1153056760108089528) (lf 140754334449752) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 99517145063587) (lf 837769595174993974) (lf 140752253747248) (lf 99517145063587)) (node (lf 15638077641) (lf 1080962874132037676) (lf 15638077641) (lf 15638077641)) (node (lf 65427989127239) (lf 8855464093750886432854) (lf 65427989127239) (lf 65427989127239)) (node (lf 3211535) (lf 6493974567954688507918) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1253509) (lf 3277145) (lf 6789122477532624715798) (lf 1253509)) (node (lf 131953274978448) (lf 1026940570868416602) (lf 131953274978448) (lf 131953274978448)) (node (lf 1080978823225868432) (lf 1135030259721961518) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7584211023) (lf 140754333892628) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879587985) (lf 1105964) (lf 7674593220167616217120) (lf 11879587985)) (node (lf 1515577) (lf 14362001454) (lf 1515577) (lf 1515577)) (node (lf 15101272279) (lf 981884780365381686) (lf 15101272279) (lf 15101272279)) (node (lf 8389566565) (lf 1022425978875985968) (lf 8389566565) (lf 8389566565))) (node (node (lf 12550627475) (lf 138547525812268) (lf 1153018272770555942) (lf 12550627475)) (node (lf 13356277955) (lf 15435874388) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457315872) (lf 9371981929517390020684) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 1153060609606910172) (lf 7231790286609372577804) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 819747502366670982) (lf 102263641718842) (lf 8191237178713918963774) (lf 819747502366670982)) (node (lf 44535388921925) (lf 981896874993221676) (lf 44535388921925) (lf 44535388921925)) (node (lf 57731273498665) (lf 9298185957018279116896) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195163) (lf 990896381156114446) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 1153049057485979662) (lf 1204357)) (node (lf 11879653541) (lf 1035940071326973957) (lf 8191291225207982391364) (lf 11879653541)) (node (lf 121509793800333) (lf 1008923970718318636) (lf 121509793800333) (lf 121509793800333)) (node (lf 909421) (lf 1022408384273760268) (lf 909421) (lf 909421))) (node (node (lf 11476770955) (lf 3424615) (lf 7674701301061115166742) (lf 11476770955)) (node (lf 3825639461) (lf 1035953265466703877) (lf 3825639461) (lf 3825639461)) (node (lf 12544182333624451366932) (lf 8043699249423435006004) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 132507192074417) (lf 1022425977399590938) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10182836929063844724740) (lf 15301927012) (lf 7674728328156437577760) (lf 10182836929063844724740)) (node (lf 1126002723126591642) (lf 102266795671606) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 120410684874907) (lf 981886979388588090) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023655) (lf 140752723623998) (lf 2023655) (lf 2023655))) (node (node (lf 120957017735316) (lf 819754097153851444) (lf 8560118009296671146032) (lf 120957017735316)) (node (lf 98530627489893313900199942) (lf 138553498501216) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 141302345441441) (lf 1135032458745249870) (lf 141302345441441) (lf 141302345441441)) (node (lf 17249067233) (lf 990888684440387596) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 565253) (lf 3342661) (lf 8560009907512451268628) (lf 565253)) (node (lf 102266058326154) (lf 138547391594574) (lf 140752253927494) (lf 102266058326154)) (node (lf 52232104534031) (lf 1135039055815114796) (lf 52232104534031) (lf 52232104534031)) (node (lf 2056431) (lf 1022407284896333838) (lf 2056431) (lf 2056431))) (node (node (lf 13758472331) (lf 3359091) (lf 140752253534230) (lf 13758472331)) (node (lf 1098979476296204436) (lf 1144040758250029158) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122610110882003) (lf 9298122882434240004148) (lf 122610110882003) (lf 122610110882003)) (node (lf 9445818464107209818288) (lf 1044959918857977888) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 7896026202252887867526) (lf 102263507337260) (lf 140752253616160) (lf 7896026202252887867526)) (node (lf 4228309039) (lf 123157785346106) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 8265123232001670463546) (lf 1826911) (lf 1826911)) (node (lf 17248985273) (lf 140754334302278) (lf 17248985273) (lf 17248985273))) (node (node (lf 12013854883) (lf 1035926877187244037) (lf 1153030368069730352) (lf 12013854883)) (node (lf 7047028805) (lf 117653515911212) (lf 7047028805) (lf 7047028805)) (node (lf 57731139018789) (lf 1144040757645852756) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211529) (lf 5903633721598635327502) (lf 3211529) (lf 3211529)))) (node (node (node (lf 598023) (lf 3211601) (lf 8191291198819703324692) (lf 598023)) (node (lf 91277957943850287122169894) (lf 138547525812308) (lf 1044957174105440350) (lf 91277957943850287122169894)) (node (lf 62128917192721) (lf 126450682937390) (lf 62128917192721) (lf 62128917192721)) (node (lf 8389501005) (lf 1022413882368851988) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288473613) (lf 3408255) (lf 8560226083593100328986) (lf 3288473613)) (node (lf 105015642841255) (lf 14630469676) (lf 105015642841255) (lf 105015642841255)) (node (lf 8191327264458147414166) (lf 7527109351664846848054) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056439) (lf 1022421580158320678) (lf 2056439) (lf 2056439))) (node (node (lf 10805780629) (lf 119855827861548) (lf 1153025969217847332) (lf 10805780629)) (node (lf 516129) (lf 688206) (lf 516129) (lf 516129)) (node (lf 1144037465621479638) (lf 1144026463994495052) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1040507) (lf 17181925596) (lf 1040507) (lf 1040507))) (node (node (lf 8412526037914533249156) (lf 981884783385329718) (lf 8191210153817619808312) (lf 8412526037914533249156)) (node (lf 5167996995) (lf 981884780365135916) (lf 5167996995) (lf 5167996995)) (node (lf 108203214782563847118798918) (lf 8412724223781565628506) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178773) (lf 8560009904213916385294) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1384593) (lf 3440987) (lf 8191075027137100775446) (lf 1384593)) (node (lf 3557187619) (lf 1135026961791287386) (lf 3557187619) (lf 3557187619)) (node (lf 1728595) (lf 1144046255204073518) (lf 1728595) (lf 1728595)) (node (lf 7449927727) (lf 1022413882503069718) (lf 7449927727) (lf 7449927727))) (node (node (lf 1204243) (lf 12080701492) (lf 7231916398394055458848) (lf 1204243)) (node (lf 101717107974297) (lf 15435874350) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101272217) (lf 8855401025763917086774) (lf 15101272217) (lf 15101272217)) (node (lf 7852564533) (lf 1044959919931719728) (lf 7852564533) (lf 7852564533))) (node (node (lf 14698373275) (lf 139647037456428) (lf 990896382766727206) (lf 14698373275)) (node (lf 14161633475) (lf 119861129461846) (lf 14161633475) (lf 14161633475)) (node (lf 141302345490653) (lf 126450682986574) (lf 141302345490653) (lf 141302345490653)) (node (lf 14093884496544902529086) (lf 6051252709085342334988) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1035927981061849222) (lf 1035930177937129530) (lf 8560226103384309628990) (lf 1035927981061849222)) (node (lf 44535388872717) (lf 1135019264605519916) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454227497) (lf 9298240000213807661152) (lf 62129454227497) (lf 62129454227497)) (node (lf 3211553) (lf 990899679691046926) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1335431) (lf 3408183) (lf 7231799298206673846292) (lf 1335431)) (node (lf 15637815465) (lf 1135019265209892940) (lf 8560262135479863541828) (lf 15637815465)) (node (lf 8117504253868195217548) (lf 1008926169741606956) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909411) (lf 1130511268005314572) (lf 909411) (lf 909411))) (node (node (lf 13624270987) (lf 3309929) (lf 8191237156723686408214) (lf 13624270987)) (node (lf 7852171285) (lf 1080989263955099748) (lf 7852171285) (lf 7852171285)) (node (lf 1761367) (lf 9371864822732938641460) (lf 1761367) (lf 1761367)) (node (lf 132507057856721) (lf 140752723329050) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12147925139) (lf 16912449541) (lf 7969885240535582031904) (lf 12147925139)) (node (lf 1024059) (lf 117659958689846) (lf 1024059) (lf 1024059)) (node (lf 9224362949183415074970) (lf 1135009369000886330) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17114783959) (lf 1022435875822960708) (lf 17114783959) (lf 17114783959))) (node (node (lf 1318945) (lf 918833289090400308) (lf 990896383437815856) (lf 1318945)) (node (lf 963880284776317062) (lf 138553766936676) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9445746397716005191840) (lf 1008923970718318676) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 141304224686305) (lf 7674701295563557027852) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1613957) (lf 3293511) (lf 990882087907393556) (lf 1613957)) (node (lf 3020251149) (lf 117656804573268) (lf 990910679236673616) (lf 3020251149)) (node (lf 1712209) (lf 1080962874132037678) (lf 1712209) (lf 1712209)) (node (lf 1859755) (lf 1022424877082640398) (lf 1859755) (lf 1859755))) (node (node (lf 9961448974183116652550) (lf 3252619) (lf 6493974574551758274586) (lf 9961448974183116652550)) (node (lf 34638441930775) (lf 1144046255808168048) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804653084887) (lf 9371927873127721943092) (lf 135804653084887) (lf 135804653084887)) (node (lf 958563) (lf 1022413883442593828) (lf 958563) (lf 958563))) (node (node (lf 2214797335) (lf 112155286667271) (lf 6789194542823244169252) (lf 2214797335)) (node (lf 69823216705591) (lf 138550948364346) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690001999) (lf 9371927876426256826426) (lf 53332690001999) (lf 53332690001999)) (node (lf 17248887001) (lf 1044959922079203408) (lf 17248887001) (lf 17248887001))) (node (node (lf 55528357404707) (lf 1080962875541815348) (lf 8560226095687728234544) (lf 55528357404707)) (node (lf 13490512069) (lf 139646432821292) (lf 13490512069) (lf 13490512069)) (node (lf 130307766132933) (lf 8855419057754612645974) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326217) (lf 7674521152677973508110) (lf 3326217) (lf 3326217)))) (node (node (node (lf 598057) (lf 3375445) (lf 140752253517844) (lf 598057)) (node (lf 7583703087) (lf 1008923973335646294) (lf 7583703087) (lf 7583703087)) (node (lf 101553901350691461164236816) (lf 125351037141038) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16980517101) (lf 1130511268542185492) (lf 16980517101) (lf 16980517101))) (node (node (lf 5436219409) (lf 3539327) (lf 140752253567002) (lf 5436219409)) (node (lf 135802505322647) (lf 16107044908) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798001593970114710) (lf 918834384776822838) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056419) (lf 1022435873809694758) (lf 2056419) (lf 2056419))) (node (node (lf 14563942553) (lf 125351036813319) (lf 1153030367264423972) (lf 14563942553)) (node (lf 466993) (lf 15435874382) (lf 466993) (lf 466993)) (node (lf 139653010940118) (lf 8412697194487219961932) (lf 139653010940118) (lf 139653010940118)) (node (lf 2089211) (lf 140754334580840) (lf 2089211) (lf 2089211))) (node (node (lf 30239724216359) (lf 1080963975053443126) (lf 8191291218610912624696) (lf 30239724216359)) (node (lf 6107521035) (lf 963872580610506796) (lf 6107521035) (lf 6107521035)) (node (lf 131407143297191) (lf 9371954915616207143002) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293461) (lf 990883187016384526) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1646761) (lf 3318163) (lf 7674584207470803320854) (lf 1646761)) (node (lf 12550840499) (lf 1026943869403299936) (lf 12550840499) (lf 12550840499)) (node (lf 6107586627) (lf 819754093865517108) (lf 6107586627) (lf 6107586627)) (node (lf 16175194343) (lf 1022431474689376278) (lf 16175194343) (lf 16175194343))) (node (node (lf 10134659219) (lf 13691314252) (lf 990888685782564896) (lf 10134659219)) (node (lf 12416622761) (lf 102266661453876) (lf 12416622761) (lf 12416622761)) (node (lf 12765696389844703002650) (lf 9371972910223507357750) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2007221) (lf 140754334122032) (lf 2007221) (lf 2007221))) (node (node (lf 10805797013) (lf 100064618266670) (lf 1153029267886997542) (lf 10805797013)) (node (lf 97926090784102505085681668) (lf 131955757547606) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025179297) (lf 1144031961552699470) (lf 123710025179297) (lf 123710025179297)) (node (lf 141304358953151) (lf 7969714092754625363980) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 3825541159) (lf 1135009369739460666) (lf 999920076306759742) (lf 3825541159)) (node (lf 12249124497688531386380) (lf 125351037091884) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13282160193960214593576) (lf 9371981942711529554020) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3178789) (lf 1153030365788028942) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p32561 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e6e6e1853f1b1135e62a085431af14de6232876126f1312e625875f0ec60d329ccc15502654e5e6fd8ddd0a8e3722969d2d30f854e16234808098973c643af8763270a354419d8c4aa70b0cd49c248219182208245dc8c111761b2a9cac8bf10d94e4e3fa939191861f329c7c86d271b22fc3fc5367a6ce37ac6ce85451ba94e2e384867309b6136429b83930efa4c3c2eb5389863a0c6c5e853879aa20c7461d5385866631e29c1c85726ff23143e15367a6fe151c9b3537f9b82152c6c3537d869a0b927afc15f17c703bc04049f792de4e0436f86d70c6e1b3c35986b10e924df410e80f313ee3d7c04092b700a217945f18ab293ef27dc7afc03d007e3d7c76985b71e5127de07986cf0dae1d2410e937d01024adc31b86df0dae1794028876317c60c7c4fb4be39ebe3b9c2e88f3692df4e0436f86d70c6e1b3c9bf8be30c161acc35885c50e920874079803f010225bc3b1893986560c7c49c496f8ec627fc18e896ea7031b5c31b86cf0c221ac46a5c3cd0e8d30c6078808097c71d8c618832b063e2f8a618c7631a960c74618537f8dae1d8c367937d26fe1d2c786815f06c23aea9bfc60b06024dfc6a5831b19994dfe180860b191f0ca418f8c8ea6fb1b5c367874702c21d229bdc395145d4de629a8f5694db29bc5368080a6ef01840e3937590021eda3ddc7bb023222a43ee537389da4b6e03092db10dd4dc6030845f26df1ee445f8858a6db08741324803917e200a9b5c0e701014da60b08080a6cf15246be5365a4de1bc430d8766a6c703c40d5807d08e54d86146828b262d4d7e3af871d0d061e2a9aec0ef0355219e460886690a72224429535b82c2087407980809047208c9acc8b311314d5e12d8258a6ab11f429c84fca6a701fc1375351872a3cd29a7c8cb11054bce2d492f2a69b1c243398774a697039406253498c7a1b9428f5329872a175a451c5ed0d1921d643a88a326514c6e3b19265062e499c145828d26351fb646187eca68f4b6c03052658ec6190c119823524c94d1633086b0a68719b43ba5341914a18a299fc6810f114cf638f8788a6331d8c374828b051a4c6429047ad8f5a232299dc4430d1d4c063ac83d90cae4c0299cc8d510e54a563b1817b07d24a5499b477b8eae1dea99bc763046a05ec18b53358cf21dea945c7632515221e38687788f5f1ebc4435333820e04ea998c66d0e1a1dd23d9c4e3096509ae299842284cf09ac03b826689bb21cc3d988ab0d1d135e26e86db09ad1dde33d87570e1a0d0c3bb532f8eae1d9c40c932d8eae1c2433987768bb716a42ed532b842a083c2e3532989fa1b2431448a18f66228431453278c52095c45188cb10294c9631488c711aa2282991c5af0b6607c243dc7af10f54c863b18770a507195c469c5490eae4c7c3b388c70f6621cc4699282a63f15241ed86790eae1af4360877508e213f298ec8cb10e94c6e1f4931987ce00ba98bc3e507c200ba98ac77508e311c443a53138c9e234c3d988ab26230984346530fa5ee2362986c5b10b6600ba985c70b0a961dd2984c8cf109322cc42453078d1a4c1646488cb11591e963d287cd01814c0e93488aaa603235c3d6887511a61ecc46387670d8213f297fc66d25fb1d5c3bb52fb84c21a3a97cc5ad0e02198c2e352e3836e0a140fb4819a5c6234a3d8c7b110314bde4608896a5eb089412e8256a4e349c431452f3872a176a978c0eb04d94bbe314887911662292185c22d04f20c2a976c47909611dd63ab8774a5d34ba443952eb91a64ba646a8842a5cf08b412f8256a5cb21cc971c8d5118d205e4598816a5c3205c45988daa5bf03fc09152dd809e07ba96dc8a90f754b661b783a0a5af00f410781af03ad0ade1678302855b0ab436a82b6a5ab1f64969c8c50fed4b46241851aa59f041408186eaa59b09fc18852cb82661c9c09a52c984fa0b9a963c3c108dd4b162c285830d6d12fe25b84bf0dd5440e96290f3041a440a962c2090416443a961c10f0a261232960c03b02b20202266c5dd078a133295fc5af0bbe191295ec1af03a94ae637f82b0a237014495c5117a22e446c1d9912aa57719943308614a5730dcc1cf511787760edc88b44cd809e133295bc04f0426020295ac5150c894ace1f18644899b07cc01683a2898f133426386eaa56301441e28080a27744ec344912ca06b40e43c19034a55f0c0c956c6ff05694aae0bf82b4a553062c15a4801918a2002952c20f25494a9e0ae81aaa54b013c0d781f2a547013c10881f480030034001800100c20e5c3da8839918620e2950c75d0cc61c043b5529f879e020294ec07509f14a6e42586290f5e229a94cc47909c612c294bd27f0ad911c63d688d688d711ac03c8470a52b1ba42905263a4c6148293dc5a70dee195493d529384fe0ad2948c87308f60df43d9885f09294a3e271856ca51b16b42e2528b86260c5436a86330ee14a263f388bf0fa14a1e39386eaa50b1d841f1851ea5071d5c33c83db0eea1b1c27e482d8f6220b2940c3c90e8d49fe9348880a4fb0e1c017527b838616f293cc4410ad949de3ab887310ea1ecc3d688c711ae1d9c30b8774a4eb1d5c33d82250eee49ce31488d724e3232c451526f8eb249b623d84fca4d70dbc1df86fd071949a646a88d2a4cf147c3748316a4cb147c931c489091600ba930c7210f1d497e03a807b04dd) (ReplayFast.packedGroup 6 0x1da28bfc75522fd266e01e899a8daf197436b53498ec24d22991c04f264549ae01f926a9f1709141208f8aa75b037c9d653b18afe13e29d6c3ad0f8531d603081170fb21eda61bd1990582423a5decc3704be09845de4c3798ea096c61b53a9874616c41ba86eaa74b1bac0889380a74718fc11a82330dd64e862428487005d4e0631f9380951b052401b8a8ca70318f4052930ca6eb0ddc1f5802309194dbe0ce8197012a02ea2ecc6730bb10dce1b983a0a69f1b4436c87469d771bf42d685c70e92086475d526d8dfa182c3a351e9861e19128bfc7590eae37aa874c05109ad10f61ea84410879415e8f483652271374e384870b1ba53fc67f8825122f527d617e89f49b0f495c8b185b72441171637e92810b89312e0978c4a8ea3361c3a85055a23216dc8744d878a8614f46c347519b2215246ee474f8e9e1b343a84fb19e3216927a7c3c307920de278cc4f51e313b9e0aa81530e953aee3a3874902c20c0a625c4f309ad27d617d8080933701a400f81d69243415c7d8842f20a922962d486770e222292464d34f119122960f185d891331b4c25d874a912f16bc75d48118e2a2552031c8b31021006649086410032018c74586d9112e0d1c4aa88a518963c5a44bc9f7113107be1ed926e80c72484745832b1eb624b200cc9210c823a2c77388970ee6018c00c8071189622644fb81ef06923aec8bd899b063e26024cdc31f13ea078c4e74899863e266a44bcee7007e1b5c031801900e23d3c0f78ebb112e0ce419d897c912f018c038801903de225c7ad8978912f225c7ad89b8912f19ec384932d11b622cc44c8f5b1362265c0f188969eb700ec01e8f0c9e9f27dc7a2c32b12593b9e7a28ee7114a1c541a389549e8b00ec01e8f0d11e93cde01d803d1e1a265a794c03b007a2724786c6ff25253b9e4fb88f49da71fb40b44ec5864e24a275dc6050e2e250a745c329124139be3028e5f8cfe1aca717c34512a9387e23e854709fd2146459885098970cec19a89809583151c3ba4a8d89224e9225cc4b90dd528de4e289f78dfe27da43ac25b10e9286631d86b693ef00ec01e827d13ed204e46a881293ef0be4159499183f63b8a4c4d3a300c125be03093a301652556340878a928719fc2f248978b4e00f401f913d0bb216dc8bf4875844a095a439c87311aa22042b6484da5d20fea3a9c71909de1d1a36bc5ad0dad1b8e44b88c1109d1b5e37e860b0b8919063b187530ebe1d844b789f70bd6181436b88750c8210fc37184631099190601c803f0c8210844c48a1e90eb1b5c01c803f13ee18144b7875f0c821d8c32886ef10ea10844528989143227ac19a932e914b0c7c501487592de194436b8039007a27dc3b086ad114a38bc43a48a5807200f43af8e2f12e521d64a188d312a921362d38a77158227f4557896b151a28dc11487090ce6195429e83db10ea232c426889511ae10f42ec877d04aa2642371c6050b4e1d843af87530ec6387c32986e314ee2b044fe8aaf12d60f6411486730c5222944598879146e29542a4926c8dc71d8c3718c4a912322cc4484e2f9dfe3b4c1218e2e9c3f27ac50f83251279312e4f8832512951b8e01d8039007a00fc37186cf06fa387c72f8ec5048e0a7415a892c93133d1479483f71c5d1e9602187a48ffb19cc2eb47b9917e1ee403047cd90ba069441587fc8f871174370d36f00c11b5e37086cf0dae4e044fb86130c6e262435b896f18963b9c9d586050d0a3aec3e187450f9923360309375038921b644788c111991f361b08f0c8f873d1436786d727563aec06e874b1e9e0ee40a6856b08ba216442a8857117e230c462886d0f9a1f0c27684eb093e3a2c1d1836f1e5200dc1be84911cde3d5c960819101ca38bc727808501593a2e79b8049094e3a2c0a9808101d603947178e4f010a0302370c6cf0dae4e044fb86130c6e262435b896f18963b9c9d586050d0a3d1475d80dd1eb61d2c7a783b9029a15ac37083a527423cdc072804901024b040a98e6f27523a2a370cf451e9e0ee437086d7093e13ac43688bf10b2117c9d693a109b603949d7c15301014eb61f683a125b2009c79483f71c5e03ac05d4f5b9e8a4eb4279808101ca393c9d08433097a3d6a9d6cf450ec21d7c1d293a11e6e039421680811eb613dc2ab538fa71e13aa9d5cf5f17c61d2a9d4c0f9094e13ac094937990d21f8e46187e29e3313dc0404be382ba2f8a773c6510096014477387451e324e849bc48b9919622e436553a19e8a3cdc2178e4ea6f31b8402680510dae136c5138f4f094e3cda78cc04d1d153b9e027804d0ec21d7c37186d705d23c647458ee705823c32773c04f1dcd3c664eb89d311a6279a4c4c9f727024de44c4492f86460c9449749898dae1b3c9d0874b0d5a184c77f89890102057417e8f191d751eee3dd8060a71b06949c687e69e331d7c3b1834906ba3c624c4cf4f1dfe1b8436b804d0096013c0288e8b1c9e3b9c79b84db04a2129c4c453a5a74a04649d3c86b0fb323143ec537988d24de29d2c3b509d94e8e9bf87b6a7431ab43a293a101e23c349d18efea7431d1435686131e1a3bfc9d0808102be4e8e1b28ebaa743012c027804d0dae1b8c1748f0d1dfe3a2c7278ee7058209444bf539f81f204a26bfd39f0a7214ec29e8d7ea73f4e7c6c985451b954e7e2a385491af54e766c0854b1b79)) (q (ReplayFast.packedGroup 6 0x354059542d868a0a14390942ca877195ca1d545b88f613faa2cc37d0b79515e1a79436a8ab32742208ca6a8a709fc9d192cc90331d9c40c8778a8a34e8c18b544f8e461baaa26c66528971c1494654058dfa5012a24c62509f9511e38a878ca88b024c01754438e2e17a26e8c7110e263742a20c14f026550fe13f8316a87b078c12b543b8cb22fd2411c823058d50e62d48711117550de13f831291ab19f446a5435846a0c52999c5eb0bc9186630c8766827704ec9998109062550ce0f1917a8f6711e43d9543182aa04e2a17c21303e950b63c5863b062150ae13f82b0a853054409954278fb21ed2a12c6650719508e37893b725ca232aa10c1772635507e0bb941ca4ff1c2c271877924fe15baa0ec3e30a52147aa0dc27f0dd51b86370845aa833235c3d68766a82f19443778766a82b14cc3b8541388f6502aa02c717280950461b88388a81f1c743418788a4ef49dc27e861b0c461d9c40c8774a81b1be445d540b8de222fc93b84fd11ae188c3ba54098bd61d1aa03c5eb0726178aa02c60327f9500e43d84fea7fb178c2f3862b26564ff496e54018366074a9ffc86511a14ff60d785c6a7f70dbc1cf539fa76e11049cf88d0a7f3194c27186f508f20df424a83fb27872124431452d8a5a4f0a9fbc6830e3a0f0c1e885e2a7eb06a42d253f38a621da29f8c21525b94fbe08392caa7db4c7427e53eb8a62166a9f4c7470dfe0c0a9f3c6f1276d4f9633187010ed1171630685c4a7c722e446b53c78cc64f1a9f0c37d27a54d0637d934107a21d2a9efc15302654f7637d938aa7b7088430a53d98c760c529ebc21d06054f56258886710ed44c610087b88193026c06450f1a1e21744898496f8ca625ba9e9d2c311954f4646b931d11954f3e29785a4917f4c743d688bea79b0df49e5c4e308f21bd424a53c98f4e1f3a9e3c70125194f16298876ca787199c3b453c1813603129dfc7150f114ef61ec889ca77716e49dcc49510ca224a9dbc6570ecd4d9632b9365276b4b943b353ad81ce031a9cfc7af0ad94e2e33385330ed14d9623e935587b213f29a0c6fb0e914ca610f8614a5eb0f6c27e52c3892a499e4308876a4c700ac0994e2f820e04ca70fc657265d121e26b84d5090e04ca5f1c54f090614624b7c37d0b712356112887e91970f6493748c58eae4e2a461c04927592306018896e917f1d549b248bd8ec2498a2e2c5ad0b8922de387932891671d8c93345d98b52176244cc6db113122c63af8e2e915301149cf47fd8b521ff2453c21d17c5227e3ab8e1e913b1d649aa42b782a60ada19ec67125e90c2e19e830a910f1d5c443489b896e4b0a2dcc5a70b71045e01981168baf16a42eb41cb806a072a0e3c035038d072601a81c8838b00d40e24381806e0e021bfc03706fd0e0e01b8382815f00c405740b1806202c2055c031015502b601880ac816700c4059412b808a04aa094c045025104b6022812c824f0114093411b8066046a05fc043017d030e02180c28183010c06041e7808e079a0f4c04703d1079602381e4823b00cc08e41cd806a07320f5c04703d504660198118873301241cc439b80920e6a1cbc049072d1de63ab8778908b232c422488d919622323dec8d50f79004e4548012906722a44194805915220123e3c8a90f8d223e454889c8fa722a43e9485b9152216a41ec8a910791ea645f87a8911322fc44d480d917e20323f3c8bf0fcd1f6e45f87da907722fc41d436d91120db2432c88910c9212e444884a90ff22cc9a0487d916622c2430c8c110c120de460888e905720ac41b4871905621c242ec82b10b921064158840906321fc44f481d90fe2072407c87f101d201e43f88068f4f23143d3482f918a20c23f7c8c50fdd2026461887c8f7f230c40446cb917a1b2a3dec8b70d9518a6453862886db20bc1b640618f7e01823dbc7bd00c11ed63db80608f571ed403040138f56004a3d4c7a900251e9e3d38012a66b1d5c99a47678eaa1d9a3bec7570ef914063ac85008a0b1d6428244fd8eb213f227fc75909fd140e3ac85028b77169c2dd45bd8b4e16f21b9c05106e53d3e2d88f4ea73301349cc48118ebe20424aac75f12a94d2e025934a928716bc4a146418eba190299fc75f267d4cf63af933ca597013496552e3809e4b8a9d9c20f25b94cae2d6932aa5bf00ec96f52d980a24b62999c04d26654c2e33c930aa5a31d8496852cd8ec64b3295ec20f2579133610a84cc83e3013c0f841f3809e07ca0fbc04f03ed0e8e02883a2874f01441d343a180a20e821cfc051073d0e9602883a48f1b1d7c3c6478b8ebe1e2a3c4c75f0f111e3e3af878ea4c31d7c93041f5809e07d20eac03d03a914763b0851c8a371d8428d43198ec60c62290c7610a4114663b085188a3f1d8428f476d8eba1db20ddc5b303750de62d883788193012c06445e98b5e17a209ac04d026904de02681368277013409d4139809a04e2063c04b018d031602580c4817700e405d41238076048a099c04d0265171e2d685c68b9316b42e445e78b5e179a2f2c5af0bc9178e2d785e283a700f40e941db807a076a0ebc03d03ad076601e81d8871700fc1c54389807e0e221c7c03f071d0e3601f838c872300fc1c843118ec60c42189c76306250c563b18314862f1d8c18b45cb8b5a172a3b8c75d0ee11dbe3ae876e8ed71d743b547698eba) (ReplayFast.packedGroup 6 0x82c06b80ab04c64dfc40d555581e60992aa9c28506214c463279310aaa30fec21f86b08c03180433f86b0aa9f1a0499e554d912221e22dcc5b907f6552e4258892a5030e441e59280aa9315443c455478436076aaa2c3cb0721550e301874caa831d7c390953f84fa1baaa9ec1af25b954ee44688acaa73057ca9bc0f1035554d693492fcaa670a0c08f82b0aa631b6c3a6552f8e360be4964552d8ba2496aa0ec17709065072a29c76328a554ae3788766aa5354940aa8135273212ec16c9522aa4f184c00c8080aa4b042408595238e721cb4375552184aa0792a8fc1372a3b042c08486eaaa3721043ea5245a48a1eaaa8cc155098a04d2a8bc62b0c721082a8ad4430c29109e2138631083d544e20d840b0c891f3606e87cd08b154461408287060552061458233062d4d8e1d5836b023252041bf52458fc6049a82bc6330c86108a602c69f0d2a1912577c2a702452bae38285ca903b012402290a68fff1a0c3c745f38f6e207413145f186760ccc19b8cdc83bf503c0ef92450be617c48e8825f15de2bdc5758447072a49341e0923a8be317cc03f80790d0a09b20e3c047006a06b42f881e70f7e1ffc3d585f5038d17ce2f992452272077c3428563180a53f41b191d0980b44e43428563249a15ac92a8c052a264742415c37f10561f2a602cc050e8a415a922d363248a543612f8aeaa7d30f3c1e6807f00fa4fa29b1d24504be077c29f8aeea48b17cc3429245088e543492281df281e1a142b183a526c611cc07980e7236e10e47f55363a48a111c3428267238149162f981df0d0a158c9b183ed08a25434a88912d2382159c9229513a4be13e2a88c56308d5543603c807f04da44148e08567079a47229b1c5f303be1a142b193632a1a15a42b395112a2601e403f83cd04da4702a89c4f900f601d413691cf2382104c23a551184ce4722a87c0ed08e554361339104aa0f09b4a7fc07f00f613e29b1c5f30d0a158c9b181a308ae4414a7e912ca6c71a1413385f30d0a158c7cd91050ad2159c8e091c9079a535c7f580e708e517ce0ef940f26c61c543c4878d0c7619a4a838079019603bc07480e3074a5434223845108aa2bac12f85f329fd54369269005238248b412f843915d5541e2b195072a17057c0d5550984ce473aa83c6852a0e09b410e821f0e9d541e9b1930729fd541610e826caa0718ac31c8422a9ff47448e485652381520641587e0a6ef46841a99198a6c7158c342936283bf077c983c26104be2b1a602d24d128b1a2492e45f1806a17c42f6937683bf127ca0786850ac6251423594fd07da4744a7f91c9079a11cc03b80cb01e2039c07691051fd63e6c0d08085015a1f143e087e72722030405f8439236e0e84262802d211e07c40ef812c928b54044a247a581161e924a2d40f2a064cf4334863b0e3e1e348e891c1220a111c22b845108aa15948e491cf031e17ce7cd91cf031a060c82585f3027a051c8479199059e0d1c9cc8109062d17ce8e785f3031a060c82590cd064e03ec0439481022d17ce600894517d2230429985f3180a2fec378864b260d540ea8091d10ad24702a80c68504cd30de1d887b883bf097c342856308d60fb4a7e916f008e077ca7f91c9079a11cc06580f101ce03b48828feb1f3606840428031015a473c3e2840d0f7246b41db83ab23a646dc2628745186d53fe2b1856726c64412a7ec0f326a611ca20ac27d2995101e381877085d7101c20a864485c70bac36e82e2a9f70e441c484f90042183c78c54f9a6b21b2aa61c0e1298553de08686eaa9eb039c06254f381f20462a78c1b303ad53be2c384f8a9db1bf42e3480785aa0b2c37547c9900e1f22a75c5c3071953a607d8118a9cf1f6408c54e5801202b2a71c0f929c304643eb87e311511f7e40387dea9af0214a6b54dfa6fe1f3aa40d4810159523608b948d025153761b78388a9b7021406154d78182535c3e754d981fa05ac09487e70fe1535e9bf80aca9ab024c07080c4a9a71b9c36c82e8a9a3085c0eb5307a60e1d9aa67c2b1056a533610c81d4a9971c6c17254c981de4a9aa63c13f296e03f43e887e7025153162e183909923324418e8bd0a987024c05d54c189061362a5fc48d0dd5306e18f8c1aa97b21b42dc54bb85a20b344a154b981a2033c87d54b781160302a5ac0dd01a63f3aa59c3b907664692a58c033006e00d481e54af87723cfaa56c21d293d3b7e7968edf0ba23d2aa55c0eb26d917fe3db88310bfd52a687f91c30ad646eaa53c1ad038952962b58a8ca94739ac14e8ecea9430e3420e549f81ca099260dc31d183552762b580f915192f06195831f06522f02a4dc21d00f20992a4cc71b069d525e3b18285250d525623c8498a927054409c549181c6031aa47c117291b1f643f2548b8e0609fc3b594898c660c5aa1cc2732871521e14282e6a90b081c9a3546d850a0d14a36946ea9070a141a28312a8b3194ca2c54818f8e1f72a3fc375091951f61ec8400a8f733146f681c3185551e637d8746a8ef4e8c18854618e365182a3ac107026951ce363862309f9519e17c9466a8e32374468877b0ef2185c35e87669a3b34742208d10a8df1c841a2878aa8db18ec18c546b850a1baaa04c4e12811518637f9460a8d3070c37b85baa8cf09f495c54658e061daaa31c28703e1518617c874aa8bf09f417c82aea8bb))) (q (q (ReplayFast.packedGroup 6 0x58b61b585d1073158ae0aa9474ac530f342c98474ac4f4a8429a47c9894e04a2058c0b10f92529ab12c0fb0536045a057c243015d203e0aa84c102691ede02383b10ba21edc40781e8ac4700b40eb5621827e03f49c68126a74f04649d384e6ac3f13240858134a733041c9cc529d80f24a72b0ec1fb035a0722a71c13d29c5586e239846d0cc21092b0cc1a525aa04629fdc3bf27f54a7e079929eac2f022c05f4f9d86c20d5c7ce5615911a2252b09ce230ad63892b08c36106c63ba2780c36106ae3c02b07c09b2619583606794c6ac173a6c2b58e98ac130be4ac755b5809a013ca694a238b5a16c41c7806b00ca296c5118abf154e2a5423a95b4aacf11ecab355eb9d822d041988b2a9d830cd419c8b169cb357ac760829d1cb1581e0678e42ac0b1a2475756039ca60524758560187ee036405955ff8532051c08b55fd827a03e409355e98f8a06843dc55e5abca3c941d98f3e932357a44c88eceabf70a74a5355f9829a051473255f785a607caafac0d52be7021c05554d18b5a16cca6855f181be034472155ef853a32c2af6c2c118fd57ae14c82971ca957a610382011d79579e01b80351d8557961dd83b71e3923360d688ccabc7035406e8e22abc3105c1c755df8fa20302aeec0e504d9576e153958eabb33cfc2b58f4aabaf011c0218e38abab024c06255ad878656b2ae9d5d11d623ad42b28eaeaba3574479c85671e7957462b585691e91573e3f48128ab9b1ab49ed55cb81f62a32ae4c6891de9571e72d84911e1d4de6094937909cd571606a808701564b4e96981a4ab1f16b42d9958eab873c1478183f71c3557062db8eaaab7f04fc09455bd8092011473e55bb8db21b942d785b10742136aadcceb32b6f3cec2b58f46a777194c1be93baab6b11441be8f1cab6716b42d8838cab6316b42d793db26524b6aad7c8310f6d56b62d785b1097a0e8aad5d37f015556a67a68f430ad63ae2ad3c40d078e0e2aad2c5ed1eb9568e1e380ed082211d2ad0c5ad0b5e36cc6dc85ed1b6d567e78483651ded566e76085b71e052a262d685af150a29fc2f68a8a950716b42d78a7d150617b4544559981da11b2acbc6110d61352e36c86d1079e352aac9c54b16b9563e10c81d6a73b1dcc6bf939ca5b73ae478583651df54b5e7988f49094e3a12952c21103e149ae11083029a5b16b42d7807d00f618524d9c793267d26961e786ad01e611ca473c7010ee117860ba8171005d13362a3853d1a5d0b8669685411a6d015e02280571f8d0b6e96d84e680af0b6c37f80471fc6015c1698fed05b601247ff92df1f661334806926b0dfa1ce47fd92d705c2405a266d2df1f66011c7f1805705a63fb416d85e1092213347fd45e1808e3f8c4d2829b1fb61bf496b44cd85b601249358ffe80af0b6c0248fff00ae49ac7fd4057a54a3ecc4d980491ffe1334262900d099e405424f82db008e3f8c24888e700ae2694ac785e10b6a4b5c7ed85b70536405c39d8fecab1f01342b385651fb240140a880f101024adc1078fed05363f6a02bc491202a127c003800500a6015c148811b0fba1f84419887106fe139c1f685630ace15947ec9005285303c423652a585b6393e37f92de94930dbc1c649b380923ffc26684c5201a133c80a849f05b6011c7f1839d078a0f041df92a5202e40147fd8fdb0aca16dc2f084911f66404496f818d0e0a168c53e45e1800e014c02b84e70706134e419886e899b0b6c0238fe300923ffc266901709a640344d9807d00fe04dc01480ff0bc207ca4d9c4d3201a01247ff80471fc6133480b89b32b3604da4d9c2db00923ffc015802901fe0e8c2f0cfb300923ffc0238fe30bbe1b3437f926b0dfa563c7fd8fdb092216dc52444d380923ffc0238fe3099a405c16d8155026e03fc37f926b0e7a1bf47d98ffb1fda4b5c170cfdb053616dc4d942db808e3f8c0248fff1c9e39342698155098a0f0c16d8137005654742f083a285b7013417082db05a61d242ee93a889a7565c7ec80471fc601247ff95992b26011c7f180491ffe393c7269429005600a408481f309a601fc1d15599808e56647f1559780923ffc7278e4d2b3e134cacb80491ffe011cac98fe289a7132c26986eaab3f011c7f1959f00923ffc16d81b72b2607caacfc21104263fac1b28fecab3b1fdc3ec8116ab2f011c7f180491ffe566426695972b37054c3a7559985c20b4c3a55597826e1334014874f2b2b084c0f955938bba17843a352df829e4b7aac8c1af03a5563e0eb92d704361792145c28b04660c429f8c5e927e2178aac6c5cb04364a32ac5c451088e313aa1ac17b2869562607580f30841561e39587370dd556160bb85292635560e353869d0c8956061f185230a394c663749318aaff190c1198235117955f61a292608b730df42dc540b88f61524a05557b8e1a4bf2abcc3e30a3155de10c81daaaeb00a40eb5555912e39bcab982112aa955ce33f86050d6155c632f9464aadf1c6c17346bb8e1611f493b46b98d7618ac35c556d8cc2118c35848b78b5222daab5c6e90a0e144c9328318aad31d9c97292f4aacf21cc97a41c7840e071aab2d0fb22260d64884556382a604e298cc52107d24c62ab0c48309a92b063858ac0aabf144c98d555d8e3651ae3b1946aa5a3153c968555b8f261daaaacc33925f9555e2f6866b2621206e10b826484c7) (ReplayFast.packedGroup 6 0x5cb638788baa667205c43e82570d1a0774999572b8d061c742f257298202048ab93c1492ccd5b8eb71817cae4b0fc43474aeb95d6171c1e58388ae4700ac0be4c25863a3092b90cb3f063a2b82b8fc36306aa4452959c66125655c761b19192ae3701ec03a8264ae3303ac05d5717820e59e299dc66f26754c66abf9319062d146e28d851d0dd2190c18b527d8e0a49f220ccba51652078c57d44098812106432257158b521c440f1881eae27464c1b090feae1f1bd41be970f231f11ec1ec8502a20f463c1b19106aa7754ec34657118f7a222ab87d54d0b795c36315863908395c2e1e4838cae130df48d35683ad060c5ab83c6710d195c1638b85e4ae070674075936eae0321e4465527d8cca4a3493e85c6adff074401756fd84c22b8ab74d58d2dd20e22b7dc34f06255bc62e385c9077e0dbc3328388addb5bc4b768c38adf314c43b856f78f3a5b82b7ac15b0245555e2f68e06a8d319242f695572a7651a2b79c21f04dd5bc6130825b18ed5bbe1bb848caddb097c5df56eb95fa0cdc59556e9ab1a01fc1e596e783a6171a930d5530c764982b72cb29066e2beab71c02709190c66abf9319063149f60e8927cab1b172cac681d2adc31e5c5d656dfa386412424891a6adbb0ce4abd53ed958211f42a393ed11ad5b6e45088aaadb317ac34645bb8ca21bbc2dd56918ce25a42b6bd6a50bc2146c28e848b07d200bab52c48907ce14621bac02d06ea5a92b6ad48103a95b4e3cb87150f15228e12f88a2ada31494a1056cf82ee0a1418b538588ce4e12a93c6112a4d53ee1e494faa8a31d8ca2854778ec651da462c5a9118950663ab9418a6c3192c9b054e78292539a058c1fb01611ede10087b6854705641515619828a586293fc54124fd4e8e3b193a2a75301449d444d3875e134ab57c3af2d5d5a46325969085531d8c15454c781fa531a9c6c0fd271907ae10081ea8f5703f43d544cd827e0692170c4cd05c1557e283955ea7a711ec9e953e18dea4f82b52c6832d4955ee336957a88230f1c2084c31809a30c2b12c1472c4959ae069966a815f035c057562f81a658bab1ac0d32c6958b61db962c8f93050c3e455fb83f657eaa6bc13f2b8916ae06694d686db16ac1b656bd81d65af20ebc21b03ad58f60a7963cac7315ecb1c5637879658da155c3c9055550a62ca9428a94f07eca534aef82b22bba20ac2f9082922de33a88b68c03197430054db819a536aa5cc21703a952d606994b8a877037ca5a48a98c9650ea2ecc7090bb11ff609e88a88eb71c243fe430b8eb60c2a44dc37111355b3610e92f091631c84458452d8f3a14b202bc04300ad29261df8a48ad970f24ad947ff8e3a1ffa320c3c106e518be3178640a76706bc9d952d9877e4b6295ec03d25795a9638e93f0a83316a4939932ca6c35064abd428385065a9298bd31726c205bc18b53a782924e9ab4cc7152d315b261f185290a395b1e2a48500ad8b11c43be56c38e4a17a2b60c17f030a03d29b4c21d26d15afe1c5802701755af610b826e89a7050c1b584a70706134c274481f9172207c1635671871259c41c656bb87820e92b5cc7230bcd5ade02281430f71512e0e9944b03a95ad638b85e28187003406156b381ce4f02b58c4ef09ad53161e594c483af170c0eb56af8942159427556ad81ca4f02b55c0210719104601f80ed08220204010838aad531c6426f567581da59d294fc21f253d5a9e05180a10c894cae99581f0ad4b0a0401756a381e609a2b50c4bd0ab15a7e0bc802ead3b195c1ec83fa98630544618569b8e3e2552b4cc795267d506e3b1941aad2f14cc203569582e605bc986569387aa0feab48c25f0d1914b637d852cad1f1b4c36d874a89ab135c38c889909a95a362d885af0dca1b6426a968b87820e82b44cb8316ca15145c75289a96e03f494442598ce20962b43c5a90cd62282473c66311cd5a1696687032d0718cc3b854258a3a147c241855ea4635094211441f883e108c3328a48a0134024920842f24615a060b5967f8fda1f5aa79c13d29e559f6965961f0dd559ee2678134acf3054c1678132acef4dfcb275675882202eaa7bc10f29ed59ce042967283d709540f55673819a02b2b38c6650b8d59be01b83b3268d531e04580cf027e531ca6c853b271959b61e18080acd7022cb1747ab810e00c406e813f008a1eac3da87ed26fe05a418e95f4acd31cc439e92cea5a74b4c0565667a68e21bc275566587da02b2b31d3472cc31fec0d241eb8ba207aa9d8c3c302be12f49d8565f87da0e22944d289024d539e27494e710d55676ace81a4acbb0f041cf565b87960e32b2cc3c50745595e1b783bf07115956208846caca70f2427c565181b20fdc056564f810e02b29c6c13f271a04a2b26c2210101592e27d8558ac93084c1815647819a0fdc21994d6ac8b021406680c0ac87182c32e86b2ac83547409a42df85b20b7c37548118f2a2042b1fc3c3073d58f607f813485a30b4416486eaa9d31c843c64925924e24940404c37809230da154c6ff04fe12fa00bc017003a020200ac01500360202150c2a905421baaa14c3cd28510aae20b83888547048c15182ab0dd502660a294e8812f025c04c8644ac771304b155639879a055426084f8ac6f170c1c5563588660302a75c3cb29d558ce12a80beac63083cac8562f885e03023ddc0330f75)) (q (ReplayFast.packedGroup 6 0x111c325856d11921d9a147c7a124d906e60dc828eb0c314f4a09585f84e61be445c585d8a7a4c52c2dc77b117e235ac2cc1b505d155663869558b0af1bec3b558558422614e0da92dcb0a31c543c748cd83f6233205fc085017d613e09c81330e325472c26c3c9007e012c0729368b097472482584912359046e0a480fb023561264b7837d10116086270849130415ed6c15852b2f69611e0918192b08b004c3f98168b087168c0c6859ab08311f42a292f4b07f16ec4369416b0631984c18583d81f21eeac1dc3d910fd179697c96310bc95e061db9780870f19941c352b38ec24aca35dc53d0d75601e3859806a8b31bd4a2c45db8e12176abc4c54f2f1125be37a896eb05714ac0bb83170daa60ac4595245808e4912c1cc6532d2560de1e6846cb06b18ac3b557a98e3a5ea2c19c4630846109ca8183e12cb655b2c18c4630d6d1e361a3878cb05301f4c14582f8a621c0a9e1d3c3080160b6331979ead270df4b49529b87aa4a6ab49c4412d2560ae3188770b04f21f4c13582980ea11bac13c66f088e1a2ac12c66b0d15536604594d8b0470dec2f593c6b03b1e64c0e582187f610fc2d1581f827a5232c0ec5532a9d523607c948ca677193499d581b8a621dbac0cc36f0715605e3649354b02b111c347581388a21934347537982864de2c08c84107315d8e32b9762b01f18e421247038e061db2c06c45119295ef62a19334a7a34f443be5427b0121524bde411ba84e046ac05c53d26a9140e3648502a4f3150c93c58098cf215243be58078cf2152c3be48a58cf62292037c06f02425c0aa7cc6310c721aca452c67918b51c8e23186b88bc716a4a7c88a4873b181c391867f073a178ac02c52f08c61682c01c66d0cf22d82c00c0b707ca108a09bc14f026d2bae32e87058e0a2baaa27c5af289d5ffe39193fcae8f09fcba357fb803a5feabfec64b0ecd5fee0338122aff3087496054158cce5052b92c64d04ba5c941254179851a05e418953fda51a595c9fe544f8906513aa03c3d50d16501c21d57f7879e11b29b0c66d26c15d462aa9750afeb1c0ca2954498eb21dd446c944911ad5fce95e82e88a4f199c29357f18906525a933c8bb10ee13f224cc49924ce13f2bf7c67d07aa2282bb0c3db2ec15fb62ac878caaf314a4abc57eb82ea0fa429045db8ce6176abf4c64910fd5f9e0cb819d012a05f2bf2c0e301895f8ebf18c9885130a1c14457e3998a110c65157e18e3e1baa575d79f15d550f6112825b2879146e0bb852b2516146c3c1876d0da61b54bf0546b82ee515a930c285266e520c1a2872128d64982bf0c1770a560c5cbefc6430a3d5f7601e803b05695f6e19d97c8a83319cca0c57d9a7a21de2bebc72328a14c9e2d4867703c64c9a98ad3151195554699582e89367194c1be83d90d02197c4d98537119621e4448884912de17acaa857d590f6232abe9cbbb1856096c6364cc7998e32341948d44afa3417c929849124495f3e2a481ee8a4f149c3b8544991764c74a2457cd8c9e4beabe5c54728255f2633d92fcab27564c5bc57bd88e24bd2624d7bd1a8e0cec6244cc7863e0c6c6634bcd979a331c1938c2c979b0ca41958bccaf8f2e645c2854916b90f2e1e595b2af8b10740c48420af870cac56c57c18da6137abdfc4d909ae12141d057bd866a0ccc63857bb84220992bdcc31f063a30b29a9c07926a55ede29b940eaf6b05dc93257b381720992bd8c3c707215ebe32b8d649777098412f8bbaae9b03e409e974caf5b0b0c45d57ab888e16aa17bc27d02420bdc15857a98d06178abd3c25f2e0d5e961e48390a5374a6cb4957a184be5e82bd1c4410a7621cc46557a18ce21a3abcfc03f007a172ab7fc5ad2f3d2baeb7f8aeaaf3f506c13f848528a22bac0b981d127415e7629d81eea7c311ec9f044dd84be19c426e579b80ca00babccc3e308455e5e0bb8198af2b1c9c9d157938c7a1baabc8c7190dfe09fc9d1943eaf1f0a0c375572d8de21d5423c972caf1b17acbc2578b86662bf2bc4c4ef0e325302bc3d2bd05655e1638d86ff05f21d32bc1d73723255e062db8380aeff013c017577d99f60cdc635577b8dfa5632bbcc32b17cd54c63699530a8d705e4289930d28d55dde1be9692aeeb0ca4bb9c32b17a55dc61dd8458ab8f571c788576f876a599abb6cc330bda30d2b7bd6f70f2e5db23d2c7a510a95db61958ae2aed70cac5fc573d86fa5cf2bb4c6d50dba1d32bb3c32b184d5d962a281eeaec70f5443f57618cfa21fabafc04f00a217a2baec07f03e15d6e0b184feaeb35d6456f4c3f987e096c5e74c699846096c634575984b62be2babc3d907fd5cdeb9b919eaeab06bc1745753835e07c2ba8c71f2ac14b46292817725a14e4e06092d3a726069288ac08701aa4b4a1acc35906ca4452ba7c66525195d36a478126ae9703ec08b559d81f60514ace52d5a5aa0692ba4c033006e126aba3c70528a15d161a29260ae8716a438787bcae8319bc346572d8b525cb2b9fc4432d2554ee37a864d2a7625bab9ec49b28fa044cb9dc0a703251a1e1be86f50b4e0f643268891109221fc4b7868707f5517e37f945eae731cac151573786b643faaa5c491225d2026aa5947c8a9b20242a6573589061baab99c54f2ac10e1e01683872b190a26144802e8e4b1c942f35731871a109ab4bc6672d2d5cbe91f83f71f55) (q (ReplayFast.packedGroup 6 0x4fcc1948e02a7e718b436893f2b1ff304c1be8bf8adfb3d6445386d90da25bf4c7f96f70e8d64166dd9901865232cac7fc743320a3d72b7ec2fb0db21b9c36f85ad0b5e1b446ff96f71eba4d3c27a84ef27523cd42e893231dc956960a696669beb09d43de48a79eb20be4c7885ad0b5e37d47ac95a50e821d0cb0482f90f4663c4b7e88a704ce63fa453c06500da01e445380f1321e1144ae485331adf2fe42d685af1ade35b4a348c9eb1ff63c4c8698ff2eda0984c898ea501da15acc8756fdb1e23d64ad2874105f609bcb7e99011ded645672b84911dd9644e1308ebf048e3862c86cf4b321a3bcac88c62d0da2063c3b8590f9e7e3bc4c86c2612ed95726ae48f52ab4b3d642d685af2b4a34b49ed874532160f3cc8681ab2b5164367ac85af0b5a0be4c788df59be237d46649469185d5eae137826103863afaad2d8f10b5a16bcbd58df12b4a37d2bd5cf5931e23d7417d976d04c23becb66826f01ca38b40798e4d1e861144bd55905ac123b442db96cb1e4d4df60c7841c9eb31b64368937d1a5a6414c85990d0e960f447ac81ab2b613d6636c86d10e9613bc1e88f590b1656c27acc63d0dca4b6c2bf85192d123d62c86d6f726fa642cc828d2d2c225bb40d58ea4b21716b42d7990980f201dc30a590788a230bac82c5af0b5a4df410f932900f209ba9a4c5e1269164062d685af174217b45d3537d84ce4df2bb6c5ad0b5e5db29bec6d90da21d34b65937d32025bb475f8eed0b6e640e2d68ba0b203099cc7fd6ed1ded63f607181aaaeff1a2477d553b8bda54ea9bec5ad0b6607642d685b303aa1b9cbbf86d9041e4df2c7dd61131ef3a9c1af8ea4b1eb16b42d994b8ac0b3adcb028ea4aeff18fc37386d1062e50acbbf817f1e160d8475c577f8da250ac373863f062e040401e86d90c5a16cc2d8874d030e1dc43d184ef2c7a05ccbbf94d2b1e3639c6a798f719a663c4c7d98f50c7e1b9c31686d131c60c5ca1581870ee163d636c85ad0b5e1b44c7a821b31c963eec7898f719a61b9c36882aeb1e363dcc7858f9838630e2c7bc327187163d636c86d10e9163ce2d685b3316563c617c8cd2b1df3b342db8f20b1db18f42d6862d0b620f1cc75c423071d63a618d8cd2b1cf0c7461c560f820e583ac72c74b07a21852c71d6f70f4563861e68472b1bf13bca3c57dd8c6618ec35954538dfe5f74a2958dd81de4db29b5c3cd26d5636e32588d2b1b31c24c4c58d78676097c8d058d5a26e494c2b59248b1a732cc6db8c131b7251a46d958d1a38245841218fa883db00b40f683a0931b096c130898ca50f0a2494358cf8e2a1e5caa458cd8c22184c040500fa48e403c2179232b197401421c922cb193161c92c58c7a49a48ec2179014ad53014402684832d51631638f8483317d630e035806709f1609e49c89feaebf19449a685ed304e236a38ec6830e3a5d7ac60c6052d69371e015839e9b7f36fc2a085471bb536fe6e3853d1b7d4d5e1129356b17f013402884deb17b58f4a3358bb86562b7a124c249015542ee25084a721754e4e0429392a88303fca20566d80a259b2c5cc15328e9030e03087b910821f440618398b023604403058b787820e8a979c70f25e55e3e37f87610c7a0fa4bc757938ec25e4c29057e98e121df2babc6db0a261e22a06c47b2819100e2d397e887fb100c30d83fcaaf7195cbab433f867e55ea314c5a70ca60f5431458b58dfe4ecc96e8213055d62ce10d81d4aa6b1af4a9a5327844a096c99352f38cea4bca11cc23910fd62c623e85470e1649dab63c3db2d8d62be10a82e2b15b025401757358ec25cd22edd3590bb562ae37f803d00760aca9cdcd7f273562a63cc933eb14f03ac13240538fb61ea40298116919b011c46653458d024d12c4bc5a7312d52f632894bd282d6296328928e8a470f8c291841c90db21b44b758a38c861072c50d1ad0b6e453a5f1c52517c5627e2a18d1690db21b49f3589d86864d82c4dcb690a8e2d9ac4cd79d08e21dd2c4bc65511a9625619d8af0afbf05dcbef943eb12719b433d8c60910f0ce444358918cf60cec3bd588f8ca254aaa4ac4e3292908f6313823ca4df49bc43d9470a5370df494d588d845a5d82c3dc79930f54f3e23193ceb11311e4c44588b88f60df424d548f81f204f4a47588989c61252c43c3d908f6194c1be87570b4e61cc46593e110f221dc448884910fe21844b7840107f619cc24d8207077603640a495ae90130df44049458a61319241be930927cd2136324837d07b2232c228884caf971c2cbe5573f8cda1deaab4c25d04b14a3e23d95689193111ca9588c9251d4c1698293b6a6134c24b9f58258bda6092c42c47b0a7655a2b9ec47b2e79620e325952aa5cb463c97293e6b1031a84322587fa63615e498c587d8092011c2ed4ed39da61f5ac3dc6812a915b1629192848eeb19e42a48774913f151cb62889eb0d30f6cc34587984f222e29adc6fd26b561de30586b8847b08f4200587588820f549fc535b8d021c549ad55afab5e17f2c39c8cb2a9a5162c38c3c3074561be12f933ab0db1c643a653b58cae1b1c35e93b526a9590e98094710ef221ec363980aa6b71974305964324da1714358935b0e9161ae077826ea60b4c14bd0564d879e5932c34c67927d960de220853f07da158c2719251248e4a74c1b58678a8261963859342b0c7) (ReplayFast.packedGroup 6 0x1b9c158862d1522061c3b88c789523006437398ab063e5a5462640b58f6e16bc2d981f715220d2476b81e3016a0c7461a4a918dce18fc18b85af0b661edc0fb8a91069e3b5a548c7b70b5e2af40f18ab52d2917c6c7a8ef6816b2cec0f18c4c803317c400c80b50db21b44b658746816b5bdc05a4a2380fa01fc18140b5816a00643db94af00fa01fc18185ad0b625a5c1c740b5803216b42d8838f0be21edc63985af016a381c00c94af078e0efcad08a232d963b7c1d480790d0a2b0c79a899107da2a449539538ab4356847955539aa723ab2a57d5b30031288e70487a314463d729b8d371077a0eec79c5371a95e3d2a548c14d0ad603745489370ab4f16b42d895a6ab433cfc2e88edcaa733a8c2e88eb6a7d30fb41c74bd997b23d729a4c5b30b5a075266ac3b7077a3c7a639c5af0b66565255bc5af0b620e82453c3a11e35029e78d85b71d8d00662f886d90da200643a38cd52bb6029a05ac32b18e5029e9a48cd5114e1e6c55b8019016a029c3578c732a724fa412282471d7d54e631f86e70b5a061418b819131de6482053c5ad014e4fa40c8818b31de3accadb8df0a7d316b470a8c730b6e0cac70140a78c7a18b4053842118e6091cc8d832b1ae54d2666a88a70f363b0c9a48e1d048e31ca9a4c1911e413356453879b003202d437385ad0da23cd415a990526924b6c7618e5d053a5dcc66a52db8b6e4b6a9a4d8d31c054b6e76584911ca93cd62d685b3299930ce70e8e250922383255bc8a70f4200642f8934e80331d0c0b080b5114e17c43db86d90c6a18b42d785b30b621b4435886b30ed64fa410e80f303e6005c00a8019005e59b455b8bd99dca174479a40b58be23d743a185f10f6e2f6405a807d18661b9c2d685b303aa3b3c9578c73048e644c7154c73a5b630ea5ecc5f10f6e16bc10c821d04263b3c77b8ee304822f6461a81e3177d02d661985f10f6e31cc0ac8303007616cc2d681d5016a020496d8ac4816b00ec03295c1023e54e405a96fc98e717c42d985af0f6e07cc7718f4b1e4a39ac24895cd18c530ce2f88f5d0f36229a55ec9e7156e078c4ca48a78b6616b4a6688a6944716b42d79348914f18b43688c73157a30ccad096f70f461dc4a0a976d1446229c0c898ff323a3b0a453c6e70da20ad419388a6b1ff16b401d95c1324a0df4c904c3398e617c42d6862d0da23b3c792992d0ee250543a18f4b32560644715824731fe30cac96c5f11e4a31cc31f86e70e863d4c7a5992b0322061c18b96fcb2571b9c36882b5294639ac2488cb2b1cf0874b514abd957e2af4ae098e71a9d64a67ae8f270b6e3b42639d9290b5e1edc2d9821d03e617c42d68f5d1e4e3b4477285b71bfe33fc0f18c72a7e74fcc75b59298be216b47ae8f271da23bec2db8e0104be31ca96dc32b25b65de2c8ad9151de5649e73695cb1d3d63e670098f919a5570631f86e72b8117c62f887410c5a1b443b58bbf065631e22f8c7410f6e18fc373834f062217c2ae6cdb703c633c278bc5ad0b5e0f3cae6486d82a6005cb3c45f18be23c5a3dbc7b710da1b443cd862d0ed564965fc831d1a29648e31686d10ed509ae31e862d04d56486619991f863a3532c8ec2471c39646e7648e1507ee3b0ac8cc2411d4951769bf945cb22f0ca418f8c92b22706447a9590f8c6a18b435a87410d6d5de618f9778adfb38ac767824718760c7c5f347b7adfa1edac81c0f10d6d5e6e7098ea504863a82a9cc5b30b6201b4bcd52db8dce18fc18b897712e65a523dbd2db31f64b6c3db886d2a723adc3558eb8aa730d8478486ab1e154b6e2d785b325b64a9496d80ef2b6a1b6437382e52a720992c7bcbc1270d579e0778264aa7318fc373807131ed4b6eada886d2bce1edc96d953910da16bc2d987a13206184c0f85539aa723bdac81d5b50db218fc37382e505d205440d5806d31ef57041a658f380ee01ec0d555e78db21b44af3961182be1d2aaf3c6350c5a1adc359952781e2549aa9cc6d10dce0abc7848ecf052e09045e952dba5b621b431a862d31e663d435a52db90da567c96d85952a71567e36c86d10e9a1aa43a552db90da1edcaf386d90da24b6c3a486af2b3d579e75b92db8d5a1aa496d47b790da1b6436885eb2dfa1d343a487a10f6e1abcaf3953931ed579e36c85eb0da221b43a486af2c211edec81886d0db21b442f596fd0e921e843a686350c5a1ad4a6981552bce1314c7a96cb0c6a18b42f5886d0d6a1a142d785b3254a566c2f595e505724d743db44c58b5e16c426283a2abcf1b642f596fd0da21d3431a862d10da1ad4a69815532061d243d08685057216bc2d9807907520f241e192a5035663d4acd87b7841a579c9f9814b1d7a011c3db8ec91d8e03742e895ae8f6f16dc0d68f1d1e3603743db4ebd9d7a16dc76c590d8b5e16cc95258f199920c9c61758d38652333abd5c3c72b655bf65d682f92f565bf419489c8af570ca44e656fd85f22eb431f86e717825706b4a8316aaaf18d431686b11a9603cc4fa54d38b5e16cc95294d2a7e757047505349aaae380a453c5ad0b5e229a7acc3d12a2935be2d985b12691229e66785ed19a121b6c788f59114e5bf42f5874105f264349f985ad0b5e634c4368f550a5e35ba9f9d8f11eb2229cb7e822132161d0417c990d2c124fcc66a97ab18756436b7e8f5905f21d0445385ad199e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f7402680c71e06051c2d685b31d123b0c01e960f1d2a03ec08b829103b13a2655b87dd1d123bb40968f1d1a02229c02680c71e06051c019829b2c4a045c74a8005001e583c3da80391002387412181c49d13031c78198f51d865894b568e949a03032c06980d926f92ade096880b025a3c7445380c71e06051c0199347008e3b6455b807f26452ade019812d1e3a229c0638f03028e4d1c0248ab71e35229e1d483b9075a3b7c78f412d818e3c0c09688a71d5504b60638f03028e16bc2d98d01025a4a9476c4d019dda031c1af8f0299ff16b42d981d89863021c06b80aa93cf0a6c0ec8ec2914f0d947938d051dd91efe2d685af03f208341048f251dda1ab41e78614818f279c0638eab06c63bb20f3c0850155031e74480c726fe3a540f38e1d114e3bb43df8cfe914f035c68095f28f7f3a540f38e1d255e031c9bf95f51a023bb410e80f304de1abc79341e79d2a03ec3df92af018e1f646188eab028a045c148958f1d86079c7878203040e3bb478b8f2483cf4abc2d785b10752079c3a28f250762229a0f3c0ed00723c7c66a81e7075e3c940a98f1b04424ac23dfc0470f7e31cc76c4c31a7623bb461880fb018e1f6408b8291053a563c7614c3182ba4abc0768039018e20040a4813d1e3e39ec1e692b718623b6410c8ec3048257ea9d8d2af007203ec06387d9043a4ec408b8149027a3c7c73d83cd18614ec62d985ad29720a747614f0f9e1e52ac7764f0f9d56051474a803301b61ee43e894d51c7e585c12882531db23c3c1668c72a55f279c77692af06c63aaa957c9e71dda031c405937f255e38740c78f20a55f3404af98e951d13060c7904d018b5a16cc12194cc93cf031c40081e51db252ac70e98f513ce3b0a67fd8dd1d55337607d8cdc93cf091cafd480b9e3a034c06c80dd1c7e38746808eaa83cb084c99140c78fca031ca938c72818f1f9408980331db2011c06381e51cf604f4b7c880b0f6a279c7448f1c93cf079473d80f913ce1f941e683c119fe3c7a744c6e70b5a16cc06f80dd1dda3aac10e94b902ba4aba4f3c1e51cf61f9407c86d90dce1b7c2d786d113ce3c7cadd93a919ff1f2478d49e783ca39ec3f281610ffa127cae68f2310db15ec27c480b9cf616bc2d883a903ce1d1479283b11e360e8c262c49f0ff9079e1d486d90dce1b7c2d786d11e3e0ebcadd89e683cb031c3e7815319fe131477693b103ca3874a908e3f018a008c09941e58f9e3a247878cff098a3bb443683a900e64ec410e8153018e0c0c0268ed9008e202c01985ad0b6652e476181ad03f65b340f398cd1e4a174478d83c307823c7c78e814903ca1ed2a90c7cf19fe536e06680be90db4ec410e886ca76316bc2d8807901ca03cc0758e3f1e3a3874a6d842f114d131626280cb01ae03449bece1d2baa38fa262ced91d123c3c0a980c7006618d42628f2526fa20940a48f1f0e8604e41a784c1267933fe0a980c71db2011c0198cff1dda07f41288e3f0266008c06280cb01c6039c7558f1d028a1ed41dc95e50e8a3c7a744ccff06aa3bb267fcf27043a054c0638ed9008e00cc3a08cff1e4a0c0c3a182011e3e05243da80cb03ca3c740f5c6af04d9079637385ad0b661b4406e80d91d563874a5c92a8818f3b6440582b91d120b3c06384c51e4a08040f581e5035a582476141eb9e1e1b6431a878f06760062063c2cf1e1e0ae440580c7028a05247558f1f2762203c78d802303d61d1479241eb83d65f9471f40c7859e3c3c15c880b006616b42d995e72df2031c0d694cda99a3b0a063d521018e38fab7cc201098a3c92af3d5e703f607f4b79cec331ea3bb2af3c0cb059e3c3c15c804710161ed49be8f252c121d147618f1f035a0ee4a908f1d01ce38fa744c2b90fca3a22ae6c49f0b5e16c425284ab1e3e61c478d552785a60ae4744d5fd1cf5209602382010f691efe02380451db20b4c73d44c58e823c9a096c0ef025a0ae416082bd1cf63c3c0a881ab02720d3cc0e8266825b63d4a938f251d8606b40ff82ef0db216bc2d886d12bce01fc3a68e8905ea20943f187bf03d2174478d83a3098a127c0968e7aaa4f03bc10f8f270d5609b2005c00b015552be04980cb018933fe2d685af07524df467f8f24a6fb0ea466a83b11dbf131478d4c7581f231d2744c29129a20a5c7614d058d5e099a680c63d0c5a4df4a614cff843e1aac30a4cdd828a045a55ecc7319263c0c1b28eec93cf4ea478d49e5848e529a4e4c62d0da25be23dbc0cf01b638ea05ac5432ebd006605a8019066e2bf205ac7b71655006600c87b7016a27944f3862d0da21dac7448d048be31aac55e40198be21edc05a89e70b5a006437385b30da262cc15789c88be31edc2d780b51a0216b467f85f10bda340c3cd87b7016a27944f395c10f6e02d4682831f19b917c600c8f090f6e02d44f386e70da227241af85f1055d3a2618f95c119b9381e31a862d2a4e1ada649c5af0b6608440f9409b807616cc2d8809b020200ba55ed90b2de52ad62d785b3042a07ca4e6c191270102d600c85ad016a2ad400e8067133627340918e58956b02d44e4cab513922f4c18e95c119252ad6193831b12e657045f34a919cea3a242e88e7c816b02d44ca86e7016a18fc5488317156a0c7c6264ab580321b9c36882b1055e18b455a877131ea0634c7d4ab5816a31e2548c6d10032) (ReplayFast.packedGroup 6 0x36342f68d8e9d13003c781949b2b6537de02480471db509aea6a826a9187024cadb85ad1b5a37b46ed88c31bed39f67448f2e84d709ac00748c38dde024cadb98a5297a3cec7a38f2f1d9a3bd4ae4814d006a081c4614e7b9cf6003a72ac07f2b65365e0248e3f1c81346e01a80311c2932960218093001e16bc0d287f50ff64e4496c8c01268e00d4764966b1d8d30060fc932313212ffe06e9606817b00cc01a8e54815f1e642b04093801e02bc04980bc84d75eac73e40bdab665354c764093812609ac2c8800f015e56cc03e98fc815f024c13580bd001e391c2c88bfe812709ac05e800f0b5a16c471a965b2f563adc6008ea1040e00d4025803f0b5e16cc75783bb1a365b2c7588d971d4a329406f80af10065adc73880ff261a024cbcd8f0f042657da787cea3294e0a4496f40af81363a343e28eb30b5a16c4af0838f1c260fb404380ae9b2f16c47578d9701b2384c2d695e11d65365e6008ea1321a3a8c0728d1b2d963ac404d8eb71d5e0eec1038035009600fc31f86e70b6616c46cb8e13012600bc07b80ff1ce2050c92282c505720b047548ea7043a09b418b87950691365e75180471d1a3adc75783bb1d42081c01a85ad0b62021c6cb87b526fe3b0eb32838e9b2f3a340438ea32d963ac40a18e711cf60fb496f82910163091c0584d1b9d6e3abc1dd8e5329aa384c06c8d1b1b2e051c0a48ea7309a3ac26cbcc011d42643475180471d6e081c01a85ad0b621ed49bf96ad1d1a4fa4b274d1b9d5e535470980d91ca63adc1dd8c011d42081c01a804b007e18d431696050d6a5e6c4b38d1b2c1e39c409e85ad0b624fa44604d1b92ce384c7298e8d2be61f143dc81492d963ac2652c6d90da213843a64c019e6a3c3a55bc221258109ae00796cb001e0f2c9a740bd801e16b42d785b1017a4b6413595b32cb65b2c1e387bf156e30042c2934e9803003c5ffd5b30b6216b4b2d80792d961b6436892a70e991e962a197c684d716bc96c8ead085e3b0a05ec00f0b5a02f41358a491d5909ae00797ab001e16b42d8965b056a18fc37385ad0b5e38fc799826b1cf60fb40c099111d2e0c5c5ff87a51b322cec1928c0097ff365c5ff83251a351e961dd80d30bda1e9422d426b84d639ea15ac5ad14923caa05ec00f056a3b0cbd580bd0316063473e40bd87965eac79f83b10726398c37385af0b661b4405e92a52b423c5c78298f51d920acc14d8ca49e2f03bc2d685b1071e3cec29792a6817b00cc79f8043017a3bc4af8820b2d963ce40a487b90f8a16b42d8838f1e760fb420b96731c453c3eb658f038db21b443a64eed827a60f276cc15103553aae2d685af1d553b0ebd58eae9d571ab49944e9585a631ca15ac00f075a0ad475983cb087e034c2d685b12b660e3c1f684171c26021405687cb10ba116c34293532c090ad615a800e9d133d1c2538e82856b10fc2d685b11d120e3c135ce7d030606341f6826b2b6601fc15a85ab1c190ad62d685b303aa1b4437382b50c7e0c5c5e2829d0b563852744c63f0dce16b42d986d10302063cc88818b062e399ca6785ad0b660764766829d178b32246548325178939f631e85ad0c5a16c4c754e7b8b5a16c41c74e5d9eba5dfc7a14e3f8b5a292270ec5851e8535e67a88f2f09563a0a680cd7927392af63df8ab79e7a10bc79848a78dde52f2407d2d7101e12842528e7c901f3cb42558e80900301340838ede8f7f10cc21c8f2a825b537c05540c782521fac43884ea801f3c84063800f1cba0634755812d029a3c7c2c48f26825b003c72e818d1d56064470e81871d2a04b4afa937f0fee035406385630349031e0078e5d018e203c24f88a71e3e20040a780ff099e3c6c02483af1e42061c0c681911d2a3aac70e814d0062035409695f502661f149ca87b909d615ac78e8f270f7e3c0caed82d30e82264255ac0d52719279e36c86e5139b013402884da914f203c06384c11001203e0078e5d2c7a200673d8f21001e39740c3818d1d2a2004755480b80965112400c13f01fa003c72e81911c3a021c09695f50f8a1f043f388030fda049c0b482b906360d8455e8f031db2576ca538ec285630f3427c41c581fe203a063cf21001e3974063818d1d563c9c3a183611e05031e0638f23001e397478f85670561031e0078e5d018e3c7c0c3818d03223a547558e1d029a071204dc04b01350e8e2d785b1316d031e063800f1cba1b6437283cd02b613e4c5f82b1001e39740c88e1d02b60f3427c849f030e3a5401d86e70da203549c68e7b01fe4b7c9c0936b05fe3c0c157814b042e57141228eec818f3c8c78e83a310023aac06e80c71d2a202c73d95cd2719202e4008eab10160d8c1b08eed295a3c0a405c00f1cba03fc01d804d018e2732400c00f031a39721d1cf1d1e46003c72e85690563063475541c5ab8a04b612382452de5031e00781871cb9003e00780c71e06082410296f2801f04b40638f03028e003c73d80f90562045c40581c48563031c78185ad0b660a444f341c581f2011478e80c71e06051c01985af0b621f5c3ee87e3268e0ea4af283ad1e360e8c24f812b05720b0455a8ed8801f04b478e80c71e06051c019804d114e2adc3ee8d011d1238fc02187b510020ac4761829b2c4a045c74a80f7001e0714c8e8edf8b6616c401c98ac8563031c08986e70da20ac467f4e89956e)) (q (ReplayFast.packedGroup 6 0x1efc2108e291c1e1b6437285af0b62389426c84a52cb238ac5bd8e11013630cc2f74b7b894a00042d680fd26f22dec1be8b469737003c5ff8e12907f0e8c418c3c12b7517ee2d785b1074d0b6e0078e1305b6116471085af0b620e9c000837b08b238842fd8e292b5a30cc7068e0f093e03e402c94e08bf711647108e0f001e384c02e80cb0db21b9429b85fb2a1613622fdce0d01f200041bd86d90dce1b7c2d786d127520f0c6198e25094a539a22cce0f00021b64372839306d617ec70680f9106214dc25584df107e2e6c61b8e0b0872116261bc0cb27812e6e255853700020dac36c86e50dce1b44bc9845916f214ec5bb483f8956383407c800106d6003c709837b08b210b471185951866538a418c5fb001e384c71488311c46037c70c990d1c2e2e6c41f8bff8af2389a5cdce0d1c1e00041bd86e70da205740af98f51c36534c6198e1505660a6caf6483f801e384c41ac0cb035520c6714800f1c2617ec02c805d0196160c41883ed2a16383c70680f900020dec61993629063383c70680f900020deca148c331c4a129ca7345fb801e384c16dc18d1c4d003e00780d505b6643470b95e30f6e38ac3df8e210ba20004c7a8e150b6e16b42d78b9a801f0b6c007821d0bf6527c5ff400f8bf6037400745fb819e52bc2fd82db0f6e032c781821d03d639322fdc0cf295e1efc720800105b61edc72585b30b5a52e471b85b70072032c2d783cd0bf638cc6148e390ba22a649b494d31c7a0b0467e45fb879a000406794af0f7e39041b582db0f6e392c2d985ad297238dc2db803900ba032c36c85af009a055404082111c7217446ca85fb106a5e041f6959908de58e4c54883f1c9200642a5839a8bf7017402d88310bf530a60278c9326d2534a22cc05900ba1162543c29d29192a0e000837b014e174475e47bf8b5e16c4b4547b7879e3aaa22cc45902511aa61b5839688b31fa441e839685b7036c06e87b705b63bc477a841329850f2e3548472856b0eb49a340af87624d1a007c3611e09000600796cb001e0f2c0008093000207e4991409383f216b42d981d51321000600780af2b4e4dc404985ad0b62000479c8f4b01ba0ad422c95e12b660e3c712818700f201fc1f68e9b2c9e1f2c42e845f0d0a1a241378ef288b300045418f2d056a024c00780af2b4e3ce406e8f4b2bf239940198c3708b10ad600785ad14923c0c1778c290f7e00047128093001e02bcad38f3901ba4dc468d8e7b07da56cc15a8e9b2bd2593a15ac00f015e569c9b880011852389478182ef0f7e346c73d83ed01263ce406e85ad0b6601fc0c395f90f6a4dfc05981d5048e3b2a000c0930002068c04980011e06003c05795a726e22a0c68d8c73029a16b42d88a8700661ed49bf838f001e02bcad38a83012615acae88563029a00fc36c86e507da105c71182b52ce6142c721804b2c1e136c2ac4a87812600042b58f03001e02bcad393711506346c0a682ef0b5a16c4af0838f150e1efc71183ed180359dc3da4001801e16b42d893e9001e02bcad380930b5a16c465280af001e569c9b88f0318e62a0c0008d1b012605341778d8f18021efc6c587b500c24dfc42e964f1b2e39840c38e969b2f569c6cb95b3150e061c03c807f08be1a14344826d1d21365e7318e5108be10bc3448e312d5a395a6c5cd1b0126053417787bf00c221746c54c019802003a6c7c0af001e569c9b88f031506346c049814d00661ee422cc7f908b1362e00795a71c46388422f842f0d0a1a247058e1901ca541222cc1a50125000668d8093029a0bbc00795a7007e16b42d895b3071e01ac20b95e30f7e1ed4030937f10ba11647958e232c9e3a6405696730002390c253960f1cfd1efe019803500621efc7064d1b9bee3a54ade4ca5abc2578a639c00f0b5a2924049800f015e569c79f80dd2bb205349b88f33009230a471580312cc530a600780af180316b42d895e0951303ec3dd4a879cc6061c74c4a839c7e003a15ac093001e02bcad380d52c160ad404380310b5a16c461b87c51d85230e2d685af2b3e18523dfce152bb6386a2f7c6d90b5a16bc3688da31b42367c2f687470f423692057c00f0b5a16c4b2d800f2f5602ba16dc0db01aa3862135c14d027e3a0205ec4a705b502be049800f2b6e4dc472a934904d62ffc3df80af1c8a38dc6cb814d006a081c030885d1c8639542d685b12b6601e41df838f07da117c22c868504de363a057c093001e00fc2d6862d0b6616c4057814d2bf204fc74080ff009a00bcc00838e815f1efc049819f0bde16942ce800f1caa4d241358bff1e064dc4adb803f0db21b9465280bd1322081c105804f18e63afc6b795b305a601e41df826f09b602ba05ec00f1caa4d2405e8043012656dcb3140bd806a02f468d81851d1d1efe049826b17fe003c72a934926e256dc7258f4b1d9e010c0a68035034a1fe460087b88bdf024c1358bff001e39549a493712b6e3a242f78e4b1e963b3c77b8043029a00d410196628bdf18d43168e890d6a003c72a934904d6024c5ff93712b6e00fc2d685af15062a246b795b3077e362c6148df31bda2a1c2f78edb1e1e390476387bf28f6101c4614f0f885e0e54ad28e449db73cac79c83952b4930a65ff85af1b1e3cac79c8ec91de2053401a82072cce09841ca8c289b1f1a2471d842f1ddd362e2d685af1b16) (ReplayFast.packedGroup 6 0x4b2478c9290eee24c219fc8f106760cfc7ad88fd132e1bcc0969361122123f647e89f71202235c3d693e70652268a480c12d25fe4cb43858909067e0a140968905123224544869283120124563b1944f12021bf49848914867f25f44c1898713024f9c4639269067e253a4bec12d12fa0c7c4f889cf0de262724cbc12d132e268c378936092fb0c7c4be812d13e24f9c467887d04be4cec4f6497d93d60c8c4fb899c867f04b44c0833f13ee25f24d3c67f318104b6195812d12952446498832d132d04b64ef812d12220c7c1948f37139d253e4bc8321125124464fb894f118e49a448888f0929f00fc36b8329311e26c2488c9f7129e5f6c488870b134d253e48897db0e160cb44a7491192221c24bed49118cf6246419d88970c0a1dec48085490a86243448887a12f1213bc169874e93bf04b44ef89f7137e0cb44b2412d825a0cac4b2412d825a31ce1958928825b1ddc46b87ad007e1b5c378812d0ecd30de4b585bf12b930ce3cd9570985300f401f86650b952ffe336868c8bf7197c2fd4b9b8cda4c425bdc6f5310d2a760228eec950f19b498893032db9286e38b86050e8d284e19c936093e70f649f64967838660fa4afc6c7268524fe122914a91930a74871483f8de2192c94748358c961f7a418d1192a9640ca40ed0552269202e38f94c08fbf14fc46446a793e616fc4fe412d8ca219644ae40bf810a033409680be8d431bd49dd45fb8f361dba2efc7270dfe09f4b9a45dd86fa49ea2dfc7013059103e3ce98de85db013c02686e90db60bb21e2c90b0a96240a04fc9030a92243a04ec047008620748448fc5013a202c7ba85bf0cc2199495e83c5210642e42fd908d0486259c4af809f0b6e42a4207909e8b7f027440e85bf0cba177c2ee90a9008e422404e85bf0cba4af4841880b1eea0fdc49f8a13048616dc84686a1217117760239089013a16fc32e92bd2106202c7ba881d07821a9c34f9819211a42e484f82430b6e257a2dfc0431f8a20742df90a901ce4b1a2dfc80b1eea20742df90b9013e286c3ef88308b7f17744058f75013a010c7e28047211208542df85c1213e420c1fb893f04865774846483190163dd440e8a1b07ee537484f45dd90163dd40239089103a4af41e290832172027c54e8a1b0b6e1f7cc0c909e878b08541e285dd0c29202e0218fc5013a18cc3158e871d0a530ca8990b28fbf0f041df90a907ee427a388c30702d1177e84f83a1877e606204ec0431f8a027407390a901c23dd4072908d00ee011c844881d074207d49d985df0bba420c85c86b50486027c4b343a180863f1404e80e320ee0394846804721120e84166836521250e860218fc5013a038c83b80e5211a0d7484d409d80863f140239089103a3a1c04e409f8e221a24846409d818a009c012809d013e4afcbae83a08e231a14023908900863f142fdc2112bb9178ea0783a48b73034cb3742db8e22178a054c6530b71029e0539217085e4832053c4390866482202cc00f01520164738818f1d050166054800f00b2062c0c88eb280b302a40078059030206247594059814e02a401c800f00b2032c000837b0dca1b9c2d685b30222139c16d8e531c6a03e406980d11d5e3a941e694b90f6e30a475093f31d460a7408b87df2c390b6e37286e70222029c05480590b5a16cc0af818f05b6034c0688f3b0b2a0f3427c849f1dea52e47338a871d990b6e0c784e71c8d029e054880b1062063c72386e7015217ec4058831031e1b442d985ad29724aa40698f3b1e8e16cc2d694b90bde0e8c3db8e6700020dec2d6849105b63ccc76380a72bdd0b6e07c82da9063003c02c80011d62394c71a849101f2034c08c8eaf0fae17bc1d187e30f923ab2405c0a901961b9437384e7278204422fdc00f0bf63a947588e5301be03e475787bf1d5a0b6e25382da8bf702a437286e7031e060408884e70bf620c472284a7101520c624f80d301a23bc477983a3094e3bba405ce3b1c8220fcaf845fb9dea034471880f905b63912273c0390b6616c440542db80ba00040abc49129cd02a6007805900020dec16d80d709ce055c2f783a30bf63bbc7528e771de6129c77a818d1cae645407c9363015230222fdc5fb02ae139c06587b7269e07ae10e81ea8bf7055c3db84e71e0517be36c86e51062136a22ccee305823c220abc4e708b20b6c06b80d9001e032c00086e70da23abc73f8ef11e72643476e92a71e0a534c16081ab02ae398cc7a82b309223b2414d8c7e89cf139c16d80d9001e3abc0af84591069139e06584592a16139a2cbc00106f616dc75e959b058239ca273c3cd08b20b6c06b800f01963a9423986af1d71116616d800f08b2139c2ca85871d65139e06c800f1d5e165c7a1445985b6036400786d90dca116426d84d90f7e3874757445985b6003c2fd84590bde2dec2738e710b1e3a0a5bdceb10b1e3d1a2f7c00106f618f431684250b1e163475c44e78ac6035c007805900ba00042d685af0bde3a9475687b7321a0dac2539539073635746e6883906fa21a427345ef8b32163c7aa44598ac60b6c06680d9001e00041bd863d0c5a10847578e7f1c863ce479d85791e7a01740658b7b27823a6216dc00f1c26116471082db1736388c06985ef1c152e6e2ca883e8bdf116471082db1736158c0078e1300ba17bc2cb8e2c8bdf00041bd863d0c5a))) (q (q (ReplayFast.packedGroup 6 0x6122404c653101127f6329970e93f31bfc955499d827a26724fbc0fb2bfd1aa61d586a89017155440549f1819e585a17bc6ff05ed27b637f942a93d71bfca0d49e18dfe54ca4efc6ff2a810abe37f82ae813b011404e49db8aaa6312367c6cf0da21b4c36682a2939f189cb9249b38f2626ca4e2c661306526fe37f92a893731d54bb149b18eb25d82343c7590d0d0d661ac9736935b00e41e8821f1ebd268eb1a856925a5267607c8116932f0b4c9ef42b581ba0ad24c1c3f712090e5e09e80f909560e5cae74965ae4224e618f832b15990c6601c81772ad60c62497c6fb2641249e37d87708fbf1b5c55f43e380ca006c05d40b5924e24bc489802100d6240c48b80b511fe0e2c220890706fa485205ac92f122e240c48989651272248c3288983123a02d448d83e312161f7c48343e387c60144027802100d201acb5c95150c5652824c1c92f12ca0f8c010806b0cc252824aec6cd0da6136a49cc965004201ac1f18667294124be481895d1272260c4b288ff07c624bca12498d865623ba497c177125e23ea4aec9130a8624e44c1896512ba157c47b86f3273e13844be4939931a24e44c1498d9206244c4b2854312ba157c24197de9307260c4c08922930f0cec47949839226259448185431246260c2af895c93074f94028804d09061c6426d873f130525f6028804d090625f24c1c701003e0084034806b278e074cb3849818cc6101a4bec71909b525ae253900892cb15744b5896492f3429c21790a892e7019c03281aa92d7027c4ae890292cb157454a8a7b147614ec4aec0510096403a4acc8cb2a9a25ba4a7c03904665a7a16cc2d90dd50ace37f82b29297022c06787d70fb24e443f687f7296e05ac29d81a4927b1304a18493781c64a9a498c1532c3e201c099813909a2547201dc661134e225c2d7862f1cde55cc01d98552236560a304c6091cbd24b63d297c70a762e3a494c0392c99071e0fe804502860ef40e385f2923312ac9c6483d806230021cbc7d3107a0304006839687070dac1d58382922b0864153957515dd24461d9803701ba052c3da46e385f6532a2ebc5d70dc610ea173c2e328c60b9a486c54b16ed241606a964e92030ecc1dd920e91fb00cc0188f6891eb0be437f82852f0d23c6337887d10a2110ca0348af87aa19bc21d483784a609448bb47239fce3f7c1278fee8d8316ecb0a88b6859f0b3c15b86ff309d1a9e01a94848c0f050c094449d88a2110c68c4497893a1b0424b45c98f421c8a2dfc03901024da410f8748889f00e4079929f26d21d22036c65d0c1653b201ec039009a4eba01dc6610cfe118430386b0807300ec18f8038807700f401d8936807b0cac01c403b9eb601b201cc06d0dfe00ec01e9293007227f418e896a80e718ac3c540718c861082036c03900da3d144e2406d80723a2a01fc8970c0a1c6c3ca8811059a1d2201cc06d00e200e4476826c807300fc476898d00e600e401e833f9f36091c8a7403f807e23b44b2403f807a24a43b28c3700e600ec01f825f0c92412c8a798a12f4e0a74457892d106e5a5c49e896f129501ce3c8807312e60c741938f29140509a6c1c92e92f39029e0538ff51ff210b47f9412d87b64bbcbce407380e604b44fb8269063624b2134c31d00e504b60398305067e113c12f833b00da01c447a826d04d216fc3b9803d007e0d248a0919b025a22ac2e4831d12b9172632485b72f4d04b60399269063a23c2039c33f089e097c19d806d00e223d4136867b025a1dcc01e803f00e63d6c4fb86a7126e0d244e7914123361ddc2db931280e7172419f844f04be01b403888f504da09a449686fb00da00ec01e8073282a24f4451895908ea1144823829d2289228e37d88a28b930cfc227825f04d21bec036807111ea09b419394150b92228e3ce93c48b9326740368039007a01cc4d6847508a23e4c1239144889f23d422789f91eb626fc1938964889f23d418e896487e7192419d867b11464c0c996426984d223d40368039007a01c41f9826d229e113c7c143f3825a23d455c825f067d09a609688f515720cfc12f88fd025a0fcc4e2826912d50fce036807111ea09b419f812d1572635c3b989f71eb60d22134c8fd025a23d455c833f0cf61d5c0368039007e01c4112864f038609a455091ad1f363be437e85c9185222b450f83f324e123f622788fc8b9300f401f979f0b92191cb6c444f825a23d455c833f0ee601b4038826d0f46097c227803f00764114824858d208e0fdc2978a1e889f04b447a8ab9067e097c3b987a300da01c41368563025a00fc52a8901120a12440a491a70b2214bc292858d0aee43dc50f8a77234646a406a844f0a8e24269c781a4920b00fc8d291c30a5e163450f83f72371240601c803d007e1cfc2c487350b2617242138aa12e12287a47ec12d11ea2ae419f877300da00ec01c803f00e209b43d1825f1eda3e4452a84911f2a16247cb48f5825a0cfc47e833b11ea089433d825b12025f6c46d881704ae23b40ee89c5112e27dc55781e313c1240647e812d0e1a240451b89e092031c2438688fd0cbe1e6caaa89b913ee276a47ec32711eb04b44b588ed8cbe1bec3cd876a867f0cfc37f803b007a4a4c4c0831d12510cfe7628978825b04b44fb88ed065a23d2096c33f11fa31cc195812d126123f637686f10dde30a4523412db13a) (ReplayFast.packedGroup 6 0x224c2b2884b07f53a3e1be93b928b1140e3278759044a19c412e868f115a4c7428192709d171db43b786d529113a26a9a88aa9d0f1c544aa935f31ca1d22742c65b25f537062a0853d1b81316e2a085471bb931661b8838c98a7021c0b44b7d8cbe1a043c986b096bf03e4aff4b4f819a57ca587c03101ae4d1a57bc143075e129c27540c78286031a30fc6230c3e499a415d65107ee20aa556c26104b6314a552c04f035e388a54dc5ad0dfa1baa52cc6bd0a7a500a522c2850e161c24383891b16fa291452c8ba506522c3c37f8e0a901b2034aef4a598e1229143858b7d12360a1438386fb1c1529163848b6f02ee2e245228a59174a0cac56e4a598df6228ca0a8b93169e294635e853d2fa92916384833b15ed28f629e86bd0ef21dec43d9472945b2564a0493e0942309f41574a0982b6594a4b1c0cd25a6536a3bec217055d189638686bd10f614f43ab847b09fa188c312877d30be235a468c7170c061bf43a446bd92c614f446e88d1266a1de43bd86bd0c2e19ec3b38c5a92c723b446e853d2e7e4cd43bd867b18b1252633997e88b7b169c14e82932e2216f249dc5370a7624ec4a48683281e55f45978791063e2d8a4a4c53b16bd250e10797529283197c3cd9554927714f429d8b64812f025c05d491f843e08444a148e18cba182c35a48b784ba5c1a453c759307522360188035006e00cc81f8f6b082e40f22ddc60b0d610ff648f83fd11c10a3e38c84ef051d0ff61fe89491276258c2f58a090b761c24446940b1559223601b88a7145916ee45b83db111a16ec52c981d147916ee01a86f108f63a2c431885f11224ce42dd84fd154a14dc38a98a8916f0cac4a0488d806a22dc44a931d111a5d942dd8a449413252449d8a0892c7252449d896314132a6c32886ef1d0a224c4328e8b14a1258e1fe8949127600d43d089630a5e118c33085c92ada3a2431c9503083a02e496c97bb22ce457c2e8913c92c73a1c50886510dde3a1444988651d16282249dce870656258c036860b12763a263d0852f08c61724ab69503042e5eca4a4c32b12921bc474593ff2ff93a1e7438aad86562522554c0ed08dd2a5e10c830292a711a49fa48e191c2247a49ac443186d2386195831f12a62384710893495031c54c3d491f9146247a538c031006e0f6432693c31d15293619c9426946314c42fd4a17ac2a1d6a4dbd2cf2de912d64338479096a5cb24b0c2ef0e9d12d616184b491d71c64b9943fd91d60ff45388e89155a390c59d831d12c10ff67448aad07fa285c423c5330cce249a404c53311cd0ff61fe89b7006200dc1ec88090802211c4308a3115021be45264a81ae922932518c47b1499202632d896087fb3a245568031006e5a5c50b8809152e239c2988a8114620ff422888ed155128c67448aad10122a5c52688e70a622a0442193392f3a28c2404ce89155a5a5c50b8031006a20245264e8b88f65d22744c32b12c13656acb821f1b293a1e378847b2e92218c4248031006e195ca3e4e85806a00dc37785bc9cff0ca418f8c869cf70b04ba64c3184320b3e0a982ce9313035c0fe8989186139deafd829d100a1f744ce403980725a52739c0392b8139be01c95569adf00e46b74e5f8072633272ac0392f1d394601c966c9c9b00e49434e4b80725082723c03926b5391601c987e9c8700e4bda4e4180725d1a71fc03926310a2601c82889c7b00e4beb4e3b80725fd271cc0392f2938de01c92609c6700e4b7f4e3180725e42715c03924f938a601c97029c4700e4b6b4e2180725b4270ec0392709386e01c9316850700e41414e1780724da270ac0392b09384601c957e8bc300e42f04e0f8072557a706c03929f5382e01c94509c0f00e4a3b4df780724e826f9c0392745369601c936e9b4700e49d24da180724e026cfc0391f6127d601c89f49b2f00e478c4d9580724eaa6c7c03924c92ece01c931a917b00e4986489f807222f2435c039256d00be01c802e810300e404040bd828602f2360c67b113d055e0bf81570e2a52620abd467069e519c47686c101d203bc07880e3019601d403280790dfe1d7c3ca86b91c0e53dcc27818302ae3c341a341578072519c6ae87950d6e198435c935b2d321d7c37f93b3316600b4140834707164ae437594210e8a123424f84c702ae2ecc01b8d8f076a5f4485b8045028613a4435886f0fb24d1ca7981fd20812ece7d1921522fa3fdc9058245085e09445d94d8f9f56401c8c4972f048a09445d84157a366470c824908b234e0ebc07c81568d831bfc3608d8b0f2a5a6438a87490e8e15fc9534d8ba8ce0d3a360c0390dfe519c36098cd0602057c95c89ed0dba0d2c3ca874a8d83519c6ae88ed0c1618142f5801b003a019c0d587a11b1606f41a7981d1236248c48b89030d82242a6c5cf0d13f20d2c0be86dd2a913576340834e8147028c1f54cfd8ebe5f82652d2f3261e601a649c1f5285e08543a74c7f8b4e1bdc13988b898e71a0c0f840538066014a61bc657260926ce37a89b2856b012415a4c298eb25032600d2db00012ae613f9452919b00d44664aaf8ca65dda550c5632735187637a98a4847b187411e4a77893e60da44fc70b113d295629e9642948f1d64c464a378de24a3a4a7c6f131090286050894e915f110c45745b9808616e2461c3cf11851e963b987a4943f1bd4c454a038ca6)) (q (ReplayFast.packedGroup 6 0x3dae019803500623daa77bc0272e453afe18686ea858b4fccbcd8ada857f000470c8ef71e323afa15ec2bd23aa425c1609174857b0afc84882bd210d0afe15f82c522e144f631998a2917b1c841734111822222f2896c1851191448e06e8045027e59bcb30511ba0da1a2483c510fa1fe1a2489a4fb9808a3ee2886c28905d143ee1af90f6a10b0d841b19190a08343ec1af9108920303740d287f90ff61ee415a8900a05f01148424f6381b63d8a815d02b205d40a68208f6291932324814501d828a4072820c0df2081082610582030412443c8a84fcfa21a3f3a881d10f220544462d986eaa21f07e4ac88fb0a21b0ecc1dd91aaa2070814106914ca203090456d502ba0561a2481b50f7a1e61a2488750858092011c8424fb9808e010c7dc506f808a41ba108c04f04220202871c43f222e0eec1d693fb2245232614c88c8a05340b414b90289f87010c7e140e381c63b62870c451088e281a837c0431f6d033606c80cd20093fe606e8ff89f53051c0a2813d20dd3e361b08f8c83cf3ea40f39004a1b30c1c8d050bfac0202ac0428ffaa1730d8482150a9802a02ea7e7d1bf076e468a2dcd0fb21ee43cc8159103217e3f3c0a389f70b721f72853cad9063a2cda84fd105211b0d848cc42f585820bd27c9cf93249e0ec49164f9387760eb491e4f79842e087415649df93be1e327b2cf6501aa03747c94f659ef2036487d46938d263f3c0668f789ec33d947b0908ca12711442238b429ec303640698f60a11b3df40668fd29ecb035406e80cf1ec90d6e8c8835b23394226067938c88a7114c2258b429d7b1c6c75e501d829604fc80e5083a39615a48dd5077809603840404ff9819e40127b1d4b528763f921e3c3c71ff11a4e06a80cf1ec51a460d381a90101185e34986170d2141ce130825f17713fe60768ff8a0ab0984823c25f176141161b1835f222140ce8f08365225931560a2903298a31a14ac58c5518a141060688fd28eff1d7c09a877f2a3913b62b584eca07b013c81e4fbd80863ef281fc0d101ae3d82095c0f9025504760a292d5023902f602280bca07b0a0c01781af255940ce0a4813d20e5408609f814d2041401e130825f12553fe600a9674815f012405749118fb224421bfc6fd2519001e0a2809915121f74003883306fd13163f184c509f13fde0af96529feb34fc29d8d209fe718b431e84208d5310bcb35951b0d513f7e886835f22013f263af834c85b34b7c37f82d89f633ec47e4820b03fa45ca7e4cfb122d208048cb4fb183fe0834104916c85d70bac05d4e39850a38e27d5d19523be1a248f34b1996320d0c5744fa788f629627cac02d2b190b6625d82d8872f10e41cb482b810e02147e44011951a1244004801110553e2e9539611035506de0db85310f111db6924876d1f591e263c88f868edb0fdc91244b7955a2b3a0dbc7910df61db47ca81b702ba3e2c3c887150df61d740d5818f0a5601e4071876b254223b4315862d0c6218cc3c4878b014a12dc3a393db1f4e0b2416696c3098e15627d3d26b29160d1a7d1c379050512de0328077253a12fc25b84bd05920de414183029f2b1e4438a8f949f333fac21791b69f23631c219842d1ffd06de7c587910e2a06dc7c88f958df614cc95092809f231e4437d87150e961da49f286672f493e2e3c886fb03061db27c4cf67085e3e9a0dbc791036e3e1e37d876c9f070814104914e836f1e4437d87150e96057c3a493410eba06ac0c7807700ca038c3b592a111da3cc4315862d0c6218cc30a933d014a12fc25b84bd06f2545414481b727e10cfe7c5833e9eeb187ca244f71b06a1e2a7b6c47d27aa61027b4c26117693d7e326887d10920fecc11868a9c8f1e547234f5b8de6387a0e6c59f0b36072e0ae80f11251016e3ac845107b21a3c456931d302e49c2005c99d0fba1f1c40281cd0396016c0054f4b81fa0ee40634f458a6a1234b77819106e2108279fc0ed078e59521e5c3cf07953cde07c95be9e6b129c07c94e69e63057c27c4f2f945a2b6a2e5d8e723c506ce2d685cb2ef600a40d994be9e57138cc338541252d07ce0db81f29e533f4c877825121f531b63b98c1518d93c9e2208c0298db31b460f4c159e4e14f42a08c149e4f309c29c8c1c99eb1c34384870b19e92ff62288bfc89db0ee42764f258ad64162791cf231ee203747b44f2381b2035481742e3809a013c1714f21809e08540404f1f89760ba216dc27305b53c769df853714593c6e37a9291231d1e962b187a498af19c4337866b18ad31b62a38c16927f24fc12082471f3124fe49f8f8898ab31b42218c5497fb110c5fe4f19848e16dc56d4d1d9a0e34746a14d07893a34342238d069e2f433486c868921c134ae659831b1a552a8655085410a7a2dda787c4511a9d272e01b803500623e1a163c70d058d179638b86030bc925862f58960937726ecc3e89ca9ddf564c2a1854116b135fe10687aa9a0335fc6804eed8a7a15245fe47a58f4a14f45ad4d019a022a846ef4edd8b6e0edc2ff4edb90f24ef2767d8b3055d3b1e37f827f2d053b163338533125d3b0e20a92bd1d2d0a0614081d4985330a443b4ebd8dfe0be43a44eab868a53a272ac3e71ca93a8e1a288109d331bec3c8938a80eb01d41814e9784fa0be4159450382c6140a74acc39320e2fe2748c47b07b20df4a2c98731d1e) (q (ReplayFast.packedGroup 6 0x2c4c564832515fd1c8e342929d29fe09b439180170ab214a463a4da382b65bd427c86ff07a21d2263ad307239d31ce8879043052e40ea591c6d10dce1b946d14b1b81b640fa552d045211924fe09f814b212923f6315980e91933d8c81448c189ee13d438a87390e691c8e391857f0ae6065cb1e819929aa005c2b1857b118203ac27b84f504223ee434296bd2492114e8b29137216e462c01a81fb2246114c91283bb1c1a496a229c45322ca44dc85b918b03f604fcb3148c1a26e0d8c8e747238d0a53fc94e826d0d0a4a741ac950b0e461d148814723a53a542c00b868506b2030c87d8722911b005c79881b707a220de29a835c8fff0a748a7478fa08a4dda3c0c36123c91cd607592f100d216fa391c363238116e62df806904d911d63c38644888b411484f441b81d616fa205d04b20c21a2482c439f8486535a1aed249239e1a2492d4359879a11d2173c25f04b10b5e87d82ada0664702144c9f505121d2479082e8849b20dc3918c75233d030e89d910480e30cac58940178f2e53fc94e801714121d0c34298e104de01c40bf8187030a109c8814071a9fe4a7400b8a090e6a1e443a187290d0a6384137875f00e2062c0c89103222644f44db943f12c901c606194ff253a005c0ad8a090e6a1d0c394873f0d0a63841378b1b0ebe06ac8818f012e9e5b2403889b7223a50fca2f834684133f9c7cb91a72c8e472a061d4ff253a005c0ad8a090e861ca434298e104de2c6c3c7862b0c72030ca8b81910839030e0d5824c802f1cd43a187290e7e1a1494e98e129fe09bcc618b1b0ebe005c156950b2c56030ca6a8189012a421c1738c732c7e0d6499194f702fa40f4552820920823eac16b435998e644341a342e796364a7434294ff04de638439f87290e86005ca85962b018653540c4908721de0e7c0fa877f1f6240bc82082d79ec63ea480e90850d120eec01990832cc5030e94e8017055a542c89f83ed0e6a1e443a187290e7e1a14c7094ff04de2c6c9e0819d0a52030c1ac8ef71f7a58fc1a380df05ce1d7c99182d729ee44221accb1b29fe4a74342826f31c21cfc39487430f22005c89f950b2782030c06f83ed21de0e7c0fa877f05cf3ec481782e681872594877839f03ea1dfc06142e7a0823ea480e90850d120eec0198f8d0f72598c3e285692ce63fa2061cfb1018640ac1ae829921ed0ab689f80170e521a1494e98e129fe630c58d878f0c5618e4156815501020f24be242ad8d0a4a74c708017227e1ca458d878f055a1d0c39f94ff04de0b9c0c4835885cf4a7400b8b1b0e521e3c34298e1227e0ab49e087430ffe1dfca7f87910e7e09bc173896486bb3ea47d888fd01850b9e3c780df1f521ffc17381f5205e3ec431d83ed259a0c44a00888d11920d7422288c12cc615a449f42ad8c7218ac0c08ff70841044604a80ba802f4a7434294ff04de1cd43a182ad22360444c7d80168223451458d873f0e861ca439a913f055a1e0488d929d0d0a53fc13798e131861d7c8a894d5082e102c20d974f016e2c8c08881db0c8a0824a588fa922be5d14a409111073e1dfc2dc8f631efa41028afc347046e0a1cc2c4f7d888a52048888fb9210a598c7be8447221e2c0a8a8d11b032501c63198070a2975b2c8895145a236065a1f2c427004e0f9491842ad8f222c6c1568964a27f4a7434294ff04de1d0cc70911b22053e766b785151f3944ae2858534906b05dc2ac42bd857a20d288ed2cf054a0754375802d09193c0688981911fe52c6e2be8b1b223a14a42ac4b23882e513414048fd81be23f47804b1b8afa1e0c3a1911b253a1a14a7f826f31c2093687d824c906b2c8c5948b1b163e20d458e511d8afa1e0c39f874322364a7434294ff04de63841ac511ba53a542a852c0452149444e316863d0839438e316863d08490a0614092b8855b4f64c28428185020ab263ac25522d5044637386e5022104de07f813691933ec47d4902b2052030c87188c9006631d2887c29d053244fa885d08b2092464c73d916aa207410487dd0932206110c5ae4fa3a1fe0d7c8854f01a1c631d6815911b008a31d2754cf011d513e760ba85131f461baa460cf9d1182407285cd0b90a16542c0c950b9aa160672460c3bb11813ef6b1f97a89f5701147de4f2992023ca4b314c73ad4a3bda1cfd3f72f525cac1cf802d25b90d661ac9086835f06bc6394f7da68e1fec1b281a50ad23eaa1add8e1084108267be8209227e081c8cb435986b20d6c8ee5087a21e449a222c44508aa2d722dcc5b921f6030a842c363217120de41b8722a0834214820435d86ba421a80ec36106c6465a7d4d01d1f511dfe1e183a4802f05543bf4015802e00540be5111a9064b72884d0ef05d205f401281f0a1df0d14a43509184c2097c5d74fd3959a0c8c5704f29876e0ec4904435d86c20d5c8ea435b86ba5e0a126d565049a0d6a1aec689212109361b2835d23a9030e7ee902b22563ca4884911d1fa6444481490ef0066051c1d885d1018508ee11d824d017d44468948fd308724472544c14515113f76024804700863f727b7c033006e00c47b74f6583a653c488840df9eca037a816d22b075648627dec0491f793ea67d49019028240b2881d0931695425e34297e3088e6032848c35d06ca4762843d11306a644227bec20922053d9606d8f6481bf3d9406f80d71ef9) (ReplayFast.packedGroup 6 0x1c40af80df01d2542c0c0810d02e907d67c898cb318d043638a93bf09ea043431d82110daa0ba418b878c82eb037c074950b0b2a063c00b8071288e06dc27a85e3292205d41a39467051105d606f80e9031e01c40c08017277e18eca48950b09ea178c2ca940f062e4b8c92481f502e910261e685952a1d0e1e3a28444857b035c06c91c081bf01c400b875f0d0a1c549df863b0c6a037c37f94670f1a27ac13f831729ee0e1c15e837108350e1e38a80df0dfe01c400b93bf0c6a1d7ca3383870f1a18ec13f831729ee3c344f582ff0e8a18ac204944b005a106e0bb848c88131d141e494112f4a0a84a76438780e2005c06f946713da0d1ca23435b8ebe0554b2041f59f22543206fc071002e4efc06f8685057a07d41ad840d03390d6e0388017277e037c74c95030a5e077c5e642bd8c7218ac47e84210b0e0af2186cb1b0d2507d631c862b03ea4a747fb835a83eb162c2ca950281bf540406f41f18b0e11aa06fc40901be0e1c00b81f12c5603243a283d1260e07d427b858701ea3c840ba41f58d0a11ac87d91c082eb412c8cc82991cf5037e0388017277e18acc2b838700e2005ca2381f12c56058c9df86350c56503c3bf87150ebe10240fa8f6f01923eac0ba85250b0e037c06180f50ac64c1c1868fcf1b2e07e47be4175802e01c49df875f0e2a18d431c868508d614d40ba850f21f63d3c39e904083eb0f24bd286fd03ea1d22204c19d070f0e1c1e88f310b1601c400b93bf2852057c31581a91c1a1024aa38f288813183cbbd801f0d210e1e00b81f12852060c1ae41f183e2064a152c68508d620da0f8c071002e4efc31c81f10da6148439c868504ce0a92144c2891f22489c923836988724002152c017285222342c5835c85132c0c597832316c507c60f88192841310e47f241f1802e1c5434294292236162c0d4810d03e21d141ae41f58e8a5044bd282d11d7507c634280170e2a01c488d81a9021a162ca48942902be1d2470692490d0a1db425b8208821b13dc27a85b880e31c8c0388185021a1c8c03881870202056c09181f1141213e40f9c3cd084d07c638a85510af613d421383e52296226c4f5817c822f452478c91a6821b1c8c03881850e46032403887230202056c09186ff0e2a061c3af81f30f0e045cb6595ad021a633cc618f9c821b005c08b85b30b5e01c4391810102b6048c38a85ad0dce07d417f81f115de1d14ad696cb030e15642bd810c83eb1bfc7678748822f1c8c0388715002e1d7c34281f50aa215ec08b8f8d04ce5b0208bc0710e461d7c00b871503e607d42a887870202056c09186ff022e1d2414482af04fe2592144c6ff02020a9410d86eb223a5bbc15685c123d107d60808da3106a0ab415141f380e21c8c080815b02461d7c00b87150d0a1e2c31d8635259a0ab413382a3083d045e0c38f86821b1db4c948bd91ad502563c28ebe80e31c8cb1d80170ebe1c540f985630aa215fc2bd857309ea13dc1b4809529aa01c477b817d2c7e00a407b810f021a3e1c54d970b051227840fa914b0172548c00a81d903f2045c04a817d005227840ec94b1002a07e4a6a893e822f52c47d48fab222e40e48969127022e1f749a3844b178907d63af871509ea13dc04a817d03ea0a2600e87450e7a106a0facef70ebe1c5404a817d021a043c00e84f709ea1a1422a87392a4618d4c8596d305120d1a038c0710e7a1d1400b81f306d213dc27a85730af61c540fa430d91fe248c48792e5120d07d6342873506b901c639181f30aa20da40fa87150ebe0c3439c89ed0a5a005c27b84f50d0a1cd42298787061e102498383872a8e31cc0388ac888a71a1400b871509ee1ce427a8735083f4c1c9bb430d83e615ec00b857f0d0a099c20f41f583e60da4a6a84f709ea15cc2bd857f0aa2158c391963b002e1a1445e88c103ea0c34b6995b1208240743bf99090c2a3eac790821b08a50c360f98369002e22f4342857f11821e1c3c741f58d0a005c45e81f30aa20da42bf87230ae6230439c963b0e2a43bc3af85ad0c06183ca7b81f50f1e1e1c186830f2a465bbc32285c1260e31cc88548bd802e07cc2bd85730afe1156714841f954a030a1b4c1f30ae615fc0ce436582c213e216bc0cf01aa3d9a0f9c68503e60af694e98e083e7005c0f9929d0e4604449ee855902ee2592156c5132dc507ce72e87390e461d7c34283d109f234b43a2963b1e623ea494e94ff002e1564289850b0a2a548c9e08f6103e61e1c18682bd2f32109c20f866525765c2c7ac925f0b9a0da495e8f6b1f56429c8f28f8305ae0ab4223845530210b5e8db836522490af672e83d109f2005c3a28f310d0a497c16b41f38a161c549af8f93117a3a1c0f993e50579407638a87390ebe53dc18683452a463ef61ba848c917b4d7cc5788bc9cbb1c8c80e81891cb93d3ea7f98c30e9253dc7de8161005e3d3c27c4e5da9fe407400b868525e20d7220dd4f70836397280ed29d217215627dec7490dd60584a884f93afda1e2c2859502857b43ec15e4f298eda0cfc56749019202598c794902c927f3eac7c9893f1ff2598a7dcc37109193e3639e9669054626dc24682ff0042365a7bed3072cc6051482543878cca0e1c0d94f639236078c47c47238d0a099c39185731e2f005c63a4f019e2e030cace840a88135b2c2044e7ba2de423c73d9198864b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23b449386670c8e18cc473828d2d0a2fdc1a7428d97be239c3ae8b3904c214149458317032e0cbc36e86e9050a0a3415197690bd605d4385870d19e514160b18d010a092ce66ed8d671bda36b46df947b30e514165ca866d170a1414560c3271969141623e8ac111ae4c7428283d9064e3262170c92711da199c1708d47063a30ba170cbdf063a34dc6978d0d05c2350c59c8d22982f19b498a4bdf9856307c60b8c0b03e22fc459cc66d0e164c52550ce4b214e172e59c8bdf0ab60d545509251226631bc1b085ca98df159c1b191ca98db1becaae4b399c962ce262dd0752242129c8974c2dae9a5252612c31d1785306e2288f2a95ff2b3418e832715fd2b365f08acc967301bc5ef8b3916660c7456a4b39967230565a0831d15c52fdec5e8bfe9673249c33388e717ee2ce419795eb1d8658f4a974b398a821c2c3bc88d910c2305418e8b31167230449e54c1595a62b6c9e68ace97ff09f417c945f0e365fca5fbc5410e16249c33388e717fe2fdc608cb3116720df45964bff97fe4d0c486877897ff236c4488bf715fe2ce493d8acc97ef0c745f0c31b15912f7e476806e97bb094c6fc4bd998220c74694406f80de392c4b2488d860222325e8c6d30db61d1a1aacbd106aa159c2b4923e97a344bc8998565224d2f3672f874688c3119423080808d471a643514bc586c63e8a3bac03500861af61038edc86ab491c2b59250816f02dc1aa835321e502de883835f21e9027622286ad0e9d01be03787a3226e0d8ca84406f8eea02dc35e8bc50ec6155c928925922662f340a6836306c21bfc8e591e30d5e1aac0378e290e560be4153924724ae547c8b180dd0772027401a82072cc52f160f8832b272d1a8e351809781da025a58bc67b13e502de3ba80b70656307c60b8c2f2f96302a3bacd01162e155c3ba46bba63e1aea3bad251226615ac1b192470d5e472a05bcdc91bf61c2c62d8ddd08fa45fc5e68c2d1b220f6c3ba88db11ae4c7428281630332065c05b811f02420d746378e2b312e37ba58dc4e320111af65db86bd16063544699870b1a7a34a4c4c8d1e8d7b2c0c5db8309054b37041528dd48613309460d8b1b0f464e1c23e831d06360cd438586bd14b221ec0b18309113a4ef40cc81970c4651245e8811f02422fdc05b835d182238ac37a8ada87c318441f042a58a720a925dbc31f06562f8418f832b17ce0cac5ef832b2f962f7258dd13724a6159c58bc55724b10d76308835c96075ee46978d471a8a34dcbe5831f1a450b861708d4695531a645544aef9ae211046cd4aad8a7a11ec7ba4aa98d461912175c0ed05d52a9691d925d0ba24632526c3b1076e482a06bca4d21fe035c7c04a4d81b603547cb4a4387a20f3435c41f3879207ca504c001076e0eac79949df948629fc1be8a0e939f1554b4c449988f612624d1cb09065a2b5a4a2d2372a5a462a2dfc5bf127f01a4132492d80d20194132490d967a0d0457c4901866a0cec57348fd8e126172475c37b0dad230629985fa917b1c3452648b78812304a44dc7570e124f8c9a6435d8cc2182c72f846501720d72446c2ff010120f623d92c32f3920de5568bf48c4b0ce431247a58ca22b6a3c3cb5108822d821f0c60b2d56397a1aec3e10845094e129835d088e355a1f0c3e12e61094e228835c849f3fc412782531fc5178e04585e28eff3edc128906a8e6b14ecab343818bee0e02391c4172cad1c863fa87f70fc64dfca7281288d2700041bd950f21c611aa30ac4832509183e49697c70f4a2d922f1c0dd1345102e0a2840a8baf15fca8544ed829a13b22dcc64f116d15462a4890c825704f409545218e4243ba28ec1452041103e27788ea841f1c6420741af841e06ba22ac6532e79114e3389332838f00d40e3444f879a113a08dc0330235112e31189ce883f19d42eb441b81aa20f2205c0d52725102619b932686d3190c70d435d9b26110c6b4435b866e0ccc58b40498092429216ec6cd2f810aae7b9824320d10a966e08dea851349344a291d08423033c06d8fe683e331b460a8c2e82eb4bfc9818bfe826b477c1b09128822f097c1308bb6821b09041228f76821703c4b1440c38502076a038c369244d005e34282671e2e030c0388017277e18d43af871502b6061cb1e863b0c56503c08583d10e8a1ce427c92cf136e1494a1f878d13be09f4a2f848d05d200b499592bc82174efc31598570c6a1d7c38a863b021650fc75e878c821726dc36a8109862e259206fd1cd022e3e5a061c10901be04340aa801700e20844085813500560aaca6a868503e2503c3bf875f0e2a4efc31a952506b61cf4a1882dd04ce3f7420588c901863ec4019814502ea158c480421181be063c084410ba9d250c2084c10901be042c0868155026a008cb8c410b84220426086815501be005c038875f0d0a1c549df81352c5600ac085810915365c2cb868409032d0846086815501be005c038875f0d0a4efc09a962b0c5618e431a876f0a3a549415284f515520d72086d5010d0a043400b80df03e231d2086c10d002e01c406f94d5281e1dfc144818904210a26086801700e2037ca6a88c9277e18aca07877f30ae07d45b181df088a1d141948f00842316840bac1f502e907c620981f082eb077c5ae410d81be03a4342810d2a0a005c06f80e9031e04343a2950b0b2a0d72086c685002e) (ReplayFast.packedGroup 6 0x4f6c23190a889cf027c2b184e713931634261498381da02ea273c63f0dce648c55e43a79cba000204fc6d10db2027c3a58f030be263ea04fcecf0ac616bc2d9809f02b2576c27383a70202026c0c38f610b4a048c3a082f92b2a51044c895d71cc10e9e04f95db09ce27242b185af0b66066473487410aee324417c9595288209ac4c886d90dca16bc2d8805909b2398c4c183a7101d39a627389c9013e576c2b181118b5e16cc64882f92b2a51041358e630222016436c86d10e8e3b3c00080370b5e16c49a3898310de127cb2c96631d6239c457b8eac89cf272404f8ecf0ac616bc2d98191030a16943a08c9105f2047caca84e70126575ca2080591cc309ac7294c918c7e1b9c55ec3170649044676881fb1dc9027e2b186d90dca1b7c2d686d102223894734934f0f2e006404f82191eca5824180819d032614942bb8e2f09b22af41a58357180300041bd8f132b8e626a55ec6e50db21364739804b00a22af44078a26813f4d3c3cb80190f3a158c7678e9b1d8e1b9c2d692ad033a14942bb809f178232445ec94a3064e300456d409f9d9e39cc020804f00a2027c4c88e611e9139a62b181110e823ada088cec71d9e158c2d785b31cd23abc400805902225824aca80931cc6062472941119d5e39a49a7879d00020dec0c4911302213c065468e66822304440328e731ded3abe734934f0f2e1e742b1863f0dce0c5c7578ef78dce3b7695683249d5f582473a4e698e8216940c485630e820004c938f4c93073b3c0008037130509ae1358e689ca7000401b96631d65389676780011d623abc7128e5293075dbc4c18eb09d9f00041d983b51e7139d600c83491d8239d2763d5f92c053a6e000800f1e463ac47578e258022384a4c1c001006e1ed4bb7937f1e723a6c4c18e249d8700047a38f3b1cce00447134ebf8766004275bc0011e9a0ed40008f4d1e8639b40088e2c9ceb00047888e5b2b963a4a71ac0d11c6939267508e131e323ada0e6c5990e8e07343a54abd957a15447244e699d62050c7384e63808e011473a4e61800200dc030887126e612447348e632d5e3982753c65f2ab539e673c8ea7028239c273cc13f029639e2264c7270b961324964465d885e197275ad3072eb1383626884c913d51e1e3c38e0c83ef1a5cc4041b58c6606d40fb4e9d8ec24ad230ac55d0c2a157a23ac763061e11d2743c41308d539ee20995989cbb0eac1da8f2c9c371984bcc4e0da1f62e526f7c72705d1134e10080ae849b124426941c7849a467c8bb9155240242647f791fb01a2071a50cc7192d1e136a0fbc1f725b918263198a1883ef18240fb4ae58fce181a28ec51d15c91b3636686d309b1315621994b6898700047338e9d2b963d1a129cd1d066a094a25cc4c3097101c6038842d08663ff2572cc5515ca050c80c4ded9bde37b492183b7242537be1dc83b30776487a6f6c3b5077a4862279c4f309e202026eec60306fd2f762b58f4a84a7094c5ee4c3fa12230fa6eac563212e515203ac07700e9208e13982f1104530a69a68ba28dc330a40f7465d875a1b822ddc65d0b7537266358de703c633ea60cc25b183137066dc8d711e363802622c33b2f924b8443a46778b5219dc45346c989ea385a363c5a904e6078c1788337103d1b1619d833918890d0e1a1822507b61d6436286c70d9249ccc0446c587b61d6497a942710f21b1446a4dbf866e19dca1e41b38dfa06ca6d8c65911a9108e23186610845305e3858547182d36b638b860327f9226e2d4889a9b47169c94d4d938e16151c9e84d918dfe3642173c22d06660b9a6c8c88d0e9535be9ca84ea90471c4c0f1833710464bca6b5c37b06fd355e36e874a9aa30f6c977984091e31934478496192c25c526a2c7170dfa550a60fcc1f1fbd34f63858cf29a5f475c697909a9a6700b4b1f4d2f858245e2694c6310c721ac25b7c6d30db61d22572c51d18aa40c21adc00106f63fca198c35b15ce0cc45724b6d96e22b4c5b78b0528d22db2156c2350149043e08782ac8187030c15081da86df0dbcb1b474d8432074a10fd6a331ce087c3a64d23ae3e467c1ab90fe8f0f424c3c341b39f2a06ca689c31d2be506c60d894b899bb1b6c369968f0e8e1ab4c734cb5808a010c7e04b038c6218e435a432596060c92658c0f1254d32668fb91531f3e3c648f54c758e36172a639c71b0e961b541744c6fa9ea009cb2e4c1f86c60d848ca4bfd8e761cbc3754bf78c6618ec35a4bdf86c60d5c8d04103ae72040cac34bb78d5e1e8a59cc0fb2d023372581cfd306420cb459f4aef97e22ff46154aa18ca25eba486c391071e01fcb1147c9877a0ec491747a5a4a642dc25392368ee303f43e446f3a396470c2b390fe8b8343c488f41d18b820744aa8425384a62bba377c90d1755172e37f953e861303b408842e199ea1de2152c6f10dde1bcc65841cf839e0aba146c6590f49084e109985280df01bc739828d054a01bc368862d0ee22c0a152c06f1ce601bc368862d0ee20b841468f5500020dec5db8309054a444c357855723960d8c75a430980de1b443168771051a2edc15285af0032374c759830906ae34f468997d91a510b863d18f54851b35bc037c06f0b962a8417088ed124e199c14688e71bbe37e46d88df11ad230bc1be98f11d8e058c8c789fd10f2212411e86868a0b0c9c664428d85c2)) (q (ReplayFast.packedGroup 6 0x46e368862d0ed60432088c0930da2026c316876b0dce63d4157810d9ce60c9204dc09b001e039e3a18f548137026c00787430e8a576c0c881088137024c2d685b30dce026c316809300020dec31e80e72b124db2073c0e71c52024a084c0010b5a3d747168f191da1039e07380930c5a0874000837b0c7a562413240e78126003c0b093d70c5a1b443a1876b0e8a039c0c981090b0e0e8a084c62d0c6a1ac413340e7843a4bc4b8c801b1cdd00460c48010816300041bd85ad1dea3d4c76698ef2201024e00780930e8663ea049c0931d7100f67828ee90d123c22008c0011d723d0c7688e6d1d3e3c2c10289112c49003e007801080733acc1b08f06802363ec0078f030da21b642f8874a801f16b400895db001e00e40c280b1007a4d3a058c0b10e823d52058c011030e00e600780112bb600041bd85ad01621d0408480391d424fccc8c8ada807300e4058800f02120d8c77a40b19eaa00e6008800f0322576c01c87410b5a00f201cc011001e0644aed863f0dce0c5c0ac86d90c5a1b443a3876b0f6e079477d8ee5016200e408f83248163011c0008037009a014413583a706c63a34709810d131100f610f8109098500e649480e71b41003e00895db02b200e4000837b0b5a16bc2d985b1001e0404b94829105f2565401e91132b7206144ef802f01063cec7668e271dc20fdc058403d8022061c007c00f0022576c00085ad007a1d0408887bf043e576478c811a822300f43a0800f002204443cd85ad2bb6087c1b18267057d044600895db001e00f43a08111043f00042d68e48822300e40078011007a576c3a0800106f618f431684210b5a324417f811f13be36841b1949f057d00f600795a90c5a1b443b580112bb60442007c00f043e3aca007cecf0022576c01c8001006e16b4007803d0e82087cadc8f471d9a3d4c0a682070b6e29f4b31421f8322004208dcecb0ad63b2201ec01103223d52008c11b033a087c3a0809f0072004401e811b043e20042f782c50c5a249c77b42c582ee39cc162806b0f2a1a4a162cd010ab63d4210fcf550237046c2f080110db21b4410f411b8bc21d0408d803d031200041bd85ad013e0b122f0ceb90237046c0088109007a046c3a0809f031216b4261c363057d0e8e2d985b10a6a0e8c2f0411b8db21b443a380110f6e024e1b18efa807b065c01e801111da064c01c8e86807b004401c81930826024c3db934f007a2eda049c01101da00e42618741007a024c00794d51c6a3a92049c0190c7e1b9c18b800106f61b6437286df0b5a16bc2d986d11dee08647b29609052256541a480931d82571c78a8ed71e223a4c72d8cd5008e046a261c6d10db2004401c97f70e8d087e357821e874701ac032846c821303cc0f5403d8f2a11aa008c03900020dec7678011222656e401e8ec3000216b44ef8edf01ee3c047a3403d8986004601e803900020dec31e862d0022574cad4874107460624210810922550e8e000837b0b5a062404f82bf06c60b12008c03d007200041bd863d0b5a18b42d985b10022062421089df0bc23adc29a81098f36099a008cecf0002062471283631cae3bcc77880111c3100f601e821d0b5a16cc08495a9032652e41d186e7255a18fc55e4139899e04e23dfd6131c25042601e821d007218fc37385ad0b66042418b819329724ab466383a38f364bc2084c03d007218fc37385ad0c5a16cc18b9857198e026ea5c92ac807b00f43a0809f01361b9c01e863f062e3bdc29587912ba600e42ae409b807a1d04c8780390c7e1b9c18b809f255a3bdc299809a813f00041bd862d0b660864a25409b8b5a16bc5ca8b9117262db45a5866b177654ea01ec5ad0db21b443a3863f0dce18b42d9831730ae62cc77b40398dce027c08480391e06230c03d821b007a0abcb94403d8072027c36886d90e961634084803d1002067201ec0391e06027c46186d10db21d2c2c6821503f2158c02c85ef1cc60e8c1d3803c8073027c36c86d100721edc9a787a1043d00e604f803902b20424b9482f9030e38bc2f783a3074e09ac04d85af0b665654aeb95db0ac6061418687bf0e82264472947bf80720424316818500020dec31e809f030e10942d781592e520be471785ef07460bfc36c85ad0da21d1c6a593db1c3a0c2673e84e6807b3b1c72940398072067401e8741013e16043ce8ec70212158c00080370db21b9436f85ad0b5e16cc368880100b217bc1d18d1b1412203c18482191eca5824148959501261ed4b3387d91cca267474043098212200404f85ef0746203c77b890b1ce500f601e8039033900f604f86d90da21d1c6a585ad0b5e4f6c2318309021100e6084809f0db216b42d786d10aea14bc298858d0e8e352c11093db08d21efcb46803d101e00e4273c0010b5a282c51f837d14c100e636c86d10e8e16cc2d698b300723bda084c09f0db21b44084874b1e06230c3ce821b0dce0abc648410989ce1e7431f86e70211139e04f84e702b21b642d685af0da21d1c6a5822127b611a470e87bf007a272472e8575033139764f3880f1215272636c86d10e8e08840ac8e5c883f0f5420f44e7813e158c36c86d109ce27243a544e7813e158c31a863f09ce0be47308195287e15d42c693bf1ce9398627382f905fe0c0404f85630c7e50fc72e87971ce9397607686d90b5a16bc36887471a96) (ReplayFast.packedGroup 6 0x4f9c467887d317619b4983868e900f195c5b8989315da0cecbd08e89186d2006a11811b16e11ede2978b5516ea14c43db85370b4610fc5d6865727ce233c43e8bab2f422bf23dfc9591c051ede5ba853128462eb23b7c7191bee11623b5c66d30b51bae8398c688dcf19cc9e846e5956a3e6a36fc1c3003102c637c833904e611ec05893d08db3411c41b46d18c9a196c61c46bd84be3da235ac54916851a8e2a48ad08d2715245ab4689973e0e4c1ca94051749191650b896e8c7f15445ad463d8a922d8a000c0011d3918d60008e0c899300042644475800211d2316c001180907de00081f68973000425c40c38002030a310c00117f90b7e00082de8c3f000463a40978002025a2f8c0011551172e00085ca8bdf0004ac341038002040a2f0c00118d9177e00086a285d7000417545d78002590216cc00105b10b3e00082ce8b7b000461845b7800226da2d9c001126116c600088068b5f000467e45ad800259f22ccc0010bbd165e0008e4c89cf0004b9a44c78002613a261c0012fe112fe00096a6896b00049594459800227aa154c0010551115600094f68543000415042d180020b42151c00105450f9e000951c87970004aae43a7800254a21d1c001292d0e6e00092ce86b700042634343800212fa184c0010c890bd600086ea858b1c646c842bf8cb2195c5fc42b796e65f3c5b142b3863e2cd214bcb5715a62c7457686790cb20d0a135c36b0735088611088c724d261945bb4221affa0ca43788cae843f18cc31d86b08437009c01683e7113d0256000875f0129085e0008ceb0bbe32a2106c27d05d108166da896f1bf907ae000827f2b0e27b20f2cb6308862d4a0e6c6d51aad072e67a92fc836b000439d893080230ecc00841318cf6311208fd855036901660a08058807319c401c411ba6024ed49a141118dea1152086c6ff1c65016e326805a821704147a241098dee16f2073c713096903960a68908817b00d435e40b18c42187a04fc6f51d21026e1d780bc812715147b6405983fe0bd201ec3af1e6900e619992e680331bd4747401187ee0364b28938308bd003e07983cd1c2d000631e801900020dec01e803900ca01ac008800f0b2a586c008800f007a165401c8019009a01ac2d6818b1e62127c7418e67303e0a4414e899b1d9900f601e801100320194035800f0db21b9479885d7317d00f601c800106f6444c00c801100a2013400784ef09ce15fc6bc403980220064028804f009a003c37385ad0b5e063401e87430e7e56d495c899b1cb226d44de89991506116454840118032003c4b980110032279c028804d001e00041bd85910b321614889803880230064007800106f618fc373862d007a1dbc02c90e3031606040084059809a01444f38308807b1b44007863f0dce18b40c1818d0ed6004618b86e7003201a42d985ad002100e640784e68033006402c8d05007200f4007801901e20f342ca800106f618f4049818b2c35024e01c80590e7e00f404986e7257233fc0584059807a39cc049800f0072057c00c80f1079a020431689270db21b9c368874904360162049c00f0072006407883cd0c5a00f4493888d021900e6007801901e2026c04f8093013e003c00c80f103d60064007815d01e224a401e8038813f006400786d90da21d1c0e5874a813700f400c800f0db21b442c181cc807b00f4007818d0dce4ae4739809b0032027c19288ed0a66042a04fc03d001e063437392b90235026e01e800f0032163c07886d90da21d2c049c3cb1e0500f600780190b1e32c200cc09331ea003c00c8093135a026c01e862d124e39cc37382af00020dec2d68f071ea63b34c778297191e3332049c03d0126026e01e80e7003101661578324807b39cc007801902be162c9ae800f031e0d6c0c6800106f618d437385ad0c5a16cc02c92b903b2396404d873f0d6a0afc1af803d2b86327204dc00f031a063c02c862d0dce4ae4368876b064901663a18745013e042200cc6d90da200643a58f0300b217c4049cf0706be3bd202cc6e70032003c0c692b90da21b643a585911e0639cc19288ed321634b40d54039813e02c200cc0191ce618b449389648033003c0ae80390b224d740078039031e39cc0c681830b221d0431a86e70c5a1ad404f92ad064a06dc295801906b61b6436f92a731e624dc03a8da1164604c415b855d1a0230041298f3c80731b643688747044218b43b5800f0dce16b42d9818d1ce600460ea8edc801f1b9c049809b023e024c04d800f00221cfc01c804f041a01445048001006e010402680591cf21ed43ec97fb2b6a0144027804d0dce16b42d798f5056639644cc89b5137a165c5488f0916be39aa01cc0e5013600e2072c00f03ca026c04986e7030e064410282af13c2085c6d080e509e658f4088420d843e08341008ed4843f3c240ff8ee28223024c31f86e7062e5774049809b29a600443ca834902220062102c093040a07940c38c9083cb024c0f2820591da099a0f2c093013639ccc7a86e705660c92088cec11d51004604985ad0b66026c373801129720aba008c111001e0074b7a809329a21b64368809b0e921edc088800106f639644d081e5135e08144cf911300020dec31e862d08420104008420581261b64368809b0e921edc2208f4283cb044400789a10b5e26f402884ef26a226a208fd8f5055d))) (q (q (ReplayFast.packedGroup 6 0x88408d8e7e835f519cb1e945f2a5e3f2417c827d0dfe1c6c34485d7069a0ba40d793be86831e645bf41d18ec60be4142871b0dfe3af42a88e970bae23440e84311af961c2c57892ff06822cd2049c525054a07942778093002e1374320852f06222e3c5aa8b7525ca058ca2b97748623154c18846418a5e2cac33686410f1d024e15281e50a4a13bc2b9858909c22c9c373940f01251b9e5b88b8b0dce2eaa3ccc54717151e3e6708cef13e633b226ec525054a079427785730b12138426e940f002e2c9c049cdd117162dfc5b080931745137615281e509de149429784dd2ef20c4437886412bd64d8226ecbab09ba2e2c373d7cb16fd190659097cb163d0c46c4d8b4502362da2152c7a1013a181415282db2ae618cc32082850dce1d3ca5d83108dcf0a943d08641116202743028ebd09de14944d1832906562f245e397cb17a5004604280108c83027430287a1054a3af45e042db8f42161c234846713ea1d3a152c09d112e269c30287170f420b6c2c384ef0d72247c69992dc813b0a9438d809d0ae65a6427b84f509de1e84317852f0a4a1b9c142864109c20a343b389a306520cac56d8bc327c22f1a3b3c71b0dfe175c5ff46e7ad3218bc1a68bc10d131c6c37f85d72a5d190636b863fa8222a6a2a8c2850e361bfc17c88f50bae0ba2152c09d0ae613bc29785252d320a343aa88371212190434494231631024e1ca8092851b5a2431f96890aa2151c5ac409d8f421a8c04e88b128c22f0204ec7a10d460a342d1846908ce27d43d0828d013a168a146c5250e36518493686e70f1a64041528537051a1d9c46988c724d24d346bb478d865232ba373d4610e3649b429b852f0dce1e343c789312ed51e3e29b8a4528251e3629b94231cfd1b9ea30852513451a8e0f2811f0d460b6c16281e5023e1e64292852f0a62168c5b985370dfe1c547238b8d0d8f2d4c5168b9e85b7079408f82db0d4715d4b4c42db823e07943cc85a30a6e0b14292852f1c8e0b6c349c32b15a50b6e37f82db0e2a0cac7978ace85b70cac56b42c5858a079408f87992d3215d416d981d0a4a14c45b98b8d165211ec3ac8b8116262bec5d287130df21b1a32cc32b15910b160f2811f0f326074292852f2d32391c29b8575054a0b145a28b69054a0ca49b28cac858b0b14243c32916010b16162835192225a62162c2c519020cb45eb42c590220cbc16282db8c0a1d3c4b086b8858b1d545bb8b0917122bc423c82da823f14c408f8bad023e14c45b9811f0a622ca4298811f06721c340f2852f0f420b1423d942701621bfc50d863d1aaa1b9c6cc40b1867218f423d870d284e35540588ca8858b047c29282b38a622e3214bd1fd23de1244827411f8a4a047c159811f03ca1e84292852f0a620d4414b95eb058a121c4cc8549063e2cba243c69324090b163d083510b46119caf58469240a5a241628324852f15d43d088c30a6214bc29295eb0a6e45fc243829708f61edc29b83d924dd0a5e29b8296890f14dc49a8b74823f1a8c40c81e50f421494297834f023e19641a787a10b46119c6498b6913121bc43c6863f0e325efc24381532e361e3a351c1e510321a8a484c64119ea242423d94272f962d62484d89b121222da320cb752d1224d226ac62f0e325efc24381530e9e1354320862c926b508cbb546a38f420d3c351811f9436225c36a811f06211a8e3d085250a6245fc29789351322266419586a293330d3ca118b19240926463498296926b1e842d184670a4a14bc5ba8b5528465a2438c97bf090e054cb8d8444906f1964bb38b690de21e36362878c903320dc2ba853703ca1e84292852f11860d3c649893513121bc4362878d0cb3196432b8bee8f1b2064997878c93135df46e4917a92c35c6c9eb49359b5633bc62e8da70d8a50ca498c32906562f4c56d86ff1459242698082e0906f15d40f287a1106e230e50d8605112e1bfc35c874f2e36592241bc5370a4a14c48bf852f052e11eca118b5516321ede41b8c43117a313a14bcb4507b2195c14b87b718c51a2634488b786562faa344caed0cae0f643db8b170d111ede67888b71b6d1e363868cf88d130cac60445538de2284a26ec31f1a4d0796292853103ca2e340f284dd0a4a2e2a26ec8c303cb1edc26e853103ca1dccb70942d167e51849c441e58a622ea43b9852f0a621e34b70855317022d4c5b181e50a8a07bc43c884910a22abc34488ae8f1b14c45b944dd8f6e1e5c3db98bb0a5e14c426e942d28c20c9226ec5530c961c5426e878d0a6e1a2c4848a371685242638a89110f191a2e18f8b3089bb192c26e868b168e2d0c2a28a368d17242437887150c96315c972942327ce058c29b88cf0b464efc424887d087e18ac31d969d186e1a2ca1f837d15ea17ac75d44dd968a192c5ab8b6715da110c26e98408aa7154c38f940f0b4660a4243c48707825a2c93197be922314dca114909af6e508a3dbc5310a4a1edc5c687b70a4a2e2c3db88c38a4a14bc5b48b490de22bc449a8b5a85b709cc4b082da901f0c7c59947b78a5e14c44618b530a621edc40788c38f6e14bc461928306562b423dbd6f70f6d201e40388ca9003180cbff47b78a5e14c43db880116a6230e5a898db168520de33d985a900314c4400880f8c7a2dcc5d48afb11960cec403c87b11ba5cfa400c657100214dc2d1843f100e) (ReplayFast.packedGroup 6 0x6d4097828f01722d345a98b430d6a18745a241b5825e607405c8b54825f28c4097415386fa2b4a097c61307ba18443488605303a13bc3d0840f02a6168c234812e82a71e84277861307ba1844348981d081e047c302809d06e6054c2f5828f0e3202e43178537040a107c1f081b5039a0b940f682b685cb0cbc17281dd0bb2225498e82b687c317ac38c83e10da61b5439d88c5065e55ba20fcdb512b237f21f0c7190d8e2dca102c7bf1b7507b643c8891040a21ec46e83e0825f13bc348811f010227d40978a1918e607b49528444881f184c1ee86110d2213bc05c87a112a6169435686130c223694960844487c30f844a487be87c336ec4a48db486e7184430282b3881e0dcc5f141538c220f74309869107ba181427787a102a6169404e82b282a7054c29b83dd0c2218142f5828f303a1c6427780b90f4218bc21f84690aea36442fd917f08460f8450c839306e618b4111841f0876379c6f58de51b1219d432b8da2887710ec6c186451b0910ee1ea86790876213c42992f70c521d6c6f0441f9b4e36ac6ba8709083d0f861c88ab72fa20f82211c3dd0c2638740a781530f4215d42fd80b9051e18441c884ef2fa21c641ee87a109de18442348d9107c31e346d4415387ba184430984ef0f42054c36686910b460f7c0978e1c82a718441ee86130e3213bc3d0862f0e96054c242869107ba184c30284ef0f42168c1ef8e1d2d16312a0a9c71909de0bd426c81530596131a1eec5eb051e13bc05c82e712fa14dc47f8907121e256448b40b98a36145421187a101721b6c38c872d08c614bc9e781810b365b142b040b98a2a0f7421186110c26182c3d080b907c24f3c34881a7009a007c0288a1909b662cc93586e9137d0f8629780b90a36145421184630cc21e842d2859b01d2069c2b083e10a4502e628a842308c6198427b852d0a4602e41f0452d8a2a108c309852d0172365a296c51b0a2a108c309861109ee41dc27787a108c61584481805103e9146e3d08681306214542118613314d0f761ee85158846182c3d0852f13890f7638d84230c16118c33087a10c5e145428d804d00420074027852f279e60143a287392e160ba420e828504fa16dc1ee451b8a2a108c30984630f4202e42978d9e8a2b108c30886130d2214bc3d0842300ce1454c1880e908c60f84b86451581d2108c30982648847118c3d085c91a5214bc211851b0f42118c694852f0846172428a852d0e3603ac33086b10c764d142a886d504ca0604bdd86e3062e0d32296c5150b921e842318d290a5e108c33086b1268a14b42a985470c7606041a783150649154e075881a8a8f1e842e484631a5214bc21180eb0a8e1bfc2a886dd137e14522a8c7470d921d222a3c5c90f42118c694852f0846146e03498a68a2b17243d084631a5214bc21180eb127e1724231852f0f42169427a8d29084603ac6cb8e1716de13bc2d093450a5a1584a0f96c5030a3de419244dd80ba069224bc08b02d1115e6898c52880f172c13e8f1e85833f8c1608fc687bf1a8c2cf43ddafce14540cb40ef87ba3e2c077990287bb4b142c18d950d610d0677385d686231d546d842e7809a43a2127cb6b0f224f745a586fb0e2a3e1cc2b92a10a5618ac5c88f1d170907be37d87910e2a146c9ee985725422e145a5862b1e3a2e420f0cdaf0656302a0d1c15b12863a5a0d0d6c90a5218520b3c71909cd05960f792e9155d04969508ada8073228c01c8b4a81230c9c56d4039968e158c01c8685168a1e1c7954053b05614ac319892e807300e41278b4711da0c1450e8e431ac2228c6b3870b0a8e1de446e87af11ae4c7446c886708fa13fcc3484fd1ab20f7c271927f0f664a642b681a301fa0eb40b4845b10b61fca01cc091007223b418e8bf4807302440928039063a2faa01cc3110072014c3ce982e80a70c745f84039968e17ac385824f25fe236443383110522150494c8393063a101c5a3870b0a824bfc46c88670f66138c46b931d10c2236c40b8bef31323e9c0b38165113a0f74795927f0682115c0d08adb278e2ec41bd82e70072125c060928903c2014c3e844078bd614ac20389810c562b6cb5a85ed17e504965a3870b049e4bfc46b931d11b2219c46d887d01220c443ab8b9b17d611e44518bf10a821ecc09284dd0a5626045ff8adb17aa169c37a987889bb2e6c5f88b4717de227430d97a717610d0646c88670a821c2c3d9847910c2235c3ab85a70dea22e413c8c2c86230c6c6124091849e2d1c623867b13d21c2c1888c87114623b46848d0d1a2211e4271854130ce097c46d88d911ae237440b887d10ce4c743d787b325da0d04295856f1e56342c0d181a1075a1b0427e809101fa189c30d816904ae5e9c3f788248683049468487571302343c5ed8bff0b4e1bd409897ad19ad0c461938bda854b058c7d3424f86762ba2110c1e50b3908561958bec83a310ac46a41af849e468208dc33b158d024e04982a503ca13dc27785730b12149408d8eab035e074410a913906520d5c5848b150ed62c1210ac32916122c542a38b0683a33aac37341af850a1d8c38d86ff05f23af40e885d705d2517c0c3821512862344b6a411b81260a940f285890ae613bc27b852f0a4a06bc08d801716220c8c59e411b8442645c08d989b3106231c934989b0622203a110c34d0dde2eac1a092048237)) (q (ReplayFast.packedGroup 6 0x51040c38e4f07460b7c86690d9166d02b6056823e851f1fac3f188710fea13742754273b03e1f9419395aa847f1ff4825418983120f0c8db418981160f341e491c1235a59ac1b593c8829f12942b28f4a828f43340c391ce800f0fb42098417032247048d6984b20960374a598006828b067c2224139801a3cfa099d1d3001a0eec1db91c11e7e46b2083c1f900ee01fc00687ab083647041f6846c81ef038c84780fd01f20d4486640e381c60b9486640e382a2003407180f71db201e4a9b91c102660dcc8258eff31e60b3c8cc814701963faca5b87d10fb6041a099cfeb08663e648e8967b099e371a07bc00d01c63fac0a291a100ae0dcc825803302a23bfc717813331e606aca9b9493219a00a407b80cb2382022c0a791d1127a04e426891c9236e0f9c0a483b92c5e1bfc3e8830303a61ee47c19198829f022c21994b70f9e1fbc3884145a3420dcc8258151001a06ac06580e91f36021417290cd01f60c1c1a9816923321fcc16987d32c6645ba08ec6c52ef900368e78531001a44142c7858b0306063c0c691c91f36412c15e81490191041e77f974b13ee0a748cc85bd229d032686680fb1f3603243ed974b13ee0a448cc832529020a92064c7c50fe2115a006c531001a423c2b18efd1df2067c0a58145219a041c0c481871f36412c06a81a50fee4dfc0648feb0816258c0429673015609241ea833f047e5fbc421814f239207941398575304204741968b7284e7470414786b8829f15cc2c3951903e903260a280c9219905160a585310a4a14bc2b1814f2b8a3e6c0c8904b1f362b4c56b8ae1159e530c9f394231fd6233c0a288492af5053e0b18531001a423c02682732096393c07f814f288258f416592de84e714bc16d814b0ac609ccace42db81aa033c7cd94c31fd509ce07d81a50fea1fb41398f9b29863fac190849684e7044c0b1819f2e7505160a285e2801b0b6c8e7800d2382161c8e4857523a21294882813f0ac602b482580f91e6e1f8c3fa81a500ba031a056c18703221b94866400d801a473c0c88f9b001a0b6c88280dd027e473c2b181a50fea1fdc3f1937f05e6594405691ad07da595c8db836f23a22464139436fa39e061c2b990cd0ee24722179d1cf010e09ce0c390cc801b0b6c88280dd239e04fc2b18efd1df2412c07c82f31f360694b0c87f50fee1fec9c887e326fe1f64417885b2b7e57f44ce847905721c4c139985f0df21ef436588ad10be0dbc7f5804b0d46138424a83b307ee448cb2896010f9a117c006864f07025d021b7d67329b6591404283f107f2235405542f3a09603e416d910501ba473c2b18efd1df20e748e4857323a20efc266959d0fea4e3448c96212c324e4425484ad236e09cc37c83c30f7a217c24a912303f20bcc8cc816120ee0dba1dfc38f239d0e7616d9105239e158c15b838f8312433215bc4e1209603e406e938d2c32127c25382b730950b6e16d82e5219a03f48e785790b1647448e484a50c0e1f949bf87ef06e6412c1c7818f1f350e3e07e82bd010e57cc0b48321303d0dce0c691ce86df31547f5435182fe412a172c183239d0b6e2c791ce85974b2c13e8e0b12c900260a68f9b01aa06943fc939515ee46dc004849f27f500260a68f9b01aa06943fc939515ee46dc3fb937f0fea1f8c07287210c0e0ef41f6800923a60dbc19f80aa856f4fec8db42b3898a1fd2152c291053a1d348a7428f87da0fdca6291ac84bb081c100914f22de0b349d9420f87720eb41d991c9236e46b425e93fa82973bfc0a6814b027e05148e49199211e412ca2080ff2c7a0b5416586cf09760bd2102c189239d07b622281e7ae2e2f7a066c0cd03ce033485f41cd92f23f120dacf2520b50596112825d08a504be86e90d50b02437a08fc6ff1c76382c19782a48163197c3c99464813b0ca44d180b9162a1d941a881cc804f13bc3d0812f036a009a015d8dd0d71009e27787a1025e1d3c38c87530da62734c0e80b10b4a047c35c81650126083c04e854f0a6e07b437f86ed051e127c05c856316e6009c6f6802b13ea032c0759577114a272c5cf8b8d06fa194c2d388cb12b24f84c39887910ee081c42488a710c208f450f896d2e4d00ae6f6849f0ac60e741e98393173e0df45c688cb040a21e402385db1561009e376849f0ac60dec1c8838f077e0ea4013802b12ba4d2c4cb8fdd171a08161ec847b11964f4c43c88771092218424d814909d621bc5cf865312b261cc1fd840101b21a9a058c165013a153c29b81ed09de1c643d0812f0ea61b4c4e6874f303a119c234857513ea02c432b82052846234c980888719c508164fa86c5069e480a058c12f02ca153c1078b8d09de1e84097874f0e321d4c36989cd08ce11a44fa8165013a1bfc10780b9165202c45b9416589de1c643d0812f0ea61b4c4e6859f0b460b6c1ef409d89de1c643d0812f0ea61b4c4e6820f303a02740b284690b4a024c5d6409d89de1c643d0812f0ea61b4c4e6820f303a119c1ce85a5013a2eb20b2c54f0a6e07b427787190f4204bc3a986d3139a1d3c37f820f051e60744fa86a30b4a10fc1028deb1b76380c0b28d9c840b2dd44988329197d07b63d0812f0ea61bfc10780b9039b121c5a941b58e9e637427787a1025e1d3c0ae86b92fba119c234858310d60b9c44b89f509a904be3028611056604bc05c8b491462) (q (ReplayFast.packedGroup 6 0xc9c1948ae0800f011c8984003a39e000c882818f1f36060c866808701c6423c00391c9010a129c8db849f00be4744004904b01ee050c006855927f613ecc25816b2cfe0462042c0092096000c88280f701c6423c00687fd303e1f948e7818326fe1f643f7818f219a3e6c4fb8c5323320c8449b8b4f1fd5017e004904b000e4724001910501c6423c00684a50ffa1f948e787d9030643344fb814f233232c48e0400980060dcc8824007800644140af800d2a6e473c0019105031e3e6c0c190cd031a412c003919913ee1f743e387d70fda03dc15e8456800f000c88291cf031e060c071908f001a0634825813d02be1d1495395370196470435c80c90a661e1a001c14500be47040048f9b01aa000c866814b001a473c0c3904b0116423c003850b23a215a40d281770a561fdc59b8b970fb20c8c4ce4007828a473c045908f000e472400190cd030e412c0b0805f238200247cd80d5029600340428569034a0acc52184f1172a005c6804085828a473c045908f000e472400190cd030e412c0b080091f3603540a5800d23a202b404c8085002e069427882b2815b051400391c90e8a474c045908f000643340c3904b00123e6c06a8031029600342ad849f097a1ff48db87e9015e09745ef4085828a473c045908f000e472400190cd030e412c02f91c100123e6c0a5809908a2005c24f80848133017c0a291cf000e47248e887450d72474c045908f000643340c3904b1dfa3be45b88b8b08f6516c43b8099093e12f4c0f91b72f520a7c1498ba30b9e22ea04cc00d0ab1021607c8129303e1f94193945c80bf000c866805f2d663faa02fc19f00be423c045844480bf00247cd8085000e472400190cd239e061c82580d50296003407c805f093e09cc094405f879a067c1b2844480bb056c9cc962b27de0b62004d1cf071e000e00181450116423c07e8045000e47240b0800900be052c006874523a604cc02e8365093e4e3409487e90fa61a9c8a7821920ee3faca6c960d298e13ec39a80ad23a101760048145000e47243a291d30006473c1e491ad0322412c249848f00ba001c8e483c9235a00dc1e191b7079a4704045908f01fa0114177805f02963bf477c81890d5259ac2178357095e1f44944883b04f658b440f408b800e472477f808a8013001c8e4800d1dfe3e6c06e815b019e423c04c919901c2002427c40e1800e47241d483cd07a247046bf91d281333bfc00391c901ba033c84780fd1f36052c070807f07520f341e880992382474c09387ab040e080415c914f2a7a45ba070c00723920034004836481bb058c0cf819281170554398873d0682131c25d85b0801303f40a5849f013204a2001c05f239e000c0c88eff000e472400180cf211e03f47cd809901160022067c15b2c7a510407f92df259612ec2e5408b800e4724001815b001a022cadf91c1093e0ac204cc0e50fc9022e7cd8907001a2dac0458057000e4724001815b0296067c21f844d08a203d40838b7114860202045c003000e472400693ad2382473c5b5856923a2071484780fd03223e6c00483ed08a20fdc5b891ad0d72182cbd24009920a2d143e085330fda2dcc18f8c528007052c82580fb0132586400191d1129615a47f593ad2381000e0cf904b01f6586404c87d727221fb43ee87c7000e472400491c101ba033c001808701163e6c7f580e10096083c5448bdf088a07e40b0825d01020f448e940cf801a033a06ec0072392127c26094e3211d02b600391c9001a59acb5091b6801314dc8e780072392003477c843f079a15b49d688851fd6022c06089f102d205ac5238e7b04923e6a003d1cf028e412c00490cd028a001c02f819f1dfe02b4ace95cb03260a4414e91ad229e04e420b890d23821bf415b85b3211d02b60048147033e15ac8e080ad0272064a056c009219a051c82580fb09c246b4c2583b529ce127c06e8083011653d47f54009840a05140a3819f033a001c2858147209600248e080ad03ce1ffc0f640099f36051c825856b1d7e2f7c8d697170012423a0f3c0070a16051c82584e1001a02b40f6829103ce423ca71984b081a589c48641ed828e412cc0f81e7211d02b600680ac828f051c8e7814b033e00340f681911f36571419f823f054e111211fd5c5064e2c2a0f6c56b2382067c0c8823f088a3e6c5ef81ed054e423c19f80fd2bea2b4c3e284e315c908fe0c88f9b17be052c0cf844502b207b484780fd047e0c1462987f10fe61f9c3e381272bea0ae454b833e847f0644192853325425ec448a91ad067e2f8460840e5a6fe1fbc07241ed81fe59e2072c0d508ad0376003800d01f602643eb87ed019f592c0b540ad893e1562003c007093e4744252908f2c7a12848db856709c2067c0568f9b054a4334c5c8444815b47442b3814b000e127c25091b7015a06943fb87d9094a423cb1e904b09c20814866809930961c8c8e740ad81ba033c8e08c6f1fd5001e8e88567000e46dc1d780e500bf03540678f9b00bb53547f54007a3a2159c8e7814b033e0a3c056908f000e07b48664007801a2de40a5828f015a423c265823f2096138407d82a51f36001c02e80dd274e470409c984a800f13840068b7902960a3c056908f099608fc1528f9b209603ec072961900be612c0039656854b412c07d814b01aa4454b0c83ed2cae612a11fc00d1dfe) (ReplayFast.packedGroup 6 0x13e458d8a5a829f052c05381451246050c0a78a9514d214ec17384e114b61bc430e883d30c62a9c1bd87de829f029c0a289230286053c02898db14ca28fc4d3940b0e12298a0a7c145014e050c491854900a2013c02682e7263e1cfc38c87432d7262fc23b86e924ee0ba4386870913b9052e05381451246050c028804d02965ac4028804b14d24a0c10a852f00e1052e053814512465bdcbe58906828b029c4918907014e050c0338051009601ac37881450ac6052c53d8543029e297427c8b1a829f0144027804d05ce1c6439f8743317e5ae409584770dd229cc6f7889b0266275c8c082bb23b5052eb54814b0a8614fc534414b80d6019c2b184f900a2012c80484e3121505160538143028a2a5453596a914be4c2c46b87ad27ce283c0a3c529016905160538143121e0144025852500e1050e51c81418656251a07fca272d5228a2053c79d014e1e6c07f4133809e012c2e88fe1085e4612095c051009648e4809842f249503fe07f8791147503fe3c88a95157e111c55f806500a2012c034899504da097c8d7820901fd029e3ce8051009a029c5128a2b0f3628d4336813309ae04ac2718a2682671bec5158a2500a2013c39f98c32d725aa4a0a8a33145223f4503412b80a2013426b8a270a82490487085330cce5a5c49789a1128e0c844f740a78f36014402780210096013403586fb025604cc0a096a90e320b9cc5f84e10e7e1d0c23b86e9282a0ba41c480a7278e277c0a189d5117a29020a1c143141a0df45374143af4622f44e841418096014402681cd00ce01ac27c900912b604e42239229094e2542099c12b00ca0144026806904de03fc09984e109ae05041308a8a8283098409cca6509c6294a099c06500d209bc09580ff00a2013c02590090e7e630c13096b92d522a2c5298ba331b229d2095c5430a96152452f96a914d503fe028804b01fe46d2094c2f90419049e3379814820f14ec97a41058e2a1e44a3c407180e2403a07fcfe9085e46f207bc2672dda000a07acc1918c903a612d8c0e81cb099c8e240e38dfe0a0c17a40e1804a0a0c44681ce81bb114474240d58b120b12066c70b196d032e29e887911b6257c27e40c98dfe50fc71c82f70ec61d9c17c94670ec6187c082945f0e360bdc37f8285287e390431982350bae1c1417483711bba250a059c26100bd02be39389cd0b2d02b60cb819b013303a40d5407380e61da202cc059214d022e37f87150ebe2044b4c834705f209f475e94610c220e9c1a182e9034613e202ccb6b00b207bc04c405996d62e640568b9501161beca0a8b4b015e016443c887d15e661bc5ae40af92262e640568b950116390c5c28b6b0df650545a58c1716f238c4585832715b102b64768099af862e5a045c6850ee61e8c579808584be017e133800280b3058c0bb918f1709015e3a285a48017017c7ec800b031e4042023cbbd0005002e02f8fd9015e3d9c02c8fed00a23ffc0278fe3009a3f1c033801f1f6602147ed800b008e266c0eb92a1202e174454b8725137a0ca45594047804201ac1c68fb3009a3f1c148899d0fba223c0278fe3010a3f6c09e805f1fb201447ff806900ae16d42e19017040217441d88b0f0bf2000c342986a801701347e3804f1fc63d9c0428fdb00be3f64032801f00d2002c1488047048a075400186d704dd002e0268fc7009e3f8c0428fdb0016266a023c0511ffe3fec1d5804d1f8e04f47b3899d0fae1f743f088390f8e21c40668047201a129c24884e8808f01447ff804d1f8e04f407c8595008e4d8c1f69428808f01447ff83ab00b23fb40278fe3008e630c80b849f0ba209aa042c2471ced002e0268fc7003e01a42da800b0109017e00f806900be021402f804d1f8e04fc0288fff009e3f8c0338069006a07ec04c8ffb01165fec7d9800d0fba0f1c15a90048117013c7f1805f009a3f1c7b382471cee022a04cc04f1fc607ec01a804d1f8e04fc0288fff00ae0eac04c8f6705ae091c3da8e7726fe3ecc80895f5030e3f3204cc0991f66017cbfd4099809e3f8c0fd8035009a3f1c09f80511ffe019c032806900d600343ee90a9056a0264802405f80ce0194034806b00be0b5c7fc90a90133104c808405f852201347e3805f1f6626743ee8833006604fc02c8fed00a23ffc0278fe30042134c80b80991fb653ac7fd80ad0b6a011c1c140ad803e01a40ea4099852201347e3805f1f6626743ee8805006604fc0288fff009e3f8c033806900ae07ec0d689e503920ad49a38f670b6a40141d584111ff5017e148804d1f8e04fc02c8fed00a23ffc0278fe3004201ac1538fdb00be02647b3824713ca233440183ab0f8a3fecb2f80b281330644808405f81b624b40014059809e01347e382c100b20264056805f1f6502b605680af831a4042056c3611fb1016602c80998522007c03497fb1f660a6c042c1d31fb501660428099009a3f1c0278fe3010a02b44138058815b01447ff9005075a013c02682c111ca3f1c2559015094e40347f181ff0282015c15a93471fb215fc4ec844913a5026680280511ffe013402782ef1f8e12ac80a84a7201a3f8c0ff81410e360164174882704fa238c15a8fd90afe25ca045d7fb1f6502160288fff009a3f1c253900d00d6019c24f84ab10da405202fd48f0255011e24887452019003614e899c8017091c14e800a8013))))) (q (q (q (ReplayFast.packedGroup 6 0x298409c80d104a207f42f98651307e08e4467408d8e3a019403589db0e3e11cc99f8537121e01440278903120e246c30e89450c16245a030c49f318600f6028804d0f4900d638b85e6800f00f4003803500230194034826f002100d6032806904de25a4001802184b6263a00ec9931566078c4f14011a00e000a003c011026a050c0088811026a28ec09a80110d0a00f40288021009601ac00591f923ea0eb4003905100c20fb4046838923e1001e0038291002200f48fc805123ea0eb4025800b01a6013c8bd804d213a007409a868500ce0194020806900d600cc1cb813d133a48143eb87dd2722216c2699347296e117422d920703fa07ec8678a550006480cc1f86970a1616ec5364007802200f48fc805123ea012c00580d3009e45ec026909d003a04d43428041003e01a401a86012ff64144019813d000e19740fd81d322ad001e02891f5009a42741d6804b0016034c1cb92050d0a00d400387d110b252dc22e90cf14aa480c2858a731eb626aa003c04d213a04f4019804f22f6001c305920680c3034c22d885510ae4e449bf94b72ce6433c0c28fa0806b0084035899b22ae00d41c691f0806b013c8bd81fb006a01448fa804b0016013484e804106d60184bfd9050811b0fdc90181911f4101861d680d3027a2a74030865d0de2210470f8398803b04d40088685007a019c028804f00820074010804b009a01ac0058a390cbe519440880e70246266c1c694b1028642748fc917b23ea41448ab91f101a60eb407c813d035a07ec1b587bb00c21ed432e87a710820fbc1be83f5011a0e64a0c8aa6828720440a0833b13090506033806500d201ac4924135802200f409a804b001601440a0825511e505068fc842f23e904a62d385a9153103fe027804d025102d61128676802300f4028804b002214dc0fa9699147602d4515853d0a8203fa05ac5372d3228ec01383c48023050400888ed1471004601e80b50282050c340806500d2004433082650d6d004601e80b50282050c34085bb002223b4510401180ce01940358069215200841c5801f03aa00f409a80b50282050c38e868500a200743b68011245a458490d81451e822a8c54c865f28ca14ac2ea8a4b024626d45369059052a1b820a2c37d129a0194034826531a10046025800b00a210bc2208f89002248420a1c8ed1589050605a806700ca01a40358925007a240c18f813500a2269c47d88b11ec623ca09ac04b001601440279183085e461a073d465003e00849f287010a665ba205ac32f007a0144027804b134e02d40fa923b231a050c51985d111b6235c55288910f5a182c51780e7282e28e2073d3dd140e25bc51240b58ee600f405a93dd0172039c3b980b9026902d63b980b5028223b40734141816a28c451c8027016a01444d38a311ba62884197803d004201ac0a0852507c60e243b641418cf229e49e88a56816b01444d3832f028623743d788d70f5a4c7401e806700ca0084034806b016a0504a0b83890dae29b451797cf149504e602881388283009c02889a7065e050c46b87ad004201ac29283890dae04e6a0b923714c24dec54c40b58ee6157419794170abe01444d38773004201ac4be838909c21b5c05a8a1524f228ba09ac135065e01444d38537028204e446b8143a69a4cd45194139827222fc0a14141865625da09ac147065e01444d3853700ce0194010806900d60e2436b80b50abe25f42708925120e1bc447f8e1f273e28ca05aca95150a2dac55086f1265d00f64c6803c815f006c01082ed015d00f649187910079029e4559812807b029c05a803c81cf295c5628051134e2acc3848a8f01ce28e4c4c814714f1039e29b8051134e2acc9a688db109200840358a2107121b5c5519839147102d605a852b0ab9029e01e80a72dee15f43ce87a1123a248c3258537269a236c43e867301ce401c34640e7828214dc07381350a9e192c09c8a3702870cac4ab413586562542073c5ed0bd64d3419488db10a20e5445781352f0a4d3446d935925e60e5446c80e702730cac4a640e781ce0cac4994135803e01a44da899f0dfa1994b7340a78f42029c01e85370f2e1e7451d8a3300a2013c38b85e70bd628d451c898506765a44981973e814f029c48d412b948a2cea053c03d0a6e0144027879d0f421c5c2f385eb0c061d04b7b80a7025604d44c7897f150e24aa09ac33b266a236c43e969102670cac4b4412b95762a8c4f1833913261924386825f02e9029e027804d05c60ba4197827d050a4cd446d887d014e27fc18d89c6814f029c4fd831b1385029eb48832912f501c649189072816243a01ec1430f2e240c0a1803d00b21c74028890f1236276c485853f072a48a42238795123900f601e853b00b100f60a1871d014e01440258145007a4024038844724521cd439f8a4f026604aa038d69915761cfc52986f1146e187441e86471ad62a7a01ec0a7028604e40a28051009a138426b803d0f2a299201ec0510096029c02684e109ae299c03881430e3a298c0e684470c9648a451b8133007a04ac4908741031a04d209cc1450096014402681cd093e04e4223801712d648a209cc14508fa127c38e984110ee219c3ca8aab072a1c3c09c84b0828b2a3cb4c81e1107e2a2a0a1c0a702860514491814b029e055435d97cb16d505562a28a95093e019c028804b00d6) (ReplayFast.packedGroup 6 0x21c50f811500aa004c3f981c103f210fc2da832d03b6089c11588a10cd207ec8ac85311c121e848ad41fbaa8a36740fd8d9a8457463c1148168844f4ce48c783d90eb208aa009c0d90062216c3e3845d015610c421688a106da089c009422b886205a411488a0829311ec1be8a1f029212520fdd6f70cbe1ac20f7ccc908a2327a0f0c3a30e4e11dcbad806680b723b45b8805b0f2207ea02dc1ef16d207846d9866d15b6098437d8c5f016608943ce8b6b0a7a016c11741e18df62da45ba88a316d608bc065c66d07b207840654221865e29620f7c2210d0a08ac3c881ee84572da41158c1304c2318c3388225046e356cb4b8c13064e32ca11bc6490b4e1d641ec96db302508ae5b482210456236c336887d0df61af4c09822fa82a2d12115c53d31222bb2110c8a316d5086e5c3853d00b1085624197eb000d06be0ae85a4834315e410a407d835e01f40d042158ae60712107c2cd142108365b58df113fa35a2104c64d08a25e84456931d04be19c41ec805b26aa1404115822f08fe1204c22420584fa1bfcb1e85d705aa4ae20ffc7270b9507f601c8d7083f71a140f741f582a254da0f7c6bd00bd07b682a805e83cf269c38b86050dfe286c3a484bd29fe4a741808e5083c30f642288f5e807f00fc04541d7868e20420e9c66b1ebd073e2bb858d0b22162411040e38af2024a059c6850165001e00380e281c3001c07040d5800e0352064c0070191047e003811e81df001c07741cd800e0f7a0e4c0070edd071600386a28127001c04941b5800e086a007c007001d06be0038d90835b001c27941a3800e5fe20d0c0071799066e003888c80df001c0374197800e11820c7c00706b9028600380a08313001c18c416b800e113a0afc007125105560038e5e829f001c72a414b800e392a0a3c0071c8d05160038e448287001c5754141800e38fa09fc0071c7904f60038e3a8273001c71c4135800e38da086c007021904ce0038e308253001c71540ff800e388a073c0071c4102be0038e1c811b001c1b44081800e3852038c0071c2101ae0038ab880d3001c7074067800e382a032c0071c0d01860038df680a3001c6f9404f800e27d2026c0071b1d012e0038bb28083001c44f402f800e00ba010c007010100763ca800704fe1bfc148875f0042007424f981d2a9e5a6c38f86350b5e382c29b83432e364d743a38cdd06ba061c02c803d809600f4c0f8040809706d481a4041a0f615ac856403da0b6607c85840218d021984c1886b30d6e0f3c232800704fe1bfc3af87152d3211646c883431c1e156200ec00701721c54b4c84591c1e1564b4c401ba77a11444394015827e053485840118a82619c614400b8c926092003c01d1216008400d8011000e010400585370af615d42a78907121e240c49183db24de3d5c057400b8096001c00d8041001600742b1801500a2013426b85950b0e437c89b9089216d008600d8007007a0084020c5930b020b9a01ec01d1215008600380210cbe0102010d81b00350076003801b003a0044481854b0036001c01e98c9004100f600889030036005498588d70f5a241c385800700ca01ac01e846f2b021e74038403d8f3e118c49193e711fd0086028804d24aa42ec91d401d8b0215ec2ba803c803703fc491801b065223da00dc06100ce006c76080108037006c033800700ca01a400e80210d3a09ba010c6390c6e00443b9800700a2013c02580210c5a19fc34c834923ea45ec90381af0ba2262a010c0110ee61e8c0108002803b019c0089827003a0c7c4c9401d845a0c7c7608051009e27fc4c989e304f21ddc46d88d9102e208400f94430039007e33d825706be0b1a00dc0670036007c11b4067802a019c03280110ee6001c03581a108d9019e00880670ea20cac776895680cf00440328007002a01a4132877300ce09fca9b855d2df60be460f4021a00e00844b4404180ca01ac333846e802b023448780070082039c2bd85750b0214dc0b1801100ce0194034806b002a1d8c01e890b12065b1c43d80af28e2228c49140af80a201344ae832f067202bc47c40ff800e019403588ed08e5039e02080110ee61574046c17711f60c7447740418022261c00887730082243c0bb80e7069a0232073c00700ca01ac292852908d90236028804b23fe47cc7f78439120501060b18011008201647d389068083014402680412d62242a020c0110e1611f4a13890280230044b7b808d12ee004404680410f360cac562408d80221e5c3ca804180ca001c0358472802301040a0808d01ce00440998aba81cf2a04c0e800708c6023438e89231206246c48788f311de23fc48587550cea16a4112865b1aa10236518800700ca01ac9ee846e80c31c6c07f4041800e019403581410ebe0104239846d0d02198429484050a6610341848223121e1c74032806b08e61b5c094875900c2295c5278a251496505c33a83db0ca24c92030c06500d611cc36b8681277e14dc030808d0e2a240c21f8051009a5e7439a933909c222044ae85710e8e26941b1800280c32a3c0308a2a811b1a042ac93be80c329ac53f861d03c101060208923000e019403585fb08e5010602c871d000e018404698c3147e494c272871500a248dc92983af009e462c53185d10ba625142d488e90eaa012c0058065008201ac2398a27134a1a1493684350006)) (q (ReplayFast.packedGroup 6 0x3e454691190136535406b40378f42494c3d081a1087e02e42b1812f01f6572c01b90b5239a488c06d9657271a129c91a4037877a00dc84591a7018e595c25391b2806f082c06d809b2449008e3d08015034211a4233804f038a00cc0248022806702e4019803707fa414cb2b89a680931e840d0846908ce013c0139562804707143d0925b038a008c1058207040245249d9916a80470714055851d0f42068405c80270ac61a14011821101360124b5d85cd2b5e0ef41db921c815701147e14049838a084428e85630092293492997d126e5026e3429657041e01242da87c90bfd008e28e912f20de43fc7ea83bd01a2599c9b98c5b2cae20c200ac7a10c5e02e401385630d0a056405581a108d2119c0af80af0336013c0d1886b17a207e410c81c5039a04dcbee889700da17ecb5d83fd035a048cb94820f004603142b0925b0ee61a04175830d0136005404e881d173d02ae0bf87a102b223b40c6895302aa02ac3a3807d0daa0c9418b98dd2fb903163d08953018902ae3d08159031a254c0aa8bd111da05fc01387150156610c694851f0ac102ae36e817f0e2a1c6cb7d846703360c9204dc30d002a05240558f7301363dfa055c30d029205c441580aa82e341b404d90fc81570c3405582430556026c87340ab8762098c05581fb0f8a026c44485c10bf905267bd90e521f23f44876882b048609441314015a05e00540b883bd029105c67d290a322ba46c41cf90d2802b0ec400a9662812f025c0ca400182e205dc0dc800083cb13d43d0862f01721d1435c846903ca36920d6c15903465ca40d6402b805606820f2c73103361cf42db41ada9f2147a0d0c5a501c6168a023c267008d038e2bb8573034215e429785310a4a0794071822b303a051c5c68b530d0251bc59f8b9f0b4e194c57d8b63045a19f40d68b80845f58f4a3a8192845715e42b981e50a4a009c2b041af8f421a049df8b7d0e9e087411581a1035e0c0a115d46f064901062838040844f63542d28058842b099c25b8002841f5514bd886b883f71dfc83641eb89120de2044c761011101f637f807c822f1d8410a40f5822e03d20edc727080d07663b181ea83831664a35409f8ca6027a026c04d116503562c880d4835b1d646a841698eb22ab20a6c1510b59038629e989e80c306b438c82dd09be16dc24280e100c104b6b1e812d288105260a69662825b07fc96f4029a54a4a8c4a18029041e5bd208ac3cd0b2a3cc2084c20b01b62a72083c3cd29dd036616f834681530be42644089890655842d984da80ab0f54337864d1092214443e887f07fe10f411d8126806309fc08f40198026006405c8019002623040188cab1b3a0cb4603403182d200c4a0b83db02d211ec2d387591bf6041c43c8c3b0caa235463c403188f6231c99c80311bf6041c6ce40318062301c46393392f3a30ba018c8c72672233c2d3803107b65e741888c7080630c9c65540198062004c02a80190112015400c80a90caa00c40b480130b4e3b146268d470ce20894690807b8eb204b202ac0130a5e015405482672dda070c2da914903b255dc0ed8029232601ec0918299209102a60188be700263b1461d876531c603da044c5330cce24bc6a7405598822f4c1128cd30c9205a42d38cab136221e4bce8054806363a418d8bd30062015666496f7016500c618d8bd3045205a4c7486490b4e1d6465583db2f3a19bc97740198f4603da009cb15002601540098d2b08f62c541ec865306fa00c457181c30bba61cc00c88930a6e138442583fb31ee10fc1154031806230bc1348c068063194c0e1809f0642351a009c0a9162a13ec018865300262c540848329187602240b180d9013e30bc29896f71d1503661be865307b20a7450f886310920fec47688a31d2902264ba897106fa194c1ec86f70b6a463c4fe8f1b10f221dc0e083bd1092218420083fb029203643da937f01560224476868731f104261938b148027004c054cb15010f0c9c5fc401380262c5437b85a70eb20f640b4847b14e20df4501895912de02a435080d91116224c22883b9267221948c78a1f0292021c08a810903f61284251836d0f7a09d413b98451526228c56141fb82d22c54009847b12b21a8437b83d9015211441dc896f112621940a4844309d61534434410986fa192419695f302121f142518d6e82d32c5427d803180b60ca46dd4013962a004c0188dbb12ce304a018c01309f6016a009c013006235c202acbf906423452018cb1511da35ccc1f81c317f1004e23d8b150dee169c3ac83d906fa194c501895912de1a84054888b11260ee42b2933910ca463c50f8149010e04540188a93002621bc3f984eb094637d40b44031962a25bc4498865143e0454501888b2672463c043837d08f61bdc0a489590d420f640548565087e0ee4270853701b200c432985a70eb201540fd832d04562b0c00987c30fe6089a115d6f727d507ee4b7889310ca280c4459339231e11ec37b81490d420f6405483b901b200c4af987c512ea1ee202acb1512de224c4328a1f022a280c4459339231e021c1be847b12b21a841ec86f7015215941dc80d90062194c2d3875900aa004c3f981fb2be61f143e5885d08ba10c4216816911420db411887a883f71d642d3847b07b20df43298a0312b22c5437b80a912de222c44986a1077215944329339231e) (ReplayFast.packedGroup 6 0x1c2cb9f866d2ab20564193831d01d633646748c7d19ca14f413f816719cd03060ac80eb0c9e19b418e80cd01825e84455926902b503060ac80eb063a033419d82610c9e03040ba870d19d503060ac80eb063a033405987730d0a1e8c2b1804902b203ac13383f30676098433680c111b6056eaac8cea818317d4112866d0eae205c201956901a6023c06087d10faa20ec42e977107da0f5c1f7839923660e848d340eb844a0cec2d3864f0cda1d5c07597a1115a22ac938926910265cfc21b956881d7089419d85a70c9e19b43ab80eb11b65cfc214843324e220549ab40eb844a205cc4b842b2ad1033605986850e361dcc3d1833b0cda347c3b1828501d603346be870b25fa236c0ad83270e8613dc654820505d103ae15c868501661dcc3d1833b09de056c46d973f01d60c9c10b415b90fa0c9c5cd978d195103360ee92bd0262517c19380cc82b3047c1958b9e823f0c740ac811f2d2e056c687411f87da056408f88a30eba0984336815b1a823494c098c1b115a34c498e859903fe34e423b980a82b7047c0ac82f711461a1402982670436519c17c8bff0bc203240bf961f183d05661938b0c823f19b459296dd0672236c46b887d263a5f3408f86fb02b1047e08f88a30cda11446a08b6b00a6375c6c9918f1b8a058c099411f8df6228c3b994150072343c6b28b4503821c6413f811f1abd0566b6e88db10fa0c9c45182610cda3304c0994151935052618d8ec51a99029e3359687014d050e3c880b280f716a433a807a825f198c09796571bb904de3398709262a016a097c6030bce58c497c4123afb62b9a090c26702033ad400140f9987e000a07ac2670dd6000a079c05300b503ae5c6863d175903a607a800281c71c9c27340b78d162f62051c2ef06c202da04dc0b706ae441a04ac0e918c10176480809a80af040415140518386027a019c4511e4d00a600780290d720e1c007802900661adc330827f0c120c5cab881a102ee14d41134033801e00a430492cd006651846ae4033801e1824966827f062e1a0435c861330ee1d8c3a289ed055e017407c402981c600a413f80db2ae2003c3b18033062e5204319863b0c8608d4132821f0b7603ac0d882af0e8a18840d08123033100ce0718029001e09fc0908187030a08bc02880950c162ffc1a792cd051606c4157874500ae00ca04ac051001e087c75e806080a3038c0c2802902ee061c08086ff0ec6007434093bf1022051c38a9281012a0c3c2468377005a07dca5c8fad244a496c78c9164805309fc37f87630e32059c17a805100ce1214014801d2a9e028c1a181f70e8d00a638c806b0dfe09fc3b180f30972269c1a7802905f2076a020c27f266e1bfc3b18313062e52040a0864300821e1417a41238082042a08ac187286d041e13f80db293d038e08a868104fe041c9df801d255a154cab8819d01c644aa083c27f255a003c0838316822b09fc956800f1b164b3431d81078b7606c2079d461069d035e07198a8815f512c956407f82fe27e410c92b880ef0d8c8a64061869e4b32007c00f00470c0409089ec801f003c01182ff0c2654c4030941f00460bfc00786ff0c2661b413f80db0e9e1e5406389ed0ab2340460f818d012d0186011800f0c26031c03f807708d9008e007827f0dfe1d8c011871900a2019c0b382f5090a065c3b1817300c20fac31640618e32035c3a3402380c25a64057819711da003c13f80f305f254dc01196fa81e70184b4c80af001e09fc4f682af01e603c4037800f2c7a03e43059785030e515a07ccbff03aa0d3c14540f384fe27b40309699015e003c0aa97852a6e00dcb7d40d787d617c2030c0af04fe1bfc3b1855900d20bd438a855e801f09fc37f876300c24ae49568161001e086405794670e621d143a182f52fba4b3418b8d5d069e4efcbab83430ab10186030871b0e2a0d3c06b406182b61bfc03086af02d501863b1827f019e1bfc1cd82f501ae056c1e680f3287e05cc0bf818702ee03e415484b9090a5a64030834f08ca050c5ff40f9879a5bbc27c862d0be207943a440f384fe056c1e686ff046a0c3c02880f3022a041c23189830331035e0ad83cd04fe1bfc966828b046a072406b84f908d2164c2df81552fb9035e398872d0e520abc06b97dc81e7056c09984f881b708743be40d781e6206a068c4e1018f1e84000874e818b10842c78424815718fc1c8409baf162d0204bd1cb06be478a03ec177028101260e787a2806f061c0374033830e05cc0e4806e8047008c037402b8a1e14d2011c1770a6900560598bc28027004c6b640018f4200040ae81a902aa008c019871b002a0bfc057802a80671e84000815d03520554011807d002a0bec057936d0d71008e000815d035205543d087152d3201f42c181af0d7100563d0800102ba06a40aa8bd1002a02e40138a2327ae592454b94930d7253e444b806d0b1e160c1d297b10a320a349109233216641749288d87049900063d081a108d2119c02781c50172005401186950d3e18bc04b87a1034211a4233804f0172008c39d86950d3e1cbc0e6819b0c5e009c25f8455006605f408780010c4100ce0bb856112aa11d49ba809480471e840d0846908ce013c0cd89610f4206842348467009e073429b81c5002a009c01196b32ac61e8401980b90ac6147482f8037225e43fc89a90750416))) (q (q (ReplayFast.packedGroup 6 0x21e443e85a70a72005c228810500aa17aca86861681471bec3c8938b1689025e27185390df61e449c5809701224f8405186d900bd028e29c84e30df61e449c5809701224f840a18b50812f1c543c886f909c60a4423e85390eb2127c005875d0cc6171403981b3064e0dec05593d3311209c45f9974310bd0056476801480b700646674015819a004402d8119012e028c01c84e30a72005464e93e100374a84665401580360052051c8a30f221e6c09581ef19a5025e04b8791019a004401c805b0df6046404b8ea7014607b400dc4e30a72006a051d2a109c614e45a893e11739025e06680110072046402d8539093e002c45180e5253a53fc47680a306b203ac79883c907a24f1c04b87430aae0a246cd8d7130ea380204bc00b11460a040c68557012d03ae08c849f1146039402d88ed019a004401c84e30a7203ac0958e95063a047a075c8a3253a23b41ac80a30016156c60f87430e8a4a84a45828902c63702072c0cd0022046427180eb11da039413396ed21f9039624f88a30016004406680390a720464271855701c904ae01c84e308fa14e424f856d110a220c43e931d26aa22745fc81fd0c465f3208fcf0f1a290396476836301c903ae24f80cd002200e429c811909c603ac00588a3031a060ca3394570696156caf591fc81d7002c451855b24a1016e29988e72d2e004402d8e99199d016e0669697002200e474c80188073002c01c969700b63a6465f405b80163b149ee8791063634fa01cc05b0072002c3cd87911bd2309c6b18de508a22da49e693f910c6188c43e97cc80b723b400580f48073202424f800b00b6138c00592a10f22358c4768de908a2309c32d88a318d65e8445a87af1a0215b2008c0cd01d61c0408f94150022002c5b4849f0072306c4768b8a824723b40398ba28023127c476880900e600e400884712779047e066849f2d2e00e400588ed023e2da4c4989f2823f23b424f969700721c2c2a084791836048c9aa887b11ba047a091c8ed00162e2a075c0cd01d6127c76280390016048c60d805a8247127c762803911da1c2c005811f11b2235c430931d277a04ac6f1411fafb62be2075c0eb019a1c2c08f8123093e002c46c88d710c24c7409c969711da00e408893bd025504e646b931d0df6150424f800b0272322a08fc6fb01d603343858541093e0cd43bc88d7263a047c09cc47d26aa056a08fc70b0a820cd43bc88d910c21bec24f800b023e197c3cd938b28ca00e40958cba823f047c3858541066a1de446c8861093e002c6f18cbd2d2e00e4095d3cd16d1047e24f800b16d2306c01c831d2d2e2f2a075c0cd01d60466005805a82232b6c08f8d4881f303ec769811881d7127c0758847007103ae23c84e30e16150460d80eb0df20f640b48293093103ae00588ed18461b7c6f140d39146093a066c8a300b1028e45180cc8137028c04d40cda53a541a039c717025d017664c8d1d063a00ce577803317d2111c5fa40538a1a053a005c00b0a561e22005c52b1146016437d88ed124e149c318800b0a32120c0298b6516aa2dd453b8b8280a7228c3c3846b1dde491a005c52b1146249c31586fb0a4e23b43c388e700a6017429b855f0e323054c01877b11b621f40398ad1159e2b7c56d88f100162b72039d7cd063a2cf202ec05d065e1bec3c887150a5601ca060c7910e2a3dc202ec05300b9023e13380f8807f1bfc01f403784c21d94327866d00a600dc01a8701282a023c06088db10fa604c0938cde81835cfc51e854319cd023ea0a805311461dcc047860f2e7d023e14282610cda236c46b887d263a604c0478b490a7a078201bc6fb114619b40299415006e236c43e8c512f9900deb9f853d15e100d60ac80eb044a169c33680c111461bec06697cd006a00dc0698111063a193c3368ce9093a0c9cb6e8ca311b609fc45381671b01044606988a302b21bec07594151aa5034e0ac80cd006a00dc37d9415064e1a143b987190cda5f340af8dd501670d3c09e403791461bec01b808f0676034c05988de81a719b4aac8d3d25fd02ce5cd85eb0ee603ac19d87b1064e0cf40ee831d2e0a3464651863b00c100de059877311461bec1f9833b0b4e0984327866d039633d446d88d911be49d4424806310c220b40ae8327063a06f459d808f198609fc78682af05de1d0c1b3819f282a014c01b80391bb204445b5408f84c219b4c09815a806b05640668b9b0bee19b4be680eb044a0fcc19d8757057200d409588db0272018c40b8403067a55a4069808f02ba06fc40681e882bb1bec225815ba82a00e2095c33b25fe0c74095413991461bec07583f306760c7459d82850272130c18b805b02c636347d38d84806b1dcc4518159019a2e6c2f5866d2f9a1bec075833b02ba058446d88d702be205c98e85e1050a056c09c84c3064e0cf423b831703ba058c01a84ff09962ffc65041618d0a1dcc45186fb06765cfc0ad831d1146347468c852701c10576066815902ba057e33697cd114603ac193831d1a0e5a5c644415d8e3603345cd85eb0df61d7419d864f0bc20a140ae88db102e059419e862b0c7607744938317006a143c22a947e82bb0cec0af973e819b228c37d815901d60cec4559269063a0c9cb9f80cd0df6228c0ae815f91463bba0aec77302b63464644859901c1056e261860e819b0cec455926925fe) (ReplayFast.packedGroup 6 0x6e005841880330d3c901833b2dd5005e00580b6802b00547c782411f09005612382452281004e0058bac8023002c3d180468017211c00b80130016006461188a3185600540088c030a762fd43c886fb0e3e303c516812480330054009814715b62b3c0098ad3002a004438f8013001626cc56b40178d0a228c4238013002a0044019846b0f221bec00c871f0036198c56d80171689006e04b80148033211c00a88a3049e004c0058ad70d0a005400988a30eb200640ef846b006614dc7a08acf15a20154b8040198f22005200bd2810026054c90d40118022004c56a401580262b4c009800b15ae005400988a300b2005c567811b14a1005eb4b8ec51599005657180138232211c47680150026002c00b831d1a75005e1308013002a005c00c864f001603d4093879111560c7469f926915ce0384c48401980160c7468b40178016228c18e8d36802b004c476801500161e4407a401580260054008800b002e2d1c38c83270166325a00bc0110026005400588a3002e36f438c8327016632e200bc01100260054476801700162e2c005866d04c2604c45592692dba047401b401791da002c6e18de90016228c6ef8d6308a2196c67d86fb18d65e8445688ab108a204c6df8de701963794b498d88802b004c008800b002a2e3c47688a300161c6c3b280191b7a376c6338035002e0c9c65c401991da002c15c8b8b0016625401b40158df6006a009c01300321bec00a801b868a030200ac0190026006c4518015002200f46e580310a0900f6476871b0df60a140088bab07b211445c18afd0a06019a01cc2f928ce03240c3817f2e25006e4518059003223b4009801508f6294429e980b065e21ec46e934d0072006c5229343174500e6b42811528cd006e00a88ed00e6006c02881591739006e05581591995006600a8039010e006c01e80190072004c00a847b0e36016c6a688ed025e353c047822515cd016e009801b007a00e400a88ed045201ec039831b00b501ee00c865b08f6023c5d1807b1b35023e32d83d90eb209840538cd1127637fc27e809110f100f618e8013002a00e4043801b013e00f4047409f810e2814500893b15ce0824047cc331a9d00f6130803c810f24045284039802a006c451831d00720c9c64640399146351c6198d431892228c40385491a31006e00980110eba1e4400d88ed064e023c0ff82f928ca22643318bfe803723b43c8826701d1004e00a80390036196c043809f002630cc1ec87590162340c0518e04816309845d3803d88a2196c1ec87590cd6029c347822304520894456931d231e058ca1f8ae68027027c00d86ff007200541ec847b00221e4438a80b128ca18ac33193bf0a6e13f4516887910fa004c6e68dcf0cd60372009c7911146519431593bf0e2a1e2c058846b007a0c74009403d8a6e1e4438181b705220044a4582a90c6a061c01e409f80361bfc005875d0e2e02d413f8459013e1e443418789281e522c0c3837502e605bc81e8fbd06b617a204fc01b016a09fc00a865b0072021c37f80cd019604fc0b1918f10ee21845d0809f143e06f40898f0c819b00445c140b5802a196c01c801b010e004405a80cd063a34d2066c0150072006c05a89410cb6021c37f800b0196647c1348d9b109a0c747fa40cb8cc6200205ac791068e4d7a043c011010e032c23d980b10f6237443c88490a7a294405a8c33185102d64a087170169032e23d980b10f6237429e884d26622c9205ac3d9016a0ce467b40b5865e1dcc451813d04a60fec19a837d0221021e23d980b10f6237429e86ff0cc6032ca32934d0f3636b45d1401b8072005423d801b0a7a602c43d88dd010e01443128b25269a032c09140878072006c29e801514a2002c0558087019604dc09140ab88f6602c43b886110f24d64424853d0ee61bd4426837d013e5d2411e8b7b138225044dd408786722c9200dc0870072005419380ab0f2223b46538269003502ae4768cd28147102463b4087810e050c193805a810f021c33180978f22615a043c0150cb60f643ac8327190a01cc6688409188100e600a80110072034c0438719012e0c9c451865b07b21d646418cc1025e330c2048c3c812f228c3b285b5003223b41938cc5006a30f2043c8a3158100e645180150022034c01c8087012e1c641a7806a812f11ec67988bd1af5021e451847b063a336c45e8d188073228c6e58031063a351a018c8a30e3223b46fc813302c6463c43c8849002e37c4106868706fa08f200bc6630219005600a831d165900564768011168e0c9c066801516aa1c6437d847b0062005c1428c7b117a325200bc06700ca058c11040158f220852008c8ed0021004e32d8b3b016a2b9a008c0cd002200e400993bd10f221f400b86d107da0054451832718723a54bd08bbe802703340088015002e021c1488039002603340088015002e021c148803900320522043c701282a021c01c93bd10ee21e41ec83ed0cc60a4423e85390eb2127c005875d0122025c27186f927a6048ca1c837b1a061c6c0d9409780720f649de88791b72024614884511ebe19a433585e5064e30d200bc015052203340088039012e1bec3c8938b002e0c9c5a28073181e4ef41ec8c0d08a2074c43c4017819a004401c8015012e03cc00b832706362f9200bc0cd002200e424f8015012e028c9de87590122)) (q (ReplayFast.packedGroup 6 0x2b42000c01712720ca419580190ee61c54025879701ae4cfc0008069013a2f1a000c001018e254c0aa81a7010d008617c8bc50071006649c80170112022c00c81cf004201bc17c826700fd023e17f80db00fd01be133834f1a45006649c80170112022c19580210126021c89b82f905fe0d8c00c8003020e4bc4037408b8f420084014407f9f460d84b8e402184fe06a40d3808b28ae01840b9816f13f201fc3198233005e00840ea860d070a0dfa045c7630c3e0be4a3389e102fe062ca1f80c9026618cc3218fb9018901a62be857f0051005e04480691272052c0bb81410a6e0204073832b0082070400b8c2f1826307437884e3273e301a034c939029605dc0a085070a6e0204073832b0ee60224a1b845903820cbc38394710ef2219446b87ad282e2b6c03488b717e22d1c378952b311223ac4544069829605dc0a08537286e0cbc28384590e0e1de446b87ad00d2236ca1f822327ce2ed433d89b917f502261948658810f1e0489b406fa02202fc7d6406bad32079c04540698d7e1862032c31d0085017e325832b15ae253c569405db17600ca003c2670202520c0328eb52e8a001c1a2826700961c543af805900ba01a4b1d816f04ce017cb6f94a92b460672034d2df015258f2032c69300a1017e14298f302a206040bf81f503560534b0f955300f21bf439980c320ae0e4406f405d8306026c39b85b280a71af404a4007ae8a0d1414287150a42099c00381010e6e0192003c5210096014c003855880a720d4a36404b8f2e0482024cc2706560122018c5eb01a100b602a853b00cd005ebb5804a802b01d402f400d8dd24b34a1b828b00d618cc22a81871f7202ba003c72b000a0034003850708b201f2006c00d028201f2006c17700f9001e0168007000a1cac3a180150f2a0034b52811700dd00363a187370e56001c01680150f2a005c0a5800c802f1d841cd82a3090601ba006c005002a1e5417c83490e861cdc3958005000e00b400a87950e820be4af583010ec202b4037851301120a84b788a49001900563a1802d000a01cc3b0830105f21cdc3958007098e202c17f814b00621e0c00a92f10662005a018c05906aa53f475a86f2805b1d0c002800705f2071401640158ec25e5c0184007802a001c3958005029e145c0a2807c802b1cac0028007029e1444029863906020be43a0935d1962052c5818073068e6142003c015000e00b60a5807c804b109c0948c58802f3ad48cf40078e5600140168761004a001c287948100f9005600282f9002a06340c1805d068e005a02ec1d900d2050200bc005286e01f200ac00505f21cac02e845906621d843a18005010e0174081851f0e560a8422c80ff060206ac03c8cb1126e4d7404c82f90e6e131c00a81571c3601b41c8800d801a005a00ac7610e56001415082ff05f21d0c3a080730f06005496e81c680bb001404380ff060206ac03c8cb1126e4d7404c82f905fe1d0424584890a2600bc05282ad07ca18cc5fb8389068e0dfca25833100b9021e2c280fe8017002c9b3402b801600aa004c00b0011020e005810a80fb002c4b2407b80165b9203bc00b0ea101d60058bbc80e7002c3d1407180162e02033c00b16c5016e0058afa80af002c594405580162e32028c00b16e5013e0058b3e809b002c5d2404b801635ca024c00b1bd5011e0058b12808b002c5a9404380162b8201ec00b173d00368fd91ed09224132002c00b064a001400694810e9900360a5800504321d8428794010bdd00160a5800b000a00345118075007a1cdc3a080d500924a9c0bb814129021e0c284855502f20c5401786330426171cb9583a503d60204b5f8046807b002c1f4943502f64a540268783009100360058737050a04d41e58043266e01242458489059a012c01780a103750016005800d0d4a1a6c00287a10f2a1cdc3a1803d064a010e14283cb2aa60c4c24480a0807b53243b082c905a2038c037850d0a1e141c1848071069900360058005007a1d045fb96cf0649001601e87a10e6e1d0c3a08aff12c2013c0bb8b0317ee0c1451180750ec201340a09481062a16cc9538d5d17ee1a1427d84b511c202ec0c894c32d7e1d34041851d119237b40068043008a0154028906f000a32d202ad01f20fa41c414e8b3880a3147405e908120fe41a402a901a808b3ed4831877520c9010e28e80450086014485e80bd218101460228057017a431c028902480af0d8c8644051808a124405e81092189010e02294b101fa05b43f887f30f721a9c105903b2286451c24880f8801b52c46f688c90a3a010c0288057008a003202bd0272186435c868949d21b5003607e816d0fe21fbc3ed93950f721fdc02b9037001a43aa02bc1a500ee080c8e391bf09c613b2028c05720f1010e28e80510086015e83390ab20464284857805581f65292021c04320063f2c5ee900a808753641b190ca800b011402180051f5e3efca528fba80a33f5c86194d920f1013e57f817715fe01d43d092a7008f05040348761008d00f6005803d0ec21e843ca8cb1064a0d3c04081770312177c023c103032500f60058737007a130c192403d801600f402780f101da0bf43d087950e6e1d0c037804707960c92023c48b0a1e611a01ec7370e561e843ca8743078202242af800b00fa0c9201bc2872ea900ce0058ba8806306640ce810f00ad) (q (ReplayFast.packedGroup 5 0x1a14008401f8172017200ec02700b9005e036805c802b269c02e4013912e0172006c33b00b5001e0018012800b00040214003800600143cb8014800b0164006800300ea001443e803300b619c4c0980450cca205c03180430c9e08942dc81270bd653b40de824b00fa001c2d5807b04b100360018075000a21f4019805b0ce200f4324868f002e1e5c0068058800b001402c8797002f000c00a4005800600cc002800d888e003a002c005002e007402a800d001300240234017800a20a400b802c803b14ec0074017809e005c00e80710a7e003a00ec599003d005e027853700b6015c1858163036a1c54007853f00e2045c57f4005802e013c442887900a215b42718071000a006600c8054800b1c542b18003006615542418459008e077c003941d000a015c178846b23bd005e00b805510f2014400cd79d001d005e442856d09c20c1402d875f00a2138c03885550906202cba8812d06660c6cabc80472cae1bfc06c82968007007400b8019009e000c00f401d83ae00660118021008e007402286ff00a21c5400c8055028e1e54516803c804714dcb4c4021864e010a00cc019002e01644e781470f2a3a8c038803d001e016c02b805130ea011400e803b008e208c0264019809e006400fc31b008d00663ca806b002f2a0402a81472d3202e4028803d0a6e01144ac803127c1003e0008066801b05dc020814a80071e54751803e80030ca41958001003200340398003179e02145d740039272000400c800d00e6000c01187630e360be4a33945f28c23af406783d1006e13e409981730391000e1958019159600040068073002e03dc07a82670e1a000cbe9986100a5003600080171272022400f800d0cc2003c01187630c3e0be4a3389e100425204099808d01063ee420e40218ec6187c0b98187030a063c01281f32f090036195893900320224010801f0002005c565800f04fe01841198235039262d40f8834f046a08cc0e4827f0dfe1d8ca1b813b02de156c0178d2f240a0bfc2f7872b0e8200341b8913c8043046c571401f8112006400089390656008400f8acb066e0ce45df4021804609fc3b1871b0c3e519c064802b02fe00a4047802104ca1a9435580792f0a13e4067810d17fd007e49c808904fe00640008017065601841118233046a2b2cc5a81c9112e07c401c82e111b6236440b882100922fbc5d88bf3168e078c00f98b08093235c3d688d91042236c40b801706564c046108bb9276e078c00fc6c3003d00e60248c2f186a2fe45df82bf183a19dc76d401992721c5400c86812d321e5440880890dfe00a40ab80ef0c6650fa00cc00100b2005c1958adf00be) (ReplayFast.packedGroup 4 0x4032804f000a000c004817701020322001c0070016003400e807700060014021805b067619ecc4888db102e21d40ee800f009e0d341908415008d003e0078163001604cc004400f800e002c006801d00b60cec02c80551f4e0142006c007001a003c021864f000e002c001800500b60044112803509de50640268d4505f20022007c05507b6003a005c00700aa01c4c34800e800b001c02b870d00060ce4009803d0b4e005c02886f5003201c400a8045000a015400597d8800b006c07380048037015c0028013007a169c00b80510dea00640388015008a11e40108025008d005623c800706721c343ab801b11b2219c45d801f00b2138c2a092ed09660e4c1618015009a3294007401980a2001402b80230dfe09fc00d88d7263a009c02c81670031009e00b801f002e007402280050046014402b8025800e0ce4001805914a251ac02a402380a2004c01e800500ae001c19c8047004211dc23d805525a20164a0f8045001e194cb4992eb2f790086003870d0eae31fc46b801a8027004c00bc0030086001c33680570e1a0ce497f88db10fa5f34130864f102e1d5c1a7805b2a02003c9ab8eeb03a1004e0218017000e015c386805b2766004c098401b800e0ce438697c900b50016027831d0009004e009801a8023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32561 : (runProg 6 (evenMask 217) (s32561,get4 s32561 0) p32561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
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
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h46 h64 h78 h79 h86 h87 h96 h103 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u94 := (R u30 Z1500 30)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32561 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,(R Z7023 u46 46),(R u1 Z4 1)⟩,⟨(R u4 Z980 4),Z4417,(R Z7792 u46 46),(R u4 Z980 4)⟩,⟨(R Z1949 u46 46),(R (R Z5143 u86 86) u103 103),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2693,Z5859,Z2693,Z2693⟩⟩,⟨⟨(R u68 Z174 68),Z3758,Z7210,(R u68 Z174 68)⟩,⟨(R u121 Z1270 121),Z4653,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2102 57),Z5319,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2834 117),Z6214,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4078 u15 15) u79 79) u103 103),Z7431,(R u65 Z418 65)⟩,⟨(R u124 Z1436 124),(R (R Z4940 u15 15) u79 79),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2319 u46 46),Z5502,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u121 Z2977 121),Z6498,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4198 u87 87),Z7615,(R u78 Z680 78)⟩,⟨Z1735,(R (R Z5027 u15 15) u79 79),Z1735,Z1735⟩,⟨Z2488,(R Z5725 u103 103),Z2488,Z2488⟩,⟨Z3246,(R Z6789 u46 46),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3575,Z7048,(R u65 Z27 65)⟩,⟨(R u68 Z1016 68),Z4508,(R Z7812 u46 46),(R u68 Z1016 68)⟩,⟨Z1973,(R Z5167 u86 86),Z1973,Z1973⟩,⟨(R u53 Z2727 53),Z6002,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3801,Z7270,(R u65 Z218 65)⟩,⟨Z1316,Z4686,Z1316,Z1316⟩,⟨Z2194,(R Z5365 u103 103),Z2194,Z2194⟩,⟨Z2898,Z6294,Z2898,Z2898⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4114 u15 15) u79 79),(R Z7470 u46 46),(R u78 Z478 78)⟩,⟨(R u30 Z1505 30),(R (R Z4958 u15 15) u79 79),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2347,(R Z5541 u103 103),Z2347,Z2347⟩,⟨(R u121 Z3038 121),(R Z6614 u46 46),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u32 Z777 32),(R Z4272 u103 103),(R Z7659 u64 64),(R u32 Z777 32)⟩,⟨(R Z1814 u103 103),(R (R Z5046 u15 15) u79 79),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2504,(R Z5755 u106 106),Z2504,Z2504⟩,⟨(R u124 Z3307 124),(R Z6855 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨Z88,Z3651,(R Z7103 u46 46),Z88⟩,⟨(R u30 Z1087 30),(R Z4560 u106 106),Z7834,(R u30 Z1087 30)⟩,⟨Z2032,(R Z5207 u87 87),Z2032,Z2032⟩,⟨(R u117 Z2749 117),Z6074,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3861,Z7299,(R Z303 u15 15)⟩,⟨Z1349,Z4730,Z1349,Z1349⟩,⟨Z2222,Z5397,Z2222,Z2222⟩,⟨(R u57 Z2917 57),Z6358,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4145 u86 86) u103 103),Z7503,(R u4 Z554 4)⟩,⟨Z1568,(R (R Z4978 u15 15) u79 79),Z1568,Z1568⟩,⟨Z2407,Z5566,Z2407,Z2407⟩,⟨(R u124 Z3096 124),(R Z6669 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z879,Z4299,(R Z7677 u64 64),Z879⟩,⟨(R u68 Z1851 68),(R Z5074 u86 86),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2599,Z5794,Z2599,Z2599⟩,⟨Z3372,Z6912,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3710,(R Z7172 u64 64),(R u4 Z158 4)⟩,⟨(R u32 Z1197 32),Z4600,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2068,(R (R Z5273 u87 87) u106 106),Z2068,Z2068⟩,⟨(R u117 Z2782 117),Z6142,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z3902 u86 86),(R Z7397 u64 64),(R u68 Z361 68)⟩,⟨Z1387,(R (R (R Z4919 u15 15) u79 79) u86 86),Z1387,Z1387⟩,⟨Z2242,(R Z5444 u106 106),Z2242,Z2242⟩,⟨(R u121 Z2940 121),(R Z6434 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4169 u86 86),(R Z7556 u64 64),(R u68 Z592 68)⟩,⟨(R u32 (R u30 Z1618 30) 32),(R (R (R Z5008 u15 15) u79 79) u103 103),(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨(R (R Z2453 u79 79) u103 103),Z5683,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6716,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z928,Z4362,(R Z7722 u64 64),Z928⟩,⟨(R u117 Z1903 117),(R Z5107 u86 86),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2659,Z5823,Z2659,Z2659⟩,⟨Z3420,Z6968,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3498,Z7028,(R u1 Z12 1)⟩,⟨(R u4 Z987 4),(R Z4473 u106 106),Z7797,(R u4 Z987 4)⟩,⟨Z1957,(R (R Z5148 u86 86) u106 106),Z1957,Z1957⟩,⟨Z2699,Z5871,Z2699,Z2699⟩⟩,⟨⟨(R u1 Z181 1),Z3763,Z7224,(R u1 Z181 1)⟩,⟨(R u121 Z1277 121),Z4659,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),(R Z5329 u103 103),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2878,Z6226,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4086 u15 15) u79 79),Z7438,(R u65 Z427 65)⟩,⟨(R u30 Z1453 30),(R (R Z4944 u15 15) u79 79),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2323,(R Z5522 u106 106),Z2323,Z2323⟩,⟨(R u57 Z3010 57),Z6526,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4220 u87 87),(R Z7623 u46 46),(R u78 Z687 78)⟩,⟨(R Z1760 u106 106),(R (R Z5031 u15 15) u79 79),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2492,(R Z5731 u103 103),Z2492,Z2492⟩,⟨Z3258,Z6803,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3594,Z7068,(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),(R Z4524 u103 103),Z7820,(R u53 Z1032 53)⟩,⟨Z1979,(R Z5173 u86 86),Z1979,Z1979⟩,⟨(R u53 Z2736 53),Z6018,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z244,Z3823,Z7280,Z244⟩,⟨Z1329,Z4693,Z1329,Z1329⟩,⟨Z2202,(R Z5371 u103 103),Z2202,Z2202⟩,⟨Z2902,Z6314,Z2902,Z2902⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4122 u86 86) u87 87),Z7476,(R Z515 u15 15)⟩,⟨(R u32 (R u30 Z1513 30) 32),(R (R Z4964 u15 15) u79 79),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R u78 Z2383 78),(R Z5549 u106 106),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u124 Z3084 124),(R Z6628 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u78 Z799 78),Z4280,Z7664,(R u78 Z799 78)⟩,⟨Z1818,(R (R Z5052 u15 15) u79 79),Z1818,Z1818⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5766 u106 106),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3321,(R Z6873 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3675,(R Z7114 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u30 Z1096 30),(R Z4567 u106 106),(R (R Z7839 u46 46) u64 64),(R u30 Z1096 30)⟩,⟨Z2039,(R Z5228 u87 87),Z2039,Z2039⟩,⟨(R u53 Z2754 53),Z6090,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z3874,Z7335,(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1368,(R (R (R Z4905 u15 15) u79 79) u86 86),Z1368,Z1368⟩,⟨Z2228,Z5402,Z2228,Z2228⟩,⟨(R u57 Z2926 57),Z6378,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4149 u86 86) u106 106),(R Z7508 u46 46),(R u4 Z561 4)⟩,⟨(R (R Z1601 u87 87) u96 96),(R (R Z4994 u15 15) u79 79),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2415,Z5573,Z2415,Z2415⟩,⟨(R u124 Z3100 124),Z6678,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z888,Z4310,(R Z7681 u64 64),Z888⟩,⟨(R u68 Z1859 68),(R Z5079 u86 86),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2610,Z5800,Z2610,Z2610⟩,⟨Z3378,Z6917,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3725,Z7188,(R u68 Z162 68)⟩,⟨(R (R Z1231 u86 86) u87 87),Z4620,(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,⟨Z2076,(R Z5288 u87 87),Z2076,Z2076⟩,⟨Z2806,Z6158,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z371 68),Z3938,(R Z7407 u46 46),(R u68 Z371 68)⟩,⟨Z1391,(R (R (R Z4925 u15 15) u79 79) u87 87),Z1391,Z1391⟩,⟨(R Z2266 u60 60),(R Z5457 u103 103),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u121 Z2944 121),Z6450,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4176 u86 86),Z7567,(R (R Z620 u14 14) u15 15)⟩,⟨Z1659,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1659,Z1659⟩,⟨Z2463,Z5692,Z2463,Z2463⟩,⟨Z3205,Z6733,Z3205,Z3205⟩⟩,⟨⟨Z941,Z4373,(R Z7731 u64 64),Z941⟩,⟨(R u117 Z1917 117),(R (R Z5127 u86 86) u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2665,Z5834,Z2665,Z2665⟩,⟨Z3427,Z6979,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3531,(R (R Z7033 u46 46) u64 64),(R u1 Z16 1)⟩,⟨(R u68 Z1002 68),Z4489,(R Z7802 u64 64),(R u68 Z1002 68)⟩,⟨Z1963,(R (R Z5155 u86 86) u106 106),Z1963,Z1963⟩,⟨(R u124 Z2709 124),Z5966,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u1 Z193 1),Z3780,Z7242,(R u1 Z193 1)⟩,⟨Z1288,Z4669,Z1288,Z1288⟩,⟨Z2151,Z5338,Z2151,Z2151⟩,⟨(R Z2884 u64 64),Z6246,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z436,(R (R Z4094 u15 15) u79 79),(R Z7443 u64 64),Z436⟩,⟨(R Z1495 u94 94),(R (R Z4948 u15 15) u79 79),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2332,Z5528,Z2332,Z2332⟩,⟨(R u57 Z3014 57),Z6582,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4246 u87 87),Z7637,(R u78 Z696 78)⟩,⟨(R Z1764 u106 106),(R (R Z5036 u15 15) u79 79),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2496,(R Z5736 u103 103),Z2496,Z2496⟩,⟨(R u124 Z3291 124),Z6821,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3633,Z7077,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1041 53),(R Z4533 u103 103),Z7824,(R u53 Z1041 53)⟩,⟨Z1985,(R Z5181 u86 86),Z1985,Z1985⟩,⟨(R u117 Z2740 117),Z6030,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z253 u14 14),Z3829,(R Z7286 u64 64),(R Z253 u14 14)⟩,⟨(R Z1337 u94 94),Z4703,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2210,(R Z5376 u106 106),Z2210,Z2210⟩,⟨Z2906,Z6330,Z2906,Z2906⟩⟩,⟨⟨Z535,(R Z4130 u86 86),Z7481,Z535⟩,⟨(R u32 Z1554 32),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u78 Z2390 78),Z5553,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u124 Z3088 124),Z6642,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u65 Z843 65),Z4290,Z7668,(R u65 Z843 65)⟩,⟨(R u4 Z1828 4),(R (R Z5061 u86 86) u87 87),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5773 u106 106),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3339,Z6898,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3684,(R Z7144 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1135,(R Z4573 u106 106),(R Z7843 u46 46),Z1135⟩,⟨Z2044,(R Z5251 u87 87),Z2044,Z2044⟩,⟨(R u53 Z2758 53),Z6106,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3878,Z7375,(R u4 Z340 4)⟩,⟨Z1374,(R (R (R (R Z4910 u15 15) u79 79) u86 86) u103 103),Z1374,Z1374⟩,⟨Z2234,Z5411,Z2234,Z2234⟩,⟨(R u121 Z2932 121),(R Z6398 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4156 u86 86),Z7520,(R u68 Z577 68)⟩,⟨(R (R Z1605 u79 79) u87 87),(R (R Z4998 u15 15) u79 79),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2430,Z5586,Z2430,Z2430⟩,⟨(R u124 Z3104 124),(R Z6690 u46 46),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z899,Z4324,(R Z7686 u64 64),Z899⟩,⟨(R u68 Z1864 68),(R Z5086 u86 86),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2623,Z5807,Z2623,Z2623⟩,⟨Z3385,Z6939,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3732,Z7194,(R u68 Z166 68)⟩,⟨Z1235,Z4629,Z1235,Z1235⟩,⟨(R Z2080 u103 103),(R Z5297 u87 87),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u53 Z2810 53),Z6174,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4054 u15 15) u79 79) u87 87),Z7418,(R u68 Z378 68)⟩,⟨(R u32 Z1395 32),(R (R (R Z4929 u15 15) u79 79) u87 87),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u124 Z2276 124),(R Z5472 u106 106),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u57 Z2952 57),Z6470,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4185 u86 86),Z7582,(R u78 Z632 78)⟩,⟨(R u65 Z1694 65),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5704,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨(R Z3209 u94 94),Z6742,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z966 u87 87),(R Z4382 u106 106),(R Z7775 u64 64),(R Z966 u87 87)⟩,⟨Z1928,(R Z5131 u86 86),Z1928,Z1928⟩,⟨Z2672,Z5842,Z2672,Z2672⟩,⟨Z3445,(R Z7008 u64 64),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3543,Z7038,(R u65 Z22 65)⟩,⟨(R u68 Z1010 68),Z4494,Z7806,(R u68 Z1010 68)⟩,⟨Z1969,(R Z5161 u86 86),Z1969,Z1969⟩,⟨(R u53 Z2722 53),Z5982,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3789,(R Z7261 u46 46),(R u65 Z208 65)⟩,⟨(R u30 Z1300 30),Z4676,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R Z2159 u46 46),Z5356,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2893,Z6270,Z2893,Z2893⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4102 u15 15) u79 79),(R Z7464 u46 46),(R Z462 u14 14)⟩,⟨Z1499,(R (R Z4954 u15 15) u79 79),Z1499,Z1499⟩,⟨Z2342,(R Z5535 u103 103),Z2342,Z2342⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z6600 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4256,(R Z7642 u64 64),(R (R u78 Z702 78) u94 94)⟩,⟨Z1788,(R (R Z5041 u15 15) u79 79),Z1788,Z1788⟩,⟨Z2500,(R Z5745 u103 103),Z2500,Z2500⟩,⟨Z3298,Z6826,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3642,(R Z7081 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1077,(R Z4548 u103 103),Z7830,Z1077⟩,⟨Z1995,(R Z5189 u86 86),Z1995,Z1995⟩,⟨(R u117 Z2744 117),Z6050,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3835,Z7290,(R u78 Z269 78)⟩,⟨Z1341,Z4714,Z1341,Z1341⟩,⟨Z2217,Z5390,Z2217,Z2217⟩,⟨Z2910,(R Z6346 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R Z544 u79 79),(R Z4136 u86 86),(R Z7487 u64 64),(R Z544 u79 79)⟩,⟨(R u32 Z1560 32),(R (R Z4973 u15 15) u79 79),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2402,Z5560,Z2402,Z2402⟩,⟨(R u124 Z3092 124),Z6654,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u65 Z854 65),Z4294,Z7673,(R u65 Z854 65)⟩,⟨(R u4 Z1836 4),(R (R Z5065 u86 86) u87 87),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2581,(R Z5785 u106 106),Z2581,Z2581⟩,⟨Z3353,Z6904,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3691,(R Z7162 u64 64),(R u4 Z152 4)⟩,⟨Z1153,(R Z4585 u106 106),(R (R Z7850 u46 46) u64 64),Z1153⟩,⟨Z2052,(R (R Z5264 u87 87) u103 103),Z2052,Z2052⟩,⟨(R u53 Z2762 53),Z6126,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3883,(R Z7387 u64 64),(R u4 Z347 4)⟩,⟨Z1379,(R (R (R Z4914 u15 15) u79 79) u86 86),Z1379,Z1379⟩,⟨Z2238,(R Z5420 u103 103),Z2238,Z2238⟩,⟨(R u121 Z2936 121),Z6418,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4162 u86 86),(R Z7542 u46 46),(R u68 Z586 68)⟩,⟨(R u32 Z1611 32),(R (R (R Z5003 u15 15) u79 79) u103 103),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z5668 u106 106),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6706 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z915 u86 86),Z4344,Z7703,(R Z915 u86 86)⟩,⟨(R u53 Z1879 53),(R Z5101 u86 86),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2635,Z5818,Z2635,Z2635⟩,⟨Z3413,(R Z6945 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3738,Z7200,(R u68 Z170 68)⟩,⟨(R u57 Z1248 57),Z4644,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2086 57),(R Z5312 u87 87),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2820 53),Z6190,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4064 u15 15) u79 79),Z7427,(R u1 Z389 1)⟩,⟨(R u124 Z1424 124),(R (R (R Z4933 u15 15) u79 79) u87 87),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R Z2290 u106 106),Z5483,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2956 57),(R Z6489 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z644,(R Z4190 u87 87),Z7602,Z644⟩,⟨Z1706,(R (R Z5022 u15 15) u79 79),Z1706,Z1706⟩,⟨Z2484,(R Z5717 u103 103),Z2484,Z2484⟩,⟨(R Z3234 u64 64),Z6781,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z970,Z4406,(R Z7786 u64 64),Z970⟩,⟨Z1940,(R Z5137 u86 86),Z1940,Z1940⟩,⟨Z2689,Z5849,Z2689,Z2689⟩,⟨Z3471,Z7013,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3491,Z7025,(R u1 Z8 1)⟩,⟨(R u4 Z982 4),Z4418,(R (R Z7793 u46 46) u64 64),(R u4 Z982 4)⟩,⟨(R Z1950 u46 46),(R (R Z5144 u86 86) u103 103),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u124 Z2694 124),Z5862,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z175,Z3759,Z7212,Z175⟩,⟨(R u121 Z1271 121),Z4655,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2121 121),Z5320,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2843 117),(R Z6218 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4080 u15 15) u79 79) u103 103),Z7432,(R u65 Z421 65)⟩,⟨(R Z1441 u96 96),(R (R (R Z4941 u15 15) u79 79) u103 103),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2320 u46 46),Z5505,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u121 Z2979 121),Z6502,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4206 u87 87),(R Z7617 u64 64),(R u78 Z682 78)⟩,⟨Z1736,(R (R Z5028 u15 15) u79 79),Z1736,Z1736⟩,⟨Z2489,(R Z5726 u103 103),Z2489,Z2489⟩,⟨Z3247,Z6794,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3577,Z7051,(R u65 Z28 65)⟩,⟨Z1023,Z4512,(R Z7813 u46 46),Z1023⟩,⟨Z1974,(R Z5168 u86 86),Z1974,Z1974⟩,⟨(R u53 Z2728 53),Z6006,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3803,Z7273,(R u65 Z219 65)⟩,⟨Z1317,Z4688,Z1317,Z1317⟩,⟨Z2195,(R Z5366 u103 103),Z2195,Z2195⟩,⟨Z2899,Z6298,Z2899,Z2899⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4116 u15 15) u79 79),Z7472,(R Z490 u106 106)⟩,⟨(R u30 Z1507 30),(R (R Z4959 u15 15) u79 79),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2376,(R Z5544 u106 106),Z2376,Z2376⟩,⟨(R u121 Z3039 121),Z6618,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u32 Z778 32),(R Z4274 u106 106),Z7661,(R u32 Z778 32)⟩,⟨Z1815,(R (R Z5047 u15 15) u79 79),Z1815,Z1815⟩,⟨Z2505,(R Z5756 u106 106),Z2505,Z2505⟩,⟨(R Z3314 u96 96),(R Z6859 u46 46),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3671,Z7107,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1088,(R Z4564 u106 106),Z7835,Z1088⟩,⟨Z2033,(R Z5210 u87 87),Z2033,Z2033⟩,⟨(R u117 Z2751 117),Z6078,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z304,Z3866,Z7305,Z304⟩,⟨Z1355,Z4731,Z1355,Z1355⟩,⟨Z2223,Z5398,Z2223,Z2223⟩,⟨(R u57 Z2918 57),Z6370,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4146 u86 86) u103 103),Z7504,(R u4 Z555 4)⟩,⟨Z1571,(R (R (R Z4991 u15 15) u79 79) u103 103),Z1571,Z1571⟩,⟨Z2409,Z5568,Z2409,Z2409⟩,⟨(R u124 Z3097 124),(R Z6670 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z882,Z4300,(R Z7678 u46 46),Z882⟩,⟨(R u68 Z1853 68),(R Z5076 u86 86),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2602,Z5795,Z2602,Z2602⟩,⟨Z3373,(R Z6913 u46 46),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3712,Z7174,(R u68 Z159 68)⟩,⟨Z1205,Z4604,Z1205,Z1205⟩,⟨Z2070,(R (R Z5276 u87 87) u106 106),Z2070,Z2070⟩,⟨(R u117 Z2784 117),Z6146,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3910,Z7400,(R u68 Z365 68)⟩,⟨Z1388,(R (R (R Z4920 u15 15) u79 79) u86 86),Z1388,Z1388⟩,⟨Z2243,(R (R Z5454 u103 103) u106 106),Z2243,Z2243⟩,⟨(R u121 Z2941 121),Z6442,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z599,(R Z4173 u86 86),(R Z7561 u46 46),Z599⟩,⟨(R u32 (R u30 Z1620 30) 32),(R (R (R Z5010 u15 15) u79 79) u103 103),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2454,Z5686,Z2454,Z2454⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6719,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z935,Z4364,(R Z7727 u46 46),Z935⟩,⟨(R u117 Z1905 117),(R Z5109 u86 86),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2660,Z5824,Z2660,Z2660⟩,⟨Z3422,(R Z6970 u64 64),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3500,Z7029,(R u1 Z13 1)⟩,⟨(R u4 Z989 4),Z4480,(R Z7799 u46 46),(R u4 Z989 4)⟩,⟨Z1959,(R (R Z5150 u86 86) u106 106),Z1959,Z1959⟩,⟨(R u124 Z2703 124),Z5954,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u1 Z186 1),Z3775,(R Z7234 u46 46),(R u1 Z186 1)⟩,⟨(R u121 Z1279 121),Z4660,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),Z5332,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2880 u64 64),(R Z6232 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4088 u15 15) u79 79),(R Z7440 u46 46),(R u65 Z428 65)⟩,⟨Z1473,(R (R Z4945 u15 15) u79 79),Z1473,Z1473⟩,⟨Z2325,Z5524,Z2325,Z2325⟩,⟨(R u57 Z3011 57),(R Z6530 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4236 u87 87),(R (R Z7629 u46 46) u64 64),(R u78 Z689 78)⟩,⟨Z1761,(R (R Z5032 u15 15) u79 79),Z1761,Z1761⟩,⟨Z2493,(R Z5732 u103 103),Z2493,Z2493⟩,⟨Z3259,(R Z6805 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,Z7070,(R u65 Z32 65)⟩,⟨(R u53 Z1036 53),(R Z4528 u103 103),Z7821,(R u53 Z1036 53)⟩,⟨Z1981,(R Z5174 u86 86),Z1981,Z1981⟩,⟨(R u117 Z2737 117),Z6022,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3826,Z7281,(R Z249 u14 14)⟩,⟨Z1330,Z4696,Z1330,Z1330⟩,⟨Z2207,(R Z5372 u103 103),Z2207,Z2207⟩,⟨Z2903,Z6318,Z2903,Z2903⟩⟩,⟨⟨Z517,(R (R Z4124 u86 86) u87 87),Z7477,Z517⟩,⟨(R u32 (R u30 Z1515 30) 32),(R (R Z4965 u15 15) u79 79),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R u78 Z2384 78),(R Z5550 u106 106),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u124 Z3085 124),Z6630,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4284,Z7665,(R (R Z809 u79 79) u96 96)⟩,⟨(R u4 Z1822 4),(R (R Z5053 u15 15) u79 79),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5767 u106 106),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3323,(R Z6874 u46 46),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3677,(R Z7117 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1099,(R Z4568 u106 106),Z7840,Z1099⟩,⟨Z2040,(R Z5233 u87 87),Z2040,Z2040⟩,⟨(R u53 Z2755 53),Z6094,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z334,Z3875,Z7341,Z334⟩,⟨Z1370,(R (R (R Z4906 u15 15) u79 79) u86 86),Z1370,Z1370⟩,⟨Z2230,Z5404,Z2230,Z2230⟩,⟨(R u57 Z2929 57),Z6382,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4150 u86 86) u106 106),Z7509,(R u4 Z563 4)⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z4995 u15 15) u79 79),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2418,Z5575,Z2418,Z2418⟩,⟨(R u124 Z3101 124),Z6682,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z889,Z4311,(R Z7682 u46 46),Z889⟩,⟨(R u68 Z1860 68),(R Z5080 u86 86),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2611,Z5801,Z2611,Z2611⟩,⟨Z3380,Z6930,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3726,Z7189,(R u68 Z163 68)⟩,⟨(R (R (R Z1232 u86 86) u87 87) u96 96),Z4624,(R (R (R Z1232 u86 86) u87 87) u96 96),(R (R (R Z1232 u86 86) u87 87) u96 96)⟩,⟨(R Z2077 u103 103),(R Z5291 u87 87),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u53 Z2807 53),Z6162,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3954,Z7409,(R u68 Z372 68)⟩,⟨Z1392,(R (R (R (R Z4926 u15 15) u79 79) u87 87) u103 103),Z1392,Z1392⟩,⟨(R Z2267 u60 60),(R Z5462 u103 103),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u121 Z2945 121),Z6457,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4182 u86 86),(R Z7574 u46 46),(R (R Z621 u14 14) u15 15)⟩,⟨(R u1 Z1663 1),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2472,Z5693,Z2472,Z2472⟩,⟨(R Z3206 u94 94),Z6734,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z942,Z4374,Z7770,Z942⟩,⟨(R Z1919 u103 103),(R (R Z5128 u86 86) u106 106),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2666,Z5837,Z2666,Z2666⟩,⟨Z3430,(R Z6981 u64 64),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3536,Z7034,(R u1 Z18 1)⟩,⟨(R u68 Z1004 68),Z4491,Z7803,(R u68 Z1004 68)⟩,⟨Z1965,(R (R Z5156 u86 86) u106 106),Z1965,Z1965⟩,⟨(R u124 Z2710 124),Z5970,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u65 Z202 65),Z3782,Z7245,(R u65 Z202 65)⟩,⟨(R u30 Z1294 30),Z4671,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2156,Z5339,Z2156,Z2156⟩,⟨(R Z2885 u64 64),Z6258,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z440,(R (R Z4096 u15 15) u79 79),Z7455,Z440⟩,⟨(R Z1496 u94 94),(R (R Z4950 u15 15) u79 79),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2334,Z5530,Z2334,Z2334⟩,⟨(R u57 Z3015 57),Z6590,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4248 u87 87),(R Z7639 u46 46),(R (R u78 Z699 78) u94 94)⟩,⟨Z1765,(R (R Z5037 u15 15) u79 79),Z1765,Z1765⟩,⟨Z2497,(R Z5737 u103 103),Z2497,Z2497⟩,⟨Z3292,Z6823,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3637,(R Z7078 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4536 u103 103),(R Z7827 u46 46),(R u117 Z1067 117)⟩,⟨Z1986,(R Z5182 u86 86),Z1986,Z1986⟩,⟨(R u117 Z2741 117),Z6034,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3830,(R Z7287 u46 46),(R Z254 u14 14)⟩,⟨Z1338,Z4704,Z1338,Z1338⟩,⟨Z2212,(R Z5381 u106 106),Z2212,Z2212⟩,⟨Z2907,(R Z6334 u46 46),Z2907,Z2907⟩⟩,⟨⟨(R Z540 u79 79),(R Z4132 u86 86),(R Z7483 u46 46),(R Z540 u79 79)⟩,⟨(R u32 Z1555 32),(R (R Z4970 u15 15) u79 79),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u78 Z2394 78),Z5557,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u124 Z3089 124),Z6646,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u65 Z845 65),Z4291,(R Z7669 u46 46),(R u65 Z845 65)⟩,⟨(R u4 Z1831 4),(R (R (R Z5062 u86 86) u87 87) u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5778 u106 106),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3341,(R Z6900 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3686,(R Z7148 u46 46),(R u4 Z145 4)⟩,⟨Z1137,(R Z4576 u106 106),(R (R Z7845 u46 46) u64 64),Z1137⟩,⟨Z2046,(R Z5254 u87 87),Z2046,Z2046⟩,⟨(R u53 Z2759 53),Z6110,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3880,Z7378,(R u4 Z341 4)⟩,⟨Z1375,(R (R (R (R Z4911 u15 15) u79 79) u86 86) u106 106),Z1375,Z1375⟩,⟨Z2235,Z5414,Z2235,Z2235⟩,⟨(R u121 Z2933 121),(R Z6400 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4157 u86 86),Z7533,(R u68 Z580 68)⟩,⟨(R u32 (R u30 Z1607 30) 32),(R (R Z5000 u15 15) u79 79),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2433,(R Z5656 u103 103),Z2433,Z2433⟩,⟨Z3105,(R Z6694 u46 46),Z3105,Z3105⟩⟩,⟨⟨(R Z911 u86 86),(R Z4328 u103 103),(R Z7687 u64 64),(R Z911 u86 86)⟩,⟨Z1865,(R Z5087 u86 86),Z1865,Z1865⟩,⟨Z2632,Z5809,Z2632,Z2632⟩,⟨Z3386,Z6940,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3733,Z7197,(R u68 Z167 68)⟩,⟨(R u57 Z1239 57),Z4632,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2081 u103 103),(R Z5302 u87 87),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u53 Z2817 53),Z6178,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4056 u15 15) u79 79) u87 87),Z7423,(R u68 Z379 68)⟩,⟨Z1396,(R (R (R Z4930 u15 15) u79 79) u87 87),Z1396,Z1396⟩,⟨(R u124 Z2278 124),Z5474,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u57 Z2953 57),Z6474,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4186 u86 86),Z7586,(R u78 Z633 78)⟩,⟨(R u65 Z1698 65),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2481,Z5707,Z2481,Z2481⟩,⟨Z3211,Z6749,Z3211,Z3211⟩⟩,⟨⟨Z967,Z4398,(R Z7778 u46 46),Z967⟩,⟨Z1931,(R Z5133 u86 86),Z1931,Z1931⟩,⟨Z2673,Z5843,Z2673,Z2673⟩,⟨Z3446,Z7009,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3546,Z7039,(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),Z4499,(R Z7807 u64 64),(R u68 Z1012 68)⟩,⟨Z1970,(R Z5163 u86 86),Z1970,Z1970⟩,⟨(R u53 Z2724 53),Z5986,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3795,Z7262,(R u65 Z212 65)⟩,⟨Z1302,Z4677,Z1302,Z1302⟩,⟨(R Z2161 u46 46),Z5357,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2894,Z6274,Z2894,Z2894⟩⟩,⟨⟨Z464,(R (R Z4104 u15 15) u79 79),Z7466,Z464⟩,⟨(R u32 (R u30 Z1501 30) 32),(R (R (R Z4955 u15 15) u79 79) u103 103),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2344,(R Z5536 u103 103),Z2344,Z2344⟩,⟨(R u124 (R u121 Z3029 121) 124),Z6602,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4258,Z7652,(R (R u78 Z703 78) u94 94)⟩,⟨Z1789,(R (R Z5042 u15 15) u79 79),Z1789,Z1789⟩,⟨Z2501,(R Z5749 u103 103),Z2501,Z2501⟩,⟨(R u124 Z3301 124),(R Z6828 u64 64),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3645,Z7083,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1079,(R Z4552 u103 103),(R Z7831 u64 64),Z1079⟩,⟨Z1998,(R Z5192 u86 86),Z1998,Z1998⟩,⟨(R u117 Z2745 117),Z6054,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z277 u86 86),Z3837,(R Z7291 u64 64),(R Z277 u86 86)⟩,⟨Z1343,Z4716,Z1343,Z1343⟩,⟨Z2219,Z5391,Z2219,Z2219⟩,⟨Z2911,(R Z6348 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R Z545 u79 79),(R Z4141 u86 86),(R Z7488 u64 64),(R Z545 u79 79)⟩,⟨(R u32 Z1562 32),(R (R Z4974 u15 15) u79 79),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2403,Z5562,Z2403,Z2403⟩,⟨(R u124 Z3093 124),(R Z6658 u46 46),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z859,Z4295,(R Z7674 u46 46),Z859⟩,⟨(R u4 Z1837 4),(R (R Z5066 u86 86) u87 87),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2582,(R Z5788 u106 106),Z2582,Z2582⟩,⟨Z3355,Z6909,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3692,(R Z7166 u64 64),(R u4 Z153 4)⟩,⟨(R u32 Z1184 32),(R Z4588 u106 106),(R (R Z7851 u46 46) u64 64),(R u32 Z1184 32)⟩,⟨Z2053,(R (R Z5266 u87 87) u103 103),Z2053,Z2053⟩,⟨(R u53 Z2763 53),Z6134,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3884,Z7390,(R u4 Z351 4)⟩,⟨Z1381,(R (R (R Z4915 u15 15) u79 79) u86 86),Z1381,Z1381⟩,⟨Z2239,Z5424,Z2239,Z2239⟩,⟨(R u121 Z2937 121),Z6422,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4164 u86 86),(R Z7545 u64 64),(R u68 Z587 68)⟩,⟨(R u32 Z1612 32),(R (R (R Z5004 u15 15) u79 79) u103 103),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R Z2450 u79 79),(R Z5671 u106 106),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6708 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z916 u86 86),Z4350,Z7715,(R Z916 u86 86)⟩,⟨(R u53 Z1885 53),(R Z5103 u86 86),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2639,Z5819,Z2639,Z2639⟩,⟨Z3415,(R Z6958 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3739,(R Z7201 u64 64),(R u68 Z171 68)⟩,⟨(R u57 Z1250 57),Z4648,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2089 57),Z5315,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2821 53),Z6202,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4068 u15 15) u79 79),Z7428,(R u1 Z392 1)⟩,⟨(R u124 Z1429 124),(R (R (R Z4935 u15 15) u79 79) u87 87),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2295,Z5487,Z2295,Z2295⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z6490 u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z645,(R Z4192 u87 87),(R Z7604 u64 64),Z645⟩,⟨Z1712,(R (R Z5023 u15 15) u79 79),Z1712,Z1712⟩,⟨Z2485,(R Z5718 u103 103),Z2485,Z2485⟩,⟨(R Z3235 u64 64),Z6786,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z973 4),Z4408,(R Z7787 u46 46),(R u4 Z973 4)⟩,⟨(R Z1945 u46 46),(R (R (R Z5138 u86 86) u103 103) u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2690 u60 60),Z5852,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3472,(R Z7015 u64 64),Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3493,(R Z7026 u64 64),(R u1 Z9 1)⟩,⟨(R u4 Z984 4),Z4419,(R Z7795 u64 64),(R u4 Z984 4)⟩,⟨Z1952,(R (R Z5146 u86 86) u103 103),Z1952,Z1952⟩,⟨(R u124 Z2697 124),Z5865,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u1 Z176 1),Z3761,Z7220,(R u1 Z176 1)⟩,⟨(R u121 Z1274 121),Z4656,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2123 121),Z5326,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2859,Z6222,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4082 u15 15) u79 79) u106 106),(R Z7433 u64 64),(R u65 Z422 65)⟩,⟨Z1447,(R (R (R Z4942 u15 15) u79 79) u106 106),Z1447,Z1447⟩,⟨Z2321,Z5508,Z2321,Z2321⟩,⟨(R u121 Z2981 121),Z6510,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4212 u87 87) u103 103),Z7620,(R u78 Z683 78)⟩,⟨Z1741,(R (R Z5029 u15 15) u79 79),Z1741,Z1741⟩,⟨Z2490,(R Z5727 u103 103),Z2490,Z2490⟩,⟨Z3256,Z6797,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3581,Z7054,(R u65 Z29 65)⟩,⟨(R u53 Z1027 53),(R (R Z4516 u103 103) u106 106),(R (R Z7814 u46 46) u64 64),(R u53 Z1027 53)⟩,⟨Z1975,(R Z5170 u86 86),Z1975,Z1975⟩,⟨(R u53 Z2731 53),Z6010,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z225,Z3806,(R Z7274 u46 46),Z225⟩,⟨Z1322,Z4689,Z1322,Z1322⟩,⟨Z2196,(R Z5368 u103 103),Z2196,Z2196⟩,⟨Z2900,Z6302,Z2900,Z2900⟩⟩,⟨⟨Z493,(R (R Z4118 u15 15) u79 79),(R Z7473 u64 64),Z493⟩,⟨(R u30 Z1509 30),(R (R Z4960 u15 15) u79 79),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u78 Z2378 78),(R Z5545 u106 106),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u121 Z3040 121),Z6622,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4275 u106 106),Z7662,(R (R Z780 u14 14) u15 15)⟩,⟨(R Z1816 u103 103),(R (R Z5049 u15 15) u79 79),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2506,(R Z5757 u106 106),Z2506,Z2506⟩,⟨Z3318,Z6864,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3672,Z7110,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u30 Z1090 30),(R Z4565 u106 106),(R Z7836 u64 64),(R u30 Z1090 30)⟩,⟨Z2036,(R Z5214 u87 87),Z2036,Z2036⟩,⟨(R u117 Z2752 117),Z6082,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3868,Z7308,(R (R Z329 u79 79) u103 103)⟩,⟨Z1358,Z4732,Z1358,Z1358⟩,⟨Z2224,Z5399,Z2224,Z2224⟩,⟨(R u57 Z2920 57),Z6372,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4147 u86 86) u103 103),Z7506,(R u4 Z557 4)⟩,⟨Z1592,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1592,Z1592⟩,⟨Z2412,Z5570,Z2412,Z2412⟩,⟨(R u124 Z3098 124),(R Z6672 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z885,Z4306,Z7679,Z885⟩,⟨(R u68 Z1854 68),(R (R Z5077 u86 86) u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2607,Z5796,Z2607,Z2607⟩,⟨Z3375,Z6914,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3713,Z7180,(R u68 Z160 68)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),Z4608,(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨Z2072,(R Z5281 u87 87),Z2072,Z2072⟩,⟨(R u117 Z2785 117),Z6150,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3914,Z7404,(R u68 Z366 68)⟩,⟨Z1389,(R (R (R Z4922 u15 15) u79 79) u87 87),Z1389,Z1389⟩,⟨Z2255,(R Z5455 u103 103),Z2255,Z2255⟩,⟨(R u121 Z2942 121),(R Z6446 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z618,(R Z4174 u86 86),(R (R Z7563 u46 46) u64 64),Z618⟩,⟨(R u32 Z1623 32),(R (R (R Z5011 u15 15) u79 79) u103 103),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2459,Z5687,Z2459,Z2459⟩,⟨Z3158,Z6725,Z3158,Z3158⟩⟩,⟨⟨Z938,Z4366,(R (R Z7729 u46 46) u64 64),Z938⟩,⟨(R u117 Z1907 117),(R Z5111 u86 86),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2661,Z5827,Z2661,Z2661⟩,⟨Z3424,Z6976,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3501,(R Z7030 u64 64),(R u1 Z14 1)⟩,⟨(R u4 Z990 4),Z4484,Z7800,(R u4 Z990 4)⟩,⟨Z1961,(R (R Z5152 u86 86) u106 106),Z1961,Z1961⟩,⟨(R u124 Z2706 124),Z5958,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u1 Z187 1),Z3776,Z7235,(R u1 Z187 1)⟩,⟨(R u121 Z1280 121),Z4666,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2131 u106 106),Z5333,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2881 u64 64),Z6234,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4090 u15 15) u79 79),Z7441,(R u65 Z430 65)⟩,⟨Z1485,(R (R Z4946 u15 15) u79 79),Z1485,Z1485⟩,⟨Z2326,Z5525,Z2326,Z2326⟩,⟨(R u57 Z3012 57),(R Z6532 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4238 u87 87),(R Z7631 u64 64),(R u78 Z691 78)⟩,⟨(R Z1762 u106 106),(R (R Z5034 u15 15) u79 79),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2494,(R Z5733 u103 103),Z2494,Z2494⟩,⟨Z3260,Z6818,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3619,Z7071,(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),(R Z4529 u103 103),(R Z7822 u64 64),(R u53 Z1038 53)⟩,⟨Z1982,(R Z5176 u86 86),Z1982,Z1982⟩,⟨(R u117 Z2738 117),(R Z6026 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3827,(R Z7282 u64 64),(R Z250 u14 14)⟩,⟨(R Z1335 u94 94),Z4701,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2208,(R Z5373 u106 106),Z2208,Z2208⟩,⟨Z2904,Z6322,Z2904,Z2904⟩⟩,⟨⟨(R Z518 u15 15),(R Z4126 u86 86),(R Z7478 u64 64),(R Z518 u15 15)⟩,⟨(R u30 Z1518 30),(R (R Z4967 u15 15) u79 79),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2388,Z5551,Z2388,Z2388⟩,⟨(R u124 Z3086 124),Z6634,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u1 Z814 1),Z4286,(R Z7666 u64 64),(R u1 Z814 1)⟩,⟨(R u4 Z1825 4),(R (R Z5056 u15 15) u79 79),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5770 u106 106),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3331,(R (R Z6880 u46 46) u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3682,(R Z7141 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1132,(R Z4569 u106 106),(R Z7841 u64 64),Z1132⟩,⟨Z2041,(R Z5234 u87 87),Z2041,Z2041⟩,⟨(R u53 Z2756 53),(R Z6098 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3876,(R Z7342 u64 64),(R u4 Z335 4)⟩,⟨Z1372,(R (R (R Z4907 u15 15) u79 79) u86 86),Z1372,Z1372⟩,⟨Z2232,Z5406,Z2232,Z2232⟩,⟨(R u121 Z2930 121),(R Z6386 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4152 u86 86) u106 106),Z7510,(R u4 Z564 4)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R Z4996 u15 15) u79 79),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨(R Z2426 u15 15),Z5576,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨(R u124 Z3102 124),(R Z6686 u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z890,Z4312,(R Z7683 u46 46),Z890⟩,⟨(R u68 Z1862 68),(R Z5081 u86 86),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2613,Z5802,Z2613,Z2613⟩,⟨Z3382,(R Z6931 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3727,Z7190,(R u68 Z164 68)⟩,⟨(R (R Z1233 u87 87) u96 96),Z4626,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R Z2078 u103 103),(R Z5294 u87 87),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u53 Z2808 53),(R Z6166 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4050 u15 15) u79 79) u86 86),Z7416,(R u68 Z373 68)⟩,⟨Z1393,(R (R (R (R Z4927 u15 15) u79 79) u87 87) u106 106),Z1393,Z1393⟩,⟨(R Z2268 u60 60),(R Z5464 u106 106),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z2946,Z6462,Z2946,Z2946⟩⟩,⟨⟨(R Z624 u14 14),(R Z4183 u86 86),Z7576,(R Z624 u14 14)⟩,⟨Z1680,(R (R (R Z5015 u15 15) u79 79) u106 106),Z1680,Z1680⟩,⟨(R (R Z2475 u46 46) u64 64),Z5697,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨(R Z3207 u94 94),Z6736,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z958,(R Z4378 u103 103),(R Z7772 u46 46),Z958⟩,⟨Z1924,(R Z5129 u86 86),Z1924,Z1924⟩,⟨Z2667,Z5839,Z2667,Z2667⟩,⟨Z3441,(R Z6991 u64 64),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3538,(R Z7035 u64 64),(R u65 Z20 65)⟩,⟨(R u68 Z1006 68),Z4492,(R Z7804 u46 46),(R u68 Z1006 68)⟩,⟨Z1966,(R Z5157 u86 86),Z1966,Z1966⟩,⟨Z2715,Z5974,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z206 65),Z3786,(R Z7247 u64 64),(R u65 Z206 65)⟩,⟨Z1296,Z4672,Z1296,Z1296⟩,⟨(R Z2157 u46 46),(R Z5352 u103 103),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2891,Z6262,Z2891,Z2891⟩⟩,⟨⟨Z450,(R (R Z4098 u15 15) u79 79),(R Z7457 u46 46),Z450⟩,⟨(R Z1497 u94 94),(R (R Z4951 u15 15) u79 79),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2336,Z5531,Z2336,Z2336⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6594,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4252 u87 87),Z7640,(R u78 Z700 78)⟩,⟨Z1782,(R (R Z5038 u15 15) u79 79),Z1782,Z1782⟩,⟨Z2498,(R Z5738 u103 103),Z2498,Z2498⟩,⟨(R u124 Z3295 124),Z6824,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3639,Z7079,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1069 117),(R Z4540 u103 103),(R Z7828 u46 46),(R u117 Z1069 117)⟩,⟨Z1990,(R Z5186 u86 86),Z1990,Z1990⟩,⟨(R u117 Z2742 117),Z6042,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z256 78),Z3831,(R Z7288 u46 46),(R u78 Z256 78)⟩,⟨(R Z1339 u94 94),Z4706,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2215,Z5383,Z2215,Z2215⟩,⟨Z2908,Z6338,Z2908,Z2908⟩⟩,⟨⟨(R Z541 u79 79),(R Z4133 u86 86),(R Z7484 u46 46),(R Z541 u79 79)⟩,⟨(R u32 Z1557 32),(R (R Z4971 u15 15) u79 79),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2395 u106 106),Z5558,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u124 Z3090 124),(R Z6650 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u65 Z849 65),Z4292,Z7670,(R u65 Z849 65)⟩,⟨(R u4 Z1833 4),(R (R (R Z5063 u86 86) u87 87) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2560,(R Z5781 u106 106),Z2560,Z2560⟩,⟨Z3351,Z6901,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3689,Z7155,(R u4 Z146 4)⟩,⟨Z1146,(R Z4582 u106 106),(R Z7847 u64 64),Z1146⟩,⟨Z2047,(R (R Z5261 u87 87) u103 103),Z2047,Z2047⟩,⟨(R u53 Z2760 53),Z6114,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3881,(R Z7384 u46 46),(R u4 Z345 4)⟩,⟨Z1377,(R (R (R Z4912 u15 15) u79 79) u86 86),Z1377,Z1377⟩,⟨Z2236,Z5417,Z2236,Z2236⟩,⟨(R u121 Z2934 121),Z6406,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4158 u86 86),(R Z7535 u46 46),(R u68 Z581 68)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R (R Z5001 u15 15) u79 79),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2439,(R Z5661 u103 103),Z2439,Z2439⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6698 u46 46) u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z913 u86 86),(R Z4332 u106 106),Z7699,(R Z913 u86 86)⟩,⟨(R u53 Z1874 53),(R Z5090 u86 86),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2633,Z5816,Z2633,Z2633⟩,⟨Z3390,(R Z6942 u46 46),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3735,(R Z7198 u46 46),(R u68 Z168 68)⟩,⟨(R u57 Z1242 57),Z4636,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2082,(R Z5308 u87 87),Z2082,Z2082⟩,⟨(R u53 Z2818 53),Z6182,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z384,(R (R Z4058 u15 15) u79 79),Z7425,Z384⟩,⟨(R Z1418 u60 60),(R (R (R Z4931 u15 15) u79 79) u87 87),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u124 Z2285 124),Z5476,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u57 Z2954 57),(R Z6478 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4187 u86 86),Z7599,(R u78 Z634 78)⟩,⟨(R u65 Z1700 65),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2482,(R (R Z5709 u103 103) u106 106),Z2482,Z2482⟩,⟨(R Z3232 u64 64),Z6761,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z968 u87 87),Z4402,(R Z7781 u64 64),(R Z968 u87 87)⟩,⟨Z1936,(R Z5134 u86 86),Z1936,Z1936⟩,⟨Z2678,Z5846,Z2678,Z2678⟩,⟨Z3469,Z7010,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3550,Z7042,(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),Z4500,(R Z7808 u46 46),(R u68 Z1013 68)⟩,⟨Z1971,(R Z5164 u86 86),Z1971,Z1971⟩,⟨(R u53 Z2725 53),Z5998,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3797,(R Z7264 u64 64),(R u65 Z213 65)⟩,⟨(R u30 Z1305 30),Z4679,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2162 u46 46),Z5359,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2895,(R Z6278 u46 46),Z2895,Z2895⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4108 u15 15) u79 79),Z7468,(R Z466 u14 14)⟩,⟨(R u32 (R u30 Z1502 30) 32),(R (R (R Z4956 u15 15) u79 79) u106 106),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2345,(R Z5538 u103 103),Z2345,Z2345⟩,⟨(R u121 Z3036 121),Z6606,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4266,Z7654,(R (R u78 Z704 78) u94 94)⟩,⟨Z1799,(R (R Z5043 u15 15) u79 79),Z1799,Z1799⟩,⟨Z2502,(R Z5752 u103 103),Z2502,Z2502⟩,⟨(R u124 Z3302 124),Z6830,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3647,Z7087,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1082,(R Z4553 u106 106),(R Z7832 u64 64),Z1082⟩,⟨Z2001,(R Z5201 u87 87),Z2001,Z2001⟩,⟨(R u117 Z2747 117),Z6058,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z281,Z3839,Z7293,Z281⟩,⟨Z1346,Z4718,Z1346,Z1346⟩,⟨Z2220,Z5393,Z2220,Z2220⟩,⟨(R u57 Z2914 57),Z6350,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4142 u86 86),(R Z7500 u64 64),(R u4 Z548 4)⟩,⟨Z1564,(R (R Z4975 u15 15) u79 79),Z1564,Z1564⟩,⟨Z2404,Z5564,Z2404,Z2404⟩,⟨(R u124 Z3094 124),Z6662,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z864,Z4296,Z7675,Z864⟩,⟨(R u4 Z1838 4),(R (R Z5071 u86 86) u87 87),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2585,Z5789,Z2585,Z2585⟩,⟨Z3357,Z6910,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3696,(R Z7167 u46 46),(R u4 Z154 4)⟩,⟨Z1186,Z4592,(R Z7852 u64 64),Z1186⟩,⟨Z2055,(R (R Z5269 u87 87) u106 106),Z2055,Z2055⟩,⟨(R u117 Z2780 117),Z6138,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3885,(R Z7392 u46 46),(R u4 Z352 4)⟩,⟨Z1384,(R (R (R Z4916 u15 15) u79 79) u86 86),Z1384,Z1384⟩,⟨Z2240,Z5430,Z2240,Z2240⟩,⟨(R u121 Z2938 121),Z6426,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4166 u86 86),Z7547,(R u68 Z589 68)⟩,⟨(R u32 Z1614 32),(R (R (R Z5005 u15 15) u79 79) u103 103),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R Z2451 u79 79) u103 103),Z5675,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6710 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z917,Z4352,(R Z7719 u46 46),Z917⟩,⟨(R u53 Z1888 53),(R (R Z5105 u86 86) u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2649,Z5821,Z2649,Z2649⟩,⟨Z3417,Z6964,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3750,Z7207,(R u68 Z172 68)⟩,⟨(R u121 Z1265 121),Z4651,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2095 57),(R Z5316 u103 103),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2822 53),Z6206,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4074 u15 15) u79 79),Z7429,(R u1 Z398 1)⟩,⟨(R u124 Z1430 124),(R (R (R Z4936 u15 15) u79 79) u87 87),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R Z2316 u46 46),Z5494,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z6491 u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4194 u87 87),(R Z7608 u46 46),(R Z651 u79 79)⟩,⟨Z1729,(R (R Z5024 u15 15) u79 79),Z1729,Z1729⟩,⟨Z2486,(R Z5723 u103 103),Z2486,Z2486⟩,⟨Z3237,Z6787,Z3237,Z3237⟩⟩,⟨⟨(R u4 Z976 4),Z4414,Z7788,(R u4 Z976 4)⟩,⟨(R Z1946 u46 46),(R (R Z5141 u86 86) u103 103),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2691 u60 60),Z5855,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3475,(R Z7018 u46 46),Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3495,(R Z7027 u46 46),(R u1 Z11 1)⟩,⟨(R u4 Z986 4),(R Z4472 u103 103),(R Z7796 u64 64),(R u4 Z986 4)⟩,⟨Z1954,(R (R Z5147 u86 86) u103 103),Z1954,Z1954⟩,⟨Z2698,Z5868,Z2698,Z2698⟩⟩,⟨⟨(R u1 Z180 1),Z3762,Z7221,(R u1 Z180 1)⟩,⟨(R u121 Z1276 121),Z4657,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2125 121),Z5328,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2865,Z6224,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4084 u15 15) u79 79) u106 106),Z7435,(R u65 Z424 65)⟩,⟨(R u30 Z1450 30),(R (R Z4943 u15 15) u79 79),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2322,(R Z5521 u103 103),Z2322,Z2322⟩,⟨Z2999,(R Z6518 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4214 u87 87) u106 106),(R Z7622 u64 64),(R u78 Z685 78)⟩,⟨Z1744,(R (R Z5030 u15 15) u79 79),Z1744,Z1744⟩,⟨Z2491,(R Z5730 u103 103),Z2491,Z2491⟩,⟨Z3257,Z6798,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3585,Z7066,(R u65 Z30 65)⟩,⟨(R u53 Z1030 53),(R Z4520 u103 103),(R Z7819 u46 46),(R u53 Z1030 53)⟩,⟨Z1976,(R Z5171 u86 86),Z1976,Z1976⟩,⟨(R u53 Z2735 53),(R Z6014 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z228,Z3808,Z7275,Z228⟩,⟨Z1328,Z4692,Z1328,Z1328⟩,⟨Z2198,(R Z5369 u103 103),Z2198,Z2198⟩,⟨Z2901,Z6306,Z2901,Z2901⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4120 u15 15) u79 79),(R Z7475 u46 46),(R Z514 u15 15)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R (R Z4962 u15 15) u79 79),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨Z2382,(R Z5547 u106 106),Z2382,Z2382⟩,⟨(R u121 Z3041 121),(R Z6626 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z797 78),Z4278,(R Z7663 u46 46),(R u78 Z797 78)⟩,⟨(R Z1817 u103 103),(R (R Z5050 u15 15) u79 79),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5763 u106 106),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3319,(R Z6868 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3674,Z7112,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u30 Z1093 30),(R Z4566 u106 106),(R Z7837 u46 46),(R u30 Z1093 30)⟩,⟨Z2038,(R Z5223 u87 87),Z2038,Z2038⟩,⟨Z2753,(R Z6086 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z3873,Z7315,(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1363,(R (R (R (R Z4904 u15 15) u79 79) u86 86) u87 87),Z1363,Z1363⟩,⟨Z2226,Z5401,Z2226,Z2226⟩,⟨(R u57 Z2921 57),Z6374,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4148 u86 86) u103 103),Z7507,(R u4 Z560 4)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R Z4993 u15 15) u79 79),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2413,Z5571,Z2413,Z2413⟩,⟨(R u124 Z3099 124),(R Z6674 u46 46),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z887,Z4308,Z7680,Z887⟩,⟨(R u68 Z1857 68),(R (R Z5078 u86 86) u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2608,Z5798,Z2608,Z2608⟩,⟨Z3376,(R Z6916 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3719,Z7186,(R u68 Z161 68)⟩,⟨(R (R (R Z1230 u86 86) u87 87) u96 96),Z4616,(R (R (R Z1230 u86 86) u87 87) u96 96),(R (R (R Z1230 u86 86) u87 87) u96 96)⟩,⟨Z2073,(R Z5285 u87 87),Z2073,Z2073⟩,⟨(R u117 Z2787 117),(R Z6154 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z3935 u106 106),Z7406,(R u68 Z367 68)⟩,⟨Z1390,(R (R (R Z4923 u15 15) u79 79) u87 87),Z1390,Z1390⟩,⟨Z2264,(R Z5456 u103 103),Z2264,Z2264⟩,⟨(R u121 Z2943 121),(R Z6448 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z619,(R Z4175 u86 86),(R Z7566 u64 64),Z619⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R (R Z5012 u15 15) u79 79) u106 106),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2461,Z5689,Z2461,Z2461⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6730 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z940,Z4368,Z7730,Z940⟩,⟨(R u117 Z1914 117),(R Z5114 u86 86),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2663,Z5831,Z2663,Z2663⟩,⟨Z3425,(R Z6978 u46 46),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3505,(R Z7031 u46 46),(R u1 Z15 1)⟩,⟨(R u68 Z999 68),Z4488,Z7801,(R u68 Z999 68)⟩,⟨Z1962,(R (R Z5153 u86 86) u106 106),Z1962,Z1962⟩,⟨(R u124 Z2707 124),Z5962,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u1 Z188 1),Z3778,(R Z7237 u64 64),(R u1 Z188 1)⟩,⟨Z1282,Z4668,Z1282,Z1282⟩,⟨Z2145,Z5334,Z2145,Z2145⟩,⟨(R Z2883 u64 64),Z6238,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4092 u15 15) u79 79),Z7442,(R u65 Z431 65)⟩,⟨Z1487,(R (R Z4947 u15 15) u79 79),Z1487,Z1487⟩,⟨Z2328,Z5526,Z2328,Z2328⟩,⟨(R u57 Z3013 57),Z6570,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4240 u87 87),Z7634,(R u78 Z693 78)⟩,⟨(R Z1763 u106 106),(R (R Z5035 u15 15) u79 79),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2495,(R Z5734 u103 103),Z2495,Z2495⟩,⟨Z3263,Z6820,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3629,Z7076,(R u65 Z34 65)⟩,⟨(R u53 Z1039 53),(R Z4532 u103 103),(R Z7823 u46 46),(R u53 Z1039 53)⟩,⟨Z1984,(R Z5177 u86 86),Z1984,Z1984⟩,⟨(R u117 Z2739 117),(R Z6028 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z251,Z3828,Z7285,Z251⟩,⟨(R Z1336 u94 94),Z4702,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2209,(R Z5374 u106 106),Z2209,Z2209⟩,⟨Z2905,Z6326,Z2905,Z2905⟩⟩,⟨⟨Z529,(R Z4128 u86 86),(R Z7479 u46 46),Z529⟩,⟨Z1553,(R (R (R Z4968 u15 15) u79 79) u103 103),Z1553,Z1553⟩,⟨(R u78 Z2389 78),Z5552,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u124 Z3087 124),(R Z6638 u46 46),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u65 Z840 65),Z4288,Z7667,(R u65 Z840 65)⟩,⟨(R u4 Z1827 4),(R (R Z5057 u86 86) u87 87),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5772 u106 106),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3337,Z6884,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3683,Z7142,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1134,(R Z4572 u106 106),(R Z7842 u64 64),Z1134⟩,⟨Z2042,(R (R Z5247 u87 87) u103 103),Z2042,Z2042⟩,⟨(R u53 Z2757 53),(R Z6100 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3877,(R Z7369 u64 64),(R u4 Z339 4)⟩,⟨Z1373,(R (R (R Z4909 u15 15) u79 79) u86 86),Z1373,Z1373⟩,⟨Z2233,Z5407,Z2233,Z2233⟩,⟨(R u121 Z2931 121),Z6394,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4154 u86 86),(R Z7511 u64 64),(R u68 Z574 68)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R Z4997 u15 15) u79 79),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2428,Z5583,Z2428,Z2428⟩,⟨(R u124 Z3103 124),(R Z6688 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z892,Z4314,(R (R Z7684 u46 46) u64 64),Z892⟩,⟨(R u68 Z1863 68),(R Z5084 u86 86),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2621,Z5803,Z2621,Z2621⟩,⟨Z3384,Z6934,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3729,Z7191,(R u68 Z165 68)⟩,⟨(R (R Z1234 u86 86) u96 96),Z4628,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R Z2079 u103 103),(R Z5296 u87 87),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u53 Z2809 53),(R Z6168 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4052 u15 15) u79 79) u86 86),Z7417,(R u68 Z377 68)⟩,⟨Z1394,(R (R (R Z4928 u15 15) u79 79) u87 87),Z1394,Z1394⟩,⟨(R u124 Z2274 124),(R Z5465 u106 106),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u57 Z2951 57),Z6466,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4184 u86 86),(R Z7577 u64 64),(R u78 Z631 78)⟩,⟨(R u65 Z1689 65),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5701,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨(R Z3208 u94 94),Z6740,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R Z964 u87 87),(R Z4380 u103 103),Z7773,(R Z964 u87 87)⟩,⟨Z1925,(R Z5130 u86 86),Z1925,Z1925⟩,⟨Z2670,Z5841,Z2670,Z2670⟩,⟨Z3443,(R Z7005 u46 46),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,(R Z7036 u64 64),(R u65 Z21 65)⟩,⟨(R u68 Z1008 68),Z4493,Z7805,(R u68 Z1008 68)⟩,⟨Z1968,(R Z5158 u86 86),Z1968,Z1968⟩,⟨(R u53 Z2721 53),Z5978,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3787,Z7259,(R u65 Z207 65)⟩,⟨(R u30 Z1299 30),Z4673,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R Z2158 u46 46),Z5355,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z2892,Z6266,Z2892,Z2892⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4100 u15 15) u79 79),Z7462,(R Z461 u14 14)⟩,⟨(R Z1498 u94 94),(R (R Z4952 u15 15) u79 79),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2339,(R Z5534 u103 103),Z2339,Z2339⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z6598 u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4254,Z7641,(R (R u78 Z701 78) u94 94)⟩,⟨Z1787,(R (R Z5040 u15 15) u79 79),Z1787,Z1787⟩,⟨Z2499,(R Z5741 u103 103),Z2499,Z2499⟩,⟨(R u124 Z3296 124),(R Z6825 u46 46),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3641,Z7080,(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z4546 u103 103),(R (R Z7829 u46 46) u64 64),(R (R Z1070 u86 86) u87 87)⟩,⟨Z1992,(R Z5188 u86 86),Z1992,Z1992⟩,⟨(R u117 Z2743 117),Z6046,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3833,(R (R Z7289 u46 46) u64 64),(R u78 Z263 78)⟩,⟨(R Z1340 u94 94),Z4708,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2216,Z5388,Z2216,Z2216⟩,⟨Z2909,Z6342,Z2909,Z2909⟩⟩,⟨⟨Z543,(R Z4134 u86 86),(R (R Z7485 u46 46) u64 64),Z543⟩,⟨(R u32 Z1558 32),(R (R Z4972 u15 15) u79 79),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2401,Z5559,Z2401,Z2401⟩,⟨(R u124 Z3091 124),(R Z6652 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u65 Z851 65),Z4293,(R Z7672 u64 64),(R u65 Z851 65)⟩,⟨(R u4 Z1834 4),(R (R Z5064 u86 86) u87 87),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2576,(R Z5782 u106 106),Z2576,Z2576⟩,⟨Z3352,Z6902,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3690,Z7160,(R u4 Z147 4)⟩,⟨Z1151,(R Z4584 u106 106),(R Z7849 u46 46),Z1151⟩,⟨Z2050,(R (R Z5263 u87 87) u103 103),Z2050,Z2050⟩,⟨(R u53 Z2761 53),Z6122,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3882,Z7386,(R u4 Z346 4)⟩,⟨Z1378,(R (R (R Z4913 u15 15) u79 79) u86 86),Z1378,Z1378⟩,⟨Z2237,Z5419,Z2237,Z2237⟩,⟨(R u121 Z2935 121),Z6414,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4160 u86 86),(R Z7538 u64 64),(R u68 Z583 68)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R (R (R (R Z5002 u15 15) u79 79) u103 103) u106 106),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R Z2448 u103 103),(R Z5662 u103 103),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6700 u46 46) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z914,Z4340,Z7702,Z914⟩,⟨(R u53 Z1877 53),(R Z5094 u86 86),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2634,Z5817,Z2634,Z2634⟩,⟨Z3412,Z6944,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3737,Z7199,(R u68 Z169 68)⟩,⟨(R u57 Z1244 57),Z4642,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2083,(R Z5309 u87 87),Z2083,Z2083⟩,⟨(R u53 Z2819 53),Z6186,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z387,(R (R Z4060 u15 15) u79 79),Z7426,Z387⟩,⟨Z1423,(R (R (R Z4932 u15 15) u79 79) u87 87),Z1423,Z1423⟩,⟨(R u124 Z2287 124),Z5477,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u57 Z2955 57),Z6486,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4188 u86 86),(R Z7601 u46 46),(R u78 Z635 78)⟩,⟨(R u65 Z1703 65),(R (R Z5021 u15 15) u79 79),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2483,(R (R Z5712 u103 103) u106 106),Z2483,Z2483⟩,⟨(R Z3233 u64 64),Z6779,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z969 u87 87),Z4404,Z7785,(R Z969 u87 87)⟩,⟨Z1937,(R Z5136 u86 86),Z1937,Z1937⟩,⟨Z2679,Z5848,Z2679,Z2679⟩,⟨Z3470,(R Z7012 u46 46),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3574,Z7045,(R u65 Z26 65)⟩,⟨(R u68 Z1015 68),Z4506,Z7810,(R u68 Z1015 68)⟩,⟨Z1972,(R Z5165 u86 86),Z1972,Z1972⟩,⟨(R u53 Z2726 53),Z6000,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3799,Z7269,(R u65 Z214 65)⟩,⟨(R u30 Z1307 30),Z4680,(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨Z2189,Z5362,Z2189,Z2189⟩,⟨Z2897,(R Z6290 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4113 u15 15) u79 79),Z7469,(R u78 Z472 78)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R (R Z4957 u15 15) u79 79),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2346,(R Z5540 u103 103),Z2346,Z2346⟩,⟨(R u121 Z3037 121),Z6610,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z758,Z4268,(R Z7656 u46 46),Z758⟩,⟨(R Z1813 u103 103),(R (R Z5045 u15 15) u79 79),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2503,(R Z5754 u106 106),Z2503,Z2503⟩,⟨Z3304,Z6850,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3649,(R Z7091 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u30 Z1084 30),(R Z4556 u106 106),(R Z7833 u46 46),(R u30 Z1084 30)⟩,⟨Z2030,(R Z5204 u87 87),Z2030,Z2030⟩,⟨(R u117 Z2748 117),Z6070,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3854,Z7295,(R Z302 u15 15)⟩,⟨Z1347,Z4720,Z1347,Z1347⟩,⟨Z2221,Z5396,Z2221,Z2221⟩,⟨(R u57 Z2916 57),Z6354,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4143 u86 86),Z7501,(R u4 Z551 4)⟩,⟨Z1566,(R (R Z4977 u15 15) u79 79),Z1566,Z1566⟩,⟨Z2406,Z5565,Z2406,Z2406⟩,⟨(R u124 Z3095 124),Z6666,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z871,Z4298,Z7676,Z871⟩,⟨(R u68 Z1848 68),(R (R Z5072 u86 86) u87 87),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2598,Z5792,Z2598,Z2598⟩,⟨Z3359,Z6911,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3707,(R (R Z7169 u46 46) u64 64),(R u4 Z157 4)⟩,⟨(R u32 Z1191 32),Z4596,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2056,(R (R Z5271 u87 87) u106 106),Z2056,Z2056⟩,⟨(R u117 Z2781 117),Z6140,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3886,(R (R Z7394 u46 46) u64 64),(R u4 Z353 4)⟩,⟨Z1386,(R (R (R Z4917 u15 15) u79 79) u86 86),Z1386,Z1386⟩,⟨Z2241,(R Z5443 u103 103),Z2241,Z2241⟩,⟨(R u121 Z2939 121),Z6430,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4167 u86 86),(R Z7551 u64 64),(R u68 Z590 68)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R (R (R Z5007 u15 15) u79 79) u103 103),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨(R (R Z2452 u79 79) u103 103),Z5681,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6712 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z922,Z4354,Z7720,Z922⟩,⟨(R u53 Z1891 53),(R Z5106 u86 86),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2658,Z5822,Z2658,Z2658⟩,⟨Z3418,(R Z6967 u46 46),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3756,Z7209,(R u68 Z173 68)⟩,⟨(R u121 Z1268 121),Z4652,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2100 57),(R Z5317 u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2833 117),Z6210,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4076 u15 15) u79 79),(R Z7430 u46 46),(R u65 Z415 65)⟩,⟨(R u124 Z1435 124),(R (R Z4938 u15 15) u79 79),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2318 u46 46),Z5498,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z6492 u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4196 u87 87),(R Z7611 u64 64),(R u78 Z679 78)⟩,⟨Z1734,(R (R Z5025 u15 15) u79 79),Z1734,Z1734⟩,⟨Z2487,(R Z5724 u103 103),Z2487,Z2487⟩,⟨Z3244,Z6788,Z3244,Z3244⟩⟩,⟨⟨(R u4 Z978 4),Z4416,(R Z7791 u46 46),(R u4 Z978 4)⟩,⟨(R Z1948 u46 46),(R (R Z5142 u86 86) u103 103),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2692 u60 60),Z5856,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3488,(R Z7021 u64 64),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32561 ok32561)
