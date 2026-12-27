import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s29556 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8926117934) (lf 90117) (lf 90117)) (node (lf 3825541159) (lf 12214796342) (lf 3825541159) (lf 3825541159)) (node (lf 44535388872717) (lf 1022425977802244128) (lf 44535388872717) (lf 44535388872717)) (node (lf 139654084813030) (lf 7969930269934786052116) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 1138699) (lf 126452897726542) (lf 1138699) (lf 1138699)) (node (lf 131953274978448) (lf 8855473095452583051340) (lf 131953274978448) (lf 131953274978448)) (node (lf 135804116066455) (lf 140752723673156) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798679) (lf 855785094605373466) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 98961281417262) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136297) (lf 15436021862) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510288929) (lf 7674737324360576057356) (lf 6510288929) (lf 6510288929)) (node (lf 3178765) (lf 7674674287159932289060) (lf 3178765) (lf 3178765))) (node (node (lf 846764701211852940) (lf 7896026217641687826484) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 14161600707) (lf 124803965747212) (lf 14161600707) (lf 14161600707)) (node (lf 128108608659625) (lf 7674674275065304383502) (lf 128108608659625) (lf 128108608659625)) (node (lf 3391821) (lf 1044936275599786040) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597575) (lf 918833288956182580) (lf 1597575) (lf 1597575)) (node (lf 15637815465) (lf 918836583800078394) (lf 15637815465) (lf 15637815465)) (node (lf 5436465223) (lf 140752723410980) (lf 5436465223) (lf 5436465223)) (node (lf 141303419117745) (lf 6789122477532624715798) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 9887797105876965343236) (lf 15301640199) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550824083) (lf 117655797940302) (lf 12550824083) (lf 12550824083)) (node (lf 123709622509721) (lf 5460875833932270125068) (lf 123709622509721) (lf 123709622509721)) (node (lf 1040507) (lf 6494001599448057430048) (lf 1040507) (lf 1040507))) (node (node (lf 118209782145171) (lf 112155421147182) (lf 118209782145171) (lf 118209782145171)) (node (lf 11585104750433446281242) (lf 8486511197877514797142) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 843875) (lf 6789077437138304417806) (lf 843875) (lf 843875)) (node (lf 3277079) (lf 1153022670817132582) (lf 3277079) (lf 3277079))) (node (node (lf 1318945) (lf 9371864822732938641460) (lf 1318945) (lf 1318945)) (node (lf 56630151028807) (lf 124804099964942) (lf 56630151028807) (lf 56630151028807)) (node (lf 909355) (lf 1153029266276384782) (lf 909355) (lf 909355)) (node (lf 3391845) (lf 1044938474623041596) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1613957) (lf 12214919222) (lf 1613957) (lf 1613957)) (node (lf 11879620749) (lf 138550948364346) (lf 11879620749) (lf 11879620749)) (node (lf 132505178579145) (lf 1022424879364341808) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023669) (lf 855785094336938006) (lf 2023669) (lf 2023669))) (node (node (lf 1140973581) (lf 17046741118) (lf 1140973581) (lf 1140973581)) (node (lf 6936804533563976614036) (lf 1080990361923141710) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332555817037) (lf 7969660049559096819724) (lf 53332555817037) (lf 53332555817037)) (node (lf 1153060609606910140) (lf 7969822190140798730272) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 5973155865) (lf 15301640238) (lf 5973155865) (lf 5973155865)) (node (lf 8389107765) (lf 8486529214475047567450) (lf 8389107765) (lf 8389107765)) (node (lf 9003074085041039229092) (lf 693632414114856974) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309873) (lf 140750240481328) (lf 3309873) (lf 3309873))) (node (node (lf 55528894308389) (lf 138550545711156) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973286983) (lf 1022431474555158548) (lf 5973286983) (lf 5973286983)) (node (lf 9224444023323630321834) (lf 5903651739295679725588) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3441009) (lf 8560226106682844512324) (lf 3441009) (lf 3441009)))) (node (node (node (lf 79791760605869320014184452) (lf 13690830853) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 61026184060967) (lf 119860458373196) (lf 61026184060967) (lf 61026184060967)) (node (lf 14698602707) (lf 124807321976892) (lf 14698602707) (lf 14698602707)) (node (lf 8121131061) (lf 972859989058846742) (lf 8121131061) (lf 8121131061))) (node (node (lf 14026940557) (lf 1026943869269082208) (lf 14026940557) (lf 14026940557)) (node (lf 135802102669463) (lf 131956025983066) (lf 135802102669463) (lf 135802102669463)) (node (lf 1040481) (lf 855785093665849356) (lf 1040481) (lf 1040481)) (node (lf 141304291885296) (lf 7674728328156437577760) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 14698111123) (lf 123153356161070) (lf 14698111123) (lf 14698111123)) (node (lf 17047216310) (lf 9372026978707803340900) (lf 17047216310) (lf 17047216310)) (node (lf 8781695141208057757862) (lf 6789140487533087719438) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375425) (lf 936853188446388280) (lf 3375425) (lf 3375425))) (node (node (lf 56628540153895) (lf 8855464075059188760628) (lf 56628540153895) (lf 56628540153895)) (node (lf 15638077641) (lf 1022405086678351898) (lf 15638077641) (lf 15638077641)) (node (lf 2072813) (lf 7674638249566820237332) (lf 2072813) (lf 2072813)) (node (lf 3391869) (lf 140751447752784) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 155659) (lf 125353251864622) (lf 155659) (lf 155659)) (node (lf 7046766629) (lf 8265105215404137693238) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939109294114947084) (lf 1044959918857977888) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577312605488510992432) (lf 1153049057888632852) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5033385995) (lf 8926462030) (lf 5033385995) (lf 5033385995)) (node (lf 3557187603) (lf 14630469710) (lf 3557187603) (lf 3557187603)) (node (lf 9076770979996205891734) (lf 1044959921408114758) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783959) (lf 1153024869035114522) (lf 17114783959) (lf 17114783959))) (node (node (lf 1220629) (lf 1008905279020367918) (lf 1220629) (lf 1220629)) (node (lf 8120639513) (lf 138554572243056) (lf 8120639513) (lf 8120639513)) (node (lf 53332555735073) (lf 1153035863212032012) (lf 53332555735073) (lf 53332555735073)) (node (lf 3293453) (lf 7674692301558441803812) (lf 3293453) (lf 3293453))) (node (node (lf 103364428988556) (lf 9371765743541136310324) (lf 103364428988556) (lf 103364428988556)) (node (lf 55530505150531) (lf 1022399588314824718) (lf 55530505150531) (lf 55530505150531)) (node (lf 132506789388457) (lf 855787292823355406) (lf 132506789388457) (lf 132506789388457)) (node (lf 3342673) (lf 104466221858876) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335443) (lf 12080701492) (lf 1335443) (lf 1335443)) (node (lf 3959775267) (lf 12482887738) (lf 3959775267) (lf 3959775267)) (node (lf 53331750412365) (lf 124807321796646) (lf 53331750412365) (lf 53331750412365)) (node (lf 9445818464107209818288) (lf 7305631311597431685142) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 13758472331) (lf 16107044869) (lf 13758472331) (lf 13758472331)) (node (lf 31339638464533) (lf 1080983764853276750) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311374549144) (lf 6124958620587021942796) (lf 119311374549144) (lf 119311374549144)) (node (lf 2089211) (lf 6789194540624220913696) (lf 2089211) (lf 2089211))) (node (node (lf 963870386017198214) (lf 1035940071326973998) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105016045559963) (lf 1026938370838528086) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859747) (lf 7305586271203111387150) (lf 1859747) (lf 1859747)) (node (lf 3227941) (lf 1153030367398641702) (lf 3227941) (lf 3227941))) (node (node (lf 15100813465) (lf 1008905279020580916) (lf 15100813465) (lf 15100813465)) (node (lf 98531217821732469624815622) (lf 140747018821646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941731) (lf 8560181040999756775438) (lf 1941731) (lf 1941731)) (node (lf 3408231) (lf 936857586895552582) (lf 3408231) (lf 3408231)))) (node (node (node (lf 581639) (lf 1144014369836744758) (lf 581639) (lf 581639)) (node (lf 12684927117) (lf 8855419042361449857082) (lf 12684927117) (lf 12684927117)) (node (lf 132506252353681) (lf 124806381666352) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023651) (lf 855787293360226326) (lf 2023651) (lf 2023651))) (node (node (lf 2214731789) (lf 1035945571099918422) (lf 2214731789) (lf 2214731789)) (node (lf 9002857884217955877012) (lf 139646433427534) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1567305453124927564) (lf 6493974566855176880140) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 141304358953151) (lf 855787294031314976) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14563877015) (lf 16912449582) (lf 14563877015) (lf 14563877015)) (node (lf 1548475) (lf 9298239996915272777818) (lf 1548475) (lf 1548475)) (node (lf 1892455) (lf 6125039686479826386958) (lf 1892455) (lf 1892455)) (node (lf 3473717) (lf 936845485690978352) (lf 3473717) (lf 3473717))) (node (node (lf 11342749859) (lf 8412679166894570913844) (lf 11342749859) (lf 11342749859)) (node (lf 7047028805) (lf 140752723279892) (lf 7047028805) (lf 7047028805)) (node (lf 7584194637) (lf 6936696429023057936404) (lf 7584194637) (lf 7584194637)) (node (lf 3391859) (lf 1153049061109858372) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1646727) (lf 1026932874152804428) (lf 1646727) (lf 1646727)) (node (lf 11142328842871013457934) (lf 131955086458956) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 14698569875) (lf 124807186972732) (lf 14698569875) (lf 14698569875)) (node (lf 16980549861) (lf 6789122479731647971354) (lf 16980549861) (lf 16980549861))) (node (node (lf 7674638256168252850316) (lf 1144037459715145824) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 135802505322647) (lf 125359358771296) (lf 135802505322647) (lf 135802505322647)) (node (lf 8523571279) (lf 828739303424589836) (lf 8523571279) (lf 8523571279)) (node (lf 141304157569248) (lf 8560181050895361425440) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 120409073868947) (lf 125352379449390) (lf 120409073868947) (lf 120409073868947)) (node (lf 3825606689) (lf 9372026979807314968678) (lf 3825606689) (lf 3825606689)) (node (lf 62129454243941) (lf 7305658328797149446158) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522881) (lf 140750240546872) (lf 3522881) (lf 3522881))) (node (node (lf 88859811120682653817520134) (lf 1144013269855305780) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302231115) (lf 1022420479841370138) (lf 5302231115) (lf 5302231115)) (node (lf 8523751535) (lf 7231952420594004721684) (lf 8523751535) (lf 8523751535)) (lf 3539325)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131948911902727) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 9298122883533751631926) (lf 11342766245) (lf 11342766245)) (node (lf 114912724033677) (lf 1022418281489170468) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507191877809) (lf 7231817313704694988822) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403045515) (lf 14362386518) (lf 10403045515) (lf 10403045515)) (node (lf 12282405043) (lf 983118) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769431) (lf 1044959922079203408) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577650871) (lf 140747823874074) (lf 16577650871) (lf 16577650871))) (node (node (lf 12147925139) (lf 1135006070465789998) (lf 12147925139) (lf 12147925139)) (node (lf 833265998702641304) (lf 139654889193596) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 141302345441441) (lf 5682263785514463297550) (lf 141302345441441) (lf 141302345441441)) (node (lf 3178773) (lf 7674728330355460833316) (lf 3178773) (lf 3178773))) (node (node (lf 270363) (lf 9297996781644673400884) (lf 270363) (lf 270363)) (node (lf 11953940561512800755716) (lf 1022408384407977998) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1049465172316979368) (lf 1153024868229808142) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3293529) (lf 7969885255928744820796) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1089541) (lf 1026919680013271092) (lf 1089541) (lf 1089541)) (node (lf 1400971) (lf 1135009369000886330) (lf 1400971) (lf 1400971)) (node (lf 62128917192781) (lf 1022435873809694758) (lf 62128917192781) (lf 62128917192781)) (node (lf 958547) (lf 8560009908611962896406) (lf 958547) (lf 958547))) (node (node (lf 3154255887) (lf 983045) (lf 3154255887) (lf 3154255887)) (node (lf 93091568007182266614972436) (lf 1026943867054456910) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 51133398278171) (lf 7674485122781442850828) (lf 51133398278171) (lf 51133398278171)) (node (lf 14020088513050675347548) (lf 7969786161343779700768) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2214797335) (lf 117653516173358) (lf 2214797335) (lf 2214797335)) (node (lf 9224227824150620029082) (lf 9298239994716249522262) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 107598678076773038304280612) (lf 8559964868217642598414) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309863) (lf 1153022671488221232) (lf 3309863) (lf 3309863))) (node (node (lf 2617548835) (lf 1135006070466002996) (lf 2617548835) (lf 2617548835)) (node (lf 963880284776317062) (lf 1022405086275698708) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2056431) (lf 8560226076996030562318) (lf 2056431) (lf 2056431)) (node (lf 3359083) (lf 118760007237720) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1630343) (lf 12483354682) (lf 1630343) (lf 1630343)) (node (lf 1062952877965000868) (lf 9372080998813587701818) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 1080987069898653840) (lf 1022420481854636088) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2056403) (lf 1153024868766679062) (lf 2056403) (lf 2056403))) (node (node (lf 5436088337) (lf 1135024762768031830) (lf 5436088337) (lf 5436088337)) (node (lf 11437512781245968695334) (lf 126458199326806) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 6510305359) (lf 8560009903114404757516) (lf 6510305359) (lf 6510305359)) (node (lf 9445881521099734106302) (lf 8560136014899087638560) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12416458905) (lf 1035945568885194798) (lf 12416458905) (lf 12416458905)) (node (lf 16980091061) (lf 9372081016405773746266) (lf 16980091061) (lf 16980091061)) (node (lf 108203214782563297027211302) (lf 855771899660337166) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473719) (lf 140749300269104) (lf 3473719) (lf 3473719))) (node (node (lf 15369281699) (lf 8265123228703135580212) (lf 15369281699) (lf 15369281699)) (node (lf 13490512069) (lf 1022418280549646358) (lf 13490512069) (lf 13490512069)) (node (lf 16175177957) (lf 720657310414012436) (lf 16175177957) (lf 16175177957)) (node (lf 3375481) (lf 1153035867104346182) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1646725) (lf 1089614) (lf 1646725) (lf 1646725)) (node (lf 3288719401) (lf 8486466156383682871372) (lf 3288719401) (lf 3288719401)) (node (lf 5973401671) (lf 124807724646468) (lf 5973401671) (lf 5973401671)) (node (lf 2023543) (lf 7969714100451206758426) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 1135033558995271782) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925142) (lf 138553498501216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 712783) (lf 7969840193544191967244) (lf 712783) (lf 712783)) (node (lf 3547567) (lf 1153035864554209312) (lf 3547567) (lf 3547567))) (node (node (lf 12684894363) (lf 1135033558256893998) (lf 12684894363) (lf 12684894363)) (node (lf 175925618933792) (lf 1144052852273938552) (lf 175925618933792) (lf 175925618933792)) (node (lf 66527500754985) (lf 6936768483318561112078) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260741) (lf 1153029269094957112) (lf 3260741) (lf 3260741))) (node (node (lf 819747502366670982) (lf 112162400469046) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 14698520779) (lf 124804905271322) (lf 14698520779) (lf 14698520779)) (node (lf 7449927759) (lf 1153022669609173012) (lf 7449927759) (lf 7449927759)) (lf 3441023)))) (node (node (node (node (lf 1597573) (lf 139646903238702) (lf 1597573) (lf 1597573)) (node (lf 11879653541) (lf 1035927977907241014) (lf 11879653541) (lf 11879653541)) (node (lf 8707800064226900869260) (lf 1022431475628900388) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057660081) (lf 693636812161368086) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 13624369291) (lf 15033475168) (lf 13624369291) (lf 13624369291)) (node (lf 12550856883) (lf 1008923970718318670) (lf 12550856883) (lf 12550856883)) (node (lf 12691900403601495359512) (lf 140752723837016) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 13872496543863466033208) (lf 7674584212968361459744) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3691175955) (lf 963870381587218478) (lf 3691175955) (lf 3691175955)) (node (lf 101717040758936) (lf 8855419057754612645974) (lf 101717040758936) (lf 101717040758936)) (node (lf 140752589619360) (lf 1153002877996924942) (lf 140752589619360) (lf 140752589619360)) (node (lf 3293461) (lf 1153018272770555942) (lf 3293461) (lf 3293461))) (node (node (lf 1812127759) (lf 8043699249423435006004) (lf 1812127759) (lf 1812127759)) (node (lf 1026930679425286276) (lf 1022424877082640398) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 893027) (lf 104463134851086) (lf 893027) (lf 893027)) (node (lf 3244381) (lf 8560226102284798001212) (lf 3244381) (lf 3244381)))) (node (node (node (lf 565253) (lf 1135006071070359604) (lf 565253) (lf 565253)) (node (lf 11879669901) (lf 125356808634426) (lf 11879669901) (lf 11879669901)) (node (lf 101553901283135817486237712) (lf 140752723427366) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974899) (lf 1153012774138593302) (lf 974899) (lf 974899))) (node (node (lf 79174434898054) (lf 16912449541) (lf 79174434898054) (lf 79174434898054)) (node (lf 101716973625493) (lf 1144037459110920270) (lf 101716973625493) (lf 101716973625493)) (node (lf 137453652033690) (lf 6124985642184786214924) (lf 137453652033690) (lf 137453652033690)) (node (lf 114852565098911132447113276) (lf 6936804522011184791584) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3825410069) (lf 138546787237934) (lf 3825410069) (lf 3825410069)) (node (lf 1548349) (lf 9372081014206750490710) (lf 1548349) (lf 1548349)) (node (lf 134705812644005) (lf 6789095451536813932558) (lf 134705812644005) (lf 134705812644005)) (node (lf 3457327) (lf 1153024870511509552) (lf 3457327) (lf 3457327))) (node (node (lf 11476983971) (lf 125356405981236) (lf 11476983971) (lf 11476983971)) (node (lf 1035945575395639430) (lf 1022418280415428628) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1859755) (lf 1153049057485979662) (lf 1859755) (lf 1859755)) (node (lf 3539307) (lf 140753059168360) (lf 3539307) (lf 3539307)))) (node (node (node (lf 335889) (lf 1135009369605242938) (lf 335889) (lf 335889)) (node (lf 1062952877964951692) (lf 1035940071326990412) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 6107619411) (lf 1022435875017654328) (lf 6107619411) (lf 6107619411)) (node (lf 9224480056518695862450) (lf 140750240268310) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879456911) (lf 1080983764853276679) (lf 11879456911) (lf 11879456911)) (node (lf 105015777091751) (lf 139652339056726) (lf 105015777091751) (lf 105015777091751)) (node (lf 8523620439) (lf 6789194529629104635916) (lf 8523620439) (lf 8523620439)) (node (lf 141304359002353) (lf 972881983854805024) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 3959644179) (lf 1008926169741606958) (lf 3959644179) (lf 3959644179)) (node (lf 12819316918) (lf 1035953266674679908) (lf 12819316918) (lf 12819316918)) (node (lf 131407143297191) (lf 7969714093854136991758) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440955) (lf 7969840217733447778360) (lf 3440955) (lf 3440955))) (node (node (lf 125906229469349) (lf 9371927873127721943092) (lf 125906229469349) (lf 125906229469349)) (node (lf 14027399365) (lf 1022431474689376278) (lf 14027399365) (lf 14027399365)) (node (lf 16980484325) (lf 7674584206371291693076) (lf 16980484325) (lf 16980484325)) (node (lf 3473785) (lf 972891874896052304) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1384601) (lf 117656804573262) (lf 1384601) (lf 1384601)) (node (lf 7583703057) (lf 1008918474770874444) (lf 7583703057) (lf 7583703057)) (node (lf 119311441748119) (lf 1022431477776384068) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147447) (lf 1153012774407028762) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 138547391594616) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 15301804132) (lf 1515577) (lf 1515577)) (node (lf 6510321753) (lf 140750240186380) (lf 6510321753) (lf 6510321753)) (node (lf 3227913) (lf 1044923081460252704) (lf 3227913) (lf 3227913))) (node (node (lf 10805747853) (lf 1144052852273938478) (lf 10805747853) (lf 10805747853)) (node (lf 13356277955) (lf 1022401787203895308) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642281) (lf 6936804512115580141582) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227975) (lf 936849883737489464) (lf 3227975) (lf 3227975))) (node (node (lf 1035927981061849222) (lf 123157516910646) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981896882577490058) (lf 1022413883174158368) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7449731119) (lf 1153024868632461332) (lf 7449731119) (lf 7449731119)) (lf 123154228576263))))) (node (node (node (node (node (lf 90119) (lf 1089582) (lf 90119) (lf 90119)) (node (lf 7046766631) (lf 138550679928886) (lf 7046766631) (lf 7046766631)) (node (lf 51132727140365) (lf 1022431475360464928) (lf 51132727140365) (lf 51132727140365)) (node (lf 1974385) (lf 8560226080294565445652) (lf 1974385) (lf 1974385))) (node (node (lf 1006739467) (lf 131950321729614) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 1035940072535146572) (lf 1466419) (lf 1466419)) (node (lf 1108004270019068102) (lf 1022431477910601798) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 7986798647) (lf 7969822186842263846938) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 12080021550) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136281) (lf 138553901154406) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510223393) (lf 7969885229540465754124) (lf 6510223393) (lf 6510223393)) (node (lf 3195149) (lf 828752497564123172) (lf 3195149) (lf 3195149))) (node (node (lf 87971266199692) (lf 8043600170231632674868) (lf 87971266199692) (lf 87971266199692)) (node (lf 14161633475) (lf 1044959917515800588) (lf 14161633475) (lf 14161633475)) (node (lf 132506789404873) (lf 828740402936217614) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457357) (lf 140749837140024) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1204363) (lf 98964972617780) (lf 1204363) (lf 1204363)) (node (lf 15637881001) (lf 112162668904506) (lf 15637881001) (lf 15637881001)) (node (lf 5436465167) (lf 1022413883576811558) (lf 5436465167) (lf 5436465167)) (node (lf 9445818464107210014928) (lf 6936696430122569564182) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1207006482449645572) (lf 15301927012) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1482805) (lf 1135024762163740750) (lf 1482805) (lf 1482805)) (node (lf 123159866687688) (lf 5534662810227242549260) (lf 123159866687688) (lf 123159866687688)) (node (lf 1007707) (lf 855775199403229216) (lf 1007707) (lf 1007707))) (node (node (lf 819738705199775878) (lf 13690830894) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11585104750433446215706) (lf 8855446079352376918102) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1876195) (lf 6936651389728249266190) (lf 1876195) (lf 1876195)) (node (lf 3326231) (lf 1153024869840420902) (lf 3326231) (lf 3326231))) (node (node (lf 270353) (lf 12080234548) (lf 270353) (lf 270353)) (node (lf 56630687948871) (lf 1044959917650018318) (lf 56630687948871) (lf 56630687948871)) (node (lf 811051) (lf 7674737325460087685134) (lf 811051) (lf 811051)) (node (lf 3424613) (lf 140750105575484) (lf 3424613) (lf 3424613)))) (node (node (node (lf 122887) (lf 1026920779524898870) (lf 122887) (lf 122887)) (node (lf 15906250917) (lf 139650460008506) (lf 15906250917) (lf 15906250917)) (node (lf 132506252353741) (lf 1022425978875985968) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007267) (lf 828744800982728726) (lf 2007267) (lf 2007267))) (node (node (lf 2214731791) (lf 17046757502) (lf 2214731791) (lf 2214731791)) (node (lf 9002857885867424759972) (lf 126451891093582) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68725987057755) (lf 8559955859918876213260) (lf 68725987057755) (lf 68725987057755)) (node (lf 1139548161054703804) (lf 828750298540867616) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10268893333) (lf 15435874350) (lf 10268893333) (lf 10268893333)) (node (lf 12685107381) (lf 8855464095949909688410) (lf 12685107381) (lf 12685107381)) (node (lf 8707908163813707907236) (lf 8559982882616152113166) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3375413) (lf 1153029268558086192) (lf 3375413) (lf 3375413))) (node (node (lf 10773132748219717271556) (lf 139650057355316) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7047028807) (lf 1022435872601735188) (lf 7047028807) (lf 7047028807)) (node (lf 1941613) (lf 6051252713483388846100) (lf 1941613) (lf 1941613)) (node (lf 3457393) (lf 1153035866970128452) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1187975) (lf 13691297868) (lf 1187975) (lf 1187975)) (node (lf 61026184060943) (lf 123158993305676) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430134467) (lf 1022424880169648188) (lf 14430134467) (lf 14430134467)) (node (lf 8389566565) (lf 8560262110191096102934) (lf 8389566565) (lf 8389566565))) (node (node (lf 11879587985) (lf 1035951068658057312) (lf 11879587985) (lf 11879587985)) (node (lf 105015642841239) (lf 14630715482) (lf 105015642841239) (lf 105015642841239)) (node (lf 6107619407) (lf 7231952416195958210572) (lf 6107619407) (lf 6107619407)) (node (lf 141304291885280) (lf 882793494069411872) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 12550627467) (lf 1135030259721961518) (lf 12550627467) (lf 12550627467)) (node (lf 4094107697) (lf 1135032458745413732) (lf 4094107697) (lf 4094107697)) (node (lf 9076843046387410583718) (lf 7674584203072756809742) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408193) (lf 972881985465417784) (lf 3408193) (lf 3408193))) (node (node (lf 56628540203047) (lf 8855473082258443518004) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638143177) (lf 1022407285701640218) (lf 15638143177) (lf 15638143177)) (node (lf 1941709) (lf 1153018271562596372) (lf 1941709) (lf 1941709)) (node (lf 3416479) (lf 1153049061915164752) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548875) (lf 126452763508782) (lf 548875) (lf 548875)) (node (lf 3825606697) (lf 8486466144289054965814) (lf 3825606697) (lf 3825606697)) (node (lf 114912724082885) (lf 140752723378208) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577312605488510795824) (lf 5903651740395191353366) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9597722763) (lf 9060679758) (lf 9597722763) (lf 9597722763)) (node (lf 3959873587) (lf 15033172046) (lf 3959873587) (lf 3959873587)) (node (lf 1108004270018969750) (lf 140752723689542) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17114783927) (lf 104463940157466) (lf 17114783927) (lf 17114783927))) (node (node (lf 1243006692703223812) (lf 1026919677798285358) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 94300641405253634983526424) (lf 139654083887216) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 53332287299617) (lf 8560262104693537964044) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326221) (lf 7969840206738331500580) (lf 3326221) (lf 3326221))) (node (node (lf 103364831641740) (lf 837768491972378676) (lf 103364831641740) (lf 103364831641740)) (node (lf 11953832472922519257092) (lf 1022401787338113038) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1080992019110461640) (lf 7674692289463813898254) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3211609) (lf 140750240579644) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1597587) (lf 963869285229969460) (lf 1597587) (lf 1597587)) (node (lf 3959775243) (lf 963872580610670650) (lf 3959775243) (lf 3959775243)) (node (lf 62127843434573) (lf 1022424878693253158) (lf 62127843434573) (lf 62127843434573)) (node (lf 9445818464106941382832) (lf 7674566193072293806102) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1187981) (lf 16107217008) (lf 1187981) (lf 1187981)) (node (lf 33538661720085) (lf 119854821228622) (lf 33538661720085) (lf 33538661720085)) (node (lf 1008925627905540248) (lf 6493893502061884063756) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056411) (lf 6936768493214165762080) (lf 2056411) (lf 2056411))) (node (node (lf 963870385950048390) (lf 1080976068271767598) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015911276699) (lf 8855473100950141190230) (lf 105015911276699) (lf 105015911276699)) (node (lf 1876069) (lf 7674521152677973508110) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 855785096081768496) (lf 3260709) (lf 3260709))) (node (node (lf 15100813457) (lf 1035926877187457076) (lf 15100813457) (lf 15100813457)) (node (lf 98531217821735768226848774) (lf 140754333843470) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941707) (lf 1153030365788028942) (lf 1941707) (lf 1941707)) (node (lf 3424615) (lf 1044943977952641094) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1171591) (lf 1144014369970962486) (lf 1171591) (lf 1171591)) (node (lf 15906152589) (lf 9298140900131284402234) (lf 15906152589) (lf 15906152589)) (node (lf 1080987069898653896) (lf 1044959919931719728) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 2023635) (lf 7305757412386998288406) (lf 2023635) (lf 2023635))) (node (node (lf 3288473613) (lf 1080981567239487574) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424645268) (lf 1144052852273938510) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1567320846489067610) (lf 6789122472035066576908) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 141304358887615) (lf 7674692299359418548256) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10805780629) (lf 17046683694) (lf 10805780629) (lf 10805780629)) (node (lf 16980091067) (lf 9372026973210245202010) (lf 16980091067) (lf 16980091067)) (node (lf 57731273252903) (lf 6493974567954688507918) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359031) (lf 1153035865627951152) (lf 3359031) (lf 3359031))) (node (node (lf 99517145063587) (lf 8486466143189543338036) (lf 99517145063587) (lf 99517145063587)) (node (lf 5973352521) (lf 1022405086409916438) (lf 5973352521) (lf 5973352521)) (node (lf 8389501029) (lf 7231844334202947633172) (lf 8389501029) (lf 8389501029)) (node (lf 3424627) (lf 7969930297422576746566) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1187973) (lf 1035940073541779532) (lf 1187973) (lf 1187973)) (node (lf 11142328842871013425166) (lf 13691191372) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 981902380672499858) (lf 1044959920737026108) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980549813) (lf 855771900465643546) (lf 16980549813) (lf 16980549813))) (node (node (lf 1204243) (lf 1035953267681312868) (lf 1204243) (lf 1204243)) (node (lf 135801968320663) (lf 126458870415456) (lf 135801968320663) (lf 135801968320663)) (node (lf 745551) (lf 8560117989505461846028) (lf 745551) (lf 745551)) (node (lf 3162371) (lf 7969930276531855818784) (lf 3162371) (lf 3162371))) (node (node (lf 981886983751221386) (lf 1135032458745249838) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 175925887434800) (lf 1135033558257041510) (lf 175925887434800) (lf 175925887434800)) (node (lf 66527500755045) (lf 7674593210272011567118) (lf 66527500755045) (lf 66527500755045)) (node (lf 3547567) (lf 7674728341350577111096) (lf 3547567) (lf 3547567))) (node (node (lf 100616656707747) (lf 9372080995515052818484) (lf 100616656707747) (lf 100616656707747)) (node (lf 6107537483) (lf 124807321698330) (lf 6107537483) (lf 6107537483)) (node (lf 7584211023) (lf 7674674278363839266836) (lf 7584211023) (lf 7584211023)) (lf 3359103)))) (node (node (node (node (lf 1138821) (lf 8926461998) (lf 1138821) (lf 1138821)) (node (lf 11879653543) (lf 981884782378696758) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323533) (lf 1022420480512458788) (lf 130306155323533) (lf 130306155323533)) (node (lf 141303419347177) (lf 7305604289999667413014) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11476787339) (lf 14362402902) (lf 11476787339) (lf 11476787339)) (node (lf 12550840499) (lf 16912449614) (lf 12550840499) (lf 12550840499)) (node (lf 66526426882121) (lf 140752723771472) (lf 66526426882121) (lf 66526426882121)) (node (lf 66527500640313) (lf 1153049058291286042) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12147957909) (lf 1144013269854748718) (lf 12147957909) (lf 12147957909)) (node (lf 101717040857256) (lf 8265123247394833252438) (lf 101717040857256) (lf 101717040857256)) (node (lf 141302345375905) (lf 5903624714399380570126) (lf 141302345375905) (lf 141302345375905)) (node (lf 3195157) (lf 1044925280483508260) (lf 3195157) (lf 3195157))) (node (node (lf 2214780943) (lf 9371783757939645825076) (lf 2214780943) (lf 2214780943)) (node (lf 125907840311491) (lf 1022413881966198798) (lf 125907840311491) (lf 125907840311491)) (node (lf 1080992019110232232) (lf 882809990099271694) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3342681) (lf 1153030368875036732) (lf 3342681) (lf 3342681)))) (node (node (node (lf 106501) (lf 1035926879402246196) (lf 106501) (lf 106501)) (node (lf 12550758563) (lf 117660227125306) (lf 12550758563) (lf 12550758563)) (node (lf 62127843418129) (lf 124805710577702) (lf 62127843418129) (lf 62127843418129)) (node (lf 958515) (lf 1153009475603660822) (lf 958515) (lf 958515))) (node (node (lf 5301985295) (lf 1089656) (lf 5301985295) (lf 5301985295)) (node (lf 101716973740197) (lf 1080987063388209230) (lf 101716973740197) (lf 101716973740197)) (node (lf 104576584816600607743361050) (lf 7969633027961332547596) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14020088513050675347516) (lf 792721501521838112) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3825410071) (lf 123151745400878) (lf 3825410071) (lf 3825410071)) (node (lf 9224227824150619963546) (lf 9372026971011221946454) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 107598678076771388835266596) (lf 1153003977508569102) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326247) (lf 855787295105056816) (lf 3326247) (lf 3326247))) (node (node (lf 11208532131) (lf 117659824472116) (lf 11208532131) (lf 11208532131)) (node (lf 1035937878814244998) (lf 1022407285298987028) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1958091) (lf 1153035863346249742) (lf 1958091) (lf 1958091)) (node (lf 3391851) (lf 140751985426520) (lf 3391851) (lf 3391851)))) (node (node (node (lf 204807) (lf 1026922978548154426) (lf 204807) (lf 204807)) (node (lf 1062946280492531852) (lf 13690847308) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1080987069898621072) (lf 124807321944120) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1859795) (lf 882809990636142614) (lf 1859795) (lf 1859795))) (node (node (lf 5436219409) (lf 1144031962157006934) (lf 5436219409) (lf 5436219409)) (node (lf 11437512781245968695318) (lf 131955757547606) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 8523620443) (lf 1153009474932572172) (lf 8523620443) (lf 8523620443)) (node (lf 1153061709118619838) (lf 1153024869437767712) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 14563942553) (lf 1080981565829988398) (lf 14563942553) (lf 14563942553)) (node (lf 16980091061) (lf 8486529217773582450784) (lf 16980091061) (lf 16980091061)) (node (lf 131407277777095) (lf 7231844330904412749838) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277113) (lf 1153049059767681072) (lf 3277113) (lf 3277113))) (node (node (lf 125906229436579) (lf 8855419039062914973748) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399367) (lf 1022420479572934678) (lf 14027399367) (lf 14027399367)) (node (lf 16980517101) (lf 8560009907512451268628) (lf 16980517101) (lf 16980517101)) (node (lf 3408249) (lf 972886377337913414) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1253521) (lf 638983) (lf 1253521) (lf 1253521)) (node (lf 3288719377) (lf 8855419052257054507084) (lf 3288719377) (lf 3288719377)) (node (lf 5973401623) (lf 16845881436) (lf 5973401623) (lf 5973401623)) (node (lf 8523817079) (lf 720660608948895770) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812127763) (lf 1144040758115811430) (lf 1812127763) (lf 1812127763)) (node (lf 9076626847213796245654) (lf 139653010145376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1040471) (lf 8560136003903971360780) (lf 1040471) (lf 1040471)) (node (lf 3383707) (lf 972865486616985632) (lf 3383707) (lf 3383707))) (node (node (lf 10403094669) (lf 1135039055815114798) (lf 10403094669) (lf 10403094669)) (node (lf 1597507) (lf 124807724097604) (lf 1597507) (lf 1597507)) (node (lf 66528037642341) (lf 7674638246268285353998) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293509) (lf 7674737348549831868472) (lf 3293509) (lf 3293509))) (node (node (lf 1035920284480454790) (lf 963870381587415094) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13758980235) (lf 1044959918455324698) (lf 13758980235) (lf 13758980235)) (node (lf 7449927727) (lf 7674692292762348781588) (lf 7449927727) (lf 7449927727)) (lf 3473791)))) (node (node (node (node (lf 1138823) (lf 139647037456430) (lf 1138823) (lf 1138823)) (node (lf 12416524453) (lf 9298239977124063477814) (lf 12416524453) (lf 12416524453)) (node (lf 1062963875027697804) (lf 1022435873675477028) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 141303419314385) (lf 8559982887014198624278) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 7453250302387237781643) (lf 15033171975) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282388643) (lf 1026938369496236110) (lf 12282388643) (lf 12282388643)) (node (lf 103972048137830297584074776) (lf 127558583386204) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 13872496543862660726840) (lf 738678305993293856) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 5838921751) (lf 981884780365135918) (lf 5838921751) (lf 5838921751)) (node (lf 101716906541208) (lf 981902374564741206) (lf 101716906541208) (lf 101716906541208)) (node (lf 140752589553824) (lf 5682272792713718054926) (lf 140752589553824) (lf 140752589553824)) (node (lf 3326229) (lf 7969822193439333613606) (lf 3326229) (lf 3326229))) (node (node (lf 221207) (lf 8265060178308352278580) (lf 221207) (lf 221207)) (node (lf 1026932878448541828) (lf 1022425976594284558) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1007725) (lf 140750240202766) (lf 1007725) (lf 1007725)) (node (lf 3342685) (lf 1153035866433257532) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1155205) (lf 1135006071204577332) (lf 1155205) (lf 1155205)) (node (lf 11476967565) (lf 126456320278586) (lf 11476967565) (lf 11476967565)) (node (lf 101553901350691461298454544) (lf 140748629434406) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 811059) (lf 855780696290361366) (lf 811059) (lf 811059))) (node (node (lf 9664848006) (lf 16912523388) (lf 9664848006) (lf 9664848006)) (node (lf 134702591025317) (lf 1035953265466703950) (lf 134702591025317) (lf 134702591025317)) (node (lf 137453651968154) (lf 6789068428839538032652) (lf 137453651968154) (lf 137453651968154)) (node (lf 1153060609606975724) (lf 855785095008026656) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5972893717) (lf 14362001454) (lf 5972893717) (lf 5972893717)) (node (lf 4094124085) (lf 1008926171352268890) (lf 4094124085) (lf 4094124085)) (node (lf 128108474179749) (lf 855768601125404686) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522863) (lf 972881984928546864) (lf 3522863) (lf 3522863))) (node (node (lf 12013854883) (lf 126455917625396) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 1022420479438716948) (lf 1646665) (lf 1646665)) (node (lf 2056395) (lf 5682272796012252938260) (lf 2056395) (lf 2056395)) (node (lf 3285391) (lf 7674737355146901635140) (lf 3285391) (lf 3285391)))) (node (node (node (lf 598033) (lf 1135009369739460666) (lf 598033) (lf 598033)) (node (lf 26941189349415) (lf 1080976068271784012) (lf 26941189349415) (lf 26941189349415)) (node (lf 5839151123) (lf 124806918537272) (lf 5839151123) (lf 5839151123)) (node (lf 2007157) (lf 7674737329858134196246) (lf 2007157) (lf 2007157))) (node (node (lf 14026940559) (lf 1080983766396960858) (lf 14026940559) (lf 14026940559)) (node (lf 105015777091735) (lf 123159932829786) (lf 105015777091735) (lf 105015777091735)) (node (lf 794711) (lf 855780695619272716) (lf 794711) (lf 794711)) (node (lf 141304359002337) (lf 104464342810656) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 3959644171) (lf 119854821228590) (lf 3959644171) (lf 3959644171)) (node (lf 139650796044470) (lf 9298194966416557129828) (lf 139650796044470) (lf 139650796044470)) (node (lf 135805189808295) (lf 720654011879129102) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473723) (lf 846777891189915704) (lf 3473723) (lf 3473723))) (node (node (lf 15369412773) (lf 8486511179185817124916) (lf 15369412773) (lf 15369412773)) (node (lf 14564270277) (lf 1022435872735952918) (lf 14564270277) (lf 14564270277)) (node (lf 15906676941) (lf 1153011674492731412) (lf 15906676941) (lf 15906676941)) (node (lf 3187075) (lf 8560262142076933308496) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1646745) (lf 119855827861582) (lf 1646745) (lf 1646745)) (node (lf 11216124826914795094032) (lf 8486529206778466173004) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311441649815) (lf 1022435875822960708) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800679) (lf 6789194537325686030362) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161191059) (lf 139646903238776) (lf 14161191059) (lf 14161191059)) (node (lf 3825655861) (lf 138553766936676) (lf 3825655861) (lf 3825655861)) (node (lf 6510321745) (lf 7969876222341210996748) (lf 6510321745) (lf 6510321745)) (node (lf 3260681) (lf 140748226527264) (lf 3260681) (lf 3260681))) (node (node (lf 12684894357) (lf 7527091336166825705524) (lf 12684894357) (lf 12684894357)) (node (lf 13624713411) (lf 1022413881831981068) (lf 13624713411) (lf 13624713411)) (node (lf 108807456308923179341512744) (lf 855785093800067086) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3260743) (lf 1153035866164822072) (lf 3260743) (lf 3260743))) (node (node (lf 1384489) (lf 125356540198966) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 1022418281220735008) (lf 1679437) (lf 1679437)) (node (lf 16175194343) (lf 104463537504276) (lf 16175194343) (lf 16175194343)) (lf 98964972404782))))) (node (node (node (node (node (lf 155655) (lf 1105966) (lf 155655) (lf 155655)) (node (lf 3288670245) (lf 139650191573046) (lf 3288670245) (lf 3288670245)) (node (lf 51132458639373) (lf 1022435873407041568) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129454063665) (lf 1153035863748902932) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1812045835) (lf 131950455947342) (lf 1812045835) (lf 1812045835)) (node (lf 3691421747) (lf 1144026463994839116) (lf 3691421747) (lf 3691421747)) (node (lf 972895731106496662) (lf 1022435875957178438) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7986667575) (lf 1153022670011826202) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 963869282075574318) (lf 14161240211) (lf 14161240211)) (node (lf 8120639541) (lf 139653412798566) (lf 8120639541) (lf 8120639541)) (node (lf 53332555800657) (lf 7969930265536739541004) (lf 53332555800657) (lf 53332555800657)) (node (lf 3244301) (lf 8560118002699601379364) (lf 3244301) (lf 3244301))) (node (node (lf 103364831690900) (lf 8264961099116549947444) (lf 103364831690900) (lf 103364831690900)) (node (lf 8338874188302428700867) (lf 140752723214348) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132506789404841) (lf 8560117990604973473806) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211601) (lf 1153049060304551992) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335435) (lf 12080685108) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 8043699252721969889338) (lf 1400875) (lf 1400875)) (node (lf 5302181903) (lf 1022418281623388198) (lf 5302181903) (lf 5302181903)) (node (lf 9445818464107210014896) (lf 855771900197208086) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1207006482650996740) (lf 15436128358) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 33538930286629) (lf 1144031961552699470) (lf 33538930286629) (lf 33538930286629)) (node (lf 1008925627905540248) (lf 5903597691702104670220) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1007675) (lf 7674593220167616217120) (lf 1007675) (lf 1007675))) (node (node (lf 963853893275631750) (lf 981896874993221678) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11585104749883086422042) (lf 9371954913417183887446) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1892579) (lf 855766402102116366) (lf 1892579) (lf 1892579)) (node (lf 3178789) (lf 104464745463846) (lf 3178789) (lf 3178789))) (node (node (lf 794657) (lf 963869282075787316) (lf 794657) (lf 794657)) (node (lf 98530627489893313900199942) (lf 140747018625038) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 109412288176133264657432618) (lf 7969885230639977381902) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3457381) (lf 1153049060572987452) (lf 3457381) (lf 3457381)))) (node (node (node (lf 188423) (lf 1135007170581987382) (lf 188423) (lf 188423)) (node (lf 12685025421) (lf 9298122885732774887482) (lf 12685025421) (lf 12685025421)) (node (lf 123709085556881) (lf 1022431476434206768) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007251) (lf 8560117995003019984918) (lf 2007251) (lf 2007251))) (node (node (lf 3288473615) (lf 1008923973335646294) (lf 3288473615) (lf 3288473615)) (node (lf 9002857885867424759956) (lf 1135039055815114830) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 68725718605901) (lf 5903633720499123699724) (lf 68725718605901) (lf 68725718605901)) (node (lf 2089087) (lf 8560118000500578123808) (lf 2089087) (lf 2089087))) (node (node (lf 10805780631) (lf 16107044910) (lf 10805780631) (lf 10805780631)) (node (lf 12685107381) (lf 8855473103149164445786) (lf 12685107381) (lf 12685107381)) (node (lf 9003056068993060733092) (lf 1153006176531857422) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3391797) (lf 1153030368069730352) (lf 3391797) (lf 3391797))) (node (node (lf 10773348921001831055364) (lf 8043744285419708792884) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5436416069) (lf 124804502618132) (lf 5436416069) (lf 5436416069)) (node (lf 7584194661) (lf 6493974571253223391252) (lf 7584194661) (lf 7584194661)) (node (lf 3482023) (lf 8560262135479863541828) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1253511) (lf 13690830855) (lf 1253511) (lf 1253511)) (node (lf 11142049619144025096206) (lf 125358016593996) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 14430134419) (lf 1022425979681292348) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 1153049058022850582) (lf 8389566517) (lf 8389566517))) (node (node (lf 14027071633) (lf 1135030260326170720) (lf 14027071633) (lf 14027071633)) (node (lf 100617327796375) (lf 138553095848026) (lf 100617327796375) (lf 100617327796375)) (node (lf 8523571287) (lf 7674674273965792755724) (lf 8523571287) (lf 8523571287)) (node (lf 1157564759124345056) (lf 8560172043696106668064) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 14698111115) (lf 1035953265466703918) (lf 14698111115) (lf 14698111115)) (node (lf 4094107681) (lf 1144039658134372452) (lf 4094107681) (lf 4094107681)) (node (lf 9076870067985174806694) (lf 8560027918612425900046) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440961) (lf 104465953423416) (lf 3440961) (lf 3440961))) (node (node (lf 88858040197222780681601030) (lf 9371981916323250487348) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8560262142083443769540) (lf 1022413882771505178) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1957999) (lf 6936804515414115024916) (lf 1957999) (lf 1957999)) (node (lf 3441021) (lf 140751984623704) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 286739) (lf 131948911902725) (lf 286739) (lf 286739)) (node (lf 7046832169) (lf 8855401025763917086774) (lf 7046832169) (lf 7046832169)) (node (lf 114912724082829) (lf 1022408385884373028) (lf 114912724082829) (lf 114912724082829)) (node (lf 141303419363537) (lf 6493947550754970746902) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10403029131) (lf 138547525812302) (lf 10403029131) (lf 10403029131)) (node (lf 3959840803) (lf 15301640270) (lf 3959840803) (lf 3959840803)) (node (lf 1108003719927611542) (lf 1022435876628267088) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577781975) (lf 140750240301082) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182836929063844724740) (lf 1035926877187244078) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107974313) (lf 16912449656) (lf 101717107974313) (lf 101717107974313)) (node (lf 141302345441489) (lf 140746884349964) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162383) (lf 1153024869706203172) (lf 3162383) (lf 3162383))) (node (node (lf 2214813719) (lf 102266661453876) (lf 2214813719) (lf 2214813719)) (node (lf 97926681079912863791333380) (lf 1022405085873045518) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1080992019110461608) (lf 846754801445732366) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3227993) (lf 8560172059089269456956) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1597603) (lf 981883683739484212) (lf 1597603) (lf 1597603)) (node (lf 1400995) (lf 1080966172667134010) (lf 1400995) (lf 1400995)) (node (lf 62128917192783) (lf 1022425978204897318) (lf 62128917192783) (lf 62128917192783)) (node (lf 9445818463007429755056) (lf 7969714098252183502870) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1679501) (lf 16107044871) (lf 1679501) (lf 1679501)) (node (lf 93091568025198314593337380) (lf 1135026961187029070) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123159866572952) (lf 6789041407241773760524) (lf 123159866572952) (lf 123159866572952)) (node (lf 2056379) (lf 855780696961450016) (lf 2056379) (lf 2056379))) (node (node (lf 1253401) (lf 1135019264605519918) (lf 1253401) (lf 1253401)) (node (lf 105015911211163) (lf 1035945570093285462) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731139018789) (lf 7969669057857863204878) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309861) (lf 7674674293757002055728) (lf 3309861) (lf 3309861))) (node (node (lf 123156108083344) (lf 1080962874132250676) (lf 123156108083344) (lf 123156108083344)) (node (lf 127008023060679) (lf 1022399588717477908) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941675) (lf 7969930266636251168782) (lf 1941675) (lf 1941675)) (node (lf 3457383) (lf 114361960726608) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1237127) (lf 102263641718842) (lf 1237127) (lf 1237127)) (node (lf 15906349197) (lf 9298185936127558189114) (lf 15906349197) (lf 15906349197)) (node (lf 1008921229187940496) (lf 140752723509296) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023603) (lf 7969840199041750106134) (lf 2023603) (lf 2023603))) (node (node (lf 5435957261) (lf 1080981567373705302) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 119861129461846) (lf 1499191) (lf 1499191)) (node (lf 1567320846489067596) (lf 855771899526119436) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 140204310388927) (lf 7969840204539308245024) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12416393365) (lf 981902372551442478) (lf 12416393365) (lf 12416393365)) (node (lf 16980091067) (lf 1135026961187274842) (lf 16980091067) (lf 16980091067)) (node (lf 108203214782563847118798918) (lf 6789122473134578204686) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408183) (lf 972874282710007856) (lf 3408183) (lf 3408183))) (node (node (lf 125905424130211) (lf 963869284357554228) (lf 125905424130211) (lf 125905424130211)) (node (lf 7047094345) (lf 1022407285433204758) (lf 7047094345) (lf 7047094345)) (node (lf 7315693645) (lf 7674566191972782178324) (lf 7315693645) (lf 7315693645)) (node (lf 3539315) (lf 936857580318883910) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1253509) (lf 1144026464598868044) (lf 1253509) (lf 1253509)) (node (lf 11142328842320922066958) (lf 138552156323916) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1761367) (lf 140752723607612) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 7231844337501482516506) (lf 16443547829) (lf 16443547829))) (node (node (lf 1543675923) (lf 125352379449351) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 131956428636256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1040475) (lf 1153022669072302092) (lf 1040475) (lf 1040475)) (node (lf 3293443) (lf 936836689597956128) (lf 3293443) (lf 3293443))) (node (node (lf 10805797013) (lf 1080990361923141678) (lf 10805797013) (lf 10805797013)) (node (lf 175925887434784) (lf 9372081023002843512934) (lf 175925887434784) (lf 175925887434784)) (node (lf 66528037642343) (lf 1153012773601722382) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195205) (lf 882806688208945208) (lf 3195205) (lf 3195205))) (node (node (lf 127005875314855) (lf 102266795671606) (lf 127005875314855) (lf 127005875314855)) (node (lf 6107553867) (lf 1022424877887946778) (lf 6107553867) (lf 6107553867)) (node (lf 7584210991) (lf 7969822183543728963604) (lf 7584210991) (lf 7584210991)) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 138547391594542) (lf 1204357) (lf 1204357)) (node (lf 12416524455) (lf 8486529194683838267446) (lf 12416524455) (lf 12416524455)) (node (lf 1062963875027697860) (lf 1022424878559035428) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507057856721) (lf 7674539171474529533974) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13624270987) (lf 14630838362) (lf 13624270987) (lf 13624270987)) (node (lf 12148170915) (lf 17046683726) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882073) (lf 124809066020952) (lf 66526426882073) (lf 66526426882073)) (node (lf 13872496543863466164312) (lf 6789140497428692369440) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 810731505810817156) (lf 100060793061422) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717040857240) (lf 8412697199984778100822) (lf 101717040857240) (lf 101717040857240)) (node (lf 140752589619408) (lf 7305577264003856629774) (lf 140752589619408) (lf 140752589619408)) (node (lf 3227925) (lf 6789194543922755797030) (lf 3227925) (lf 3227925))) (node (node (lf 270359) (lf 918833285265195060) (lf 270359) (lf 270359)) (node (lf 918844288368394372) (lf 1022418280012775438) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1080992018976014504) (lf 891817189354029070) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3359067) (lf 7969930291925018607676) (lf 3359067) (lf 3359067)))) (node (node (node (lf 172037) (lf 1080962875541815348) (lf 172037) (lf 172037)) (node (lf 12550758539) (lf 119859250413626) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192721) (lf 1044959919260631078) (lf 62128917192721) (lf 62128917192721)) (node (lf 974947) (lf 7674584207470803320854) (lf 974947) (lf 974947))) (node (node (lf 81605370723237347941498886) (lf 983047) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103916265447589) (lf 123153356161102) (lf 103916265447589) (lf 103916265447589)) (node (lf 120410684874907) (lf 8559928838321111941132) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020088513050675216444) (lf 8560081971703559094304) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 5972893719) (lf 131948912164910) (lf 5972893719) (lf 5972893719)) (node (lf 9224218816401005428890) (lf 1135024762164019286) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 130307766132933) (lf 5903651735997144842254) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359023) (lf 7674692308155511570480) (lf 3359023) (lf 3359023))) (node (node (lf 11476967587) (lf 119858847760436) (lf 11476967587) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 1022408384810631188) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958059) (lf 1153040261392826382) (lf 1958059) (lf 1958059)) (node (lf 3441003) (lf 127556100358236) (lf 3441003) (lf 3441003)))) (node (node (node (lf 598023) (lf 1080966174076698682) (lf 598023) (lf 598023)) (node (lf 1062952877965000844) (lf 981896874993238092) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 8855446076609772716176) (lf 1022424879901212728) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1859763) (lf 936853186164686870) (lf 1859763) (lf 1859763))) (node (node (lf 9731956877) (lf 1008926172358901850) (lf 9731956877) (lf 9731956877)) (node (lf 11437512780695877238806) (lf 14362280022) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 794715) (lf 7674584201973245181964) (lf 794715) (lf 794715)) (node (lf 1153061709118554302) (lf 882809991307231264) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 14564139161) (lf 117655797940270) (lf 14564139161) (lf 14564139161)) (node (lf 2072765) (lf 8855464099248444571744) (lf 2072765) (lf 2072765)) (node (lf 131407277777063) (lf 7305631307199385174030) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359035) (lf 855787295641927736) (lf 3359035) (lf 3359035))) (node (node (lf 12148088997) (lf 981883682867068980) (lf 12148088997) (lf 12148088997)) (node (lf 14564270279) (lf 1022424877619511318) (lf 14564270279) (lf 14564270279)) (node (lf 16175177933) (lf 6789140490831622602772) (lf 16175177933) (lf 16175177933)) (node (lf 3424633) (lf 8560262136579375169606) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1384593) (lf 1105998) (lf 1384593) (lf 1384593)) (node (lf 7583703087) (lf 9298140910026889052236) (lf 7583703087) (lf 7583703087)) (node (lf 48934106488855) (lf 127558584090728) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 8560009910810986151962) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 1144040758250029158) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 126459138850916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1040463) (lf 1153024868095590412) (lf 1040463) (lf 1040463)) (node (lf 3178761) (lf 8560262115688654241824) (lf 3178761) (lf 3178761))) (node (node (lf 12684845205) (lf 1144046255204073518) (lf 12684845205) (lf 12684845205)) (node (lf 4765294659) (lf 1022395190134030348) (lf 4765294659) (lf 4765294659)) (node (lf 66527500738633) (lf 792711605917188110) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342661) (lf 1153030368606601272) (lf 3342661) (lf 3342661))) (node (node (lf 8486322021408760414342) (lf 100063611830326) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698504387) (lf 1022407286104293408) (lf 14698504387) (lf 14698504387)) (node (lf 8523735119) (lf 7969840197942238478356) (lf 8523735119) (lf 8523735119)) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 819754097153851444) (lf 1204359) (lf 1204359)) (node (lf 15637749925) (lf 1135007169977974838) (lf 15637749925) (lf 15637749925)) (node (lf 1062962225558880396) (lf 124805576359972) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 141303419314353) (lf 1153006177068728342) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1155085) (lf 15033491552) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 1035945568885194830) (lf 12282388627) (lf 12282388627)) (node (lf 12691900407449987383320) (lf 17181728860) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 13872496542763149099064) (lf 8560027928508030550048) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 84023517546404981246148614) (lf 12482723886) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1531963) (lf 9298140915524447191126) (lf 1531963) (lf 1531963)) (node (lf 1153045214162190496) (lf 5903633721598635327502) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3162391) (lf 828753597075750950) (lf 3162391) (lf 3162391))) (node (node (lf 221199) (lf 8486421107193269551156) (lf 221199) (lf 221199)) (node (lf 1026932878649892996) (lf 1022431474152505358) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 892971) (lf 7305793436785970806798) (lf 892971) (lf 892971)) (node (lf 3318163) (lf 972880879779774524) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1220741) (lf 1144013270325116980) (lf 1220741) (lf 1220741)) (node (lf 12684976269) (lf 131953878499386) (lf 12684976269) (lf 12684976269)) (node (lf 101553901350691461164236816) (lf 1022418282294476848) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 679987) (lf 1153018271696814102) (lf 679987) (lf 679987))) (node (node (lf 9597698182) (lf 16912449543) (lf 9597698182) (lf 9597698182)) (node (lf 134702591025301) (lf 1080989262411497550) (lf 134702591025301) (lf 134702591025301)) (node (lf 1126020317460381850) (lf 7231790286609372577804) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 9445872513900345131196) (lf 7231952427191074488352) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3825475609) (lf 14630469678) (lf 3825475609) (lf 3825475609)) (node (lf 8389107771) (lf 9298167939321234718810) (lf 8389107771) (lf 8389107771)) (node (lf 134705543946405) (lf 7231817309306648477710) (lf 134705543946405) (lf 134705543946405)) (node (lf 3211569) (lf 104465416552496) (lf 3211569) (lf 3211569))) (node (node (lf 8338730055520019054755) (lf 131953475846196) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899528773) (lf 1022424877485293588) (lf 4899528773) (lf 4899528773)) (node (lf 2056363) (lf 5903633724897170210836) (lf 2056363) (lf 2056363)) (node (lf 3375473) (lf 8560181070686570725444) (lf 3375473) (lf 3375473)))) (node (node (node (lf 598041) (lf 1144016568860000314) (lf 598041) (lf 598041)) (node (lf 26941189349391) (lf 112158239735884) (lf 26941189349391) (lf 26941189349391)) (node (lf 6107586627) (lf 1044959920468590648) (lf 6107586627) (lf 6107586627)) (node (lf 8389599349) (lf 891795195766030358) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805715085) (lf 119855828107354) (lf 10805715085) (lf 10805715085)) (node (lf 135802505339063) (lf 125358956118106) (lf 135802505339063) (lf 135802505339063)) (node (lf 8523620431) (lf 7674638245168773726220) (lf 8523620431) (lf 8523620431)) (node (lf 141304358904033) (lf 140750240350240) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 6107389979) (lf 1135026961187029038) (lf 6107389979) (lf 6107389979)) (node (lf 139650796044470) (lf 9371981942711529554020) (lf 139650796044470) (lf 139650796044470)) (node (lf 9076870068535266394310) (lf 8560009904213916385294) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522875) (lf 8560136028093227171896) (lf 3522875) (lf 3522875))) (node (node (lf 8412526037914533249156) (lf 9371954894725486215220) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012101) (lf 124804636835862) (lf 15638012101) (lf 15638012101)) (node (lf 1941733) (lf 6789194534027151147028) (lf 1941733) (lf 1941733)) (node (lf 3219847) (lf 1153040265822011472) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1646761) (lf 123154362794062) (lf 1646761) (lf 1646761)) (node (lf 16174686377) (lf 8855464088253328293964) (lf 16174686377) (lf 16174686377)) (node (lf 135804250415255) (lf 124807723843652) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800663) (lf 6936768489915630878746) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403111059) (lf 1144052852743716988) (lf 10403111059) (lf 10403111059)) (node (lf 66524279136309) (lf 139653278580836) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510321697) (lf 8560172032700990390284) (lf 6510321697) (lf 6510321697)) (node (lf 3293449) (lf 1153049058693939232) (lf 3293449) (lf 3293449))) (node (node (lf 12684894349) (lf 819754093462863924) (lf 12684894349) (lf 12684894349)) (node (lf 14161584323) (lf 1022424876948422668) (lf 14161584323) (lf 14161584323)) (node (lf 108807751456828358694338600) (lf 7231952417295469838350) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3293511) (lf 972878680756518968) (lf 3293511) (lf 3293511))) (node (node (lf 2751782949) (lf 126456051843126) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921869) (lf 1022420480244023328) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114734831) (lf 140750240251924) (lf 17114734831) (lf 17114734831)) (lf 102263507337262))))) (node (node (node (node (node (lf 548871) (lf 117656670355502) (lf 548871) (lf 548871)) (node (lf 3825541157) (lf 8043744286519220420662) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939109294114947140) (lf 124805307924512) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13577312605488510992464) (lf 140747421220884) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1812062219) (lf 8053702661) (lf 1812062219) (lf 1812062219)) (node (lf 3959857203) (lf 14362001486) (lf 3959857203) (lf 3959857203)) (node (lf 1108004270019068054) (lf 124807858061382) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17114783975) (lf 8560136011600552755226) (lf 17114783975) (lf 17114783975))) (node (node (lf 7748434236364146507923) (lf 981883680853491758) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639529) (lf 16107110512) (lf 8120639529) (lf 8120639529)) (node (lf 53332555800609) (lf 8560226075896518934540) (lf 53332555800609) (lf 53332555800609)) (node (lf 3260685) (lf 1153022670682914852) (lf 3260685) (lf 3260685))) (node (node (lf 103364831690892) (lf 9297978767246163886132) (lf 103364831690892) (lf 103364831690892)) (node (lf 1613893) (lf 1022398488803180558) (lf 1613893) (lf 1613893)) (node (lf 132506789388489) (lf 1153022669206519822) (lf 132506789388489) (lf 132506789388489)) (node (lf 3244369) (lf 936853188714823740) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597579) (lf 12080021511) (lf 1597579) (lf 1597579)) (node (lf 3959808043) (lf 9298077849736501100602) (lf 3959808043) (lf 3959808043)) (node (lf 1712209) (lf 1022420480646676518) (lf 1712209) (lf 1712209)) (node (lf 8892402629997261095088) (lf 7231844335302459260950) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1155211) (lf 15436144742) (lf 1155211) (lf 1155211)) (node (lf 33538930286613) (lf 1008926169741606990) (lf 33538930286613) (lf 33538930286613)) (node (lf 123159866687640) (lf 6051171644292049518604) (lf 123159866687640) (lf 123159866687640)) (node (lf 2072827) (lf 1153012774809681952) (lf 2072827) (lf 2072827))) (node (node (lf 7896026202252887867526) (lf 1008918473160097838) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105016045559987) (lf 8486529212276024311894) (lf 105016045559987) (lf 105016045559987)) (node (lf 1859779) (lf 7231799294908138962958) (lf 1859779) (lf 1859779)) (node (lf 3195173) (lf 140750240399398) (lf 3195173) (lf 3195173))) (node (node (lf 6509830161) (lf 981883680853704756) (lf 6509830161) (lf 6509830161)) (node (lf 98531217785703672605851654) (lf 140752723230734) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958125) (lf 891790797719519246) (lf 1958125) (lf 1958125)) (node (lf 3359079) (lf 140750643249220) (lf 3359079) (lf 3359079)))) (node (node (node (lf 319495) (lf 1135007170716205110) (lf 319495) (lf 319495)) (node (lf 15906250893) (lf 8265123232001670463546) (lf 15906250893) (lf 15906250893)) (node (lf 132506252353737) (lf 1022435874480783408) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007219) (lf 1153022669743390742) (lf 2007219) (lf 2007219))) (node (node (lf 5435957263) (lf 1026938371845161046) (lf 5435957263) (lf 5435957263)) (node (lf 9002839869819446395028) (lf 138546787582030) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 68725987057741) (lf 6051252709085342334988) (lf 68725987057741) (lf 68725987057741)) (node (lf 1720444884832141422) (lf 1153022670414479392) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12416393367) (lf 983086) (lf 12416393367) (lf 12416393367)) (node (lf 139100906021045) (lf 1035947769116541018) (lf 139100906021045) (lf 139100906021045)) (node (lf 9003074083391570215076) (lf 6051252710184853962766) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424565) (lf 7969930285327948841008) (lf 3424565) (lf 3424565))) (node (node (lf 88255274414891845003001860) (lf 8265105214304626065460) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286981) (lf 1044959918052671508) (lf 5973286981) (lf 5973286981)) (node (lf 8389533805) (lf 6789122476433113088020) (lf 8389533805) (lf 8389533805)) (node (lf 3359091) (lf 140750642446404) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1384583) (lf 13691314252) (lf 1384583) (lf 1384583)) (node (lf 11142328842871013457958) (lf 126457528238156) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 14698569923) (lf 1022435875286089788) (lf 14698569923) (lf 14698569923)) (node (lf 7852564533) (lf 6493974574551758274586) (lf 7852564533) (lf 7852564533))) (node (node (lf 14027202705) (lf 1135030260460388448) (lf 14027202705) (lf 14027202705)) (node (lf 105015642742935) (lf 139652607492186) (lf 105015642742935) (lf 105015642742935)) (node (lf 745559) (lf 7969822179145682452492) (lf 745559) (lf 745559)) (node (lf 141304291786976) (lf 7674737335355692335136) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 14698373275) (lf 1080989262411497518) (lf 14698373275) (lf 14698373275)) (node (lf 4094042145) (lf 9298240003512342544486) (lf 4094042145) (lf 4094042145)) (node (lf 1908841) (lf 1153011674090078222) (lf 1908841) (lf 1908841)) (node (lf 3473729) (lf 1044939579503476792) (lf 3473729) (lf 3473729))) (node (node (lf 88859811084653856798556166) (lf 1135006070466347060) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 1022418280818081818) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 855785094202720276) (lf 7584211047) (lf 7584211047)) (node (lf 3473789) (lf 140753058463836) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 548883) (lf 131950321729582) (lf 548883) (lf 548883)) (node (lf 7046897705) (lf 963870383869182006) (lf 7046897705) (lf 7046897705)) (node (lf 130306155323589) (lf 1022413883442593828) (lf 130306155323589) (lf 130306155323589)) (node (lf 141303419363505) (lf 855768601662275606) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 13624254603) (lf 139647037456462) (lf 13624254603) (lf 13624254603)) (node (lf 3959840787) (lf 16107044942) (lf 3959840787) (lf 3959840787)) (node (lf 1777753) (lf 124808529150032) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 1153035864151556122) (lf 16577781943) (lf 16577781943))) (node (node (lf 1243022086067363844) (lf 1080962874132037678) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 101717107974297) (lf 17046683768) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622460577) (lf 1153049057351761932) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244303) (lf 104464611246116) (lf 3244303) (lf 3244303))) (node (node (lf 2214813711) (lf 8043618184630142189620) (lf 2214813711) (lf 2214813711)) (node (lf 11953940559313576148996) (lf 1022407284896333838) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8855486620552901755048) (lf 8560136005003482988558) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3277145) (lf 1153029269363392572) (lf 3277145) (lf 3277145)))) (node (node (node (lf 7158066364012550996100) (lf 1008905281637974068) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1532075) (lf 102262635085882) (lf 1532075) (lf 1532075)) (node (lf 62127843434513) (lf 1022431475763118118) (lf 62127843434513) (lf 62127843434513)) (node (lf 974965) (lf 720658409925640214) (lf 974965) (lf 974965))) (node (node (lf 1171471) (lf 16107233392) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 1144034160575987790) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6241869851) (lf 7305550241306580729868) (lf 6241869851) (lf 6241869851)) (node (lf 2072701) (lf 7674638256163890004000) (lf 2072701) (lf 2072701))) (node (node (lf 1677910037) (lf 639022) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150620029098) (lf 9298194958719975735382) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 107598678076773038304280644) (lf 675618015605342222) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227943) (lf 8560118009296671146032) (lf 3227943) (lf 3227943))) (node (node (lf 1335331) (lf 98964100202548) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 1022401787740766228) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958115) (lf 936826793993306126) (lf 1958115) (lf 1958115)) (node (lf 3309929) (lf 140751448555600) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1368199) (lf 12483338298) (lf 1368199) (lf 1368199)) (node (lf 846773498378748044) (lf 9372026955618059157562) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 1080978823225868432) (lf 140754334122032) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2056419) (lf 8560136009401529499670) (lf 2056419) (lf 2056419))) (node (node (lf 3288604689) (lf 117656804851798) (lf 3288604689) (lf 3288604689)) (node (lf 31339772698647) (lf 125358687682646) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510305367) (lf 7674566187574735667212) (lf 6510305367) (lf 6510305367)) (node (lf 1153061709118619886) (lf 846764697050382368) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 14563877013) (lf 1008923970718318638) (lf 14563877013) (lf 14563877013)) (node (lf 1548469) (lf 1144034160576233562) (lf 1548469) (lf 1548469)) (node (lf 108203214782563847118798886) (lf 6936696425724523053070) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424567) (lf 1153040263674527792) (lf 3424567) (lf 3424567))) (node (node (lf 12148056227) (lf 9298122882434240004148) (lf 12148056227) (lf 12148056227)) (node (lf 7047159881) (lf 1022413882503069718) (lf 7047159881) (lf 7047159881)) (node (lf 8389501005) (lf 7969714097152671875092) (lf 8389501005) (lf 8389501005)) (node (lf 3252619) (lf 8560226107782356140102) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1384581) (lf 638981) (lf 1384581) (lf 1384581)) (node (lf 1450033) (lf 139651667968076) (lf 1450033) (lf 1450033)) (node (lf 48934106587159) (lf 140754334220348) (lf 48934106587159) (lf 48934106587159)) (node (lf 138554908639412) (lf 7674566195271317061658) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1812111379) (lf 126452763656294) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 15033368672) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8523538511) (lf 7674692288364302270476) (lf 8523538511) (lf 8523538511)) (node (lf 3416479) (lf 8560226086891635212320) (lf 3416479) (lf 3416479))) (node (node (lf 10805797005) (lf 126451891093550) (lf 10805797005) (lf 10805797005)) (node (lf 175925887369248) (lf 1135039055815180400) (lf 175925887369248) (lf 175925887369248)) (node (lf 66527500755017) (lf 6789194530728616263694) (lf 66527500755017) (lf 66527500755017)) (node (lf 3227973) (lf 8560172056890246201400) (lf 3227973) (lf 3227973))) (node (node (lf 127005875298467) (lf 918834384776822838) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758980291) (lf 1022431474957811738) (lf 13758980291) (lf 13758980291)) (node (lf 8523735143) (lf 8560117993903508357140) (lf 8523735143) (lf 8523735143)) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 138547525812270) (lf 1335429) (lf 1335429)) (node (lf 15637749927) (lf 8855464076158700388406) (lf 15637749927) (lf 15637749927)) (node (lf 936861435992506508) (lf 1022425978070679588) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 141303419347153) (lf 7969687076654419230742) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 11476885643) (lf 15033171973) (lf 11476885643) (lf 11476885643)) (node (lf 12148170899) (lf 981902372551442510) (lf 12148170899) (lf 12148170899)) (node (lf 12691792317210438467608) (lf 1044959922616074328) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 13872496543863466164280) (lf 6936714450018637217824) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1237015) (lf 12214255662) (lf 1237015) (lf 1237015)) (node (lf 833265998702641304) (lf 8486484176279750525014) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123709555343520) (lf 7674512145478718750734) (lf 123709555343520) (lf 123709555343520)) (node (lf 3277077) (lf 8560081975002093977638) (lf 3277077) (lf 3277077))) (node (node (lf 270351) (lf 112162266251316) (lf 270351) (lf 270351)) (node (lf 8412634141899923931268) (lf 1022420479036063758) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909421) (lf 936853185627815950) (lf 909421) (lf 909421)) (node (lf 3195229) (lf 936852082760745020) (lf 3195229) (lf 3195229)))) (node (node (node (lf 303109) (lf 98964972961844) (lf 303109) (lf 303109)) (node (lf 11879669925) (lf 123157785346106) (lf 11879669925) (lf 11879669925)) (node (lf 101553310987325458780586000) (lf 140748629237798) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974931) (lf 7305658333195195957270) (lf 974931) (lf 974931))) (node (node (lf 79174434898054) (lf 1106040) (lf 79174434898054) (lf 79174434898054)) (node (lf 103916265447573) (lf 1135030259721961550) (lf 103916265447573) (lf 103916265447573)) (node (lf 137453652033738) (lf 1152999579327774732) (lf 137453652033738) (lf 137453652033738)) (node (lf 14020088513050138345532) (lf 1153018272367902752) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 2214797333) (lf 8053702702) (lf 2214797333) (lf 2214797333)) (node (lf 9224227823600260169882) (lf 1144031961552978006) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 134705812644037) (lf 6493947546356924235790) (lf 134705812644037) (lf 134705812644037)) (node (lf 3408175) (lf 8560136023695180660784) (lf 3408175) (lf 3408175))) (node (node (lf 12013838499) (lf 123157382692916) (lf 12013838499) (lf 12013838499)) (node (lf 1035945575462789254) (lf 1022413882368851988) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1859787) (lf 140747018567694) (lf 1859787) (lf 1859787)) (node (lf 3457387) (lf 17181425756) (lf 3457387) (lf 3457387)))) (node (node (node (lf 204817) (lf 102263507845178) (lf 204817) (lf 204817)) (node (lf 1062952877562298508) (lf 1026932871938031692) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1728595) (lf 1022431476971077688) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 104463671722006) (lf 1728691) (lf 1728691))) (node (node (lf 10805715087) (lf 1035947770123173978) (lf 10805715087) (lf 10805715087)) (node (lf 105015777091763) (lf 138552827412566) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510272591) (lf 7674593209172499939340) (lf 6510272591) (lf 6510272591)) (node (lf 1148555360443678910) (lf 936853186835775520) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1269787) (lf 1135024762163740718) (lf 1269787) (lf 1269787)) (node (lf 140200551866551) (lf 8855473106447699329120) (lf 140200551866551) (lf 140200551866551)) (node (lf 128108608413863) (lf 7674566188674247294990) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391803) (lf 7674692312553558081592) (lf 3391803) (lf 3391803))) (node (node (lf 15369314469) (lf 9298140896832749518900) (lf 15369314469) (lf 15369314469)) (node (lf 15638012103) (lf 1022425977131155478) (lf 15638012103) (lf 15638012103)) (node (lf 1974509) (lf 7231862348601457147924) (lf 1974509) (lf 1974509)) (node (lf 3449251) (lf 1153049061244076102) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1646737) (lf 117656670355534) (lf 1646737) (lf 1646737)) (node (lf 7583703081) (lf 8412724216084984234060) (lf 7583703081) (lf 7583703081)) (node (lf 5839052823) (lf 1022425980218163268) (lf 5839052823) (lf 5839052823)) (node (lf 8121147479) (lf 1153009475872096282) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 1135039056419192944) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 131956697071716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 104463000633356) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 1153040262600785952) (lf 3211529) (lf 3211529))) (node (node (lf 12684845197) (lf 138546787581998) (lf 12684845197) (lf 12684845197)) (node (lf 5033730115) (lf 1022399588180606988) (lf 5033730115) (lf 5033730115)) (node (lf 66527500738601) (lf 1153018271159943182) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162439) (lf 7969930289725995352120) (lf 3162439) (lf 3162439))) (node (node (lf 1035927981128999046) (lf 119858981978166) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14698504331) (lf 1022408385615937568) (lf 14698504331) (lf 14698504331)) (node (lf 8523735087) (lf 8560136008302017871892) (lf 8523735087) (lf 8523735087)) (lf 1089543)))) (node (node (node (node (lf 1335431) (lf 837768495663366196) (lf 1335431) (lf 1335431)) (node (lf 12416589993) (lf 1144014369366933558) (lf 12416589993) (lf 12416589993)) (node (lf 1062963875027648652) (lf 1044959919126413348) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 132506789224625) (lf 6493974572352735019030) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1206973497100812292) (lf 15301910628) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12550824099) (lf 1080981565829988430) (lf 12550824099) (lf 12550824099)) (node (lf 123709622509769) (lf 140753059471464) (lf 123709622509769) (lf 123709622509769)) (node (lf 1024123) (lf 1153011675298037792) (lf 1024123) (lf 1024123))) (node (node (lf 118209782161559) (lf 1144016568389681198) (lf 118209782161559) (lf 118209782161559)) (node (lf 11585104750433446281258) (lf 9371927891819419615318) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 827491) (lf 6493929531958414721038) (lf 827491) (lf 827491)) (node (lf 3211543) (lf 8560118003799113007142) (lf 3211543) (lf 3211543))) (node (node (lf 188431) (lf 9298077846437966217268) (lf 188431) (lf 188431)) (node (lf 1630279) (lf 1022435872199081998) (lf 1630279) (lf 1630279)) (node (lf 909411) (lf 7674728318260832927758) (lf 909411) (lf 909411)) (node (lf 3375461) (lf 1153040264479834172) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1351813) (lf 1144013270459334708) (lf 1351813) (lf 1351813)) (node (lf 12685025445) (lf 12483231802) (lf 12685025445) (lf 12685025445)) (node (lf 123709085556937) (lf 1022420481317765168) (lf 123709085556937) (lf 123709085556937)) (node (lf 111830139851395718072385586) (lf 6936804516513626652694) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187857) (lf 16912539772) (lf 1187857) (lf 1187857)) (node (lf 134702322458773) (lf 125352379449422) (lf 134702322458773) (lf 134702322458773)) (node (lf 1126020317460381850) (lf 7674512144379207122956) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1153060609606975676) (lf 7674674284960909033504) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 5972959257) (lf 15033172014) (lf 5972959257) (lf 5972959257)) (node (lf 68723570860085) (lf 9371954915616207143002) (lf 68723570860085) (lf 68723570860085)) (node (lf 9003074085041039229124) (lf 7969687072256372719630) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244337) (lf 1044939578966605872) (lf 3244337) (lf 3244337))) (node (node (lf 1351717) (lf 12080578612) (lf 1351717) (lf 1351717)) (node (lf 5436416071) (lf 1022425976996937748) (lf 5436416071) (lf 5436416071)) (node (lf 1663147) (lf 6789077440436839301140) (lf 1663147) (lf 1663147)) (node (lf 3408241) (lf 7969930296323065118788) (lf 3408241) (lf 3408241)))) (node (node (node (lf 598057) (lf 1144016568994218042) (lf 598057) (lf 598057)) (node (lf 26941189316623) (lf 117661435084876) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107586579) (lf 140752723574840) (lf 6107586579) (lf 6107586579)) (node (lf 8121131109) (lf 1153035863883120662) (lf 8121131109) (lf 8121131109))) (node (node (lf 11879456909) (lf 1144034161180262490) (lf 11879456909) (lf 11879456909)) (node (lf 101717107859607) (lf 126458467762266) (lf 101717107859607) (lf 101717107859607)) (node (lf 794703) (lf 1153018271025725452) (lf 794703) (lf 794703)) (node (lf 141304224686305) (lf 7305793446681575456800) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 12550627475) (lf 1080987063388209198) (lf 12550627475) (lf 12550627475)) (node (lf 17047216314) (lf 9298240002412830916708) (lf 17047216314) (lf 17047216314)) (node (lf 9076870068535266394278) (lf 1153009475066789902) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3350935) (lf 1153024871048380472) (lf 3350935) (lf 3350935))) (node (node (lf 1368103) (lf 8486529193584326639668) (lf 1368103) (lf 1368103)) (node (lf 14564335817) (lf 1044959918186889238) (lf 14564335817) (lf 14564335817)) (node (lf 16980484301) (lf 6936768486617095995412) (lf 16980484301) (lf 16980484301)) (node (lf 3375485) (lf 1044949469739319376) (lf 3375485) (lf 3375485)))) (node (node (node (lf 7379454317793767374980) (lf 125353251864654) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 16174686353) (lf 1026932873280389196) (lf 16174686353) (lf 16174686353)) (node (lf 118211661586583) (lf 1044959921273897028) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800631) (lf 1153018271965249562) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013723795) (lf 1144052852877934716) (lf 12013723795) (lf 12013723795)) (node (lf 8120639543) (lf 131956831289446) (lf 8120639543) (lf 8120639543)) (node (lf 6510288977) (lf 1153029266142167052) (lf 6510288977) (lf 6510288977)) (node (lf 3326217) (lf 1153018272636338212) (lf 3326217) (lf 3326217))) (node (node (lf 12684796045) (lf 100067638165556) (lf 12684796045) (lf 12684796045)) (node (lf 13624729795) (lf 1022431474018287628) (lf 13624729795) (lf 13624729795)) (node (lf 132506789404901) (lf 7305739393590442262542) (lf 132506789404901) (lf 132506789404901)) (node (lf 3342663) (lf 1153040264211398712) (lf 3342663) (lf 3342663))) (node (node (lf 3288670247) (lf 131953610063926) (lf 3288670247) (lf 3288670247)) (node (lf 51132727140421) (lf 1022424878290599968) (lf 51132727140421) (lf 51132727140421)) (node (lf 17114718439) (lf 7674728321559367811092) (lf 17114718439) (lf 17114718439)) (lf 112155286683653))))))
set_option maxRecDepth 524288 in
private def p29556 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xda479c512d8056008c1fc512b87060fe4011846aa253036c892512786fe0eca892c0950171448e27a84f315453c9e02884849dc7366c12f8f269d373b8c2968e9aa24308bc1a4816f04a9447e033801f03b94476026804f05ed446e6a98e27033239b288cce731c5e06646ad51178a4217cc3419116a22b089c88a511783c6153a88ac5f70d8f1a7c36351138cc6172c359c69f0d6544467868df905523d7a887c03b0082110c20f510d8e9e1f92885c03d007e2eec60982a918a1442611782569fe33fc41b65107844e417a35ac69f0d69400e1139002a20b17ec312505586ae43ca363c6b320aa1b1a881c1a506d944063f4876906d543fe14382aca1fb1fac87c4cc7807600fc66350fb85260d1416450f9850a0bec16850f78b6a18a287ac7390eb5439e1e590dc8e6b1fb439a50dda1ba01826a3c06121ba0292663c22f21cd329e663803b007e329c0648d46998f00ec01f8cc691cb069447250f38bfa1b42878c03b007e18942da8252998f030c0608cc6a1df17ec2af50ed9f0a3c1c2968f70a1d700fc0208e951d8a14b475e50e9a0221d82873c34904ad1e963e287a48df31f3c37c8060a187018486181c2a1cb198c2e5851f058e0b140df83390a621acc871c7a30fae1f9238ec7db0e39432e0a890ca8f931f8c3e4863e8df71bec03050e18f161c4e3ee8712a1bf018404f90dd8e061bda86cc4c321b1436e23b842510f143662628a6296272c4c26784d109a62a92589cb131572138c5924b1389ca13a454c4aa7954e13bc58950d7963e135c5574a9789b2137454b50d595ca2bc42608a6ca1a7112403f50b985a61fc43a7c7d70e9d1f2e3eb87cb0c7d1d163f187448f1b1f3c3c6470d8fb61c3258ed0d321722c72869c4e509de2ab2868c7850e071f7438150cf86be0bba866c1532197038c03f483b8676076c41d50c981ca01fa863c0ab04a943162618adc953713942748a9aa1871c9c37b46fb8df6042c3dd8716a09f0184827878ea18310f43c687cf0f0d42fe13f807e8e531f3c39450bd9fe20daa85dc15500fd42e62748aa2a16f0bdc17780fd028e049285ad0a5097a17042348467046242ce116802ea16303940d6807b08a53ff61a48ffca15f05c476d50ad85420a7c83c50ab8d521a1c2ff86d0a14f038c0d6476b81ce01fa3aec76b0eb91fae3a887ad8f8a1eb23aad0a70fbd1b1e3f587550d421b1c31c831ea15340443ef505f8d4a417a853c7ed0eaa3fca2a8c5210aa142962db86530979428e1d1854ca143036405c509f8ad2182284ec21f063542661ee807e9fdb1ab484c83351fda0a7c150907ea137413c03050998d5a16fc11982351fd5425e10e8592a12b155c2c847b78f6e1692849c5fd0d9d41ee34486ce897f1ab432b829f054241ec25f47e18d5a059c25d84b90b7e195c19b46ef8dde1f82848c42b0c15423e2eb84430835422e2f1908aa11b08bc1a4908b815a09523cac7ed0f2942263f087e30ec5129e07e812a8947128c03d84a6a10f415439a448b8d5a059c82344858916192c24250858d4219fc36345ef8d4219ec2f786c6a107085c10885408f63149429481f28de71bcc3d885a4a10316943ef87ed0f6141fe1fb907aa0fb02640b4907b87ea00ba83cc3f307de00ba83bc65920eb02641c18105005d41ce1a585e104a141c62938529005d1e0e3f387c50f0541be304906d8fc21f8c3df506b8d421b1a834c5230bba40ba833c0ad04a51cee82a87ea8de31bc439d47ab8fae1eaa832c22704cd0c5618a85a48aa30e8c2a8506381be0a02830c0ad04ad417e145831ea0bb052409145b18b6616c425b505b82aa0c6a82cc22704ea099a82bc79520ab1fb43ef47398f8a1ce2829c0bd0176008c0398124a0a303d408a41f1809e07c2827c7bb0df5413614e865902020bc2825c37907651556027855503e50b2e01f821103660772160c2c10c8e0b2a824c04f042607c2823c461097103e607d80f90cb14116149832ea087048c3488124a0830f4c227503f8c9a195c241503da07a3aa41078eb4a07b082c1068ec4a07700f40a6807ea073155c1eb90288ab314942ac85c0a06b014481a5037842608441285033a0663b941e28eee9dbf3b7c1df83bd1dc13b7e77383c51dbd40d61bf83b0a0670f341e48ee0a0630f441e98414a05f1ab411785c08003002c000838aa053013c814502d809e085403f502b87e21702814c1f5005a0ed2813cefd0c0a3bc2812c16d02e20b22811c17902fa0b22810c3e10c36164a3d9c5a50a9e1ecc3f187a88e4f1f74393501d8422407280fc1510359407602781b303e9406e027821303ed1dde3ed8776a03310fc03f50178d4e176433486bca02b0f8403f47c78fbe1bcc3aa87c7063e168c31f45998b32167431f831f0f961f5c3ac501380e61292808c7ed0ea91146350828b0cfe0c9480286c68897112c03b8450a01f0bec1b6453f8a4614fa806c6910cb1402e35583f109791da63788768a01305741925007872600ba800c3210c664002802c7ef0eaf1f8c3ab5003850e0c7a800c3230b3a1aca7ffc3dd0b253ff611783329ff70a641b043158fc61eca189c31500f20c4a7fcc65d0b9e1aca7fbc4910cee3fd633083050d313fce351815d06453fc63b08fef8fda1faa7f6c4bd0cae0cd27f5c4bd08ce11a40174fe986fe0ee22c6c68b0dad162e2c5807d0b19) (ReplayFast.packedGroup 6 0x1e743f8521f8362070a90ec0410076106290dc6ad05324032199c22f066548663238334a42f0514094521581ae02ea909c10d0e261c7a908c1991aa1483e32e86b4a41b0a641ab8330a4171c1c38b5209850e0cec190520780e60a02902c38108d5480e08d868523f54806066843d23ff434405046b78b9e1ada8fec0fd024947ee17d828505a547e61178349065d47de0ae87d6a3eb1a2c1ab86d0a3e716d419b47d7867a1f5a8f8c2990cb147be0df8530a3db0f8c2ca51eb867e1f0a8f4c66b0d79479e14d81f2a3cb089c3e651e38b3a1ae28f0c66d0cb1477e06480a4a3bb076c16451db86c2475a8ecc3452089475e1a291c6a01f0d0480751d584320a02378c2ff0d3109b605983e904da169637885a4a28b19b48a251d3846a0cd28e8c68d0cb1473e045802ea39b050c09151cb83b615028e4c68303c6445c3f5c7eb05a1471e1498330a38b17e437951c38ace157a8e0c6650d6946fe05985f904d146f6137908ca37701f403c84aca373197486551b78b7e09528dac28b064146ce0a48128a36308540fb50778d961b2483b902ea35f054c25691ad80ee06b28d5c151063146a60398454a34f0a4c162514f8692453a8d2c1450245468e0ed85dd0a8d46863358353233f1784361519d868e1b0a7f6c1671fd9466e1f8917ea333059c80551978bc246561aa86c2a32708bc1975191852619628c7c5e3015a107a8c6c5cb0cc61ac28c5c093017946261179044a30f073c128518587e212da8c1c37d0729460634385ff0d9d45fe2f180ad083545f63bc8786a2f73dd423a8e46a2f315742b185a7210645e40f8473b8e761aca8bcc1b30a8145de143833f22e545d61bc83b0a2e71acc8548320a2e30c148b7c0b31b0d45b62ff868707aa45ae1f1855ca2d306ac28e5167831a39628b2c123004602f28b1c21703e1458607e9042a2bf0e2c3ba8060a2bb1e9c3e8515b85f20b0a8a0c5d92281456637787d2a2af03f40a38122a2ab055425651538446163a8a8c65f0ad61a5a8a7c22f066945361118592a2970d1419a5149850e0c828a3c091017945160ed82c2a287047438e86eca28319a429f513f8122428289ec091017143960d28efaa197131c85bc5cf0d6142d606d80baa14708842c750618056048a82ac0fd0245414e242848308ca048a804c461096d0c961138324a00708842c9500181b202ea7f5c3790769351e37586ec907700cc6a347ed8d3e43923f1c6ab21691f7610d8316816f012c05b47dba23a42da2cdc6ab1fd516662cd85988faf1a7c80047d58d02428a3e7c33d10751f3635290088f8b1aa482a47c38d4a400a3ddc21f21951ee602690528f6f178c83047b5878e0002191c6a5064514be28f852e8a9b14842a641c5806e07120e3c037038d070e01b81c2871b00e41c6438b80720e2a1c7c039071d028e01980a2813f00cc04f40a180660282052c03301490476022811c821b00d408640b5808602d20f3c04703cd07a602381e883cb011c0f2410f806a043a1c8c0390721042e01a810a874f01241d343a980920ea21d2c04907490eae02483aa8a9f14842a747818fc61e023d0c7e30f411e9e3f687a68e971fb43a547718f761dc2395c7bb0e551c1e3dd87068ef71eec3bd476f8f9e1dba397c7cf0e5d1c563e787148ef31f3c3bc47af8f8a1eda3d1c7c50f851e763eb87d48e8f1f5c3a3479b8fae1e8a3afc75f0f351dd63af87748f271d7c3c947898ebe1e223bfc75f0efd1e5e3ce87ae8e831e743a047318f3a1cc2396c79d0e591db63ee87968dff1f743b646eb8fb61baa31fc7cd0c7d16963dc85a48dfb1ed42d240618dfe018237bc6fd00c11bd637b80608ddb1bd403040118dda004289dc1bf0a650c7e352831e864b1a9419243218d4a0c82358c69f0d611ae634f86b88d6f1a7c35b4ff98d3e3fe2259c6a3096514c628f85308a67147c299512780a2449a892c04b22494176026905ca1e71aa487950a180964282877c52521dd42362f1908ca21f17548874ffd8d5a3ff2849c6a9212541ee354907aa087013482145558426155289cc21103e1420e2919082a0a300f4828504b80a2412a839c22f20e5129e02684a6a08f1aac82350458d5a411281cc21720714086111902083e7013c0f941f5809e07d20fcc04f03f10ed602883b4877301441dc43b380a20eca1d8c05107610ede02883b69fd301447f446d38d521b4a368c6a90da11b5635486d48d9f1aa436746d78d521b5a2c6c6a90b1907de02781f689771aac25d44b98d5612e219bc6ad066d12de35584b6897b1aac25e46bf8d4e1afa0dec52903790e162938384817b012c05e45658a4a1592092c04d0249049e0268126825701340954129809a04a205dc04b017502e602580b8822b00f408a4123809a048a2a0c5230a81151629185448ac714942b145618a4a15822afc5250abd1576292855c83bb00fc0ee439780820e5a1cac04107290e6e020839a873301041cc439d80820e72197c6ad065d0cc6356833086671ab419943358d5a0cd22a1c5230a85151e29185468d871a9c36146c18d4e1b0235ec6a70d791aee35386baa253012c894511f807e447a852c6ab21491ec602787b0a26f069475b46eb8dd6004205bc0b7012602542e05135876a149c1c08658846b16e411a82330cb244ce2318465005d44c67698f9b0a163e7a897ced31ebe)) (q (ReplayFast.packedGroup 6 0x11c6b683171b0e2eae34988b48ab701246d58149090115160a4847b09030f5425442e58902357c0a280471ada01246d58bab174e0b942a2855b1fd74aac0914545808e35b40248dab17562e9c8d2802b005203fc0fa847f00fa0ed2172c4811abe05140238d6d009236ac5d58ba705ce0bac17282df209a11fc0924481808e35b40248dab17562e9c7f5847f0a8a12041738d9a890301246d58ba71fd62eac0238d6d0ab64aac095847f88fe120432c4feb808e35b47f582e5037640a49188d86a0530da48248d769fd7084c10a8d7706d2361a2a2c0471ada01246d58bab174e3fac6d09029203a40e46b385451b7214b44505029a0520b9c17582df209a0492814c07b00f20ed4814838105d649aa97cc21503e941460a19050a5ef084c1108562853f0a7c119832ea2c715948b1855ca5eb151c10e853ea5e710c42168920a5e3176c1c98546a5df178c12b52bb8cbe4aea976c0df01ce1062975c0d72279186630c86110b814ba61f884ba897f195c25f52e786ae16328adc5cb0ad6456a316c5d3068e47a2315c62d0b4e18aa3eac5d50886188a290c5210fa94b960a28124a0af415c25952e38a9a1a541cf848f09054b860a38128a5bf1f9c3d18606897f12f41fb84bea5bb118424152db8dde1aca96cc5dd04a947c635691f0a5af1fc43ce8694a5ab1b6435e52d3a0d6168418f52d18d2e4b3e3ce87c0a1ff0c1487f52cd85320cba965c5fd20f54886910906aa593460c1ca837909054b1e1ee839ca1d343a41b552c58d521a2c961c2910cb14b063478658a2b71fcc3f887a50f3a14c434b81bf22b54afe32682c2a5674acc3f95249a4921fc295ec5730a621e8434b52bb8ae614ba3d0c7a10fa547be3d291eea573054c95bc0e503594ad614b811105894ace3d18608a563199419f86b2a2770e1c89d51cb8bba472a957c2e320b94ab615481c2a557040407f8658a4df052493752a981da043220fc5a70b66106220bc41f0b56105a953c29505360c42952c29f04660cd2951c3bd06ea042c94c838aa53f17742a045358006028218bc147042a0b7c18b440f8a6a103c1cb528f8aa60eca944c5ad0b7e106a3dac7b501411c8e3bf8722a40f0dd41c54efd82120aa416389b88e8317fc36b47018dee1d0413d4435886a164a0d3c4df034e09d4380929e894b01f491141a7a5121c0430184f7034e0fec21892071dfa3bc47a585011fba3a7c2524efd89ee44dc77e520780ee01f41408eb71e9614041ef8f4ea26f039c22a4efd89ee3adc7a5850108aa404c7a741a7a5121c0430181a7034a13dc75b80df250e3bc427f8ef70502334e03e843580f212920d3d2890c0613dc66981a7086a3adc9438ef099a74a243808603226e334c0d28d5f033a067c73b8e3301fa049474fc079240d334e944860309ee3a7c6698503250e342274fc0d90c060a0410f8213043208840fd9289014a1c149518efd1d3e3a9c76387290e5e06c494752a381b2180c140807900fa1c0427b85030a024a1c2528fdca26f4a2489b52a1a532042a94fc4db12614a5e0a981aca5134a5c944929ea52f1c0427b84a2a35b054c8d69296a53f4a7c27f84fb1fc94a7e7ee84f91fc14a762d385b308354a6e099883aa5331dd438d529782a612aa944c4f70c0642c2380c60309ee1c04858928904ea09bc83d85b30b6a169c94b84df2532095405689211fc21b042638938a5330d5449c8fe122fe131c4905297a51209d483d85b3085a10c48bf8920a52b4044949c76106d91c06944907b0b6a169c3809293252a140c27e8fe0a52b09d41378ef1204e10b4218821d20ce2482949c7012512460430181a51de2409c27f8ef707c6164a380d28904f209d434486d30c0613dc22583fb251a0694949845301b603846af8cd301060284380870d09be4962949c3e107a60f7c77e84831dee121423092331d8e1a4c4ad84d1126d4a3603e807508a54a2630184f7251a4a1c9448f4f07be114c0729136a51b180c94681a525263bc427d8efaa52713dc948c0e3050201e40d6528f838a070c2b482fb03d14a367a584fb1ea141be2e3906ea5170f0c37c528989ee14048588eb6a50f039c229928580fa0a02941d00f21124a062e3866524ff0d0435944138b5616fc128440d8cd61b0a17ac40d08261702176c2f50c9a0bb293ec22323d949ee010807ea4f3040c32c527781b602e293ac0ed021549ce38a873e8e3306dc0ee47098a72077202fc53b0b29017602e805b00be070c39687190e1249c60868009013d49be23d8124a4db1cac0e2526b85ca1962934c72d0e11499e1dd84aca4cb482c08552638a760e62930c0ef0215497e389810aa4bb1cb438c525b8bba170411d8540a4b3020c05a40d58116035405c52578caa192417946358c6a18ec92ad06b200b401418f525384320772837d06f0d61494614282fb0559493e071901ea133010484c524d95d6130c56f524b88c2121a924c79d0d2d491e333865f137d49162cb906aa487438c297524185ba0b64877523f818a030c757523d829a0adc18d523b81a2031c6a54dd7806a00e401b8dd6a47305341644c31990a30c42a58c96a46f0b6c094523580ea01cc18d523385b648c60a38318a45f3acc7a6850b1e9148b65878661138548ae8998486a453193432b8486a44f089c1345225811602e2911c07b06313fae1e88feaa443) (ReplayFast.packedGroup 6 0x47e42f086470d854f7e0a2812508d212da9eec1d103794f6e21680b31b6511461138450a7b317ec2ae5275825e49d29cad38f08424e529ebc14705b6048a9ead09b0f1e126a1d8c02b07614f4e2968ace9ae306746b85279820a49e29e8c403279b020c9e653cf80f201d40d653cd818202829e5c23b0b814eae21093aa83cb06c40f253c987aa01fa9e3c3fb07294e0604280cd21ba4e0230ac3e10bba18542ca425987c64f1a127c24f0b5a0962391c11d0e460ea29e3c15323fd4b0601481f103e60a74960525f8932497c3c553c58a761642450c8a1092d4f0e2ab81f4a783055418c53bf82aa4e629dec3dd07314eee1eb83b4a773035c05c53b780aa07729dac15507c612a29d9c3d70761478614891e086e700ac1b9812508da0e929d8c37907a20e529c0c0cd27014ebe0668403275b021405053958f0e1e143bc8703272a4eae1df83a4a753088c03f53a782a6035c0d653a5a55604929d1c2e305d219629d0c3d507614e7e07a8124a73b0b7416b8658a7371a2c369539984460c6a9cbc3df0a1e12aa9cac00b01414a2e024928aa727005400e807ea723004c00d807e85770aec1598658a71f0efc2108436a4e31c0c938538d880a02829c5c07300ee12b2476c3df11d90e5e1bd8396a71301241ba915ea70f0acc0ee5385844616429c1c13724c1498e1ee92628df700d437d53818802028298bc5d7262d4dfe0a491fca3ff00ec06e807e88730f140638401010647fc21c537d87be143422a537b86761f0a9bcc65d0d65436633f82fb217a41aa86ad0d921aa2b6c2638a60a1b3436486a526981de4a8a051c0a324d2487a9bbc0ef0552043202fc3dd00bd4dd629c82caa6e7011c1e1854b0dee4dc639881e8a6df00b4014839900f604529b6c02d03b94dae07790e18276042c8708496a6d303f482e501380ee404a0e3c1fd0362071a9b3c223043615029b2c453089a4d8e2ea841ca2eb0f448ba42bd857a0c6a80ac0e720292efe335866903b92ed65da854b177d4d8623a8bde987f4d8461f836918a14d861b2836718794d7e0489070a6bb16e49ae4c11809a013c92b4bbb9776304462882ab17712e760618b9ca6bb095c99f8254a6b7181460151958bc2190c8ca53598ada2bd29abc401019a02929aac06900ca12b29a9c5230a4a22dc451856b114d4d46153813902194d3e36c835ea69b0f7c25653258a4a4d349924a838ad22a0a9a6c57315ff15ac57f534b820e41c299dd33b18fe0f1464853498556487a9a3c61d0b154d1601f803b04ad4d0e0649341810a027a99fc5230a52494a99ec0d3018a2e72609c2ab13712eee6098bbb054a2eca609c2a70552304a91cc31324720c6299dc3cd079231e299cc1b121854cd699a86f4a66f03240688b7ea4e31c4c93853358e26043a568cad115a94cce15c8b54a6634b3c30453138c0a4c4a997d32f189607fc61a532f841a080c611532d82aa0f54256532b8a4a2f1c5e08bb7176a18145df84210a962b02994cbbf08ea2eb2993c07b00fa0c6a992c5230a4a2c1c991caf90ad22c02990ca6b14ce15ac53249e393c215ac4f14be385fe26125abc5230a4a088c2c8807b06352d56291852924d52d4e5aa8b530ae62d5a5aac56b0ada2d523a1d0110e852ebe5f38be305522eba98fc52d17fd2b46291852515a215ac567531d8c92194c29285270766122298dcc9f19321a4c62f530da636301c9868c04a6374c6c285850919294c6e647850719194c662918529043a077298bc27f0c514c56291852707314c4e12f8700a1fb1a0c88b81e321f94c4613e82230c494c3e1678bcaa61b14146015039807a40e2985cc1f178e0aa462e530987b20e62983c5230a4a2bf458593058ad22c12981cc5d06d2312a980cc110a5a315297fcc0718b60da462452fd82aa01fc10f821b04a54bee070844c953313d454c526b843607728e5c6670a5a0ab2553c6c516262a9a84acc0b18be0da4626504f842607ca81cc0f7011a41c2814c6d921252eae1f0861f116b039c229482786aa1fde33486c28ef705940b0802e8ab717a4339906a8a6f19b48e5431787ae4252029c04500a634ca172d04f092d0afe3bd878e80ab177429f4053808e35b40248dab05ca014c16f8d87057e15146da831707ae015218bc66d008e35b40248dab212a015215fc0491b560afc2a28db4857f414468c80471ada014c16f8d8705ca011c6b688270552359c165853900ab2eac6dc405385ca01246d5855b08f636d481c80531b4248c43368537205236e2029c2bf1a3240e40248dab0ab611ec6da846d008e35b43fb8053104e015445a852b0596359c15483171b0d0156026850109fe357c6d9814501ca01fc81682111b0e0aa46b3405388da001c002805300aa0a8c08687170e361dc43c9838b092e0fec27b850109fe357c6d988ed81ca113215fd039009236ac2ad847b1b6a0b940238d6d20a20afc15e866d1ace361c9188da111da36e484ac217212923b6349852d11d948c61bc8398a07301246d5855b08f636d423680471ada0eb41eb83d307a240746dc8db31b42359c27f852d116b001c0298055092e0e3c450c7710f1d156e0238d6d009236ac81c8db90ab636d4450807b00fa22d434983191b0d22862ad8db5009236ac0238d6d207236e409582e5005640a433683991b4222d445086930a5a361c15d8d66a053))) (q (q (ReplayFast.packedGroup 6 0x279e2b68608930f261c4f382fb1439261e17f898696cf12e425d86570b7e0cd20e9c66d03a52d7e5b78b5f0ad62d9a5b5c57316d54af62e292bc9e573d5479583671d75523e9eb812302260b12a46c21f063115062f6860883a7176c29f81d30a81287e1bd839486630d8419849e980c21e2421b4989931227a417d8a1ea917053c08a548980a20ebc017548780fa12a28b5c4a9090245aa3d3c7a70f7952160a48124a5eb15b45ae4b4f8132023420d4989860a0bfc4c44b37a76214fc1eb92f487070e0c23544e3969e2b242718b36a9070d343fb5481a07e417424652f5a5ea164c29f547fa59a16d42c6547d8cea179c2b6854f22ba1a5a959c4170836010483c508388064e524c3c305130d3ffe84185411ffe151a803c319058d074e0e9900695ab19cc33e8ad4a3df15cc32f85c52566156c13787f323de09423a8c2270516078c16882670e721d4295fc641257d461e1169186a8f7051c092547984ea4acaa3bcd87246e34caa3ad147017a024c19a52cf8cc651cc967946aa8e715cc96054718cfe3fbc808906b0b42417aa37d1130fbe40447f786630b9645cc19186390b4241aaa36c5cb0cc614c2a35c573283541fe32b829720fe12f2922c6730cba1d8c3b086ef1fde491435952c18bda4b02a34d4630ef612e425d846928cf0fdc017546583de06f2a31c46707ea12daa30c3f1015a178c20e541b8cf2506aa2fc03f00de00f403683190581517691c82c2a85b00b41c0942ca8b7073c0de54598342145aa2bc293229d44ee22180ad2512105c89d87b6a033111480c52bb8b8a15cc3d287a325760ffc30354558582104c12781730979514e959867306c6513a2d2c3ed0b4a46faa28c22f04a1513e2b99249a492156aa26c65f0cc62c32a25d32704461652959c5e90b8a156c2b992b2a3eb47d42da941ca8930cf411391132152417aa23c33d0d661f7c808867f20be168439d54458e76507e3ef85a1283d510e11785d7206d510611792cca13f09d484f543f8be615a496046678cce15cca1c543d88c24612929c5e325de494c12a52d1a5a2182239dc73b20d5434e22390d2a3d74ac485491eaa87715a488b53598ae64d62a1cc2fd0cf21a5a136c5f904d9509614c914ea3a71ab48e9527b808249ea450c3c711414e560669394a4bf04ec92f5389877a4e22051c1fd01454dce1019372a4b7148c92d42358d5a08d289ac05122694fa619d9424a5e30d3c97852c18b8e4fa231ac7b1258110d61f184348b3f167c31a542d8bfe50b2a11c5d328454fee1e793faa193013486453e186aa4f829bbc13926ed478629191e0a69307f49a442bd829a0af2988c5d7262150de09b810aa40f0f049035435826a4aa2956c2072559454633a9150a8670f6c25448278bb6209a9e2c21d2789500610e9400881f0f84207528f87ae4a3a206c35308191c2610e8708a72f054c9cb538784364e1a9cfc143273d017e10e805ea787085c9e148ed8a1e23b290fc1fd243d4aee2e292baa6bb16a49ae45218be21482957c0ff255d49660609258a47f031c91f523b81a648ea91bc147246d1f1634587c480a7010c029523187a248c2a18c3db26291d063438740a34719b48d1542f87a6449a89cc1b32271412e1e8904aa85b1a1c8b1542b867609d4a125429868209d48809280a83b0d5c96653f1852e4fc2856d079215a057c19a51bd8b8646f457685c50b8e2ba44138af0a8370bfc34b50ff8cc243fa8ded41b237a5072a0dd41b146e0d242e1889d11322ba42e58af11fda508ca13cadb15e613a454551bda83628dc1a4822f0d5a170c44e88990a4646f457985fd0b82509c57885cf14c61edc85681d1229e057c83c54278db2405a8ded41b146e0d248de87f715e146f62cb941b146e2bbc339906b0fea1da418285cf0682298c8de836aa1671ce48df47e3815a148c1f887e3083a17040b08165072642caa12d0e926f5506ea0d941d936e50748d08af0a83b0d3c44e88990b96173c57492f114c5506ea0e920920221d843ac8747050e0cec2e1889d1132506c5798aef060a198415782ad021206fca118af10b96173c5748a6306d60db4056826f0342094c0c185bf045a10741c98a8b0ef613ac56d542386aa1b64360541b850e0ceca0d54218eba1fa435a541fa0220c7a978c66d03b61edc9788231045a00bc14b8111059150760ab941d02ba2b6aa0ed2e914c6173c2e68af115d247a61aa87f686a30d448f4541ba82e19cc5775419a7621572a0bc5970b3a4952a0ac68f0ac9504e1f184aca177087c85d541187c2187ca07c2210b29503616c9048a8170f7c25454098bbe1b0a3a1c33b0e854f161ee93c4a80f11c427f9407057f0afc24b540788e210841d240b5801602d2a02c04f005e07bc091540381b644f2a00c53b03b949ee221844924f60e529ffc0ef0276042a9fec5d70c4d4fee0a086930939001e01c876f0df2001c1c553f98c06113a9fbc3fb08994fd62d385b504a140561109014a7e7026404b85c0a7e30a540174743850e4dec3a182ae82d305a401744078b9e0fac2628406a193051486448a191420e2a8c8c6ad23214fbe1a08305222645648a853eda29e40bc9f5c16302be41c206cc0d9016d4fa613a8608a7cf149c29286530c92120c9f2c3d307652c7e9f28aa509d62c7a9f2c4f109ce2aba9f1c5ed04d11fde2ec87f6a7c3) (ReplayFast.packedGroup 6 0x2a4aa23c6790cba511a290c56d0a4151c617f94710ec2440a0f3c7310e5a079c8a881c4ab7f0ce4a38828b0cf20bfc2d1874f05a61d840ca836cab7b055c25c55bb829e060aadac5f72b69511e1459446ab73090c0aa8518ab6f16ac2d9862484871464a05851a846f08dc12185c0ab6b17d449c55b38572062aad8c0f7291556be2fd85608b07160c34685fb075a1572ad6c4430a3511462fb8450ab5702a41f9841aa5b308bc96c55a98d1a121aad3d4170e75474629291d0ab4b190424355a3ab3a1aeaad0c5fb0d1a15fc2ae559f803a567aabfc5d70c4955c62fd957ea96b159c0ef94b48fc755c43f154b38bfe1a1ca59521d8baa4872acfc065022945e62bf85fb0ba2458c8bc90eea94b010401d841ca2f344e4a52453f8a7e4ec48bc51d188c24742acec645096d4c4610d93f52621566e0f187590e9e0b42accc3d30899565e2e986690dd55656955812aa3c71d5c37791e3063d55fe2e8957eab270f84226559182ae402aac7c2270de5563610b81f6ab1715b42a655898a4a162c64f5587850e19cc92ac5f7044e4952ac2c461243555aeab59558ab07190417955819d92065c6c4557f8afe1892379c5f907d21bcaa84c3ed2a1155f62da8254aaf7175c12955798cae536cabbc3f50979519ea319467096d4b4e7f7901125a555d60b283f7097955ce2eb8254aae316d48455445850e505ca2292b0a65b121c996848c8f870cfc3e143e587360f92ab7c185031602340b554db8536536aab6d07b2ad716cc80455699f3e3e943498f5ea58f4b1c1ce83d90c4d559e3448658aacb0d64a9f556388c212f2ab0c5bf0979557e339954eaabb00fc01e82c8aab70bfc14590e8aab31a2436b555785a6555608b8486aaa717dc39d54198c9a1b5a375c5fb0dd51afe33595530d7d1c961898f5a8dd715fca0c853e851f0a3c14686eb0e4a070aaa9c6e70ba61b0aaa8c5d30d811a861b093e08663059c198463f8d4218faa23d417288d553e2fb906aaa9b1f7c7f7855aa8431a3c8774a9982ce453a3e5c4f31531168e3ac85a28c7f167c31f87cb0eba168e3f892d28b3f168c2cf47c3a8421f0aaa5cd91032e3b4aaa4c3db0959551e322848caa8b121c24284630765550e0ce8d90aa830d347f6553f8d121b4a942c077250954f62208398aa771a2c3685539816636429b2d0b51b2148760388041007601ac9b2921caa6f0d3c149822f27da1edc0e790ac9e8f14247a35367a6ce48e2a9ac74b0ec154ce1a59192a89749e49f9816a9f433d6ca258fa0aa630d34a3f552f8522044c18782c4aa5b17fc2ae454184ea1502a95c3db07394a5619d8305252a4deaa93c2752a4d54a6182942aaa4f17b43054547808200fc2a35525834a0dc2a91c68909052f8e1828be28de319e43785155a64e4552a90d1a10dd1547e221919a92270d3c489551d8242119408354c5815a4a24a62551b86c247e2a8cc147213952c620d94b108391f1e19e869f05161a142cc87c70d6541fe83f95178b6e1962a8ac3cf27a954460df82250bc602b4a88507f852a41faa89d3f10cb118ee2d1863b063d5166a2c836eaa2309bc129438d8a5a0e328a5c2932295543e0cb8d8caa1b0d84a3e518986c24622a85c3e90f5d54262fc87aeaa0f0cf42e386b30fd21da43ef90110fce1ce4a6c5505809e01442b255038b7e094aa70d4f11011536613a85ed0646536491349e78bce279a8dac2ff0cf20a2c8da94e106d954060678700a9ff0d24a7644098b9e0fac20454fd82ce515a25fc4bf229d43468688436a9f70d247f654f983660bcaa7bc1b303e5153e2f3856d0cea153aa7ac3451fd953ce1ab947ca9e317742a154ef85320d5c8fc5459a8b2182aa76c16716cd53ae1b48edaa9d315b433a8696a8b3109ca2c51f385320d5c8f992e6a9cf15b4960547f86ae51faa72c3052851538e21f946307310c8e1138322a9c3063416954df88c21962a6ec34f0cda468c29b81db23ba45149b383dd049e02ac81d54db853a00baa6cc18f06dd535e3478562a9ab17ac99854d38cee1a5a87fc33b21fd53461cc84168bbf177c20654cf86c60da476854cd99ca0ffc67154c380f601e42ca53318856181a333c5c50ae64cc433351c38e721e8c133860903be470aa60c0ad29865302874c22704ea43a418f40118e5a0042a65c5670a6d516e14a945aa99317fc343855ea98f0f6c1ca4ac5927209d456254c5869e178c05687b7268a061c0c481db039e144c088917f082e0fbc83c80690731530e1a781a902265242a60c5e30b6a4a74977934503aa4062a5fcd5d033e38c2a2dc22d28b552f62d585bf04ad52ee1be94aea97300fc01d824ea96f05ac07b818aa96b17fc2af54b383be157a8f0d1a30a6e4784a56c37d295952c621f8398a95f468c29b94ad87ba0e52a55c02b02d5477633691dca953093c0b982c0a94f0d9c76d4ce99ef21004674502b8baa40aaa52d3b10a854e660a39398a9471a348774ffb9ffa3fec8a754a181662b2aa4fc17304ad52760e782569c5b05cc15c824e9aa7354c0cf8e269c4738b40cf8d589a9f353c0cf8e22a9370d9c691549981fa4f5aa4bcd5b033e38baa4ac3651a4706540cb8d22a9273484710819f1a9934860ca81971a415246056818a998b32940cf8cc4a8fb0d0c8c450918bd6424271dc2ff03c651f25b7c1931c75287603a80730631)) (q (ReplayFast.packedGroup 6 0x9a4acd84b31146557c59d833d0b961a7c28f8645044e0c8c0ab900b14f21bcc55a559b89be2a42517d59b145e557ca7e8aaaab3709a426f8aeeaabf09a454884d115dd54261139508aaab130c57754b5894e453a134c26928e319049acc6dd2125484e221851ca10f03b409792128f2b1cac3a9426d89ea2a42134ca9104d228fc26f826d116e22cc3ca8aee84d32c1c45184b30bd6251c0598227067a09d4889908704d1228e3358b0c84db19ac58688a315c629ac25985cb0a3e2a444a388b3116e09b4a7a8a3e84db22cc45b869f044e09b40ef947095eb4a14546c0e7089d228e2758a908f2b0d14b0844b38cda2be49ac866d0cb619044a08a8d13f619e417f955f15fa12cc51c828b20be0cf4acd874d0fa62bd416894b5283512ce33694570966059c56e44b38cda515c0ab93592c1e12cc53283431146227cb0884d515d112ce3368a8d13f60bfc9ac86790cb6191432083eb216e1f943ef874f0f3a1e5437884b3091e18f422c82d32aaa2b3ab07c3431146227c26284c314ca5844574555f8cda2a344fd86470d8a079ca8d8a38951b19b4aaf8a392c2e19b44a085f70ce6583c56e955f14722a34451889f26b2196c39d84d320d60ce457487ef0dde1ac4262961114c9583e336955f2c1e28e2b0bd4f315f942ce85987e6abb70cf488a555faabe19b4aed815d15b9576eaaf81572b23191425c555f8cda4d644a08a8d1fe70cf419190a926f12a3633693590b9e29942e38af70b86250432d86451fe61f7c5468a39067a1ad4aaf8afd2b222ba436e80ad2bb55646261918515b9557e2e78a650ce6553c3f787570fae055c80584ed15b92a3633694f315fa13d45464ff39fde3fcc51c94f32abe2bf27f9d0110b9e29942ce833d064656447f98adcac2b417c19e8763220558462f19610ac270f5c10e8594ac235304a9b560f8c8e2a62b06c3630c11582e2da86d6ac1302b4b03c5e32bb516c632286410b621b3a922d24506d94d66336866b15f52bfe57b8aff160d4c8e9ac9322ac0b2c24586857315f51696336866b16122b9457d85eb0d46147c2e2894904ea1694112822723b229025b1c56d0ad22d8ab01c6db0561538e8cd946125e2538ab00c3d50769431e2eb90c6abff02440b555fd8886105a9d4c3e1275157ee18286610d2d57e6261918cabef09d41b755f58c4e18ac2e986e2a67307f499c55f389fe3d5aa03c3c1280d438ea3690e3231957c686e9342abb31e8c3ad54a38baa576256ccad90cba0b3418e835b03ce0a2c33c82ff067a417caf5874d0ec61f4c16a82d305a20db41b5941b0262033c0ff8567079e57b4af894a3062557c67aa8de702ea063474054a38a6e528aaf6c0ed0df5528e4a5944915f92b6656c81e72bda48b256cc2ff03ce0a2c33c8b11129657c487491072b362c2c3ac9011160a174c3a7879d0ec217ec16886f128360dac0ef856704de1894a5186df15b2124457955f183ce2c4419d91a1138557bea848a94a0bf0cf482f55ed83ce468458855eb8cba1bc43e9905f8eae1bbc82f859d0d6556268ac9112a62309f4988521d8a4656221c6c3c9071940ae355902aa21f443c90e51d18d564742a32c29b28c945361f1914cab471b6cad15387836e4e1a77ec2f91df941de3569076a2b7198c8ad55e980ea165295fc56b257e45423d0c7a122a1579e19d89c2abcb255c4b883a31271566e145959b220d568eaf186bb2b4619042d986ceabc7169c2d595e18d9e577e32584b6a053190481455dd87be1132a96c6872a59576e221841b082e4a741f793bd0fa957662218628abaf0d6436955bf80f656fa4f0c56d0ad627822ecd1272011151e2ec85468fc752e435587e2aba315fc2a155c780e61132adfc073089d40fe2e391729fd71aa43448659091a40fc0a48feaab6b1b7496555a5844e0c7aa38d45b28d1478e29b856725a142462e49090a36b1ad48f187df0e9a1d8c80891b4a88f12141e99544a8730d547af42b186aa178436041e783ce156c33c906b0bea0ac4a1c95bf23ca2a3aa1cc1e70cf241ac2fa84e115150ac615881e70cf256d48355367879e0b9295fc7a12b8d47962e986df0d811e4623095a50d85079e0f391a103ce1784adf87910cb61b0a45dc33b05591e463f8874f051619e417f82d103be1e74166831303ce1784adf86c5063a1fdc36086c30c821e4436f835d1eaa0cec48189b928f226f23c8d41b0ace1b1437390ef05fe22ec8a889bb0f222baa45dc9b915d21e4619d947083cf079c158c33d288d079e3f8874f0cf20a2caeb828b0cf21fc43a7879d2b7e0bfc16982d1022e077c0f382ff0cf20b3445d88bf0562196c32f8afb03b614dc97891a30bba159ca5793b10d360df424784890c9a4d9c95f42b185fe506c2b3853715f651ac8a88b0929462c0a0f3c2b108da57440f389c08563134cae841e78fde1d5c3f8879d0e9e1d1c33c828b05fa1984a1c82d305a21a641e78203026a125c3c8878b0e2649d415891e503cd5746ae887f10e9e19e414595d785fe0b4caeac11b15ad574e19d89c0aba32b94823815708a22522305c4310b92182a16ac047008a0b52a85c5cf2a15573628f85cd2b99573e2d9841cab9b1a942fb82270f5d572e3309438ab931e742d14a57885a10c452b55c78cbe173429855c58bc20d42488c34f1221079e0d881e6ab870bfc16955c18856) (ReplayFast.packedGroup 6 0x992133c5f304cd1b1e2fb86c6a1eb0c4c7b450f38bc20d2c11792190d85435e26290b6a153519429c855ea1031d1c2d1468187a60ed22a8c6810aa141fe0ac86ab0b6e0fdca8950678d56545c25e503782b21aac230868920fe558a805c0a90839401e28f85cb2102444a802d37b2bb215026a3c5250a461642363c6c71a8e18cc8024d47a0d618bc3634ab58b8e1aca542c5650abe0dfc9d94267a20e078c87a8266945f0b0c4bac215247125860ac82c9058a086c8d545f19ca2064c6c845518be21542439c08d005d21be35594de8c6318f431b8631067a1f36a0b95a7283e1aca3e4c159007e00f416347bd9626435a379c15900de00fc01e806d200d19aeb0985648bf31594b09855e8b4b42a4ad245338bba5372259c5fd06b2556222ed03703ed08ae17f822a862b09bcabf422b8b8a15cc115428d808e4ce2134c6dd21e5056e85a90010c5105660ac8315096611742e585a504d2056c51b815d1fe624fa0adc4d502b312cc22e85f90f7a1bcca7a87c90f7a09a422e85f90fce1f7c3f487a520221da43e68a53067a06941b7836d05f20c1c184892f04de1ef422e833d10e621bc13484b30b96196c32282271fe609cc18f815902b60a341a79455037e51b429985750cd51f3626f85f88f9317e4a7a864523091ef62fc85a50e97137c5144735867a57aa2fcc31515b60c54545893f062a169451b84b308ba09a432285f9044e172c34f851f067a3fcc88981570fce542c8058a628cd70e246a343ed8fa61bbc3794315896611742e585a512ea09a432d86450c8219ac18a873510a2213c51a918526b2288c51e857326620fb43e093790f361e7419c946d28d612dc0df89ed28d252f4209945b03d6418a39ac31504d2117433584b30b9625d428f833d26f21f9c3ef873907da1cd449e8ae1044e563c2fe86dd14c228bc8df47358c8209a44ba845d067a12cc2e593790fbe0fb4335851f0c8a46149ac8a692b1e25121f6c7e70f460c54134845d0cd612cc2e5864528e64cc449e918512450c5633583ed04d2117425985cb0d3e16944ba851f0cb6190439a891d0bf251c451e857328e609d43e087bf20de1e6c3778315098a51b49bc8225144606fc19c87b68e6b172c34f851f067a4de43f395090e6a4d644a247358a3e1a7c2e5833d26f21f9ca8487a30f4a0fb42b985eb266251b430487af2a22248a336c5e320cd19ae4ba86410cd64d64547466b896611742e582690cd60cf49bc87e70f4651cc497466b8b4a28a222fc51f2b1e1ef4998445d950a25d432093590cd625242d28a41044e12cc3368b092c0a171413a85410f7a1cd44b0422b84ea17b49684011a57a1f4c3e887570f921d2c3e6845d08be0b4411582290022487a542c66b152619ac26f8af08b4b2ad44ba82690966196c1a2960f0b4a52d48ec835728be4b048c6961b127a2014542561b8b4a196c259826912ea47641ab94b525824634b07834528be4b3c4fb8841150947664ba86412c164762a5ad4b52c332b84aeac4eb151d2a162628a84a96b583ca38d47112e92a16b0894b48b4b583c1a2897504d219ac3238641129216942fe95b50dba1b443e28a03152651d417f95d515091696259866b16121714336960512ea2524134865b0a821f043ce946b14060d5c2d28a92a58315cc3f387e50f461e74960946b122d583ea3b95ef95b653d626f8a88a8ef13542758a8a950b02cca3b4975a9ea583c53784b30cd62c442e5869f12ea147c32d8645069e2a143f387a528da14bc0df83870f6e51844a582252bde2b9a542c34f118623048c69113067a290c542961115ce130c579560f896653d43358b110b96147cb0787df152a252cac78a43156a585e2758ae6ac1f53d43358b1104d2196c32390b71ff2131419e8ae71532290a998c5eb2661458e2fd9162ab830f5c1d9558f8d4a563a971c67525c546661af82f092eb25d427594f5152925d625982690ad653d458289752b8212ccb0785cb29ea09a428f864515ce1a7c5428a43152a0cf49bc87df2b1e252a527c33d148525d6a7a897515ce293c25982690ad6159ca7a866d0c822c142fd855d24624664221918ea33312cc13494f50ace293c2b58b050bf646643ea8af309a22a528ccc66b0dc5293e25982690ae653d45854975896609a42b594f5160a1914805815729ea09a425985730c82159cb0b855d0bf625d4b0785cb0c8a46647f98a4eac2f19b49189460ac1f53d43358b1096a313ac5a84aaf89be2abaae0d4f514de583453195bd144612ccae085cb0bfe09a432086cf0dba29a42b9833d26f21f9c3d192c11245583626f8a52ab8319ac53654b586ae0d1413484b30c8e248c4f892cf14d256d436e8a5f296a046ca3a8a53016634caaded5bd29fa2982adec4eb14a54cc62b99330a9eb53d4aafc4ed09ea2a22a7ad55f09ea21d443894f51451557eaaf84b30c8a0cf4ade946eab3713b4ab0c4f31599557e33584f5152544563d1960c96770c5c1794ac9ab8229b255ac645150b059cab0914a94f317dc48e4a2f84de528a4b0d1bf15251bce19e911284d309a42768ae30de628fc45b88b329e909a61348b0e8de709a43798b0f114713b457146f3928e228c259833d22261f7c80882690b961a7c28f865b0c8a089c88a832302ae402c54286f3159109a625988a304d228bcacd833d22261f7c4b09011145e)))) (q (q (q (ReplayFast.packedGroup 6 0xb3c61347519476078c48f46838d0617cc3a84bb5976a2f1a833d067190531ae6358c0083c307843d084a52629419e648854b185d31ae5fb854b1811312e1b08c28983f0f241e78c7a960b149429492f8949f149429383b2932731dc2968c1691bf20f419e8992862316a432186c283c3576498390670f4216bc2d48c9f03c2055418c948d00fa189c15bc50d095907863d082b72446078215bd30720ce01d410f8c4b056e31ac1b38c092c3e407a15bc339232a0be446f8b1083c3419c63f8c97078e00e498386030f42149429481f5186a011c9e293ed149e0ce40f08311056e0a8c15a8bc7183e04ec99c88c1017e01fa0f0c047078e00e483382f90f42148c292812d02a2302457e8b05140a2c4484a81e12a024402527c5250f4214a40fa9067186a4fb42dc85a918d64d14588923d149d4fb63d0852510954f168338c97193e4c1c3d086df2356302464d850715e523d65218a0515b22c3a425c84b11ea078c40d5307a32a419c98386e1193d4c0e64f8c810a5a308297ad31f181148f62dc86552b81425658281e31409419e29287a10446148c9118590a0730f8ca0980791a8d31d61f18b6098bf16bc2d486250c5242545d7c22329492d861108d4696af16a432186ba8f4346543d0486d96fa100c63c485f860a4fa23d0cb1110da2ebcaec8b610f42148c292885f04462d5c2c8806918bd217e32485af0ca619542d485250a4e190c42f807d00ce087c81c86270c4a1b8c28683b320ce120c58f485f829a16e432a923d063631ac19e8c5f10be05cc19a4c5f8076029c08890708f431e8462f8339175e0be446f4c5f90da00ecaec8b610b5e19542d4864318d60d0419e899305920904312862718961b8c28983671811264e2d785b70caa16a44c9883f27d91e865d782f90f420ce446fc5230a4a317a3d0cbaf2bb20be432a85230a4a190c5ab82c9037e2bf458287a1161d21b643693032bb2149463a93c511bd31d61af8c7491bf21b42918baf25ea0c3498182b50b5216e412a8525294a4d1c46f4c5f95fa2c145878c5f2225237e2db85a90832324c5c288df19014c0e43692f50b7216a41a78256a5eb2ebc5b086490b7219542d48b5504a64bd484e814706be0bda436c86d03422ebc2dc85a926060d0cad982568f431e84a36530386924d7262fd15922a1237e2008a6e90db0d249818baf02a219542dc83352bb22d842db85a902ce095c12a934518be429c9f58c9b211e23fc46f84c510d94c0e32a85b9066a2ebcaec85a91812095c62fc5230a4a00fc9f580692709304615a825497cf2f945f3836917c12ebea858c5f2606304432a86432be20b1cb12803b16ca4bfc5d789eb13b202b426289a0975f4c0ca858c5f187e3044af8962502ee00ec5b28baf06922b9c0ae8a42a7df19d49f75625a606317cb11c5b90b52094aaf8cc3f0b7216a4a89c17f04a5317ea8595d916c257c462f8c090c3a302a62fd51306ca317430e8c5eabe30d24af8551787c6351aa88c2130f61542e29285292a16413ca88551398d618746365511982219242d785b70b7219542d482ef2a220d7c9a293ecaa2305c4a12d42506bd542e5b085af0b6e194c2d495132a1618a4a8895170a1e12dc9f38b1eaa2f304432485b90caa0bbc1798145035a01acae0835eaa17544c5b086490caa1b8cb0f951705de0bccb1193052a15588e2dc865525ca03f419a835eaa2f1b8c5b095172c3d588603b80751a8d544e98185b90b5205f412955118b5e148c2d485250c5218941f082170b214c0eaec8b612a224cfc98c85af0b524c0aa88c03f182219242d785b70caa16a4a8882190f62544c17755118caa190c1a782c50b7216a4a8853038c4a1b8c9818c092c3f16bc2d486250a26189a95cc50f257142fe01f8219217d5876292852708f60ed2606cc0d0a5a30aab0dc5af0b6e19542d493ecabe32d84324865504fa1ec486755eb87b24c52aecc52315fa1494582856b161d44068809112ab834fac19a55a78a4a14a48279256a63f4c7c5fa52f58b7216a4129827d0f61402e2db85a920152d96294852725e92d865b08b65232a1b82156c287067e0ab2aa6c5a90c8605f43614bc99842317c1548bc8aa2f085c3d853058a4a149cae04b65a43a14945b252f58ef642925b2d3050a46149497a8b64989b18146265513a7da0d7aa88c25502f230fe61f8bfd17f60d8c5fc550b8c92194c2888482a6b730249ad8bf8aa0b317c1b28c0aa9f70d1416154f5983a14b463e4b6997fe2df45f680c9026e57c2004c13701921be484d87050e2e027c004943696c3148c5b0852516d22c1c2b591950dc248729afc0fd26bd537e1f1858ea9bb0f7c22954b58d220d5c36954a587c2351aa40c5ad0b6a1892a38c3df21a612b2a35cefb0a063f82a2acefb1fca142c7f0541f805a07bc1d94fdd8a12141c7ee42b7856e0c42806d4db2019505e2e7865d0ada4b7c85b53c98c82191446552c19b6610947e852bd8d12118446552498bfe1a1ca82523980ca01a42545115a43219742e385e90ce6156c92491150fe548662e3954d26f143e633f90f891970134028848c91071934a4044bf947a059c245888309e2232c46684be9107221444194faa3b30d9c7c551cd81ea47328dfc0512791441e2df85ad29491c3e37382b084d7069480740b580c21be43bf870f016a0e9a132c26b0b42) (ReplayFast.packedGroup 6 0x16a4629817104a9163e02e8c26893b01740b78bfe80bb01740618a0480bb049c62a8139006a1494294836506d2318c620823f02ee413c60a8b7d18560aa40d8805d05190c2e291852503f6083c1058c7f1882187c1f0858e824f32040938b6d18821e545ff80cf026e0c2c39e80350a4614948108c7f041a1c7c5ea901d21361e3c5b48c7b18fa141c5758ae90ad612725b4c73d0e3e2f540a3934c8e3f1c7c3899274824f320427b8b6d18821e545ff80cf026e0c2c39e80350a4a40842868c7f18f6083460f95ed05ca1bec5ea846d01d6051c62881268f2b2db462087950e7a1c7c381816f16fa032c5b44c298a2632025b6c7950e3e1c4c5b68b7d007602341208177182a318c155816f17fe04dc08680eb01da41c40268bd496db1c7c3818c2916da442c5cc4b6d98522db43ca871f18e2312c5ff813724e1312e32a864302a2409484e4c298e7a039c3ca80c1227a2e625b6c79505462d5460a82ab18c62db40648c2782e22ffa5b6c73d0f2a1c7c3818b69813e020c502d40317311e5638f870317da1e545be8b05140a3102582c0cb268128165028bff0e7a05445f6871f0e26429c28793ff18f528165f6879516fa1c7c38193428f2b2fb450287948617011c1858b05185528165b48a0501de1c7c389810d05460aac5aa8c1496d3054439e80e100761c7c393813b025e31ec5ea83df205a4324615821b184e30523cacbff17da0354625473d8e3e1c9c01a873d1856011c4258b6d188207fc6148bff026e425412f8b9901aa4294614873d18562db462081ff008e1e5401a8b68a14b2db4620873d185600d4023871f0e4e212c0ff8c2917fe04dc84a825f228e2e6284acc79212a1e543804c4b831e2e62614c71f0e4e1cf4615884b0e261c0c2db85a918522df40b78bed2a9a31f420a90a527fe312c86a4c29813a41b40524b6d8e3e1c9c39e8c2b10961c0c6148b9916da2df4885c083013d2db66148b9916da05dc5f6817d031e2ffa5b6c241182a1cf4615871f0e4e2db2614c71f0e4e1cf4615884b0e26012c6388c1518522ffc09b910b0076022c83880eb048a318c155810ca2171cf4615871f0e4e212c6388c2917fe1c0c5be91df20db21b463e4c7180961c7c381803f16aa09041518b7d24e24d040978bed26be2f52614c71f0e4e1cf46158c15184e2db45be871f0e4e1cf4615884b0e0605c45f68c7d10da4eb2613c17d16db4d24631484b98f2034c06680d118822df45ff817d0482318c9a48c148f2b0eec425471f8e3e1cf610a87b08e3f1cf4615871f17aa04bc6138035008e2db437a80bf016230a239ec73d16fa00ec615871f17aa04bc6138035008e2db437a81090ca619543ca8c41019e03145ff8b990096022c0b7934a96db149429383bb10962ebc63f83c313cb0ecc63b473d98561c7c5ea812f184e011c01a86490caa193c292864316da1cf403d815502a231ec5ff80c90dea0f0498e89e496db01dc05f86f51096036c0728b6c9097148c292910a8e7b30ac38f8bd5025e309c02380351096310406586f507761cf42918525032a2ffc0d6827b0c0632048a985132675212e38f879517a91c7e38f906d18811c7e38f80bf019603145ae471f985607fc638871f1856011c01a85230a4a44d437a83bb109544d62dc813b18f64da41ac914b0625442e9c2933aa12b148c29286030c0a162c63f506d828e523438fc71f18a30b6c6384c2981762e62613c1ff040631046148c7e909740749c28c7e8e3f0b3438f8bd5025e03b4425811c96db2e640c98bfe909711b4292852708e611dc63d960118ed1e560cf900117311d4e02382030de90c2e023804518560b7c5ea41c383860b346138c71002a0074b0d83588387070c6148c5118fe1a4c4258c7a83871d4c60a81b104022db4185879503851d4e10080470432090499f8b7d05460c2c3a98c810066038c140861d0c4231e499d80cd213540761dd8c1f07863186b0e8c7698a71954321823f058a4cfa5b6c2a3267e30541548b6c98a330a463f8693189731ec2888c809853148c29293471901309e16682cf234a2f525b6c2a5177a05ec6314b5d973248945be4a0582fa318a4f5c3691881279689a8c76923f030c0678b929227085ca5248fd8ad615a458347c98f9206340c78b8891e718248368ab48f432ee41b48bb683c31e840f08a0491bf1494294821303e9212e0a990a6907f23cc5fd47c9979606645c64751807a14a4293809101ee00ba0f0c1e106921f220f0c7510f421f240f0835b18a60bec489481b8a4a14a410b81f48f931f2463081e118a2206c41f884b221648f2425c7a103c2212c628881b107a48f2425c65518a21494321884a907f1e841ae481b809a013c61347c983c2148c3e4881b003a019488f883f022a2eea40dc7c9232a206c47e89eb067648f4528481b8682237a3e4c751103619543a885b90f920cd44f2833d123d279632185a90d861d444bc47c98c8616a43e486c312f123ce9878bf68f93078432a87c9067a4fac48f484b85860b1480e91cd184d1d463d085250a5207e4425835b1852078c3a888f318c20cf48ca8b6c91e7149429487a103f2212c1ad8c2903c6078462982fb13ca23cc1a98b6c91e714943d0852903f2212c1ad8c290a46078c5ae94490ea1212e32a914f0a4a14a43d081f918961e84292884b03c623cc9f54c2797a6)) (q (ReplayFast.packedGroup 6 0x32c06681e900ba0e1c2db85a90a4a0afc48f87730a1e04345e58bf91802301c40d951108ee1014635841d14e11dce06681e90ee5247e3b986490ca6293c24647739806144464942bf8c92194c243857d019601743b9891f14362aec15f871f11d62f7255dc05d0a4a311c40d95110e3e3254618840514e1286e02e8387142b16dc2d4841c857f13dc06581e900ae016c02e8a1517f2300440d951106ea11d463582bf0751285602e85130e3e23ac64e491f8ee615f4066805d070e16dc2d4841917b2320c646847500ba323c475c40514bd1dce292852707711cc6086872d87a64c722becb77017e066c0cf8b79227a2dd21c6c0bf035907a60f480c901862dd485a933683d307a450d80bf244907a6294891f0a4a413c0618b5d03d2293c5cd805d123e206c5d18241171e14b405f8b910a960e3410f8ba70c420a021c6cb9f1746148c2928b950d262d620f4c0c316ba293c5cd805d123e206c5d1852304822e3c296803b017e14941ef81e917122db45c8854b11d642ecad38b95059e28520f4c3df00ba030c5ae8a4f17360dd448f881b1746148c1208b8f0a5a00ec02d80bf0c9214940268149217601fc5ca82131722152c55d81e90ee60e341fd92fb089e4d643be81e109de0ea20f4c1b100b60164398872d0f2e07a40e382fd0af92db602788df2176569a5b4c05d070e264c2a58c0c96bb022c850891e949f149429393e490370f8440d43a586ea0e9248fc91f01aa293a59ec20d041e082459e8c3c8617148c292830a96ab148c29481fb040a077460e4b538786426a59ec5b90b52303c6088b549607087c1404a9781de1bea53ac22321311e3e870936b01d61e3c5f94a4f819e03245bd4a47a3b60d72513c049008e30b2512c13d18b1286e0688b9c942f2bac2b58ae8940b325c9b08c8893d7144c31086e89077100c41d49e5844640ea3d8c5af0a4616a4292858b16c218a202ec05d2bd61ec402e48738e0e4f32436c12f2bd9212e0a281ac9037148c292861f21451ec62db917f0a46149c1cd4751993e3134649473d952e2a9a38fc71f08e211cc5eb471f990a11dc5ed4311828a47f20e1c04d01fa1e3a093c5131939020621184251905017602e8bbd024e2fb4040816d17fd0206040873c824f02040ce8b98810302045ea804b00ba2ef43a8831081031c7c63c804b00ba2ef40938c7d038613dc01e80f520e202040458b7d10da0334050870b0f124e3c63b879587aa587238fc12703861434640431197da0c440c68bfe824f0c445ff812717da1c7c0c790b51731049e1888bff00ba2ef4093873d832e2e6238fc3110a2e070a188cc7d00ba2ef42db86530b7219542d4817902da05ec25e841d17da318c18883350e3e21b439e84af067a289239eca7502ba289a38fcc2903851a063248653009a0144244458fa49a2c0a1fec3fd15dd127602591ce87fb148c2928b528617186c2c541c3a32a16dc2d481c3083a31f432984b721a9070e63e81c317da12bc2db8653096e01745de85b90caa16a4321817902fe2ffc63183350d8613f4523833d1679070e02e8bbd038605cc5be41c380ba2ef42db8653096e31f42d48643013a10740ba86c321a9049e0258750821b1494293868080bb01740938c550212082c1038c4118a6305202ec05d18f2049c62a813903862f5407683fd16fa1274086871706161cac069884b188230acad388de893b049c62a82a9054e30541248c6287fb070c5ea80ed008a017463c812718aa04e4084803516e616bc29185a9019a0c2c08682a305520a9c60a8c5305964c646208c2b24ae31fc99d8627232a0b3c302883b142e1c0450d83fd04c2096c803430b81da011463c812718aa04e401a85250a4e1c4438b871d21360eec99d83bf18ee0ed4236811d059a0b3c40d8c2a8387017463c812718aa04e401a804d03860c2c38b849d0b1e2e6402186f50e061c7c60a82a926ee04345f680eb0e7a1e3e2948527007621ca38fc05d18f2127401a81c3024e315409c858f1732010c37a870306161c5c02685290a4e00fc38f82a3021a03ac077802f17da023439ecb7d20da4f3238fc1270212314c620804318aa04e401a852305964c64615931318fd163e02e8c79093a0c2c38b81c3009a049c62a8139006a148c2c78c410e3e305401f935f17da03bc08682a3054e0b2c98c8c63185631fc124875316fa1c0c582471f86161c5c02e8c79093a070c0938c55027200d4154810d000a0034861458f824e31540848c53182a4ddc89f8bec893b02fc06380cd16b90c2e02e8c790e560c2c069884b18825444615430b80ba31e40e1812718aa04e401a909b008e30ac185807d0f610c2e01a805d18f2070c0938c550272426c0248a4f18ed070e1dd83cb077e318463d405d824e042432a864300ba0d3c162405d824e31540e18bff13d601745f680ef024e315409c830b021a1c5c395810918a630542928529209e487c61541c3824e315409c80e5093a070c61588df2b4e051461481ac893b01745f680ef024e315409c830b021a1c5c3838c41093a2c145be449d9882049c62a817d06c6318a185c05d17da049c62a830b0272042401a85230a4a14a429382a9054e30546318c5303ba4c641248c4100fa31fc5be80cb26821c1494589e480bb049c08486550c86127402e82c70b1e4d7202ec05d17fe127409381090b72) (ReplayFast.packedGroup 6 0xfa441146bd90ae52e413788030bee08944528409111220dc339954f0fe61ce483281df03ce2074036909d063a174c36286bd0c82191c867488984de200c42b8225114a151c2fb828727d20cec9bd830524aa1d6c338867b0e7223bc913906503be43bc30e94111112108c7cd48a591f252e42eb826f268a1024117883910be216242bc22506aa23e42eb83391006089401d803f0ce61cec42c822f0686094c41c954f04de0c1485e473b8ce60ce4401822524aa0a1c1a7883882230a9408846c7867e2d62112c2250b8e17a43018857116619cc363873a913f13d444448578cba22ca40fc33d16b12006339873a8ffb1bbc55a46c7867201ac037828129710896455803d007e207c0ac90fb103e01048d185d71002173c44f82250ffa214c2fb86630e7619cc42b42259002173c1a7804123464d144fe82250d8e202244fc33d109d207e40085cf1006227caed85d7114a0ce49a2822f0682207a452c89f100617dc40085cf0e7619cc5388856913f1994412480196ba22ac43185d7007e010440085cb104a199444f8543143622cc2b388a50ce617bc3f8879d060a1a5a400c825007600fc3328b6910021fbc37786b3067252f48874b698ce622ca5aec34f08112d6611386c69577174450d4801aa9e13d44004a718bae331a50dc03f0082574250cc349297127f601e803f29720b0413782f9220127ae2f4860890db0114436499387e24d8a48fc5d10a8523ae022914290930bfc1b5484583363472204c40928bd210e145833d0cba46d241fce9505563ae23e4ce6b242238923c1ce991dde14b4770477d9d363be23b9c13d1bd91cc6344924a8e5b214c2a388588e3f210c2a388448de723ec42486f315b20a4c42e45cda2b21a722bec69102b20a4443745478cd2151a24ec35308130564148955c871b13cc27a8878857f4ab492e937682230aa46fb4057884a108c7dd400d83d2017432986550a46190c0068057179605e40b7817d175a041c5e9838d171203140888bcf17be09045e690230e45044602b80c7018a2f6440d8bce80b731240628ba080b3079c4c64057801a07a405f805702f2016460180c7244a2e3202cc1e9001a015c0bc805902e62f843e48523048201741c3817910364bd432a81730b7205fc19a8bfd0b52190c36185252a220e345278c6b022228ec4ef833f16b50166006805703d205e40bf8bf9018a034c5c68c03071a293c08885b90b52094432486550a46149499982cb26320bcc41f8c6b13f9015e00681e900ae05bc0bb805917f2031406a8b8c80b307a45fe8bb1001a01741c386550a46190c120805b17ea0b242048b8c80af00340f486530caa041c1c6857d0ca619540838059001a00ec02b80bf0b6e190c0be954d097a0afc06380c50e3e143c1ef849d0482206c5b690230b9a06645f845cd80ba0e1c292858f21aa0fec805907100a22ed4028805d01da4a8c4148c650556305a24ec19917c90afe1c6819b17150166006803b0ca6195429485270c860164120805b093a041c2e6817d20460afc5c38b97171e0aac41480a7005d0afe32a800d00b2016c24e85cd02fa194c2db84bd0c86148c12090232a9a0174063871f10360afc64b8bc31836319c391c52d18251c7e0cc8bee857f0034291824100ba0274396810d10360afc5d9932927a62f1a15fc05d070e148c15f8c8918ca305c4c98c12857f03b423a82be8b9b07a42bec7c917c11276291824100ba0e1c32181e90caa05bc0bb8bb117ea2e345fe82c908130aac06389b91806206c97a405b801a02fc3298655071a44f408340598ca6190c006809d03d219542d4805917f230145d880c501a603b45c68c03149e0e343968c01020e058423a81770d860afa02cc00d0b6e194c32a816f2a9a12f4083838d00b2016c5cf84750939016e23680c7018a3114623810d08ea310a02cc05b0812127406380c5188a1cb402c449d97262e6c398933c8813194c006809d00b619241cf848900b203145c380ed173e034c15f438d807614a4293849c857f015c02d805d0a464a8c56790e124be2b5c56684c10b9a197c3588783081101666238bb7189203b48708ad709862b32006c57d01960e343b9872d021a00346218bcf188e11d402e83870b6e16a420e88eb189100363b9838d0e5a043415f857d018207a405f805d070e148c292881b0e3e003416688df203e2f2c5c68c05181231ac6008475164e4c7c89e823f26660602006d5110e3e1dcc40d838d0e5a043415f81e900ae016c02c80bf00ba247c80f8c0517ee31ac600837508ea0ea4391877d001a4dc248fc71f057e07a405f901f17951c7e3b9881b071a1cb408682bf03d2569c46f891f0e3e2fec2928c05181231ac3498a188e3f4654ad3881b0e5a04344f5931b0e3e283a48fd5a711be20fc48f90a68e5b1924329872d0911247ead388df103601ec0a5931d18a6043450d8a710caa148c3218bdf175a2f345e8891f1df929c65388c35059e3172538c11b15a1286e32a8643058e148c29289fb13fa25fc5b4930a8ee70afc2be80cb019a07a405f86550c86300c5ec8c452a2230bc80f8c572b4e0b3c0d6814b1782314c1638c19055225fa1c6c7730afa03340f48c0302a60afc1c64773817e0afc94b8772923f01741c3852d181a4c041678bcc8ee70f7c15f857d019607a405f8bf908a6188460542bf8afa))) (q (q (ReplayFast.packedGroup 6 0xa3e00283df0ed500de01b828e8873054421c48318296429a34fc69f200d20b632b8882851b00dc146482b8b8a4cc23dec4f70f79202633c95c28d471a8ca8441698b8a202204bc09702d10ab633282ac904b16cc542471f8cbe1c7a411c15920490e9609792a883fb0ef41d2403b852600ea0f2c1fd03c90a7614e951c90430564a97481982b2469a40ac1592321204e0ac92b4901f056496242c382b20b0a164c15905910b160ac82c48cdf0564337470982b21c22405c15922b50a3e143828e8fc70564a4745db8bb61f8a404c5e7213d1fb60ac87ec900f05648114803850e22ea3e1c6650f851bae2e886ea8ff70d3c71647f9869e52a23ead4eb1e791cee1a794c08e5b197ca29471f8ce6513a379c44724f51af601c9388802700141f182212199000e20080070e0a0284001800b00251ae60ac93748c733b740cb8d9a8b3b1bbc3ab82872562167418f45918cfa1f3217bc2f705de0404a3d4547831e34ba297c895098622fa244c6410c8a122224ec13f027a1a62119c06500c606b20b4c005046605a222fc2e30cb10afe0d882be858f05641634439a46a06b2204c2db06250fce2c29104876b0f1c003438f800a4ea2192c375077a0e3a144c03301821bb2112c14f286506d6348848280e301dc03a859280df0bb48f382f080db19cc33d8b4680d7197457140578cba19944df4041878a0f347de403f8f3a1d3c33c82fd2b960b442b394b2807b097c792403b82b253ea018c5e10033093c12a81b503b9005e82782f2802b009c1f995ab26121072009c03908020f148af40098b4e16d412b400596ba0024431806b00de0014140803b007e178c8838252801321c40028289101e10ac035807107f6113c00a806d007a00fc020806f00123c446ff82a906363daa004c00900321d040028289101e10ac2f58325102a173c035807107f6113c00980b9002a005c01f806f00ae1f9c3d186070ace00c4a648d6303e20b9c0cf8e3480af173c33286b30d6210141124031807e01042b3852d29c100660028289101e10ac2f5806b00e20fec22780130172005c00c804100de07cc1d9880b00ae0ed421280050512203c21585eb064a20542e780150cca01ac03883fb089e004c05c803d007e358c68b80311ad60aac35c854b25bd0ed6192881500763404202941710250a261448005064a23dc2e7801523d62154035800500de0a0450c428980d601c400283fb089e004c05c803f08560a240598d6285130014144806b007a01bc14082751bc10a2600a800500d601bc1548289050209d4796428980da01bc18d4225807a00ec01f8cbf05563352018c03b0082367c2028cb0802b001441a87fb04ea01ac0378281002601c405c8823016613ac278882d105650f4410844f085635ca002c825000a002611288c0800b01bc036831b081222cc1a0866500de01c418280150a56172c88987e70fca1fa43d287470f3a1da414485670b221a5ca36852f0d3a18e433b81c1078e0abc1da91810c3a186c1b6813b0062001401d803119b23394067850b0ff20b92002c0c90012000c002809f241650da1dac06b00261b74ada8807017245bc43b4289802a0c1401f804105121b748764289860a00541a091130fca1e743a3866500da01ac01e803b0062004c01f8041017206b487582891e0a33ac7b78def1b0a1a740e08043078e0022144c305007a00ec01880410aee15d41448de919c635f409b80c90086020c86f42898aea15dc182803d007e14b48e58dd51ac2329c144813700861bea00ac03f00820ed448f83b5060a0d0421c88e1101201b40358015002602e40d681a51d760db43b194930eae048c9bd835710a510e618285fd0076010436e87d51ee233b443484051f050ed6182806b002610e436e95b5076a202405c916f10fd0ed60368015003201c455d84a9076a3dfc092917b112110e644c8803060a180c036806b0076004c02080b9035a069475e8ec71996353430d80b308723afa204c32511f20c1440a85d714e2216419d937b20221d84204845f21e209bc9f4445f864a23e4182881514e2216419d937b0eb240443b084090ace117c96588d088bf1e74330830529a5102619286dd11ca0db2192c45f00de0d54204806d06360c9401e803f2222213c41b445f86aa1024412432586aa0c94035803b007e01bc36c8281049d0fa62e2845e84cf089c133411182223d741558dee864b0894192881903c201ac01d803f00de17841aa94b9297a09bc140860f205e102442e88fb10be20f2192c22500da01bc47d8325107a0c6c182883728710c96112849d0de5015e02b8d9f08423672112c73b113e08941f486bd06490fa6035806f07d20a0439d803f20e5089644f806b00de0fa4140873b1006089401f94790a8e41cc39645479006227ca3c873b0a8e08940f395290e3e127441843258ce60fa4401803d0076215441a8287103a553c19c87ef0eae0c940ab81888e7708941f488f7100609d442b8889044a23e4036806f29721cec42c834310720c6c1828f3091130fa4035806f0501215e1f486c50dc1213e01e803f054a0a9c6ed4837807a00fc78382ab1be1207614392548d7b0d4c20443e99006089442b88a50ba60fa49a2822f109d0fa6112880310ae22942e994b9007600fca5e84090a8e01044448831106e19ccaa787f30d7a188420c88212b9a) (ReplayFast.packedGroup 6 0x3c4a625c02902d5215e6258d56820f041c42b4d1f832e350a67ec19119f9347670f86051c61346e75986051df1313662685349a2f34f40c98e1099d71814a678cfa99bb065c68d4c7d99d63d5c1b38f2c98a331442668c7d1dbe337413b8e67033a352a66ec6fb10da03bc7054c4da06640f46268cdc981b3abc6068ebe99fb065470a4cd9808a336263bc4251ee5310e0678c42988b31145d0453599fa3732266c4cd188509e629a8279188514d629a8c769a2706447064d11865623440b54c8185ae0c4a622c3692925309e09b8c449827065c6404bff9c56066c73745358a6a3b9c7158dcd18263bba29ac60517fd13360698c2680171c6c3af84cc800f001c29a80390df21c14202938d0016457a29ac7050a692ffe5ff83bf1dd134369f9802e99ff14a432c4cfd9b8a18146e94c4d884e2ffc3028c4c99f73aa43028ec499d70d941b48f3499c7533c1b28f368e1b058c017428985121c3492c4cdda06621b47154cd98092011c71b4cd59e0608247c04c7d808a31f2665c04f042601fa41fc83f054e0aa474b4cc7a92a3482658c0d71095329e8fe8e7e994b3adc6bb81931c79321675b818d1c792dbe5b78c81832a347a63fcd9b1dba064c72c4c7d8086347263dc0cd018236ca63cc03526691dce1cb877298ef37147508eb504063132638c139026e04bc7104c679a12442c6d9409fa6ae027c0418da097af37741b28dde8f931f245eb4c59819a3162632ceb71e720d947984c6398c63f8c1e18fd098c70f341df8fd698c3086410f82c098bb203caeb4c598182345a068cc590192034466e4c59999203347574847908e352c0608cc898af072c1634c559cee357c0cc8e3298a3344c0ce8dc098532f546144c4d9d5e3ad470f83cd10d9312e0cf8e2a988f36cc0c98e5e988b04f40988dbe97432f545d04c43a47e48ec6b94c35986a31067a38f4c986b142c2838f4891ff352c0cf8e1e908f03240618caa902f06a40d5807e88a3205c423845111fd23ce2e3865d11e530c673f819b1c7930be8898663248530ae1378c2a985b3a3c778818d1cbd30ae897836706c63b1a614cd111b82064c6dd495f8c064bcc4af8926984f03146ab4c1f8b26492403f43d180a20f4403f4c1b8d52049436492aa981f013c6074c17808634a260ac0c50196329208ec0ed0239304e1e1886c982339940c98db8981f227c01781b305912d4e0248b52981b0d8c7654bff9ba621b47184aaf89aa2aba5fec3ff24d12fd61e2938097db0b9c091445fa0a2056422f4be5808e010c6a44be197c22f9410681ff1e3d2f965f08f1504063cba5f0c201041e082c78b4bdb9e4207fc7984bd98c3a3a7a181d29906490b4e150882c826b0c0c16981350d31173632e8341060a17349bc4bd79c1e39ac0c98d3a8f931f240c7818d1a49117e23c845e97ab0644422cbd5033a21125eacd35033e382a5e9c1390df52f365e68bd31a1a0ffc67f4bd38802100c7e34a5b932a2484510942b14b52f3e6bb8e7f033238f25e6cfc31a1210147f04bc3884610846d54bbd840e082c77f4003878a000a5dbc65d28352ed62b692e29767146428a838f82a203941c74bb18a4617742e045558b7e16d4af0453b879e083c34993d480030ffc1e280cd086e1e1c3c2876f0e0600049c643dd841e00d409c928a872f04ec09f81411b8d08de0d98555009e0f7429d823710b20e5a2c8c287067619942c84bad82b246725d0cd371cce064c7064b9f9e1e3d941548dfa822f045c88c818d032635025cecd571d4a097c75742ed809a013c1764b3f809e085c03f4b1388f20bca4afc95f085624ca552ce7f1d1e181474947cb89be136c55247bd89c21f2a39ecb130e7a1ef459f4b9b8ce657ea2a4c54903c646c46b69147017a02ec73c802300e6035c0918ea7031a38e25ccc35727350c7e143833b063d2a161fa8a848c5b1b7c3164b9780f646a25cad24715f12e4e11693dc97230df41cc4b8f843e086c1274b8d8ba617f436c862297172dec161829503e12e260769350970f00cc065909a8b3b03349d6433f867e16725bec04f036623425bdc29105852de610c82c2948b4d6457743eb87d6435c2629056939f291459a89572a52273a5bbc227067a17b413a85c723861d6c3f38b75ab4a18cc55a4585842253da0f6c1ed0b0a50820edc34328ae08bc14991dd0bba076ca4f4b73806600e467e8ce30d2633ea5b6d5bf0a2d2da62249168907b0d1441e40f981f2522a078c0f102152c1606581ff21ba2c125b2d34905561cac38b83a4800b001491e4b5d800a2d925a3c00528e12aee0029036950b001483f4a71800a46fa50dc0052019286600294e293fb0014b08491f800a550247dc00529b523e6002946691ef0014abc48ef800a54da472c0052911074e00281d291c3001480c48d1800a51a2460c00521a522ee00290c89167001485648ab800a4bc2452c0052809227e00293f09133001485d4895800a3fb23bdc0050ef5224600290149113001497e4883800a474a43fc005245521de002913290e3001483b4235800a08d2434c00520e9218e00290cc8f7700143dd485d800a41f242cc00520f1215e00290708b3700142cd4855800a40b2017c005005d01fe002807e90a717f41b0484f81320fe241ec005247a205241cc6a92acd20de809937c906b194c32586510c8a56523b5c5ff03e5)) (q (ReplayFast.packedGroup 6 0x1b2c364823b02aa367482d923305ae1204254947f05b20a8c66c82c90776418ca2d824b030a2344a25800d265e4cac69e813718f108ee11c86c909461b6c0f9866f0a2248e402f86a904761494a9693a1004e00ac01683810cb234440c2423b894603e411c80d50db607cc337952b0a22180c41b824d00be4c8c8318c3f14ee338c60d923b189908e60f9823909461b6c337824d00be1aa46ce905b0d16163414885af059219643b582f68473128c3a093230a22180c41b824d01f2017c8318b631a9233ac75a41f3849a03e4354853720b608ec11e86cb047203540f9423d81f2035411e423b8bba54b463893b10476150a0f9c1f30946144402f853d030907ce6dd80f90a461aa43658603106e128c288824d247207446b781f311a244b4a428be11ac609e211ec24d0a6e416c2ee84a30a22180c41b80f900be1d0411e8dbb0b6a418c128876b17c206149bf8cc704f1023604686a90a7235bc0e8927910d2344432c4239848208e4a78837b176114f62ee94f104a2531c1178cfc847b1aa436b8641047a015205ad39f016910669cf8c7c847b54ac1bd925a81f3180c02f84a30a22143427b80f9029e120425483e322da08f407b937f022a14dc9918cd10832344c6714419829e03dc08a8d130ff508f6288818681f3017c2518511031503467598ecf06c63b0a05accc71089017e301805f0a4a148c6e380b5264605dc06a8bf2816b017c29285272c02017429180b509ee14349918b83193632446448421000102d602f8649232a50c42db86530a4616a432186a90c06404c669834f096e33fca6e841921aa326c64794f514ad017e07c817502ee128c126923901f22ffc288850d0c0603442f19289082e0f6c25488890292344c20b869b07de0e642f19175169e4a2427b86a90c06094c02f853d03a2156442c92790d921a2c0fb80b9292602d41b48b6e816b2f846688bd7016903461268bff0c0608f41f18c1f17b2128c07c8603047a371c3a0824d23da0f8c19487c917fe307c0a4812d0bba17fc9da85110a1a1aa467e80b72742524c66780d11dbe1a7447f9497198a215c105883a8f9333f41ca423d8c06344c251824d069e416c07c8bff0a221434068823d26fe31349bf913d1ac51e0e0228c1686f70f6c50f424d80fa3712122c295058d08f607c83db23060e5450f84b7069234d207cc0f9015a128c1bd83e3095203e411e824d02924ed412285110f060354622478387c612a40a4814f0c061aa46e385ff0b82287c09686870a22143406a88250aae314234ec049008a38a21bdc0f9015a03e4126823d0492091425185110a1a0d3c0bf837b2a561f2436486870d164c8c6ce878300f605246a4869c8f0712048d987828f930deca9586db0cde14343e486cb1836272403d8155181a1a76288850d0ab24c8c1db869c9393144428684a9090245ac99393230f07303434ecc270a6a1e0c4e4869d1dc91f2636d866f0a221d0406a93231aba1f240aa8d488f9337043e4437b8a221aa42a183db072a12a41bd814917621b2c63e4bff80ee01cc25440f98946144407c83e31b9103e625186db01f219bc2ee81590a2214340c1814f20a212a424083bb07b64c9c2a1823f181a034427b903d139233445ff8d371a3a181467d83ff008a4a6c66440f98c0603e43438dc71b853726add84a89b8f0f8c2c98dc580f212a26e1c4a301f21a1c288850d09ee0d3c0c1814f20a212a424083db00aa4c8c68f8cd081f3128c28886a901f136760aa9487278103e61a780f90305346e08b8e189a274a1474f84a899fb518c69a4ba1974221125cecb9d1fbd1f563ea8f6498fb03543e4476b83661daa606ccfd1a3e18140ca8d129393346c77647838f063b9c6ce8e2b08ee27225ebc6051d592ac65eb836906ce379201ec03d1b3129de63e8c0c848f08e412385c094af295c5588a57085629da671cce31eba0d9c7974dc18d5204948d9868b255536fe75586051d95350e2d591b699a333447778ef91a863ba26dec5a72af929ee2b9856d14f531c68b68558984f309c6384dbb87aa0eda60dc1491835357673a819d1ab927d617d89f497e72e8c0ce8bf28d3b0ffc77492691ce9156635494c92a5a40d42ac469b8bc6106a317c69b0c5e1a7204ac095017935c69c9939102d5267e4cf89990986266a6b7c24b279535862d5950293c335c473e495f84ea257a4efc60313c215cc4ef4d579cf606746b74b6396c63b5a5cec3c907863eea5b1cd611ec102d66b485351dde2e7475f8ee71aae2dac2668ea5006a04e41e1854b016906ee0dd81f8907f20fc6e18dc7054a3722155cb63055637cc1548f089b3f060c12281849b3b36746e64b6b9aae10947734b6385560a9c1528dd896b72d8c5b58b5a9b3b3afc1548e98952f04dc54b42ab9e0237ac1558f569ad3012402380431ad135f610d831a989700946254d439c62100c6a14d7387c6425a65ec035007200cc65e4cffa76e1c6467f48378a1a20da6b1d493199f0da460940d181a2333a6b0c3651f0d352e0c98d96982f012460b4c7198e236f40998dc69a933cfc1b48f669a8711dc9ca4d3d8c0614942c5935a9a6f39b40cd8e26800f101400340d1819e0342667c0d101a6032c6674d35804e52aa690c32b0cb1347e0c881951c352e865ea8ba11a3e181467e4be397c62bba020c3bf0081335666a8207041e) (ReplayFast.packedGroup 6 0x1a348b14b7f80ba10141ff8b7e98972b8c2608a6a8f6316bc2d487b10c45311e02e8387015a2852618c673050e57247fa4c2f8c2e170260dcc4b1a6a03f4686492598362494261892c973b0f8c1ef8626808301045ce4c2d87c60f7c3154c2987b6311a60bc2ff060a25f2608c66113812fd613e827f00fd2f5e33289b688374a7431343ef88360fbca684bd5884610846aa4bc3a8d613ec27e8ef094b7296ca4b4b4f833a3542552cd9b1cb206647464845954a21140ca8cdc91ef55d447b426784ea099a581cb5701523272240c23b09012afe47d82f081532d7486a4003819a000a00ac0a900290bde32b82f693fb0d3c4fe4abb9a46353a20ad1b108292abe10982808ee704dc3b94aab81960292552c15717a92a362e58c2e85a70a6416947cb89c21f2a541c33d28dd0476097811c94ff05148534a7ba57a2aea3b5c2110ed521c61958870901719d440548ef8bc623ba459c5bf1165296e0ca81971a5d29665eb8fae94af509c4f0c4e1155d265649f8949098624f2297c52f113920ee8c193b109192096320954687ab0f541d947519c86067c6c147418842108c68a400d94f60032271c4e30e8213a42728aa08e832aac2778b1a886b533420184051ed510ce67d8ebe882b44e40fc8295058510462088191032a3862208ce73033638ba050c0a11cee066c71940a183223132006ca8314fd00065a784a30002053c00680a102f2090a050c4a3001a00040a782430002053c25483db001a180c8c08dc72816128c6dd816d273e13dc90a875110762a9404280a08473305c7e64001969e0002070ca571d1d000607081492816003420a80e123661a2c006939b1732521408086cf0b5e317400080d5230200acb00937f05b6180c0be93f51ae62a94412878314ae10447a98f8506c608e2208c60513c2355c15389a281c30004056800d01c210cc3018277082908ee0cb81951a65038621a83df001a000421980e12302180c6dd80d5089e23fc1fd8dc7082208f4240820d019e08ea21ac00d000210cc8c086030a3610d406a8c10847708ec0bb949b090108ee6148bd5108a1d0409b86bd047510ce00080dd0c0610cc581800d000203748c086030866453494b850f02de03546328c310c0a215e6dc819f1cc910ce3018d1308651e0e5e192c08b9b0d8c7c24433800203740b7929709ee143c00691810c06371c00080d5001a46046dd882518ca2a940778c31086618141058f84886700d43c18c630a8e31942e684330df517365e189e90ab3031c0698d7681c3404c070851a800315640a48c2d000115665a78559001a000425181830a36111489e95b911fe524c1b484808ab300040a9939717e908f611e94be890338cc0cf8d5e80032d3c000427787be2a32000c60300020f7c5ff844e800309dc3dc800d2302180c6e3800d000209dc5ff913d10ad105628d84a284ef000400691810c0636ec240814926fe46cca19939b05b632f41738d691b8e1054412813704ee1562240c00d2302180c6e3800d182200063018d13242a00349cb86032302371c8d6815309520f6c24084f70b9a06249bf80008b9b4e5c00686032302371c8d68825049a17340a984a907b6120427b8171154a03bc00092e5242e04045cc939b05b6203c6288bcd178629744ca830514b500063a8883b18ca2f345e1800114ba29642b68fc88ad32afc2b48ac298cb397c0cf8db298273e342008cf297e709d447fcc1311fd211e5f9884698ab143c94e4c51979a3dec7028fd11f8604e49514c17884a36ba52bc19d1b65028652b883b182e100c050870b0f1201045e18436989b065470e4c2d8952502c6164c4787be105a622c603050117c62f88ed29887227c164475f8ebe1c6a616c3db082d30561aa818a982310546088ca50c0a3052615c0c3019232da60dc4c709822572493c96312b21314493446ba85a11aa60bc0cd01a6031c6554c15988e3bc2606c37d08d52fd6a1984168a8f04bc09c8e4684ef151c13b836919da3dc45fa8e848a8f151c78c4bf3819e30525ecc5e304a92f5e3028fb8976302b40c14ba18b4e573a266cc4309992dbe12094f0969f180c6894a7786ca3e0a52bcdb31d1e066472f49c99856319242bc415154a063461684190c0a399241bc8371db920ee66f8d0f0c0a342241bd1671d1920966f18e090c0a38123e4c18f1b351d467f08f510c0a3f9a3a0d11b1a2e063c0c68d268a7b315429e8d45032638722acc4150ab22a9234ec27527c5173630185250a46537c3a84559831e36ca2a3c047197a337c7a18f311cfe08045fa453d831e06346994419990a39fa08bcd1b022e151c88c403d807a3cf220ad0271d6d09e61948358847b065c0ca8d308477065470942399d0e06746c741f3a24a12f2083c5a90b6e105207ccdbf1da1003607c80ad001902d632a8653020d017e44f82c4801b00340a784a922da0f6c1f180f902e6128c2888603106e093402f81f32646106406a8d5d016a48cc68f40b582e6128c28880b483e705cc28885dd0a6e150c828824101aa2e82046c33d1319003625186db0a22180c41b824d247203e402f848f001a159c1f193b51b8e47b46a386870bfe1d040c2808d02ae0b04301906314ee104c56490690b8e07cc2e689031fe626320f9c947147e40144df400d89461b6c2888603106e093491c80f900be1aa40f9866f0472))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bde29185252641193e5ef8193174515ee1ff843c89c7146421b86dd03c2180c02e8039070e16dc3298c07192a07a41e3813f0a2e0c2c31084b71936293c9f38c4909c62c74643836725fe0834907804918d21bdc3ef864f0f2e3fbca7a85ef0af5153607690e0886f10dc5278753188e1494291858b15fe2f2221bc7530a4a148c2c5805d070e041c21b839f15fe302464883ff14da29945338a6914d619742e586750bce15343d487ab0dde1f04359836713cd10de02e87530a4a148c2c584f715fe302464b8c91191210dc09f83ff06ea11b4450443780ba0e1c99d81070a4a30246488c8903d20ffc1ba8a6714be0e2c1d186ff0f0a10da5e4c5b70ca612dc64b8649090632242388a5f159a131456b47538a4a148c2c58aff19351c9e02e80391816327c61c8bc903d204dc1e487270ea5309607383df1131308e5fd8c230416309261ecaff24392fae1af819117d52bfe29185252646148c2928afe983b0ffc64942bf98b630cc60e8bc5057e2fc25dccc6918b60d8c624472380ba1954291824102f2201c60e8723178904f602e83bd078a320a09bc137027a2ee25fdc20103fe30f2327c05d070e1924329864f0a46190c10d82b519fd2fe60f48c0301a62fe2512cbfb144a30126efc05d078a0f1c6464ddd991e140c6034ddb843a0b0a5fdc141027e2fea6ecc2b504a51156034806308a9285e50b8aee9bab128c5534dcf8ba64b525e8caef05fe27e25e5c06900ce351a122c24517f604cc5e54245826204f45e841f1a27209140f84d3da86a4a64903446f88de29025edcd3d17b50bd62fe82f49a8736f41278d4320d2077204ac0950b810e9e1df83a722fa10ea6e3cfa31f3e14147cd4993aa7a264a6e2c69105e536fe81883b2957f19cc910869889370f2c860849a8407080c5a9473f8d222afa397c72f0e7d369e7718f40982f4e2c63841f983f207c21f9c5ad21ed07e61f981f897ab121c5b5865711050d6e817835a80df1a44037487f890a014443f4b6b8c82191424349f59b7e37144df49899312275229ac8971136371a11cc535047126264d784e9131126be4d78c1713e914d621084231b4d10ce5ea8b6a81f303e421982a70a692dce34995148ee71dcc6ea8fdb07923efa458cb731161372e07688ea886f10dc3b9c3cb1bb10e5e3b983971b9d370e0fc81f7004a01d405c4dbb855613fc6e18dba956300d401c8ab11b95373e7608139027a373a6ecc3c5079a3f126eac3c7079e3f026e9c241155e06f220fc393083d373633f90b9210937068ca8dc09b9308b443b49658ada15cc4b24dc787960b9224dc3cb0935371617f897e9b8737d41548f0a9b8308bc2f08dbd1a8617024e6c98105fe27324f1c9e3160d26be60b89ae8033178c00c4dbf85f60c145004dbbabe63d626d7c2fb060a283a628c3050ce631426c2c673060a0a1c969929294bb11c423b8e4c942736140cf8e4493df15b417f8e3b0c6647224eac9ef13060bfc4ea49ef860a275417d8a1283cf29740f389ee8d77174c36f86ba9b3b4574a744d838dbe2c2a5afcaaf044253225adce9f11210b1e14882c68d3b2d6c5af4695844e1a722a7c65d147d10be32e842e88df2c340f38a02885f0a2c23787348743171c32e856d0cea2ad447987e70fca1eb43d1879d0a9e153430394e90d2a07fc1d0842f02820b926b9cf9108e6392a6b1d0110c76563a3e3c663147111be3e3905f08de1d3440447eb86fe213a342c47308e2397201fc285007d154634281e30fd615426aec2fb2851355e7cf84731ca135562b688f285130d2c8cf404380860a226a7c5ab0b66188a609cc131f31296652c8f409a9334347354cfd89f233f269ec20104163c6269bcc2b0182357a69ac15919e65652698ca9109222a1a691ccc7098e347e56b84911619331e6638a5e9a3b366472b81991d15287e4d98491137d16265c7824f05720c6a2c3c5890b0e01fa043c3d9143d02160428087196d346e2d585b30c4d219e072901e8bab219c45f441b8baa106a68bc64705e5219e26388669a2b0f041e78faa9a273d8c76c83691e7532f63108e9e8dcb32f43724d11832a383a687c5ad0b6a189a686c19b1c4920fe120883e998f12445354b25998e3b2255cd1d91e811ef60e481bc873b1ef459284f115710e6e1ce839b00fa4db2684c7f7234200c267ecf4d0a023aca61acc35245e3abc2828eb099f701dcaf44cf382b24b0a66cccd90a0213e476d4cd99f6213f476c4cd387b20f4c1c240e9815603a2668c65f0d2d32ae62390d49933327464c850718152a9e3e58cab154e2bca655c89519561f2c8d08aef15e619cc51b89b7127e0cec40e4c85990a334263ccc7919a531f663e8cd899bb0d8c7584cbd8dce1b02638ccbd28a931966388c6499571cf444a8cab146e1cf466e8cab067a2bc2675c6e30a793376468802506be02f4ac04cd99f3a14047674cd39f3a3b3c2858f96995732ac37190e499a3334428085031fb1334677984ff1dd9333e03d95c698f331e428385091f293326116802e998f3cac1b18eac997b3f7477b85051de132ae3718c70990b13e427e84fb1dd531f627c84fd1d9931e676685051d9531c627c84fd1ded319677d85011fc930be3068c2e98c7079c5854c218b5616cc3144bc980ba0e1c6108c3917924c0c0e34c57852a315a17ac2f50c5131467f8954e989b) (ReplayFast.packedGroup 6 0x41e0c88d0c813b027469b40ef867630c205ac5ed20b102a632582f6810f197460840818816021a02ec2cd0a91016e33c8134807300cc582400f924a249a002c1a119c5000e001806900ca003c2568004801f000c5e580510096003c2d785b70ca6148c2d4852503860014288850f027a12dc10b8b570c462e9c34e81370102131443d400583c2000e8ca800316ba00146554003800a000c01c800f02a616bc2d484ad214e2e7201cd03919360ff4007815300ba0e1c29184ad07be041c6478137264a10c42148abc8007003c02e83870006041c50a817902de016c01c4003800a003c001817b02f220c4b1193331771000e00280031936017464a83c7178a1d4c37b80a9170210046478c9d0c42312459e80cb10da2f740078145000a4ada054c7531936001400785af0b5205bc0778627014e02d4045c145256d000e00785b90a4616a4292800302f605e464e934704a9000e2b38c9500ba148c2d48525178a04ec0458b81193a0c2c9a38c8f189210040018a6516aa081420690e314d9022e007817d193a149429193471772588480f800e80b72ebca528913043a0afa01ccc9b00ba0e1c50a810707f6325400785b70b5214942938bc50ea604ec6df8c87193a18841c4805b01164ee2002c00f00ba16bc2d481c3007202a401c8005021a070c007805d048a1bda086c567001e06a432a85230a4a05e40be8aff2c3e0904403909d177626ec4dc856b137d001601c81c316ba003c02e8127021a2e0c2029195000a07d2086c03900ba049c64b83c7038613dc007954d02f22f1c0fa878f07fe11b4648810d1791049e01c81c316ba003c29185250c86162c35d81e907160e9c002c17b02da001409343a78072190c29285230b161aec0f481f50717003c02e8245880a2dfc2898b8483eb070c32486530caa148c2928a6714ca29ac53686750cbe4fbc4cb87ed107a0be451183ed0d2d07a601c81c3001e2d7432185250a46162c35d805d0b7216a40b7817d000a049c1ff81e91036529410e825083d3003c0b781790a4a13dc2938ddf191a2f045f7936b08da4eec2388c82824f288c5368a61067a05745f44039827a070c007803919361d4cb0f80ef024e2e02077c00f02fa1c8c634403980ba32541e384f70a4614942c580390c06323c0778b810802033421e87870f0a1dbc38187b481df149402e8c95078e003c27b852702f205bc5e28bf101de438423693bb08e2321a0e1c00f00ba0e1c0838513088630f2054c5110a1e02a43118c1d038504f600785111939049e007805d0dee10040938c8e81531494291858b001e144428783e30f6100e6093800f8a4a003c01c804f00a22f2c0548c0718d6238c8ca88f1098e311c43540a980724d4c01c8bcb009a012c3274039988e00e400780a90a4614941228a16815300e4054800f271646eca8b8c09027a5774648413d80ba0ffc2848a628073301c0f480a9001e148c29284a3271646ec23695171936285c01c807f07be377201cc05d2a2e326c1e480390a4a14a4096814f02aa05245e28c5b17ba03b410788eb059a0b3c0fa8c328153465409e800f0a4a148c0548a1707162d742c7856b218a2bea1c5cb0d2aaa2d74571438980ba2bfc35e8621041a3122122c6f7098209145ae8add0ad62b7a122cb5d189504f6054800f0a4a148c50b8c070a023252054c0a9001e326c5ae9195195502a6007805d070e148c29285270b1602a41fd810708820c2c40d8baf12260ecc64c8a2518462bac5458c8b06ea1af41d181e911423012054c00f01520c2c58140a9801e04f48ca80a8827b003c9868a630a4a148c2938c07192a323c0f4813f027a4eec1eb831708da2d849c28c3317f614d209ec00f00ba148c5748389180e325409f9407190d003e3248653001e04f40f0421780a2012c329864911962f2c0268bdf1746436c64441e197960144026868111264d4c502413d919648e2007d195086e003c2868c0b027a003c21b81e1149e14342d485af0c4a309422486490d9e194c1ef8217281642fc665848d2a0a1c9c636905102ea20f45f542178c9219542928529029e0524629801711be1c9a0f0c50d1879070e09b921c827b003c29285230b1610dc2868c7518bd003e21b85250a4e0f5400741378a4a148c0068a7d11fa2a02007c5b70b5e194c25b851b001e0e9c02e84370c92148c2d48525026e2bfc36e862703c204f45bf83ff01be090460c852d042e128424f848d1996070c8338bef095e2d0210bca9b15b904f600783a700ba0e1c08386f7026f01741c38107192232241ff842114a5003e1d3805d070e041c21b84f7007216bc2db86530a4616a42928c750b160f8c3148bf90c061b749c28d4703c207ec10b84b7001e300c5fb83c507fe15ec02387870ef21be4122879518020dd421093ab09ca2952007d305086e0f8c6a38217043a07ec03c85250a4631d49c283a7144e04f432986490952123461f85b90b52544c5fc805d007204dc3d080610df62a5c3ba800f17ce0e2c0e18b7e874f10dc60381e909c6146c1d38795032a2f721d3c05d191e0f1427b8c8706ea10841d386030dba10ec0f087870ef213cc9d543a7991e108464d84f70a461494991805d06ea148c58383a70ad62af2271c5230a4a31d41f18c49270a0da462d44378a3210dc36e84e30a2e0c2c2218a4f27ce07845e484f315a1)) (q (ReplayFast.packedGroup 6 0xd46838d051a02335c09d93728107020c9e692010e0a1e3436f8f771f960f747ed46df8276125a24dc6df0e1a4e540668da51afe36a409d869309351c3665a8caf195232cc656854b08421a4c56146df9b5a362c6c08db10d630a9c34989be8cff06ac1a4822f0f6e4754846441f8b66107c8bf467d8bfa0a02308cc71007d107e8468349045e1edc10c80e70c220a020c0c18107270a840af914e830302b41a4822f24a622cc83487b7211a08642f183931ffa453c14c885303010e4e0568349045e494c45990690f6e423410c85e302be058c0c0802f0c22107a0c0c8b31d3e0a0408a80e325da06041c9870c8ccf40a46e743518db20d422fbc9b5023227da2d1c47708e2398a2cbc64305222c4a29fcd6d059e34ca26cc52920b9084e109883086131274184836c869b17dc48342b787be0ada139c04d1e4d09c62fe92e6807f0d3451b800327c2000c158800309b22bcc1a68a3715de46844db86612a6227e433c8bd10bc224fc8de86c90db22bb42f6827513de4b443338aeb0ace2ba433488270a7d000e577834d146e000ca3e89b7060a2bc41a084d915e60d24a3f83131ea9000e57884d915e624fc1a68a37113a225c44d835713f2168c137827504e609c4576867d0bfa000c4db828505f600fcabf86c90b2e29143f286790e9e1e747fa920300b64d9c34b403f95e20d3451b84d915e622742d1826f127e09d45768003136e0d041ab89f9237a159c87e8aeb15de00fc3f2937880071ab42fe822f0bae11041ab815905260d0ca2b918704aa21744348509000603540b785c121aa129c52d459795e21364579834d146e22742cb834303b62ba48c6889521aa02b484688ef253a17f494345a389b22bcc1a68a3706ae27e4578893f237a2274577865d0b46165c358834303b62ba444a92cf21aa2bb431dc5fd11dd168e5788aef0cba0d3451b84d915e60d5c4fc893f0fce1f943f487a30f3a1da4a0d88490ace0ce41a089b702b20a4c0ed8ae9142e51cca648aed227225d4a218b8a8b2f46f44db8bd724fd0d361a68aed0b2e26dc8de8aef0b465714578893f067a4de4113827521662a2a2d1c597136e54841a6d1bd0b4619f419e86b315de1f7c808893f044e3fcc31d834d02ae2b6c9748a632b1e2a2a33ec65d15dd168e578859708b626da2cbc59705622bc48de92b10fbe0a1c19d90110b45165e14382a3237a0cec2cb8af117ae4ac48f5833f22e61f943b187470cfa180c577830521fe0dac1b682af040a033c13d9273270519f637485978b2e136457945a3ab4a24fa2cbc6d915da2bbca94893e89b313d4545434d867a1d548de86b2841308241a6948314d6248ca3c8a64892b520c532434d8412297c534834d2aa21b7c26c8a628927265c7fb8a6a88b7174c2064209944646844cb8a5f0cfa0cec14392d30ec2168c3ce874710ca29ac0778661060a57ec0e190ff092a124c31f836b055e033c104845b0df5046633f8665050a0d0417d886d10de444c359859720d637343f887f502321d1c3a7876924a20abc87c900f040a06c40e2925d286d21be33f87e50fd21d3c3b491fb032a403a436c2fb0682199486c836b0b2e4b6c3b1486b825603fc3a9483d8eae1bbc5ba4095a316025208bc187030a03548e6811690730a448a24831a2722e2a40dcce119b60da466648158a6a0c4a407c6610fdb0c1455f47b58f6a23f44b6857312dd1ed64b4896512cd1ec61188cc88f43041c8b281f88f2f0524092937f08d212f23bccec7032a391a32ac65501410ff63bc83fc8f1f1e3c58c84eb153d1e5672881951da51e3e273878589e22aa23bcc4ed09e62c623bacb1f2ac213b458f408d868202323b7c15928b91d4e8e692e105891cfe2eb84e28ba317442c386228e4f0d044bd47238682266237fc34510311be682983d327ca4184aa246f789ce13ac543429d805e21fc07a829c8d7b13ac54a46bb944629ac56c89f087130e24583468194ba35ca32cc95d04ea2d2232ad13d0901079e0f38a2087531184223869125ba121c1d9811f07510bd6a0184808007000c17a4095800602521adc00306b5194e00193a28c9f000c69a42478006091a324c003185d190e0018cf28c53000c60d462580064e9230fc0031add117e001845e8c33000c62e4237800608da2e0c003107115f6001857c8b73000c50d45b7800621ba2d7c003289516a60018fea8b37000cac2458f80064fca2bdc0032055036600180d88ae3000c40a4549800649e215dc003057514d6001939c8a5b000c30c447f800611fa294c0032555149e00191f08a4b000c40745238006486a284c00310e102de00180b689cb000c82644e3800640ba220c0030b8110de0018658875307b446043a792ee25cc4b895e5074d0dd61ba83a8885304ac094802300e602e2205c0030d521b2469044018b9227aa013c027005a0fd42cd43fd9696139c59943ed81fa458496e8124860f19d418385710d2d0f5e2538c7e87ab09d41b843c59b3a0e9e33a830a8717303ca2d438993fe318c51e430b8bce562a17bd493047a1a4c176ce23032e065469642bf85fe2c1a122c5b307ee22942af4107820e34446a44217839a06f20fcc1f9169e39aa0fcc191032e34ea0facdaf139907a682481f883c30bb439f41c38676361209ec07516bd04de2478cfc826b195c47b41278db6360a086c61f16b5) (ReplayFast.packedGroup 6 0x5ee0bd8d67055209241208d9107630d8c04842a98546007c0bd8d6703b2013c026853f1ada0804699813300a236ac0298cb700660aa468c811d054e1c846c8823f0122032c5c38b53077a36e4a008da085530a8cacf42a586ca36420bdc04d05520a9468c8d9102f605d429e4301a4c636820ecc04d1a6601446d584751b6a11b491c41c7809e35b40268d3300c6019c29f81d91a32567c15181c70e521c1455582810121076615481b1a10e047205fc201059e23aa048c1d90362024475b8301017e2f3c06b814b03590c060488eb7017e07645e783b11bc6024475b80bf03b239fc5e780d703624a5c7a88f4f27fe1c5c85a8707275e3d2a0eccf5103b20fbc7a280911d6e02fc71e81b102da378c1808f4b077e10246bb93a71e9e11d428290e088133d440488eb7017e38f40b68de302de337c1808f4b025e0764239430181223adc0b78cdf02e23ce40b68de303b20fbc7a280bf1c7a01140d894032572219c6bb8f4f1e6203041e0847517122f4c92f871106021c7408e41d98122076475b43ef81223adc0ec80911d6e10f47a880911d6e4bac6bb816d1bc6024475b80bf1c7a04bc0d8810b08e61c5c7a5870701ca0f4c9fb93cc87c3037494b43dd829e4da49bf916108bd03d60a7939f239a03d4828904308f2190a175d4991391076605f8e3d01e603b424d8e7e817f02fc6f18145036232c40298d771e82212c9e792b701ba48cc7a58cdf1e6204e40ec8e7f20aa3d441738bdb05d64e2c7a741d9828a06c4658884b256e3d2c6bb80dd19be076438283dc83b302fc6f18f4103624f3c9198f3102721c5493040bf83b23cc462780f5028a3d0497291cd208605e422f82e719be3d3c7a88f1917b6050402380be85d7030401982ea817f00cc0a281b110964adc05f80d71e9635dc175d0e727a1076607a82ea8363106471e81b103b23d3c09d8de301ea050479882eba7ae3d020eccf410362106471e92af03b24e7c91b8de302723cc20ecc1b1083238f4627847d08f210dc0ac90511bc604e42048f3083630fbc0d88f4f0a1e3d2c20c8e3d03b211ec7a28421077e01247a884f707c239fc0b693691bc600d497585591e8252641738bdb05d627a21f0c4191c7a06c47a781d908f63d14236850f1e963d4427b819d1aee420c1d8c0d519bd076620c8e3d062239fc9728023033a4ee46bb41b1883238f40d88de3273e06c46f183ef091e11b427b83b1092e0f1c0ec43b182da3d4473f84af09ee1e2c3b684c902f2337c20281d883630fbc0d8848f083238f402684f70a2a2ecc7a983cf076211b49b58e7f29323d021d8cf53079e106471e84f7062239fc9b584711e8a0f4c1d892e483633cc40d893ff1cfe0fbc08782a702e23ce2175c403087906c61f78f31083e337c27b871b0f264fec7a987170e56106471e814501ba06c41f0853a836306c420c8e3d028a3cc420f8cdf09ee1c6c3c993fb1ea61c5c01a8c4f1e960f2c24b846d25ca04a406a805321362f6c5de82e70d720bac27241b19e62107c66f84f70e361e4c9fd8f530e2e1cac0d88f4b01aa15620d8c0dd083238f40a283e111762cfc10e8f1903623bfa20fc4f70e361e4c9fd87170e56107c7a984191c7a024475b83e1028a039429dc8bb167e087478c8eff0552487a20fc71b0f261c5c383848f1ea2106471e84f71e9614741e58403028a125c2ce846d194d10661f78419083e126e0b68de2883f3d4420f8f4b25d635dc09780ed087a11ce93293d0883f13dc2878f4f083e3d0c1e38472887b05bc66f441f8a1e3d3c27b8c4f09360de420f8de3033610f473f83cf1ea6103c947858f033e49dc6bb449b89ee143c7a78f45078211ce21e841f1bc510f6239854c83b33d0c62780911d6e052c21e8e3d01ea473482190510c8605ec23185151e820f6445d93d7073207645bd443d81223adc20fc16d0833066c73f43ef9d6e024604881a1194a451c20c409181223d3c28081a10a3200fa1eed3d11ea102467a083dd0292065c0c88d771cfe03f48fe926f08f203547a2846d032e35dc0c88e7f0122068466f89c9034a0ca40b584b71ea244a48418f4a87bb3d04a4c81911cfd06c60d883dd255a378a1eec17f1e720a9490f409f98f6319c63d809e87770eec6bf84211b010eee2118c76836f140c2808f7683030d2444a8181045e1edc0e885e3004a42348508083036e0f7405683ba87bb423405683491756062c92792b921621884158803f07ba26541f784c3161a2a4c8b889c087df26d45728ae3068255a21eece071f063f9c7f286b11f450eee0c583ef00f6429a0dbc349254a423411787b703a202b41c9816d022a4dbca45807b082e22d431081af98ca00fa041c181045e0d241c9908d0f6e07440568083292204549b7841708863a7a041c349045e1edc0c081b7083e4a94012908d214206cc0e881af005a086444a80ad035606a40b6881711c2105c93183d10ac2020c14086dd2c11020e0d581a9069208bc3db908d043202b420b83d11ad230a41dd84f707f619fc30193272a360b34041877508da0f740198c59014a1c2c3c4843d1bd6380470181410a750f766b48cbf198633046508cb919761d04063820102821a4c4438b7281071dd4236849b010603040638d0719de33946808cd70a960a9c4dd408381061c3421e87870dbe339c68583dd1a051b7e3c686de8e1b))) (q (q (ReplayFast.packedGroup 6 0x22bc5f98804809f106400dc6dd00ca018c0d6801d003605ac36e806700ca0e9418d83c300c6013c0268069089a0fc41f7868b05e6195c25b43ef80ca018c36e81ad00ce0c6c1f78840874b0f0c31086dd0c1a1aa40328063009e01340d684090d16149414882f3074a0d3c032806300ce01a46b887fb096a0b2430f818a8813019403186dd035a0f0c310861b0a6e0d3c30686a90042019c0348319081216fc1d28d710ff2187c4c9844c8813018c36e83c30c4201a4845844c82d705ac1d242f780660bdc20c83c30c42018c034908d08990fbe025804d07dd0bde026804b00660f0c28980670dba492403485930812019418c850d05ee22da20fc051009e107a019c04b006621d40598804883f15fcad744198786018c034845288131a2c1ab840887870f0c028804b0f0621d2204c29922390fbe15c949287870fbc92488a710ea10640cf887509e2012c02883ef078621d4032806300ce1b740348c1f081210846d48419083e09cc28881950865107e466856d119d1026028804f009610246b5854b1b451066025804d083210942108d2a88330144025804d1cb6108c69443c387de0f0c025804d0832223443e8233108a107c426816710f6130c52d441f809a012c422887d003a006c18e816b257a136c43c441987de13ac26f88d5257a13c446243ef90ea13d446143c387860fbc20c86d911d2137c447441980a20194031804d00ce01a420c888f10fa22149248c1f1102222c2b69355090a21e424885a31fa91066373803f00ca018c0338069183e135c2688419087a107c46792bd11b910f646692bd11b5107e216856d0811106692488c9257a235a204c05100963f3c2128db087df0f0c43a84dd007d0f0e03280690db60f0c25493c9232d0f0e028804d090a0e3444784f111a50ef6032804f009a019c8d0919f0636560a1d3c051009e17eca0a43a5809601344224375830e56c40c543259aa6065c0ca8d26862b13d45a843038ce64b5c2ad4301aa660b9c2b183e323da503c10e9072813b0a2c341809d23910b5e2bf94c885730bfc17d89be85670dac8448ff8826f04dc7a684fd1d610aa6a5d91a284cb1ce413242a5867a43a41b586330ffa1d8a09ec13d05010a360ac889f086d08c62f18441046237220b4d43b0f4e05a211dc051004e0ee2101c4bb097216cc32586ce83ff080c2fe8a41040616cc25d81ff096e192c8a381570cae19148c094632ada0ee4af181c7051a0a9411d82f905520bcc3b58fff0d3a162c42b42a9aada1e5c9ef8518847712ec8a3956d06da08ec0d087970a310a963b387630f5a1d5c19183a6847708ec1b6428d8626261c2538ad71eea11dc723420383fe55b40e386ab0d9e1b54320864b0d16205425c8987094e3d7c0b8877883ff270436e8b09161a0c14520942b1291071e04695d3038d07662fe857a838f023452040198032071c11688d0838f02b48cd84452116475497741b1a39a062200cd19b28c20f64056928d116a176c00c417f80ae1aca0bdced71a963952099cec703223a12098cedd0f923a32079c185031203740d640bfa34a485c34485288147136423e91b2813f1694359409d8ace0c52042c0fd234900ce0198d91009a34cc04281710549021602684808067027c19e8033013a357c042816f28ae214204fc0332b8a22fa019c09d1abe02140b781791a320ce40198d87009e35b40268d3300ca2d946b3911f0562027c05187cf10b5028e199914f05ae1f7204fc3411051021604f959f196e02746af809f1b6e02fc6d0840502da351404280331b0e013c6b682a30572028c6b340bf813a357c04f816d1a8a021465b80331b0e013c6b6802100d202fc15182b91ace0e541fd80a2817f567c04fc3390066361c0288dab009e35b40268d3300ca007c68c8b651ace027c05f911f2802405c6dc854b0fba535c419834111e102fe0108069073234640268d33009e35b45b28d670066361c159833923b9027e0268d33009e35b45b2809d1abe02fc151809e817f0134699804f1ada2d946b380bf223d027e0288dab1b420ef40268d33025e32dc01983a50e221c5c38d87770e0e1dc43c9809f01e636d423a8d3d09320dd495f832481e701446d5804d1a6604bc07692a307f623b205fcda1009a34cc09780ed00a236ac29580a58606042a04ec33903420274052959f031502960528d6704820d9c04840a5814a346404e959e814b013c6b6804d16ca34ca04ec04f1ada0134699809d1a32029461580cf012209045b28d66814b0a8c0268d33013a34641d287170ee21c1c3898035026201446d5804f1ada008402982031b7202946b380bf0dea498c6d080f30a560c92079c04f1ada07fc0488241196e504404f40bf80a236ac01083bd06010296151804d1a66027468c83a50e2e1cac027921f1ad90276151804d1a6604c40198d8700a236ac0278d6d004201a415c8d67017e027465b921f051a1ca41de87051b424f1c052409d809a068404e40bf83420134615809d82e614f2019c04f009a34cc29f81d902f600cc0d88d18806705fc65b803303b201446d580650042019c03482a91abe027405f83c3077a0efc1e08db91b4236cc6da839524c64ef41fd8d670a56071c3799412817f0764027804d1ada34cc09980bf01e60d946a281751b210aa60268d3302da0a960cd8d4482ff05e40bf82a51abd) (ReplayFast.packedGroup 6 0xaa4533840b0dd50aa6154806b0bde1fbc3ab86ef08b647dc536445b8fde1d5c22d899726f6248a154c31d0d8a0aa43f784dd08e229b226ec31d0d8a0cf431885ef14ce102c375865b02b2265c53582870ce618fa154c7570dde47a453687d7067e055c4cb82a92aee52ba238c4710bde299a238d59708171a3c35d4289a8b60d6a035c06b2bdd09960d2836d067e1d8a035c26515c20a245728105146a24f4035950684cb0a24572840b04ca2b9a205c28908162b92144c35502b7041451a815b15ca46844da8ae306760a1c1448ae70ce6495449e428982b62b942f086c115c646844da8305020a28d419d87f715ba1b6c36c803f15c217142b98591034a0db43b387630f461d5c30385a1063d056e14485d72bde056c573840b8ac626d420585cf0b2629820adc2892bde041451a833d0bfa1b740ad893d2a722a22205c105146a0cf42b04289820a28d419e8ae105122b9c1f9d21915c50a26570893d0bda171c0828a3504ea046c8f587370f7e26d405a860903be159c29b94c915ba50fc56f411b867a20f2082c349020a046c8f295ee8237041408d8ae705120dc6b01803e85132b84082893d04ea2b8c10989b5060a17b40d283710ece1e8c305859d14c1046e57186c5042626d408283050235084e0828159051104161a483f302b251f4a2b8163020a27dca3f8ae72ac2148c1ad945b039e07ac16c8b8a820b0fcca2b816303b62b741498159045e2b941a4893d059a546c5718105259e2b3457085c106b6175ca2d81cf04a225d410943f3936a0fcc4fb818115ca0d2449e83411aba17dc17d8ae115ce099486a872487e72b941a4947f15ce158c26e43c587e60e3ca4043838bfa1cfa132d5b5159a0414571411b95ce2b8c57094830e3e2b72082c10515ce11b4ab0410584ca041408d834f136a0e0ca778a3487070c1419c85fd0cee0cfc3b187d306d63fdcafd826f007e159c36e957e823711b40828265078a1b743e28a89127a28d4059833d1b2202ec5ff8b68820b09942fe846d13ee0bfc217811b146a11c439f8a610a4216e44da81590526515c1a187530ba2102c08283828ba30d0c7239311143a46ac32a45b98682480c8868ff88a4314842c3d47d21e9148636e83c589b600fa132cae1078a11b4132956115cd099649e865d15c2541c51a893d15c22a24059822f05320d5c34582750b0e0cdc55a87db0fce077c13243c58cee27dc49e82ff0b8e19742f68275259e35749688add299626d21d1c5c70cba14841d187a90f560f1437787c1156a0d8c4f345a5868256247fb45a3850e0cec84088028b3b2b8c2ef8181146a26d4a94893c8b27020c51a86a5151202b48d0834f08122b9456e85930a3e172c2ce8ae1211e44ec49e83e70f3e089c8e2459da342020c51a8ae5127a541c2c9c6630cca2b7420489b48b2310b4544458786720cf4a0e8a3488e327dc238818103b6013c56e8ae1127a05a456f85ff00c911c604184dd15cd020e23880828ac70d0433282a315c619cc2b194451469158e0418a61127a173caa9456196b224f226ec03f09ba2a222acc4e1007d153617f96148a7b015c55a40db81b602da146c2750121006e00d828c8463006c118401980360062041c01b0105060600d81808a77006c3d8429d80360a72299c01b0ba10ea600d83a8804f006c013438f80360e3a297c01b1ba914a600d8bd4821b006c08645098036161a283c01b154d141600d86288a07006c5fa4135803604d227ec01b2565017e00d805e89cb006c62144d98036205a26bc01b14e9025e00d8096851f006c14740138036004a268c01b13c9126e00d8b468933006c5424491803616e223ec01b143111c600d89fc88bf006c48f4455803623ea229c01b11f1074e00d81d288a3006c4704445803614ca21ec01b0e75107e00d88d08833006c4604409803622aa1f7c01b113d0f0e00d8898877b006c8ff4259803609621d3c01b0ef50e9600d88908743006c444438d8036220a1adc01b10ed09ce00d8508846b006c11a4233803621a20b5c01b10c501fe00d87ba80d3006c42c402f803600ba033c01b00fd019600d88ee80c73eb42818eda80a3336401f404f803618ea026d2df26f1012e2f583a0803f06546a8401d8bfa110200dc04f1126012c1e1801b003e014402684850a1e211200dc01b003e01941e192b700ca0074033811506aa0612019c287004319cc3e6401b803e006c362804b009a08cc675401f806605ac00f802100c6019e13983c28043019c010406380c62142010c03302d60084031c1670a5d0086428801f82d6055c00d83c300c601a4010835b074a48243ae87f50bde0e3422986c500a2007c1d3841f08a231345418591118d0e9600d84e1105d0e3600d84e111c50d6e010806782d600cc00d86c50786019400f806700d2465c15883550bc247a43238bbf095a1b9401f831b077a1884306803108260d6c0b78d130a0e2c92139d5c50bbe103430b8454804300841a7816b07860194025804d067a4adc55d4021863a05ac01991a111ce0d3c00d86c507860084025804d00d208cc2ea852f0bc651841af839918fe14dc30d86e482d70f0c025804d02d609cc28782f78a1a12020b5c38d0035013e00d846d071900ce025804d14b6006c1e18051009a4ae4242838c8037230c01983c305ee013c289801b00c6012c02680670502)) (q (ReplayFast.packedGroup 6 0xd6c66940638bc22e3431384f7023e429c1aa91a12a32278422f835f16c613ec0314041802e00c40e184f70bc201043138a7f171a13dc1aa852e8083005c0e184f706aa199c045852e802f070c17d8031055a070c27b86d900de005c03e807504fa1134afa401783860ab4018801709ee01048cb86d906aa190432382bd269e0bc40f08246857b1b641aa8ffb02de091e5b5852e8083070c15686d909ee01020f0d24f10ce57d2058c2990a4e0bcc0d9823280830d542f091a1233e47a4320864700820bc4179835f05964422020c439008101be36c83550bbe02b4a0481810c82191c1af82f108722e3c020c2bd0315005e27b91bb016212b424d83db231e13dc00b91a122a9005e2f084f7016212b45ce91bb20020f6c8a084a30b064e2c538849b0d2246bc36c82cd06aa01bc1af845f072608bc14c82f3002e06cc5bd8257022a309c02040b189ee128c34891af0db20d542f08155048e00b4012822d05360d1c0f082f3200206cc1af87b708be0bf452d404188da0bf402081a519aa375c41f8e2f0efa356c6e88dcb0162242a17ec105098200ca123c14f02aa01ec8d7938b0db20d540c580ad089a128c053835b015a1a448dd85e10d4e189c12382fd06be01bc0f083af27b10bf622f8ffb0fd61232018c2ad038613dc1aa85e105fa1b6430e8031094646eca0981490d2205541a383171a110d1e116829b29f2094218bc0a7015a128c348835b068e0c5c3239196862f0d542f086a7086e0bcc3348709062e4b1c2098384868f0784017839306bd00c68d0803085c30a440ac939f0c4a0b84162403183860bf430e86d9055a13dc1a3834b06a60d441aa91e90a5e4f3c0b7803086a73fec1aa919f0c82191c8cc43518d220d548cf91e90c8e2cec244434b8c3613dc21c8c84868f4e640e182fd0c3a186c36c82ad06aa17841a3845f232e466c32086450c8e19a4963835f05de0b2c18b841304a20e1425e822d074d0d1e82882fd09ee0d542f086a7068e14141a5814501e50d2e17e81c30c3a186c1aa8c79036e0d2c280836918810d2e66e836309fe3aba0dbc1b71d8213fc75f43478386187430d86d906aa1a9c7fd81811b8205bc63c8c3506c6041401984c11ef23df42858ec2855b138415642fd83860bee1aa9550855b070ca1186a111e90aa618681d516f50a5eaf38a42850b1a4432141c389be2a3a019c1c1144600cc536834b045e17840d18a6f013a070c53291ef14d5070e0e08a230066520c53641c183460a5a019c09d0066265c1a081a314de48645354033834629bc01995bd1445068e529960d007e068c53695a303d1068e535809d0cba068c51195071245068e04e8a530bd6248c13a81a313e24b9ca3f85ff0672355453341a3813a09d432e85c705fe19e46ae92cf25a2070c4cb413f88c6213a04ec09d2c1a00fa04eca69034617f449181c114ce1b7409f8a2304e227c404e82ff14d509c6345935883d313ac035413f94d2068c36e87c513e256d452f81e9132e53f409f41e9834629a4ada8a5f12460704533828505f6154452941a38382299c49185f310c22194537867b04e229b483587f10fea1e743b481e909ee0aa44cb83410cca29ac3f695fb18a20c2418381a30ade13cc17242a98382248c537827114da00cc5118a670be619ec835829303b60d0c532880b14d507a653385f30cf629b483587ef0dde00cc511803f03d2265c0198a230526076c53295f9153201aa0f4ca6d0682199435a834903d109c653781c114ce29ac0198a230bde1fc43ce8271132e0c148a8849484e329bc0198a2314d20d1c31686be84cb19742a641c38ace14dc53241c194d207040e18a6f09ea294a0f4d4ed21a9070e0e18997284629ac1828a6d068207a453291130fd21da4ada9103007d07a653685d70afe56849d8854303a20d0453583052b6a00fc3468265144609c48bc41c3932e29ac52f81c314de1a1c2eb82a914ca1bacacb857f0c8e29b4a9693b10a8606fc182834103d21b7401f8ff70fa61bbc3a2920f055a435454c8a2283d3074416b857f0bae42acab881e9248208fc7af42a9838629bc3438351132e29ac4f882fd14be0aa41899359007e128c6638f7e86a3070c537868714d6297c4cb892305521f14511937b0eb21e742499359007d0aa636c86dd14da169401f41c389e6297a0e0ca69038229b42e981c306a229ba0e1c1c114da174c0198bad144507060e18a2303820a5e0198a6e8383070c511815903821a3435795b50552195c14b8291052a27c41a9845321a90d4e4218a6a855300fc2db820989aa01aa0e1c15903821a3414985b700d6070c53795b528ed070e3468159052616dcaaf41c18382070c537803329fa288a0e1c68726b200fc26d8a5e8383297c09fc4e700d500ce09f8a670386248c536881f0b8e172c019413f827e0704535856b0ada00ce532803314d1070e53581c30b3e19cc491881d2a9e49544cb87f305060564104835323a201ac52986a30b861b0a0e1c33b0385070653586730f3a57ec4cb81c1006629941548a6d0b96207c49142a994d61e7433995fb038746844cb41c194d629a488a91a114d904fe53586730fe241ac2fa8a5281df197c339833b050e0c140e180ef103a4b4c2d1813f0ec21f440e0836b2bf6033c2ba870080670aa432d81590cd2265c5368a6b067600ca154c31d0d8a) (ReplayFast.packedGroup 6 0x664021406182de3a22024c18d1d1100d63ca802b80563b4caa581911f163a2480082ea805700d47cd802b0846010e90a8d908057010c0b68e8900563e7c01a8f9b079613fc0bc8fa319ea100c06690d12759010e0158f9f1bf204ec01a8f9b079613fc0a0846d092e1e2c38180431d1205bc9758cf51b224f447d140439f3e37e42368f9b079613fc9b5403581160504236802b1f3e05147d180431d1205b48b08df902de00d409d8cf5009200cc2028f8f07b24b22024c4f707f6114421f81fb25d6014c6c893cd01821c141da82e51f1e0f3c1e080eb07323e947c985810765010e0a08fa302ae411c257815a80573e8c01583111d1212bc97281010972056a015c02b0a1e3e6c27b814508da127c23d8f93077e1084021807f0122034c02480dd077a21541118f231f4a18142a5843b22fa0eaa021cf5f08f63e4c015849f08da3e8c2878f9b09ee051463780f51bf204e4024816f077a010c74440499f46420c67a404383f601d463780f51bf200d42108bfd21063e3c67a8043018e48946c84043877e012437689e90eee0fec1b994c680574ae40a0847b1f263e6c21083bf00860124236814518de417405191cd02b237e401a8a7f0122034caa48f8f03fa1dfc21c8f5f005604e4030404387c233d40ee818903ba37e40a0812108f63e4c0a292eb1b2210947c593d705ce29fc7af8f2301222f6c09c825f24ce010a0eecc6f01e905060a2812506223a2401193b92a8500ae7af82010416083c10380c91e463ce47d28f0d00563e3a07dd39f02824732064cf5f040e03ec78640c38192030c67a80d51b210506142905081f73d7c63782010416083c7918f39046e3e92075c3c1078e3e4c1bc8f8e805706cc075802b1ebe50347c540eb8d72086463780fb0c6900ae0098f9f02820be41e380eb004600ac0d982191bf2017c0ee82410a5633d414b84051f450a5e950839082d708640b54237a4c600ac11b426d86f24a3c20793c30aae06e4a17844084af39240cf8d88848f067c6bd423d847a06740cd8d24847b34ec0cf8e0e844f194c1ac41c384ea2aca04fc6750b9215b418587a729a902262f392d0806f444c3ef901106461f943ce87e70f4a198c2e5809f044e17cc2b583070d3e2a34a36808906ee00da0dac57311e5049e0028b10822307ac0de406f86c24112020c6610cbe26e200dc4612aea006a00cc1eb0f79005e116949c800b17842068004801b0b645bd4005802e180c00c8181000a580c01f80410d0e17fc8f4800d20e60b2c33594c880830014b018355007e0064a988181002e180c2f086a723d243cc0068dc122420354020905526d22e5c64240418c06162c47f81e1047900369428e9f226e429c2568c84800b005c037801903020e4c22f860306aa17840da80ab233e47a487986410c8a191c32d816f02e644f4a8d81c3000a514474f8aaf213a0bcc092860115ea138c3f584830c06162c2478041001a044418189be801b17a400680f90fda0aac21585688083180c2c59323008103e64ef89be80833a740cb8d64800b47a400b81c326460d542f091e9002e180c0e1858b0032117c0c081b50156467c8798041005a2efc03e844f02de090493581730cb601bc093848f060626fc00280f883c3180c13a87b4824f006400b85e106aa06040da90f302de180c055919f08be070c020802d177e01f4227870f23d249ac1cd817307260b2c32386412a360bcc0f0846d0482162c89e84f7024d070e8f480190302005c3018393045e06d405580a706aa467c320864721e6546c0e19073059605bc322870f04ae0bcc0f0824704da120a123c0170c06091a136d0410a2d095e30193270436416c2278516848f151418041e1824a4dfc5b641c39d3e374c8318aaf213a4bdc17988e5024906d600c8393002e180c1aa86a71b823a7c08a9285045e178412b821900ce038c0c541278ee62f842668397156200145f282e51de903be47f949306c62aea037c01908be585c54a40418c02213c2714031a96e061a00cc35523d200c4b01803f00de005c301806b0032112c0198041137e26344dc89a307d2240a020c43100820cec3a54041834a3e5c76591af09f23e52018c06f0062005c30183550d5e010427b80ef245a47a48cf8ae7138619145878afd052e0a1c8c28a95060a15cc53785eb1f424aec26587490eb61f643cc82af064218bc38a93fe8083010400b406f806201bc26a80ef86e2290a037c031002e135401f82b10db6018e4a589c32a522c3a020c6030e1d00c613680312abe465c3228673002e4614019855b0ae61fcc3f887a30f3a20ac6688305134500c600b91e9147226e4a948940802f005c0188041160e46848f482b1024e018c22f88a9115a26f457b80ef1479018e02082b1024e005c01884ed09ea2aa2020c017007d00c61aa91e5007d005e0e182ad002e00c41aa860f2aa100c62fd85fd09ee0d549fa8585006201048cb86910c8a191c9968dc480830d548d0919f0a5e10e43208d1680630d546de80ab0bfa13dc018884b0a5d00c61aa811f0bf64fd42c285fd2342467c3238d7d0d2213dc177835f08be295a00bc2ad038613dc1aa85e10062005c0208121023e018c04595512342467c8f48621056e41443228c15015a02ac037822d04a2072403383d3036901be226807d03ba093c12884130156029c116853b00ce)))) (q (q (q (ReplayFast.packedGroup 6 0x4fa0a1c61702b2083a058c16d1046086c162406f845e01cc03d829302b21ab48228335028601bc1b081fd0d22003440c80b102e614b4ab9406f852601ec0398143042201ba0a1c293066a4114a4c81431031083e36186e28227044c40c420b8526082c16281550592086c24d420b829e126c149814f0416083c15b94810446376a107c14f07be083c10e84a8841f0a4c19a86ad208a0f740b6820f00ea053c10583df06c207f410884ab0a1a272210ed5b5095908460fe8dc4841f085410882c2841708041474207a1aa296a100c21f16f107f6186830f00cd078629b84d7234506ce21184211b2906b66bd819d1d01064ea50897881bb35040cf8e1880c3067c6cc4055845e030419a945700c2320402a93f5018208bc19a82a105324694a2b864d16ce037436789891c8e066c74240dd818208bc19a82a1000e0a648d2864d0cae2d9c06e80f9090e022a07cc511252d032e2738ad6814f13140194055845e030419a8299054201544168b67011501560609457045e0cd414c80cb000e4a9415080a7005e001403086ad06fe187c42980550d961b82065c1510fb90156846800701ba08bc06083350532018435692a50542029c017837f0c3e214c82080d50c8e515c1bc824b000a469406593b700aa4f3c28a824d075e07f2065d6130aa62cda060c16f000d022e37b806a80c3001c0b78332808b1314035400780c2001c40c822f008a193419a80412ae60304370808a800f093c96c822f008a0104ab9825501821b840038cfb043a162ca6191ed0c2a1a340a085150359001e07c8041045e55cc06086e1012200ac022864d066a01845ec92d9049e0c740c9836319da001c348868f03c212fc1fe40078dc20244065802b06c637c44e4819305962f6c04285471f06001c1cd8f70800f0f2400340f9808208bcab980c10dc20184022864d066a022e0b689c8808b0184020824f045e55cc0608dbd25b2080402280f9059617e42c586e10326022a07cc571049e073ca2b8201008208bcab980c10415011611795731b7a4b6412786ad0ace03e42fc855d059606cc0ac94570ae215241c0804481f30804020822f2ae6030496c824f040e03e4a2b81cf0ae2082e089816d02c60d6c29786e10485081e02080c1045e55cc96c814d0d390806117957325b2093c6de806110320b2c2fc858b0082030410086e1032600aa100c24f25b236f4117957300c2206416585f90082030434e80f9029b0d04370802a828314642834061808208bcab980c10dc24b641279387066a0cbc5c78bd90d5a0504030815106360aec12781cf0082059c0b1835b0ee90186030818a82830b749e091ab063214645cb8610808308bcab980c11b7a4b64a3f81410082193434486c90d0e0cd4253814d04022e3c8d54201a5d605b440c858b03fb07f434e802b068203e607c89e283fb064c6c7819f1c9d064e2e68090829b08bc0208dbd028251fc32683350d12129c364814d143a19520a6c0411b7a050436489c8808336f40a0947f049e08bc96c814d066a056c0208061032605b40398113227a27d4a494193849e4b646de822f0282053419a816302ce064c0e7857106b61bdc109419380820e4c08a40419b7a1b3c060822f2ae61ba4a3f818b035201045c78318808308bc12792d91b7a03045ec957328fe05040a683350d9e1ba40c592eb0a2614440ad816302ce44e440c804100fa08740e494c9020321fc1db8101032606644c3410194be1a040ee83bb09ce2952020c819045e093c96c8dbd01822f64ab9947f0282053419a86cf0dd2062c9758513035214440ad816702ae44e426c8d43005a010406d858b0201077615c8727130d06664ea89af098a08e20c9c58b028b0eec50987b50d3a051458389ad157a4fbc5604041a0a60eb424380412c26115c0d189f5020a284c1f5869c82b702148e6818a829b0cac15082930e3201e408a8188828b50a407c4141a832464a097c2c105920a449e0401d8d52007208ecbcd0065042e1238e4082030ee41f240f59ca6364c0c98ed481db531c1ca83d90a2903ae281957e81bf1b74a5140db8aca4ecc2af401b8d56006a066d5a303fd032613a82a4818f1a442cb40c38ca208c205fc6a9017d03063568dc0803308b400c404180822e52032c0650301029606f8dd280c305342c440478ae2186201cc0470071012629f8d86808b058c017404380260e9428a402b808600ac0618ed28057010c0158e5100923644060819900c233d2021c035018e371c024802b0be201147c983d3018e13dc072844d07f601246c8802b1ca2022c6fc80ed025e042c0cc87171d121c1c9e68042808b012406384f7006a3e7c0158e51011637e4076812f008a0f0437d954b01ca03247c780351f3e00ac72884750782022c6fc80ed025e497c95180a507f615dcac98fa481930f640fd80c902a2019a024c0c7006a00ac72892151da644c4a018048818f031c01a8f9f005639440458df901da04bc63790e102160f2c1e383cf078203ac3888f9b1f1e3e947c9840f0e3a4a3c08e82cd04da3c8c1678f5f01b60e3c2f840c7805600d46ab404382de33d201ac0c71f3600ac728808b1bf203b40978043006a4bac0b78d9119ea11cc7d14043805639447448043031a3b4a063c0c71d1200ac728819926c9031e95c802b280617c2045c03502da010e744802b1ca2) (ReplayFast.packedGroup 6 0x1b7436d80c7002227b448e8a41147a153c17f86790b8e17b4105827503d2478c51c401b8d12518c00d40118db6029c0088a03018e197436e89ff2a0e245a008c0c7014e030436e86db09ee016c0648339067627040ac80b5083e01ac008865f15f6468c29b8409276252b42d480ca802313dc02d89c102b22c242738ad70022468c29b8409276252b42d44011917a22e4145867905fe1a94b028afb2836147c00840c989ee032402dc28b0cf20bfc32e833d085e1cd482f874d0ec61f4c404805b05aa0dac1b6941b041a033c1e782e5031a40fc45440c7814e030436e86db160e280451f8b0d018e251c1338b010bfe1a1c5bb40c99612280c520955b1291031e51f833d161902d614a945b039e0b0c10a876e814f030436d80b51482030405a891d0db61b740788a3d0bda09d451f854f03d214942be846508c601ac05381b511e6532c51c40a78672208415480c7014e52bc83785731471031e2f180ad08a2005c27e40b58dba1b6c05a8b09016a03c436e80c70b9e068ca1e9618818f1b7405a89450dba02d458380f102123fca05ac0f10db6064405a80c70b8e47ac0f789be818f1b6c0788191016a2704a948b0c816b1b6c07881910d5215f403580b509d62a4a05ac33d0b8e046c06487370ec61efc17c80b52bee549c0ef81a1084e031c28b4191832215f403584eb125d064648189490cca171c143833b22e604260ab815d208e01aa078c0c10dba1b6c0de819101e2070448181090002251c94087df20220c7c11485a1067619942e3828722e61fa43b487e50e8e0c1487f836b06da0abc10281a12706145c38b84270e5601342b981c4838303c40e089bf138207be32e950683834dec3ae87e9250204264e781ff09ce063a078c4f7160e070407881ff1662139c5a440f195a603c494a89bc81e307bc2e786770cba0cf40d0810906461d643ae87470f3a1fa424e86b5137a0a1c1828599055e1164078875f099104260f785cf0cee197419e8157137a0a1c18287c30b321d0c22b84b1021212e45d88a7283df47ac4de41c192e6243c408880d12a60cf43328305067e19dc3b187d306120dac1b695fb1fea033c10683cf0e0106460c886dd03de2c1c0de820115a60704273847d00d5080619e85cf1ff21f7c4a28d63151d06460c881ef837a1b6c0f78ad709e22a4a0f7c001067a171c0f7811b04ea17b43b187bf28b107be3458947127624bc27583a300d6250c20f94630bfe07bc06d41bd818206f20f4ca41147a28fca72898c837b28a42788a32833307a454841918db61b74584418f93ae25745a69529149505d64d88ac7127254a4518404d8b8e0132060c1990181045617c833906ca2c9207fca0705fe2c6a060c0c1032227d207bc34502da0402060c0f7018247cc0b8947e818303dc0608115234a485c04280ff0d12582c19b411581ee03042888ffd0fc2058c0b8829f00d61bdc344887e81ef06440de818f040203dc06086dd02ea3cac74f81148403063c10081bd0dba524c07e822f06925244a0e812320ba2db20c7c201037a030475d8e81031e35ea100c0c1228e47cc85a8517040212843d04201a366041a0eec073022906f60c8831303330a6406091f883230304a3e4145a39a060c06a813d1a72065c734413d833a06446a640c1827a03041ab8349030e061406a91cd108904f690a85110a26030436486dd0db606640d5835728ae0e4c1a4914f234a14a402a8647250a04f4140822104320edc94f83130289066604181ab0a22144c06083570d921b7436d945729fe0e4c1a48987234a14a402a9285027a0edc0cc8a5f03ba1a020afc19b033a34ba080c29312c103061ab83290656057c0b689610626021497581ab02de1444289832d02c6059c36486cb0dba1b6c0608065250a2abc09e8281043252f40de90690201057e0af832902ce055c1ab86c90d961b7436d8065040215c422b8206800f035489f8006840f076c1098033040e2c344a48b0914062bec105c65f0cf208aa103c3eb289a197457c42018db6081c9b4948b0316035410042078db6145ca0182070403080455d42078dba56fc82a42018626296ca4989d5130e13140ee41d39026074a0e5c5b50b4e376412a414388f20a120a0c603250904fe2be82e0826f000428c4113a2fe02b46b040b180ce13446ed4097809e025c5e1803e812f013c28d406f8a6a4f02027c0970162013c037820b028102c604b82930226111c26c820101620cd4a4083c51bb5044e07292b7203e044a04bc0970c4201bc09b8819273e42d40774137809e04dc0378774826f04dc1498449088e07f40278330826f013c03780970416141a04bc617009e0564289820e809f53f404b868b052604fc36491c7009e05b44b0404f812e04fc36486210dba013c0ac8dcf041600fc86a8137294e31f209fd457280601bc04b868b10d604fc02781591b9e082c28c8206827f025c345829312c205b4a2b40978d5a05641498437027e119c8498b67012e185c25a801c827f01bc0ac804f0d5a0a4c21b85fd22561cfa037c29302b201bc2e08689071a17f411a941d0526056439f8233039e28bca2d406f827e4624149822f066a01bc10586ad050a003410881cb0285084620c92b7035d0036356828505260cd4822800d037a050e0b1835a827f1ab4117864905260cd482281590286110c1b082850b36)) (q (ReplayFast.packedGroup 6 0x28c2100c005154507fe0028ac683e7001459a41f1800a26420f7c005169907b60028a4a83d300144a441d7800a2dc20e9c005156d06fe0028962837b001449c41bb800a25e20dac005165d06260028b3882d70014528414b800a2b2a090c00512d5046e0028a4c820700145864101800a280a07dc00515f503960028b0881c300144e040b1800a290204dc0050cdd016e7ca8f9d080633c2029c0d51575012e0028102809303548008dbc808f052c0bc90a72ae500de14d94f880330a6c00c4035806e00d400891810d122e640d481e8806f00441ac8035242a460483d95b50d1206fc28a944705ce0b8c0238049250a00dc0b78dbc809300441ac8689230200d428a944705b60b8c072921520f616cc2da85a72b6a1aa422780530092012c23180fa80a705bc04f8dbc809706a4024817920a2026ca5880b103a501260568188808f1a2400891810a2a511c072907b0b6616d42d395b502e205f404d80371176113c20e904b09060d6c10b8b90806f00140088515087e4a14048803300d6011c2628052806b001401b95b5009600440248b09147a0cf401a4049806e012c008921520f616d48c095b523ea27fc02d817902020c4c15f816f066a4abc0dd8049033a3a1202dc011006e41ecada805b013f038c004405b806e0152025c03700960044287921520f616ccada81ab00b600248bf816f000a2b24070405b800a0044ada956d01221964029c4eb1589012e008850f20f616cc8bf804b06720044ab6849f20f616d42d395b500a60d641a0833d123a09d4048807f02d62dec02d40538672460434491f500a64da40b6816f065620ec4b081b480a70ce419a864705260b4c59b81bc8097004401a8037869200da023ce91033a36da01bd5b5008e28f44a28005034256d4008956d008e2c1c287921523020ce40258aa9168a2d2446c8783252a00dc82589d323462d0a025d5b52baa011e008956d0096011c1ac404b867206840258053126e13ac4ad4053abee1d8c377811b0a9e2ad2025c005169a13ac5634047800a56d41ab801120f605f462a849f0a1e48542f291810d1255b419c81a10096014c13a95f701221d9c3b280e300fe2abc3d687a30f3a05c41a7804705e6021c0c781750cae04848488bb5060a2672029c00512e224e44968783073e027a025c011242a014c8c0868908da13dc19c81a10cba2ad43f487692bee011c41d8bcd0ffe24840258928808f0014008921520f616d42d38515093e56d434486a906720684957847908f605f421b80470cde07b41ab84d903ae094c13781ef160e1e0c49a89ad252a28b20f7c00500221e0c1b781750ec61bbc29e41ed86920d620f4c6f90a29070619c94ec80b31b5436985b32bbd000e00280591386070434481e900060044aeb41e9800a25fc4c689bf04ca27020e0c005138226fc4bf898d085e26ca02cc9bf00b225fa0dfc0112ad903ae85a92150a39029e00281c08077001432e82f90c06171c13a810301224a1405390030a8214dc7dc87c113f61e6c29881bf00760d62074c6a9108a07e441a86c90c9d010e27a800500f203c424581c728c604440f480430752145c0d08a9113460c149224043800a01e40c8866f201216fc2d5841f0052411c07884a1093e522c02185110a1a03ac0c580d50a0603a2075c17703a2140c6b04043893e128480485b3008603aa0f4c00500f250f4078848b208e071c8048191083e040c337802b02e205dc0e885190a3609dc6b04111800a2a4a021c00500f24024a318191008619bc29c81110751079e0b1914e822b2c94795811506d23cca0e4c7cb073906ce0d98d97084a3ea204ec4c7013907160ac947d04e6515a0e0c6030205030605180c12909022633a8088829f053ca0541b5862600cc4fa81b4831b391c763818d1d0906f618986030b1627d49918f8482433a142578f8282230fdc2df864700f2128420c81ed285e20940908111005d010e28d85151842353c0a98042836b33b47c184051ee106c621a8ce91ed902262b680888323411c060c0cb018105ee11193c082b713ac2768a94825b0c5455684ed1595040e37080110dd103d61a7802a81e315f403c40cf8c964612065c6570536040c2294009a3aa002204cc15b0361020676a81971b2501e603c80f509164024ab2904722520324078850f06ba18e203cc0f50022144c2869009208e518c067912922ae122c1ae807913ea3aec0cb8d7a80f303d4289850d201244a4a3180cf01961884823801109160d7430d9055025a01e40409157239a026435584f708da05641f782c503e211fc0bb8d6917c222c44238d131a2a0b9207ac0f502f6145c9b4904682f7021482340f581ea06440bd80110dc2117c1ae417baada05ea0c8c0f52b6a05ee245835c8213035c97581f281eb03d4804904728c60264975816d021205ec0b885bf0b56017c12b819124521e4419781c68323127c26c417ba08e05b497590090b56122c20f817118ae095c0e387910a221b02084d1ab0626086c0b884e481eb145ca1e86ab201255ac2d585b306f6122c47a809514b605ec07a84f507fe079a074c25101d2072403340f1a8c61184ad4848527ca1452067c4612b5212149f28516819750f4823808526d22db482a40c9810a4da428c40c780222c2a060c6910b6d029e2b385730a6e27ea02dc98b09d6263a008c0a70182) (ReplayFast.packedGroup 6 0x234149857128ae51f405a81e706b6055c3f18233042e00fc1c1808e805f007419c80c3052608bc2f1839300ca1edc0f3908b0b6607540e7802f012e00ec33e857106fa4bb204bc22f0f6e075403285b321160844a868821214e025c14080e722fd030e0c0801c817f088426284c713a1029613f90c6800f296c0038410812b4a4402a408f803a076c01d857108ae53bc0468c0d240a11ac052808f13fe27ec0008663044a281c1f58a5e811f0234047809514be0fac3318ace814b01940568ba0812b2c5c58c894d02d22c52047c08d003a133c109408d83820072034c15b00d500c653b8efa802b10242f180ad002a00c200ec01d067a290c27a8a28808f1aac410813e803b01a4086808d01860ce40af80a50066131c00e857d0965007634485d70bfa1aa40ac85af012a190c410846508c603cc29d8047003a061c04783f8812b1aa41ac8095022e02fc68e4069811a043406183390bae17f4056801700d21494259415f814a00fa061c0a5049600fa034c46500d2030a052c15f067a02942fe8a2d097e13ac524415f80120d64345813180221b3a086c0a5067a28f2052c0a5084e023419e810d006604c401f842d145104c621e801120f6000428a410d814a0cf42158a28814b023419e80a500660ce42f180ad002e107c03584eb1451029604685c70c060cf419c891d2a4e1efc3c086ef021a01ac2a790cb007e107c00885552bc60a540529186821b101c86b838723461f1a07fcd99033a3a2a06ec15f01b903ae76780d52a1d0326064848080bb0044101405982ce3fea004c0112a7e00242fe82692a7604343dc9147242a20da004c05d00120044a9f805902610176004805d00122a3c008953f001203ac273895281d7004400480b3147a05746cd91471d1902260b781711b790026008939b002254fc00080eb021a1b4407f808902e206ac0b780091b790436008953f011203fc326817102da25844fa90f480b3004402c408380ba0124000801101061462024c011296a41eca9f80350092043202ec01129fe06d4a5a907b0bfe25145478b070b6a169c4ff80b309d62d140f182ff00ba0d2422e8f20836b2b4c2788a8e82631e1458c408381060d2402a8af50a29043600880350a3101261c9834920ba0124240403b8d121a2c01d8011021a14648d9851b05ea0282086c10d25d61a2c34492170076004407b8313026227d40cf8d8682630c4c4fa8e46821b19348a740ff87ae04c206fc0f723ad02260989217154900ee01f84db0075013e1a280968077193401d86c923f100ee07f803b15de1a2c3448a0905fe1a1c59085870d9a253c10581e316461cfc0448f21062628741a1901f012d00ee35486890d0e00440fa86cd0076175c39f80951fd2037c10389310f0608c41a48341009e241206fc6890d1600440fa86a90d9a1a1c01d85d7012a1cfc7f48089036a0f9c06f827d021906d66b68f2903ee10944f982ff033e3c849708e38821b09bc0f987830886043452f8201141606d459682ff0166361c159831323560ce404b4201816636ac2a58db883e72a740f189f281bf004434586870d1219c404880df2afe297c2b381f304c2097c12d8ba9174a080410781e3036908062e786fd0f5e1eac3ce87e70402445c5db8b2c8403283c32e8ff906c61a5a0f9cc3b1ada3ca461b825d04c610941008a9d0b9e1eca044d58d203656da01dc6890d0e1a2c008824f03e6091c1078a0b141a19742e394e504ea022401d8980848f0bfc1058a9f165602cc0f1824684170bfc4f7820b036a2c9ca1481db1395093e34486870d160044103891912a225544a9865d05fe00042e3808929d2146413787d300aa1bbc19c937883e707cc5078b0704a235744df424780ba3c846e18d8683eb0044345868928fa0c4c0fa8f6883ef25540598aa081ff1a2c343868901fe1a2c1898689048e083c0f982ff0d0e06d427b864d034a09549e7820703ee47e40f186c91e41091e1278689046206041238a5e84ab3b1c3648eba846319341a482312325093e34586870d1203fa118c6c9005503fe14980ff1532135450340ff868a10540d284f701fe07cc0da820705fe078c12793cf235a46ac1188f1a81ff03fc52f947d0d9a0192128cb2d12aa2c1c0ed8169165103fe1a284c704a21adc01587e90d921da43f0910309aa03fa128c4c7068a10540d284f704a219748dc82ff0fca1fa43ce87692836137ca92856704de24c412a824f279e46ac78e425587aa078c59585fd0e7e013c68d424f849e3a8a128c339082a069426d8a0f165a2554a2b947d03c603dc127c6c91d4d092e19e84df09b628aa123c341067226fc32e91b90fca1e7404684df048e135426d89c4848f26fc0b3920d143e1bc44be40a5814a005a0c8c19100f1089611286851cc1089634284771fa505e60bc81ab202505e60bc82248487000434593590f1d089611292970a22143c08ec417023908e6108802a803f067c00f415587c605540334237883e4a9c0e7841305921fec25d4175804a00a41c54005800a05d20c7c005031d04b6002812c829b00140a64193800a064a0e3c005038d08d6002846e8463001468f422d800a348a115c0052245021e0028086801f00140074221800a267a10ec005122108660028986842f001486a4211800a1b8a107c00514210836002895c840f00144ab4205800a))) (q (q (ReplayFast.packedGroup 6 0x484c04e413bab6a0272097d607013904b6ad6809c824715ec04e411d8832027208cd3fd0139045e3018e9e8227424c04e410f8afe0272086c61d013903ae309809c81a3183c04e40b78bfa0272059c5fb013902562eb809c810709fc04e404b8c420272024c44301390106224809c805f09f404e400f8c460272003c0071d3e53fc024809506ae020c94883490726048c800802f001e06fa017c01d1575003e26a820c800f53fc1a480490106012c0078007008202dc0754007869200bc02480830096003ca7780b3016e001c08b949901a102ce02480830096003c1b383490106010405b80d51d66065c6ba404b809653bc041834903020e4c846802f20020a4c3f19291090102561a4802f809251f4a3f87e1012a00bc26a8906812b00244ac84eb126500be04e81a5005e246c941820c805f07a426184df005e2452024c04b012a0124041810c812b020c01f40498526020c02494f30686515c2539475012a1202024c04929de00ec05981590ae20a4c1a2838d02c602d41ad40b3a9de0274189810d17c6043c08980b31b0e02ec05e914700e6008c091818c8227074ca1489a8821f48549488d87012202cc0e1410da9de0c4c04e810d242a42c4948809127b626bc7bd818112bd0436a778313034a0d24763802b003a0862082c0111385039e0088a94801b0d0c00640e58022049a065c0cb0269038e00885b081bf0044af140d784460552063c69105390276aea80e5160e027406b8ad3018e10bc51e40c780d6035c04e8ad301ca031c06f803f29fa020c4de81191615037e072801d00560d1406f40c781ca031c01f94fd01bf26f4901953504d5031e07294fd018e04644de409d80d6035c07282cd00f200fc06f801b137a027401740df859a01e401f84e11615035e0da806b13fe035c58580430ab1035e2be89bd128a035ca778a3c81af1b14072956d018e1f0c01f809da87a0272050c481228e028205bc3490129025e4e289a709de2762005c00b200201d2005c639067201d405b816d18c237f40b78cf91f6e0a8c00e809709ee13640058033080610147d783d91f4d002e7db83fb18523ecc09d800b021d025e06b816d012e37f40b78cf91f6e01d407180b70672407c53f82171ed2204c72c83fb171257fc38b88731b35035e20f816d016e0ce4016c02d02e902de0e38097803a0ce4a3e80971ed2510410c409785f20ce4a20858680eb007403a8009025a1f840e3809701e2052c278818880eb01d419c8ab91dba407c43380d71b363ebc03a833915723b740098fb3003a13fc21181d280eb0ec47b440719ec60f2c7b0405581ce305a01ac0350011004e8d781ab00261444287815300aa0f0c10f849f07b605e484e812f0482047202ad1af0a22004c0158055038e01c48d781ab00260434288850f02a602dc26c885504464c44a2d8a5900ea107c1fe40b780fa127c1f18c2d046e29641fe407582a646bc0d581e124fa1444287849f03fa037a038c055021a0d7a02ac013021a46bc02a80e30786127c993945702ce1dd2009c15300260d3c84e401382a601c410a821b00ea043400991af0a22143c315813f069205f408981050b5a16f405b835f14b23ebc7db8cf91b4e100c4954105a35e14440868013042a0d240be850f00ea01f4082862b0742177490a835f1f72369c3da413f80ea01f409f41058026041403e8075042a0d3c189868f0abe04fe2d385b502fa0e82038c34f0635004e8d785110a1e0f8c0098223277e05ec12c8155056a35840e593170d3601c42ca868f0bba094c2de91e0821b04348d78009006a05e43548511027e087c10d93f50d9e1904326864b0592205209fd1af001200d40bc84d9264e129409781cf083e090a086c105235e01f4004803502a612a2082d1af09b20d3c99340df8012037c52c838881e71cbc13d40cf8d1e1572061d4ff00d502fe00e802a812f08ac078812c811f004406786ce811b0a1c182914906da4e0c1574069a0960dec1f640658b7e00a401694650a720912030c5b30b7e1a442468487093e449ca0f90a88063018472b402f803a47043f4876904d5003611786ad050a00340e7835a803b0234034802f003a00ec9ac8082805f00bc0468217068202340178065011e00c44cd899909a62682018c01d011a019410886ad0526515ca3e803f03ce025c018408f803a02340328211011e515c01f84c700620a4c0f3947d0d5a025e39e809701ee439204bc1590a6a0b6414440318dfe05b4018408f80ca02341a0808f13ba13b44e8408f811a0822032c34100ca007419c947f011e2f8c15c80f2811f0074032833928fe00bc0468341011e453c14180970e46030c4c14097868200bc04b84d51335025e1a089bf0cba023401780bf003a0ce4a3f90b70fca025c06180f389be25f2061c341003a0ce4a3f89bf0cba023401780bf216e1f9404b879d0e9e19e4168941b03be159ca6480c303c6240a061c34109be26aa04bc79d0e9e2614484867905a2506c0ef81e30ace53244ed408f812e00741a08065137e1974046802f017e0ce4a3f803b02ae030c04786370c7a116407990b70fca1d3c3ce8699091e13544c29557138d03ce0178032811f0d044df865d005e023a061c01d011a041204bc34100ca26fc046802f003a115c32b914f02ae041432e808f87d6068a032c01d067251fc1c9803b005e) (ReplayFast.packedGroup 6 0x6a40d58515002200249729043287a055c96e401186be0006003841f004e53fc01a801100ba000404380df02de00ac00b81c68013366c0cf8e58800f001c053800880330644804841f08c2027403c40078012001c80485bf0322518c20f807908c2026c030811f0036145c24f801900ce07440af80ab0381006e03c850d0319002600385192012107c03c819101361184030851b2252411c01480cb0d56013c31c4007800e107c012800924ee007c422816700361464008835e8037107c012800924ee001c17b40098a36004420f8025000e02f442281df003d001e003841f0052521428c801129fe0d7a003d39f083e00a4092812b290a051c28b8519004a01cc05c81f900f6518c65e8007015246141ca8081006604543ea8177080a206a003c1f90fc22df40dc82c7038e56040bb81c10cda4fe2002c04d003601440138007001200441ac868b008e06ac02f8005055201bc622828d1239017e013805d026205bc04f8088808f0024013800706b2004402f80cd008e028202fc027002204dc013800700be02c2028c04d003601441a78005804e001c0c784eb0009013600d8027002202fc02881990b8e0074003834f00ae1acc3f387a3009a017c8c0891d29ce28ea026c01d0036009c2e38011017e0d3c02b86b30fd21da402881990002007401380112302146428a81a1084e57dc1b6804d060a2432028c02701c6021c0c88000803700fc104801b00a2069c01f408f801a02c2043c01100ba05c428c407780a601aa037c06b0dee017e0cc86a900d60574b078011001200d428c80a10146021c02985c722ee13ac4d1405389d60442028c211014e006a013c00d004d00ee02481a3025d00de0d88032804f004405283590011006e05b86a9003600240088131011e04ec0ea86410c9a192c01b8519049a2ffc037805d2366518c076851b227a053ca49832514b627d4162803302ee009a01bc0b7003604c4325864d0c82075409d921700ba05b40b8896129fe002435489f5038e205471f819f021235e2013c405198a06540cb8ca28037006c05b8037004e00ec02f8051026a014c42282e700ee11842e0957501362e4c0634077816e00dc01d805f00a2014c42282e70d164ba4013803f00361aa406d823b00ee333cac8862480ef06942198d311ab20674738405380360144052803b007e1aa40298c8480a300dc01d803f003601dc53d89f5062601440db90b5027901de05b80370076017c974803f003601dc42292370252333c63881b701d227d203bc037007600fc00d86a900ee0764a7e805313ea0c4c0db4077816e0d6402fd5590b1a041c21481f880a744a493b809302d1014674185011cd100ee01b801b097212ec974904708d20fdc972803f27720374116803b1c2e067c69f403b833606746964037803602dc01b86d70b1a193401d807700a601440b692eb12c2071c12b4053807e05c46429403003d00de0b080d7018205c49e78037087205449278236806f030403b816702c205940618171083e05b4a318053007e006c05b86a900be071c04a8441096a0424075802b0d9200dc4fa811681d736ec001946501ee3fa434040c3816e4adc06180d7a8c614ea061c123199d030603b803f0036321485a82ed09f2296a03bc053007e006c07e831123fa01ec0399463190a113429d81ca80a7006c05b86a92ab21184398952301fa014c03b807320aa2fb4329809b036a1762029c0b72ab2006c39884612a4600fc354884b00a6059cace822680a70fc4acc8c848037044c251938b0036035c1f194130292054c0299563224a2112029c4610d12123407580b72ab21aa42c78053096e0fd4893810f01860552029c10d227a03ba00dc4a308c202dcaac868927161aa40a18123235e05340ac816309320decaee818702ce0dd40b0801b02e62dbc029809b0181058e80484a282b3128c804938b094611841fb83f506f657740c3823f018653c40aac09b086d053682384a28287128c23085bf096d044e05b907b094503de26f89a480a7014c0c540c3864e11541ac40b5803a3e22052c68b0225028e0a481590286028c1748624812344a40ba401f803e34940cb8e24809f0b9c0608b93013500360489457069208bc0068007283a025407b80b5038a013a006c091045e0d248228361012253f4a2b8163001a1dd2048c09100b200ec0aa80c3014a135427581d2822f35e40cb819f1d72469471f4059822e0164aaf4117824e0296048834900ae0604a7f806b21ae13143f48769022e0a64052914e822f27d4189801d1eb502961178349014a025405d801d069236340cb8ecf06de09bc89040918692001c0f1814d012213b40614091800e078c0eb8ffb014e06ec18282750122045c89f909d0326361a0f1c0e10692078605380be8303060401941df82ce0d7a0a1c1590286028a0c2c18501fa55ba00dc01b038d01362f3856d0099076e0e3802a83b300ec0038112813b018404d4021850e199400e8020800f180c003404f809e0272052c0a501390756138809c813f180c04f41cb83b202720a6c6030299070eafe809c838355ec04e41bfaa3e02720dac2d70139068e299809c831b0ea404e41898a1202720c3cd1b013905ee20d809c82f3343c04e4175984202720b4c6490139057e281809c82b730b404e41578c0641020aad3590139052eb04809c827f)) (q (ReplayFast.packedGroup 6 0x6c00380270012001c00684a1000a13a44d1400d8016002400381a9001e26fc026801d001a04fc01980011ff21f7c7f78013006d00360038009001e26fc026801d001a00cc7fc87df1fde000408280138ce6553c48384e91201004600384ed134d0036004800b009206a428b4003800e003c0068002801f00240008014800f0044004800b00420004003804922fe02b40c380770cca004c00785171852057c2508ad5288a002400580070092003c28b848f0026003453c880f147d003e00580090042001c024917f030e00bc04180950b6616ec06c80ad082e00340d4802d07a206cc514800b0012003c003804922fe16cc0108187010600bc056841703520f440678013000201dc332828709da01b43e64013801600240038029004201248bf818704de0034012885f0031001e0048001000e00cc00b80450025005e00480330002001c1518031050e005c26285cf0d8e05fc3ef895b0ce64b4a00bc0090002003400b800d09d2007a018c0090002003401881ed09d20812018c009000e00cc00080448047173c4004017841a005c0f6401f837a0814ac381fe802f561c0f740078012002c007801f000e0b6c01182df002e42d401e8147023a086c0fd82cd1e7a3c947878d9903ca031407940178016001c01182a3003e051c18d821b004205e40e0800b002e001c01182a3003e051c18d821b001e0b6c16f8021059a035401e8f3d1f6a3eb46cc8f251e1e0f3406981e50e661e24211843a800f007c1519051000e003401680390069001e0118007069242d40168f3d1eca0da485780fe800f00c40038039808e3d92018c00b0042008c0038179001e00c400580070042008c08c8f3d1eca3ed47d68b9f1bf60da405983cd0b0a092409c90af1e4a33dc01c8e8a80634b3401a4023803e00c40114035805a3e22018c00b001206ac04a800d000e02ec01f800b001231cc06880010a0a03fa011c0230012002c28b804b0a31008e0058009003e008c0a4849f02bd008e00f814923fa4e7c6cf401f8062007c15180d5242a02f405d818300460772018d147003f001c018400f806a003c15189f50626007c02181ac803f0104005800f054627d4189802101aa05ec7b28f61003e3382020c2a3001e40040048017000227d4189804f03f208f40208f68809f27d418980438012042c04293690a2d01060d580f9011647342368de71d023d8c038936a801f013c151831313ea010c028800d02ee002c0048001008244f4007949280874bac0428751001600240008049008600ca028c04f00a2002c0048041227a0322028c0090016000402780490066010415189f5062601dc025913d2926026413c80450fa9013e01a8009054627d4189804f0a263da2027c2a313ea0c4c0a2810680430084014800900420004451402180420136004800100ed00862b380370ce62e6c01087d11fde553c006891c806f0024000803700d5011e1538dfa807f00b47db401580d6014c1a7800d005a005405a401789ee002200ac009007e011c00a80452abe039200ac00d001602541a78033015a10240e18049002a531490a8017005a48c427e851101fa06cc242959b01cd011e0058047006610240a54047807e010e0228076802b00341a78014807f00040044005800a025a01bc0050d7900d60028360805b00141af4029800a2c3a013c005138500960028a42803300144a54009ac1e002400c9047000a072200cc00502ce05c40b68239083e00b40e34009800a583c10880190c72077c002821100321204b07803f25d20024667814918e10026002960f042200fc013805525d2006424086390016009425e85ab0b660024638844d00fa48cc0999425000a291c4fa4009800a504caee8008804f001410880190902002c013814902b612b2013c005042206ba012c6ab0c8a192c230862480330014b078211001640040488019097a11840e44019807e44f4a018c16800f0014003400fa39a0612005c00f0016006400e84e100024864577400f80160064276801d07e5002e00580190d8a01640078339004a040c2ad87f30fde1fd439c87570ed2009c0f894d90439009e2ad87f50ed21fbc3ab87f10e8e15e42b9830506d609d448e866121fe0c7c046822924da1c5a012c1030ab61fc43ce8b9b01c1003e00c800b0d8a016405381da8017040c00c834f014e00ac396802500160be41a78101107203ea005c019004a0d3c053802b0e5a156c3f987a30016040407d829108121114019826f0801002e00c834f014e00ac396855b0fe61ce400686c50ace14dc007835f02421a5403a8f69001602bc0a0807f03f1009600682cd0469007e2018032803300140938019069e078200dc34f10410066002800d00c6290a009c005024d004619d801d011d003e08d871f02d50026108800e800f00341af40018d56001c20f81ab0352518c0128001001253fc009801100f203c423086910922402482381c70032026c2d5817102de01940c480690a86073426c811d0636127c01b803300b6304c3498043161d004e00481be8023001c20f800900220a541a78095039e201c00b4011800e107c01492e529fe000401293b9038e00440b8835f047900461af8256801353fc000801106be001c00980a7083e00949dc8029035200248d292e52086032c177849f03d61362008c007014e107c01293b90052) (ReplayFast.packedGroup 2 0x4800100ee00740018033000a03d4003802709ea0042002c009000e007400a89bf00ae041401184ed0699000e0018009000e0054aaf81048007002c004804900ee0074001802b000a06ac0be929d00750016004800b0259000e00480010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29556 : (runProg 6 (evenMask 217) (s29556,get4 s29556 0) p29556).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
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
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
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
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h42 h47 h64 h78 h86 h87 h96 h103 h106 h110 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29556 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4210 u87 87) u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z978 4),(R (R (R Z5470 u42 42) u106 106) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1937,Z6322,Z1937,Z1937⟩,⟨(R (R Z2857 u87 87) u103 103),Z7158,(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩⟩,⟨⟨Z175,(R Z4536 u103 103),Z175,Z175⟩,⟨(R (R Z1233 u87 87) u96 96),Z5698,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2235,(R Z6626 u64 64),Z2235,Z2235⟩,⟨(R u57 Z3013 57),(R Z7344 u31 31),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5197 u87 87) u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1403,(R (R (R Z5780 u42 42) u106 106) u124 124),Z1403,Z1403⟩,⟨(R u47 Z2461 47),Z6863,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3372,Z7516,Z3372,Z3372⟩⟩,⟨⟨(R u78 Z699 78),Z5318,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u65 Z1700 65),(R Z6014 u110 110),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2696,Z6986,Z2696,Z2696⟩,⟨Z3672,(R Z7728 u110 110),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4266,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1015 68),(R Z5521 u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u47 Z1982 47),(R Z6398 u64 64),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨Z2905,Z7191,Z2905,Z2905⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4567 u42 42) u106 106),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 Z1280 121),(R (R Z5722 u103 103) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2275,Z6713,Z2275,Z2275⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7411,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z535,(R (R Z5247 u87 87) u103 103),Z535,Z535⟩,⟨(R Z1470 u31 31),Z5797,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6906,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3427,(R Z7587 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z758,Z5362,Z758,Z758⟩,⟨Z1771,(R Z6086 u110 110),Z1771,Z1771⟩,⟨(R u53 Z2729 53),(R Z7015 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3776,(R Z7764 u110 110),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4332 u42 42) u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1114 86),(R (R Z5549 u42 42) u106 106),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2068,Z6462,Z2068,Z2068⟩,⟨(R u121 Z2930 121),(R Z7239 u31 31),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4586 u42 42) u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1335,(R Z5743 u103 103),Z1335,Z1335⟩,⟨Z2350,Z6743,Z2350,Z2350⟩,⟨(R Z3208 u110 110),Z7439,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z5271 u42 42) u87 87) u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1513 32),Z5823,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2608,(R Z6928 u110 110),Z2608,Z2608⟩,⟨Z3550,(R (R Z7659 u31 31) u64 64),Z3550,Z3550⟩⟩,⟨⟨Z879,(R (R Z5380 u42 42) u106 106),Z879,Z879⟩,⟨(R u4 Z1827 4),Z6146,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2752 117),Z7053,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3828,Z7806,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4473 u42 42) u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1136,(R (R Z5664 u42 42) u106 106),Z1136,Z1136⟩,⟨(R u121 Z2121 121),(R Z6534 u31 31),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2950 57),(R Z7283 u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4650,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1377,(R (R Z5764 u42 42) u106 106),Z1377,Z1377⟩,⟨(R u47 (R u15 Z2411 15) 47),(R Z6830 u31 31),(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,⟨(R (R Z3312 u96 96) u124 124),Z7462,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z5295 u87 87) u124 124),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z5859,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2662,Z6948,Z2662,Z2662⟩,⟨Z3614,(R Z7699 u31 31),Z3614,Z3614⟩⟩,⟨⟨Z926,Z5404,Z926,Z926⟩,⟨(R u68 Z1863 68),Z6234,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z7112,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,⟨Z3874,(R (R Z7839 u64 64) u110 110),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4230 u87 87),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z986 4),Z5474,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1948,Z6342,Z1948,Z1948⟩,⟨(R Z2881 u64 64),(R Z7172 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z193 1),(R (R Z4542 u103 103) u124 124),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u57 Z1245 57),(R (R (R Z5709 u42 42) u103 103) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2239,Z6646,Z2239,Z2239⟩,⟨(R u121 Z3037 121),(R Z7361 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z440,(R Z5201 u87 87),Z440,Z440⟩,⟨(R u32 Z1413 32),(R (R Z5784 u42 42) u106 106),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2469,(R Z6873 u64 64),Z2469,Z2469⟩,⟨Z3378,Z7525,Z3378,Z3378⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5326,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1718,Z6034,Z1718,Z1718⟩,⟨Z2705,(R Z6992 u31 31),Z2705,Z2705⟩,⟨Z3696,(R (R Z7737 u31 31) u110 110),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4276 u42 42) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1041 53),(R (R (R Z5532 u42 42) u103 103) u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2032,(R Z6414 u31 31),Z2032,Z2032⟩,⟨Z2909,Z7195,Z2909,Z2909⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4573 u42 42) u106 106),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1302,(R Z5728 u103 103),Z1302,Z1302⟩,⟨(R (R Z2292 u106 106) u124 124),Z6718,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7423,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z544 u79 79),(R Z5253 u87 87),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1476,(R Z5804 u124 124),Z1476,Z1476⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6910,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3491,(R Z7617 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u78 Z797 78),(R Z5366 u103 103),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1789,(R Z6099 u64 64),Z1789,Z1789⟩,⟨(R u117 Z2738 117),Z7020,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3786,(R Z7776 u31 31),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4366,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1119 86),Z5562,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2076,(R Z6478 u110 110),Z2076,Z2076⟩,⟨(R u121 Z2936 121),(R Z7248 u31 31),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4604,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1339,(R (R Z5751 u103 103) u124 124),Z1339,Z1339⟩,⟨(R (R Z2370 u14 14) u42 42),Z6781,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨Z3244,(R Z7444 u31 31),Z3244,Z3244⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5275 u42 42) u87 87) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5833,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2613,Z6933,Z2613,Z2613⟩,⟨Z3568,(R Z7674 u110 110),Z3568,Z3568⟩⟩,⟨⟨(R u86 Z891 86),Z5384,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u4 Z1834 4),(R Z6166 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2756 53),Z7072,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3835,(R Z7817 u64 64),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4490,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1153 u31 31),(R (R Z5668 u42 42) u106 106),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u121 Z2128 121),(R Z6554 u110 110),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2977 121),Z7296,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z384,Z4672,Z384,Z384⟩,⟨Z1386,(R (R Z5768 u42 42) u106 106),Z1386,Z1386⟩,⟨(R u47 Z2415 47),(R Z6835 u110 110),(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨(R (R Z3316 u96 96) u124 124),Z7472,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨Z644,(R (R Z5300 u87 87) u124 124),Z644,Z644⟩,⟨(R u32 Z1623 32),Z5865,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2667,Z6964,Z2667,Z2667⟩,⟨Z3619,(R (R Z7704 u31 31) u64 64),Z3619,Z3619⟩⟩,⟨⟨Z941,(R Z5416 u124 124),Z941,Z941⟩,⟨(R u53 Z1874 53),Z6254,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2808 53),Z7120,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4239 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),Z5479,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1963,Z6358,Z1963,Z1963⟩,⟨Z2895,Z7180,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4554 u42 42) u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1265 121),(R (R (R (R Z5714 u42 42) u103 103) u106 106) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2248,Z6666,Z2248,Z2248⟩,⟨(R u121 Z3041 121),(R (R Z7394 u64 64) u110 110),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z472 78),(R Z5206 u87 87),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1441 u96 96),(R (R Z5788 u42 42) u106 106),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2499,Z6885,Z2499,Z2499⟩,⟨Z3412,Z7540,Z3412,Z3412⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),Z5338,(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R Z1738 u42 42),Z6050,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2716 u124 124),(R Z7000 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3730,Z7749,Z3730,Z3730⟩⟩⟩,⟨⟨⟨Z35,Z4290,Z35,Z35⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5540 u103 103),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2044,Z6430,Z2044,Z2044⟩,⟨(R u57 Z2917 57),Z7200,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z289 15),(R (R (R Z4577 u42 42) u106 106) u124 124),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1312,(R Z5732 u103 103),Z1312,Z1312⟩,⟨Z2302,Z6725,Z2302,Z2302⟩,⟨(R Z3179 u64 64),Z7429,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z5259 u87 87) u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1496,Z5812,Z1496,Z1496⟩,⟨Z2582,Z6915,Z2582,Z2582⟩,⟨Z3505,(R Z7642 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z814 1),(R Z5371 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1813 u103 103),Z6110,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2743 117),Z7025,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3801,(R (R Z7787 u31 31) u110 110),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4384 u42 42) u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1124 86),Z5586,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R Z2080 u103 103),Z6494,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u121 Z2940 121),(R Z7256 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4614,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1363 u31 31),(R (R Z5756 u42 42) u106 106),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u47 Z2403 47),Z6791,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3259,Z7451,Z3259,Z3259⟩⟩,⟨⟨(R u68 Z589 68),(R Z5280 u87 87),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u86 Z1544 86),Z5837,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2639,(R Z6937 u31 31),Z2639,Z2639⟩,⟨Z3577,(R (R Z7684 u64 64) u110 110),Z3577,Z3577⟩⟩,⟨⟨(R u86 Z897 86),Z5390,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u68 Z1848 68),Z6190,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2780 117),(R Z7078 u110 110),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3858,(R Z7822 u64 64),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4514 u42 42) u103 103) u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u32 Z1187 32),Z5675,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u47 Z2194 47),(R Z6570 u31 31),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z2999,Z7302,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z396 1),Z4704,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1390,(R (R Z5772 u42 42) u106 106),Z1390,Z1390⟩,⟨(R u47 (R u15 Z2419 15) 47),Z6843,(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,⟨Z3339,(R Z7478 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z681 78),(R Z5305 u87 87),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z5872 u124 124),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2675,Z6972,Z2675,Z2675⟩,⟨Z3637,(R Z7711 u64 64),Z3637,Z3637⟩⟩,⟨⟨(R Z964 u87 87),(R (R Z5444 u42 42) u106 106),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u117 Z1905 117),(R Z6278 u110 110),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2818 53),(R Z7127 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4250 u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1008 68),(R Z5500 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1973,Z6378,Z1973,Z1973⟩,⟨Z2901,(R Z7184 u110 110),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4562 u42 42) u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1274 121),(R Z5718 u103 103),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2266 u42 42),(R Z6686 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3075 u64 64),Z7405,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z505 15),(R Z5213 u87 87),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5792,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z6900 u64 64),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3418,(R Z7577 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z716 15),Z5355,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1762 u106 106),Z6070,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2722 53),(R (R Z7005 u31 31) u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3745,Z7757,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4306,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1105 86),(R (R Z5545 u42 42) u106 106),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2053,(R Z6446 u64 64),Z2053,Z2053⟩,⟨(R u57 Z2922 57),(R Z7226 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4581 u42 42) u106 106),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1328,(R Z5737 u103 103),Z1328,Z1328⟩,⟨(R (R Z2344 u110 110) u111 111),Z6735,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3183,Z7434,Z3183,Z3183⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z5266 u87 87) u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1500,Z5816,Z1500,Z1500⟩,⟨Z2601,Z6921,Z2601,Z2601⟩,⟨Z3540,(R Z7651 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5376 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1817 u103 103),Z6126,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2748 117),(R Z7036 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3809,(R (R Z7796 u31 31) u64 64),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4414,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1128 86),(R Z5658 u103 103),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u57 Z2095 57),Z6514,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2945 121),(R (R Z7264 u31 31) u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4635,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1372,(R (R Z5760 u42 42) u106 106),Z1372,Z1372⟩,⟨(R u47 Z2407 47),Z6818,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3292,(R Z7456 u31 31),Z3292,Z3292⟩⟩,⟨⟨(R u15 Z611 15),(R Z5285 u87 87),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z5854 u124 124),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2658,Z6941,Z2658,Z2658⟩,⟨Z3593,Z7692,Z3593,Z3593⟩⟩,⟨⟨Z905,Z5396,Z905,Z905⟩,⟨(R u68 Z1857 68),Z6210,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2784 117),Z7089,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3862,(R Z7833 u110 110),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4520 u103 103),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u32 Z1202 32),(R Z5690 u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2219,Z6606,Z2219,Z2219⟩,⟨(R u57 Z3003 57),(R Z7331 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4722 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1394,(R (R (R Z5776 u42 42) u106 106) u124 124),Z1394,Z1394⟩,⟨(R u47 Z2455 47),(R (R Z6855 u31 31) u64 64),(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨Z3353,(R Z7484 u110 110),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z689 78),(R Z5312 u87 87),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1689 65),Z5966,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2684,Z6982,Z2684,Z2684⟩,⟨Z3645,(R Z7719 u110 110),Z3645,Z3645⟩⟩,⟨⟨(R Z969 u87 87),(R (R Z5466 u42 42) u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z1919 u103 103),Z6302,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2822 53),(R Z7136 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4214 u42 42) u87 87) u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z980 4),(R (R Z5471 u42 42) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1939,Z6326,Z1939,Z1939⟩,⟨Z2859,Z7161,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z176 1),(R Z4538 u103 103),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1235,(R Z5699 u124 124),Z1235,Z1235⟩,⟨(R Z2236 u111 111),Z6630,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z3014 57),Z7348,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5198 u42 42) u87 87) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1404,(R (R Z5781 u42 42) u106 106),Z1404,Z1404⟩,⟨(R u47 Z2463 47),Z6864,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3373,(R Z7518 u110 110),Z3373,Z3373⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5319,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u65 Z1703 65),Z6022,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2698,(R Z6988 u110 110),Z2698,Z2698⟩,⟨Z3675,(R (R Z7729 u64 64) u110 110),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4270 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1016 68),(R (R Z5522 u42 42) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u47 Z1986 47),Z6402,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨Z2906,Z7192,Z2906,Z2906⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),(R (R Z4568 u42 42) u106 106),(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨Z1288,(R Z5723 u103 103),Z1288,Z1288⟩,⟨(R (R Z2289 u106 106) u124 124),Z6714,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7414 u31 31),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z540 u79 79),(R (R (R Z5248 u42 42) u87 87) u106 106),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1471 u31 31),Z5798,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6907,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3430,(R Z7596 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R (R Z5363 u42 42) u103 103) u106 106),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1782,Z6094,Z1782,Z1782⟩,⟨(R u53 Z2732 53),Z7016,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3778,(R (R Z7765 u64 64) u110 110),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4346,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1115 86),(R (R Z5550 u42 42) u106 106),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2070,Z6466,Z2070,Z2070⟩,⟨(R u121 Z2932 121),(R Z7244 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4588 u42 42) u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1336,(R (R Z5744 u103 103) u124 124),Z1336,Z1336⟩,⟨Z2351,Z6746,Z2351,Z2351⟩,⟨(R Z3209 u110 110),(R Z7440 u110 110),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5272 u42 42) u87 87) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u86 Z1531 86),Z5824,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2609,Z6930,Z2609,Z2609⟩,⟨Z3563,(R Z7666 u64 64),Z3563,Z3563⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z5381 u42 42) u106 106),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u4 Z1828 4),Z6150,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2753,Z7068,Z2753,Z2753⟩,⟨Z3829,(R Z7807 u64 64),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4474 u42 42) u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1139,(R (R Z5665 u42 42) u106 106),Z1139,Z1139⟩,⟨(R u121 Z2123 121),Z6538,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2951 57),Z7285,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4656,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1379,(R (R (R Z5765 u42 42) u106 106) u124 124),Z1379,Z1379⟩,⟨(R u47 Z2412 47),Z6831,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7464 u110 110),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R u78 Z633 78),(R Z5296 u87 87),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1617 32),(R Z5860 u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2663,Z6953,Z2663,Z2663⟩,⟨Z3615,(R Z7700 u31 31),Z3615,Z3615⟩⟩,⟨⟨Z935,Z5408,Z935,Z935⟩,⟨(R u68 Z1864 68),Z6238,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z7117 u64 64),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,⟨Z3875,(R Z7842 u64 64),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4234 u87 87),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z987 4),Z5476,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1951,(R Z6346 u64 64),Z1951,Z1951⟩,⟨(R Z2883 u64 64),Z7173,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4544 u103 103) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1248 57),(R (R (R Z5710 u42 42) u103 103) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2240 u111 111),(R Z6650 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z3038 121),(R (R Z7366 u31 31) u110 110),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z5202 u87 87),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1418,(R (R Z5785 u42 42) u106 106),Z1418,Z1418⟩,⟨Z2472,Z6876,Z2472,Z2472⟩,⟨Z3380,Z7526,Z3380,Z3380⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z5329 u103 103),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R Z1734 u42 42),Z6038,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2713 u124 124),Z6995,(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3726,(R (R Z7740 u31 31) u64 64),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4278,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1043 53),(R Z5533 u103 103),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2033,Z6418,Z2033,Z2033⟩,⟨Z2910,Z7196,Z2910,Z2910⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R (R Z4574 u42 42) u106 106),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1305,(R (R Z5729 u103 103) u124 124),Z1305,Z1305⟩,⟨(R Z2293 u124 124),Z6719,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7424,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z545 u79 79),(R Z5254 u87 87),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1485,Z5807,Z1485,Z1485⟩,⟨Z2560,Z6911,Z2560,Z2560⟩,⟨Z3493,(R Z7634 u31 31),Z3493,Z3493⟩⟩,⟨⟨(R u78 Z799 78),(R Z5368 u103 103),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1790,(R Z6100 u64 64),Z1790,Z1790⟩,⟨(R u117 Z2740 117),(R Z7021 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3787,(R Z7780 u31 31),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4368,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1121 86),Z5564,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z2077 u103 103),Z6486,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u121 Z2937 121),Z7250,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4606,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1340,(R Z5752 u103 103),Z1340,Z1340⟩,⟨(R (R Z2371 u14 14) u42 42),Z6782,(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,⟨Z3246,Z7447,Z3246,Z3246⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z5276 u42 42) u87 87) u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u86 Z1535 86),Z5834,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2623,Z6934,Z2623,Z2623⟩,⟨Z3572,(R Z7677 u64 64),Z3572,Z3572⟩⟩,⟨⟨Z892,Z5385,Z892,Z892⟩,⟨(R u4 Z1836 4),Z6174,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2758 53),Z7074,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3837,Z7818,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4496,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1154 u31 31),(R (R (R Z5669 u42 42) u106 106) u124 124),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R Z2131 u106 106),Z6562,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2979 121),(R Z7298 u31 31),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z387,Z4676,Z387,Z387⟩,⟨Z1387,(R (R Z5769 u42 42) u106 106),Z1387,Z1387⟩,⟨(R u47 (R u15 Z2416 15) 47),Z6837,(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,⟨Z3317,Z7474,Z3317,Z3317⟩⟩,⟨⟨(R Z651 u79 79),(R Z5301 u87 87),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z5866 u124 124),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2668,Z6965,Z2668,Z2668⟩,⟨Z3620,Z7706,Z3620,Z3620⟩⟩,⟨⟨Z945,Z5417,Z945,Z945⟩,⟨(R u53 Z1879 53),(R Z6258 u31 31),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2809 53),Z7122,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4242 u87 87) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),(R Z5485 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1966,Z6362,Z1966,Z1966⟩,⟨Z2896,Z7181,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4556 u42 42) u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1268 121),(R (R (R Z5715 u42 42) u103 103) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2250,(R Z6670 u64 64),Z2250,Z2250⟩,⟨Z3072,(R Z7397 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u78 Z478 78),(R Z5207 u87 87),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5789,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2500,Z6886,Z2500,Z2500⟩,⟨Z3413,(R Z7562 u110 110),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z710 15),Z5339,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1744,Z6054,Z1744,Z1744⟩,⟨(R Z2717 u124 124),(R Z7001 u31 31),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3732,(R Z7753 u64 64),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4296,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z5542 u42 42) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2046,(R Z6434 u110 110),Z2046,Z2046⟩,⟨(R u57 Z2918 57),(R Z7201 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z301 15),(R (R (R Z4578 u42 42) u106 106) u124 124),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1316,(R Z5734 u103 103),Z1316,Z1316⟩,⟨Z2320,Z6726,Z2320,Z2320⟩,⟨(R Z3180 u64 64),(R Z7430 u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z5261 u87 87) u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1497,Z5813,Z1497,Z1497⟩,⟨Z2585,(R Z6916 u64 64),Z2585,Z2585⟩,⟨Z3506,(R Z7643 u31 31),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5373 u42 42) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1814 u103 103),Z6114,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2744 117),(R Z7026 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3803,(R (R Z7790 u31 31) u64 64),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4398,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u86 Z1125 86),(R (R (R Z5653 u42 42) u103 103) u106 106),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R Z2081 u103 103),(R Z6498 u31 31),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u121 Z2942 121),(R Z7257 u31 31),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4620,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1364 u31 31),(R (R Z5757 u42 42) u106 106),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u47 Z2404 47),(R Z6792 u64 64),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨(R Z3260 u111 111),(R Z7452 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u68 Z590 68),(R Z5281 u87 87),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u78 Z1545 78),Z5838,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2645,Z6938,Z2645,Z2645⟩,⟨Z3585,(R Z7687 u64 64),Z3585,Z3585⟩⟩,⟨⟨Z899,Z5393,Z899,Z899⟩,⟨(R u68 Z1851 68),Z6194,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2781 117),Z7080,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3859,(R Z7823 u110 110),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4515 u42 42) u103 103) u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u32 Z1190 32),Z5683,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u47 Z2196 47),(R (R Z6588 u31 31) u110 110),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z3000 57),(R Z7303 u110 110),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4706,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1391,(R (R Z5773 u42 42) u106 106),Z1391,Z1391⟩,⟨(R u47 (R u15 Z2420 15) 47),Z6846,(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,⟨Z3341,(R Z7479 u110 110),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z683 78),(R Z5308 u87 87),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1659,Z5923,Z1659,Z1659⟩,⟨Z2677,Z6976,Z2677,Z2677⟩,⟨Z3639,Z7712,Z3639,Z3639⟩⟩,⟨⟨(R Z966 u87 87),(R Z5455 u103 103),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u117 Z1907 117),Z6286,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2819 53),Z7131,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4252 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),Z5504,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1974 u110 110),Z6382,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2902,Z7186,Z2902,Z2902⟩⟩,⟨⟨Z225,(R (R Z4563 u42 42) u106 106),Z225,Z225⟩,⟨(R u121 Z1276 121),(R Z5719 u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2267,(R Z6694 u110 110),Z2267,Z2267⟩,⟨(R Z3077 u64 64),(R Z7407 u110 110),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u15 Z512 15),(R Z5214 u87 87),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5793 u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2504 u110 110) u111 111),Z6901,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3420,Z7583,Z3420,Z3420⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),Z5356,(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R Z1763 u106 106),Z6074,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2723 53),(R (R Z7008 u31 31) u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3749,(R Z7758 u64 64),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4308,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1108 86),(R (R Z5546 u42 42) u106 106),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2055,(R Z6447 u64 64),Z2055,Z2055⟩,⟨(R u57 Z2927 57),(R Z7229 u31 31),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R (R Z4582 u42 42) u106 106),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1329,(R Z5738 u103 103),Z1329,Z1329⟩,⟨(R (R Z2345 u110 110) u111 111),Z6737,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R Z3205 u110 110),(R Z7435 u31 31),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5268 u42 42) u87 87) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1501 32),(R Z5820 u124 124),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2602,(R Z6923 u31 31),Z2602,Z2602⟩,⟨Z3543,(R Z7655 u31 31),Z3543,Z3543⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5377 u42 42) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,Z6130,Z1818,Z1818⟩,⟨(R u117 Z2749 117),Z7037,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3823,Z7797,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4416,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1130,(R Z5659 u103 103),Z1130,Z1130⟩,⟨(R u57 Z2099 57),(R Z6518 u110 110),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2946,Z7272,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z367 68),Z4636,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1373,(R (R Z5761 u42 42) u106 106),Z1373,Z1373⟩,⟨(R u47 (R u15 Z2408 15) 47),(R Z6820 u31 31),(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,⟨Z3293,(R (R Z7457 u31 31) u110 110),Z3293,Z3293⟩⟩,⟨⟨(R u15 Z613 15),(R (R Z5289 u87 87) u124 124),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5855,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2659,(R Z6942 u110 110),Z2659,Z2659⟩,⟨Z3594,(R Z7693 u110 110),Z3594,Z3594⟩⟩,⟨⟨(R u86 Z908 86),Z5398,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u68 Z1859 68),Z6214,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2785 117),(R Z7094 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3866,Z7835,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4524 u103 103),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1205 u22 22),Z5693,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2224,Z6610,Z2224,Z2224⟩,⟨(R u57 Z3010 57),Z7332,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4726 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1395 32),(R (R Z5777 u42 42) u106 106),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u47 Z2456 47),Z6858,(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨Z3355,(R (R Z7485 u64 64) u110 110),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z690 78),Z5315,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u65 Z1692 65),Z5982,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2689,(R Z6983 u31 31),Z2689,Z2689⟩,⟨Z3647,(R Z7722 u64 64),Z3647,Z3647⟩⟩,⟨⟨Z970,(R (R Z5467 u42 42) u106 106),Z970,Z970⟩,⟨Z1924,Z6306,Z1924,Z1924⟩,⟨(R u117 Z2833 117),(R (R Z7141 u31 31) u110 110),(R u117 Z2833 117),(R u117 Z2833 117)⟩,(R Z4190 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4216 u42 42) u87 87) u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z982 4),(R (R Z5472 u42 42) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1942,Z6330,Z1942,Z1942⟩,⟨Z2878,(R Z7162 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z180 1),(R Z4540 u103 103),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1239 57),(R Z5706 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2237 u111 111),Z6634,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z3015 57),(R Z7352 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5199 u87 87),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1407 32),(R (R Z5782 u42 42) u106 106),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2465,Z6869,Z2465,Z2465⟩,⟨Z3375,Z7520,Z3375,Z3375⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5320,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1706,(R Z6026 u64 64),Z1706,Z1706⟩,⟨Z2699,Z6990,Z2699,Z2699⟩,⟨Z3690,(R Z7732 u64 64),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4274 u42 42) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,Z5524,Z1023,Z1023⟩,⟨(R u47 Z1995 47),Z6406,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨Z2907,(R Z7193 u31 31),Z2907,Z2907⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),(R (R Z4570 u42 42) u106 106),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1299,(R Z5724 u103 103),Z1299,Z1299⟩,⟨(R Z2290 u106 106),Z6716,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7417,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z5250 u87 87),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1473 u31 31),Z5801,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6908 u31 31),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3488,(R (R Z7601 u31 31) u110 110),Z3488,Z3488⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5364 u103 103),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1787,(R Z6097 u64 64),Z1787,Z1787⟩,⟨(R u53 Z2736 53),Z7017,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3780,(R Z7768 u64 64),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4362,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1116 86),Z5557,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2071,Z6470,Z2071,Z2071⟩,⟨(R u121 Z2933 121),Z7246,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4596,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1337,(R Z5748 u103 103),Z1337,Z1337⟩,⟨Z2356,Z6749,Z2356,Z2356⟩,⟨Z3211,Z7442,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z5273 u42 42) u87 87) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u78 Z1532 78),Z5828,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2610,(R Z6931 u64 64),Z2610,Z2610⟩,⟨Z3564,(R Z7672 u64 64),Z3564,Z3564⟩⟩,⟨⟨(R Z887 u22 22),Z5382,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u4 Z1831 4),(R Z6154 u110 110),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2754 53),Z7070,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3830,Z7810,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4475 u42 42) u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1150 u31 31),(R (R Z5666 u42 42) u106 106),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R u121 Z2125 121),Z6542,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2953 57),(R Z7292 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4666,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1381,(R (R Z5766 u42 42) u106 106),Z1381,Z1381⟩,⟨(R u47 Z2413 47),Z6833,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨(R Z3314 u96 96),Z7466,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R u78 Z634 78),(R Z5298 u87 87),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1618 32),(R Z5861 u124 124),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2665,Z6957,Z2665,Z2665⟩,⟨Z3616,(R (R Z7701 u31 31) u110 110),Z3616,Z3616⟩⟩,⟨⟨Z938,Z5411,Z938,Z938⟩,⟨Z1865,Z6246,Z1865,Z1865⟩,⟨Z2806,Z7118,Z2806,Z2806⟩,⟨Z3876,(R (R Z7845 u64 64) u110 110),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4237 u87 87),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z989 4),Z5477,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1954,Z6350,Z1954,Z1954⟩,⟨Z2893,Z7176,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z206 65),(R Z4548 u103 103),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1253 57),(R (R (R Z5711 u42 42) u103 103) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2241 u111 111),Z6654,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z3039 121),(R (R Z7369 u31 31) u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z464 u42 42),(R Z5203 u87 87),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1422,(R (R (R Z5786 u42 42) u106 106) u124 124),Z1422,Z1422⟩,⟨Z2497,(R (R Z6880 u64 64) u110 110),Z2497,Z2497⟩,⟨Z3382,(R Z7530 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z5330 u42 42) u106 106),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1735,Z6042,Z1735,Z1735⟩,⟨(R Z2714 u124 124),(R Z6997 u110 110),(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3727,Z7746,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4282,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5538 u103 103),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2038,Z6422,Z2038,Z2038⟩,⟨Z2911,Z7197,Z2911,Z2911⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R (R Z4575 u42 42) u106 106),(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1310,(R Z5730 u103 103),Z1310,Z1310⟩,⟨(R (R Z2294 u106 106) u124 124),Z6720,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7425 u31 31),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z546,(R Z5256 u87 87),Z546,Z546⟩,⟨Z1487,(R Z5808 u124 124),Z1487,Z1487⟩,⟨Z2576,Z6912,Z2576,Z2576⟩,⟨Z3495,Z7637,Z3495,Z3495⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5369 u103 103),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1799,Z6102,Z1799,Z1799⟩,⟨(R u117 Z2741 117),Z7022,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3789,(R (R Z7783 u31 31) u110 110),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4380 u103 103),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1122 86),Z5575,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2078 u103 103),(R Z6490 u64 64),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 Z2938 121),Z7252,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4608,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1341,(R (R Z5753 u42 42) u106 106),Z1341,Z1341⟩,⟨(R (R Z2374 u14 14) u42 42),(R Z6784 u31 31),(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨Z3255,Z7448,Z3255,Z3255⟩⟩,⟨⟨(R u68 Z586 68),(R Z5277 u87 87),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u78 Z1536 78),(R Z5835 u124 124),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2634,Z6935,Z2634,Z2634⟩,⟨Z3574,(R Z7678 u110 110),Z3574,Z3574⟩⟩,⟨⟨Z894,(R Z5387 u124 124),Z894,Z894⟩,⟨(R u4 Z1837 4),Z6178,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2759 53),Z7076,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3841,(R Z7819 u110 110),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4512,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1155 u31 31),(R (R Z5670 u42 42) u106 106),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2189,(R Z6566 u64 64),Z2189,Z2189⟩,⟨(R u121 Z2981 121),Z7299,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4683 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1388,(R (R Z5770 u42 42) u106 106),Z1388,Z1388⟩,⟨(R u47 (R u15 Z2417 15) 47),(R Z6838 u64 64),(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,⟨Z3325,(R Z7475 u110 110),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z679 78),(R Z5303 u87 87),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z5868,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2671,(R Z6970 u64 64),Z2671,Z2671⟩,⟨Z3633,(R Z7708 u110 110),Z3633,Z3633⟩⟩,⟨⟨Z952,(R (R Z5421 u42 42) u106 106),Z952,Z952⟩,⟨(R u53 Z1885 53),Z6262,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2810 53),Z7123,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4246 u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),Z5494,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1971 u110 110),Z6370,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2897,Z7182,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4560 u42 42) u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1270 121),(R (R (R Z5716 u42 42) u103 103) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2252,(R Z6674 u110 110),Z2252,Z2252⟩,⟨(R Z3073 u64 64),Z7400,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z5211 u87 87) u103 103),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R Z1443 u96 96) u124 124),Z5790,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R (R Z2501 u110 110) u111 111),Z6894,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3415,Z7567,Z3415,Z3415⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R Z5352 u103 103),(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R Z1760 u106 106),Z6058,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2718 u124 124),(R Z7002 u31 31),(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3733,Z7754,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4298,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5543 u42 42) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2050,Z6442,Z2050,Z2050⟩,⟨(R u57 Z2920 57),Z7209,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z304,(R (R (R Z4579 u42 42) u106 106) u124 124),Z304,Z304⟩,⟨Z1325,(R (R Z5735 u103 103) u124 124),Z1325,Z1325⟩,⟨Z2339,Z6729,Z2339,Z2339⟩,⟨(R Z3181 u64 64),Z7432,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z5264 u87 87) u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1498,(R Z5814 u124 124),Z1498,Z1498⟩,⟨Z2598,Z6917,Z2598,Z2598⟩,⟨Z3536,Z7646,Z3536,Z3536⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5374 u42 42) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1815,Z6118,Z1815,Z1815⟩,⟨(R u117 Z2745 117),(R Z7030 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3805,(R (R Z7792 u31 31) u110 110),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4406,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u86 Z1126 86),(R Z5655 u103 103),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2082,Z6502,Z2082,Z2082⟩,⟨(R u121 Z2943 121),(R Z7259 u31 31),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4624,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1367 u31 31),(R (R (R Z5758 u42 42) u106 106) u124 124),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u47 (R u15 Z2405 15) 47),Z6800,(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,⟨(R Z3261 u111 111),(R Z7453 u31 31),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z5282 u87 87) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z5839,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2646,Z6939,Z2646,Z2646⟩,⟨Z3589,(R Z7688 u31 31),Z3589,Z3589⟩⟩,⟨⟨(R u86 Z901 86),(R Z5394 u124 124),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u68 Z1853 68),Z6202,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2782 117),Z7084,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3860,Z7825,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4516 u42 42) u103 103) u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u32 Z1191 32),Z5685,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2198,(R Z6594 u31 31),Z2198,Z2198⟩,⟨(R u57 Z3001 57),Z7305,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4708,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1392,(R (R Z5774 u42 42) u106 106),Z1392,Z1392⟩,⟨(R u47 (R u15 Z2421 15) 47),(R Z6847 u64 64),(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,⟨Z3351,Z7481,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z684 78),(R Z5309 u87 87),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u1 Z1663 1),Z5954,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2680,(R Z6978 u110 110),Z2680,Z2680⟩,⟨Z3641,(R Z7717 u64 64),Z3641,Z3641⟩⟩,⟨⟨Z967,(R (R Z5461 u103 103) u124 124),Z967,Z967⟩,⟨(R u117 Z1914 117),Z6294,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2820 53),Z7132,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4254,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),(R Z5506 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1975 u110 110),(R Z6386 u110 110),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2903,(R Z7187 u64 64),Z2903,Z2903⟩⟩,⟨⟨Z228,(R (R Z4564 u42 42) u106 106),Z228,Z228⟩,⟨(R u121 Z1277 121),(R Z5720 u103 103),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2268 u42 42),(R (R Z6698 u64 64) u110 110),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3078 u64 64),Z7409,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z517,(R (R (R Z5225 u42 42) u87 87) u106 106),Z517,Z517⟩,⟨Z1447,Z5794,Z1447,Z1447⟩,⟨(R Z2506 u110 110),Z6902,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3422,(R Z7584 u110 110),Z3422,Z3422⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),Z5358,(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R Z1764 u106 106),Z6078,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2725 53),Z7009,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3756,(R Z7759 u110 110),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4310,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1110 86),(R (R Z5547 u42 42) u106 106),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2056,Z6450,Z2056,Z2056⟩,⟨(R u57 Z2928 57),(R Z7237 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R (R Z4583 u42 42) u106 106),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1330,(R Z5739 u103 103),Z1330,Z1330⟩,⟨(R Z2346 u110 110),Z6740,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3206,Z7436,Z3206,Z3206⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5269 u42 42) u87 87) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1504 32),Z5821,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2606,Z6924,Z2606,Z2606⟩,⟨Z3546,(R (R Z7656 u31 31) u110 110),Z3546,Z3546⟩⟩,⟨⟨Z859,(R (R Z5378 u42 42) u106 106),Z859,Z859⟩,⟨(R u4 Z1822 4),Z6138,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2750 117),Z7038,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3826,Z7801,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4418,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1132,(R (R Z5660 u103 103) u124 124),Z1132,Z1132⟩,⟨(R u57 Z2100 57),Z6526,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2947 57),(R Z7274 u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4640 u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1374,(R (R Z5762 u42 42) u106 106),Z1374,Z1374⟩,⟨(R u47 Z2409 47),Z6823,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3298,(R (R Z7460 u31 31) u64 64),Z3298,Z3298⟩⟩,⟨⟨(R u15 Z615 15),(R Z5290 u87 87),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5856,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2660,Z6944,Z2660,Z2660⟩,⟨Z3596,Z7695,Z3596,Z3596⟩⟩,⟨⟨Z914,Z5402,Z914,Z914⟩,⟨(R u68 Z1860 68),(R Z6218 u110 110),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z7107,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,⟨Z3868,(R Z7836 u64 64),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4528 u103 103),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u86 Z1221 86),Z5694,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2225,(R Z6614 u110 110),Z2225,Z2225⟩,⟨(R u57 Z3011 57),Z7333,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4730,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1398,(R (R Z5778 u42 42) u106 106),Z1398,Z1398⟩,⟨(R u47 Z2458 47),Z6861,(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3357,(R Z7488 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z692 78),(R Z5316 u103 103),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u65 Z1694 65),Z5998,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2690,Z6984,Z2690,Z2690⟩,⟨Z3649,(R Z7723 u110 110),Z3649,Z3649⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5468 u42 42) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1928,Z6310,Z1928,Z1928⟩,⟨(R u117 Z2834 117),(R (R Z7144 u31 31) u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩,(R Z4198 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4218 u87 87),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z984 4),Z5473,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1945,(R Z6334 u110 110),Z1945,Z1945⟩,⟨(R Z2880 u64 64),(R (R Z7169 u64 64) u110 110),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4541 u103 103) u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u57 Z1242 57),(R (R (R Z5708 u42 42) u103 103) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2238 u111 111),(R Z6638 u110 110),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z3036 121),Z7360,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z436,(R Z5200 u87 87),Z436,Z436⟩,⟨(R u32 Z1412 32),(R (R (R Z5783 u42 42) u106 106) u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2467,Z6872,Z2467,Z2467⟩,⟨Z3376,(R Z7521 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5325,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1712,Z6030,Z1712,Z1712⟩,⟨Z2704,(R Z6991 u64 64),Z2704,Z2704⟩,⟨Z3691,(R Z7735 u31 31),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4275 u42 42) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1038 53),Z5530,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2030,Z6410,Z2030,Z2030⟩,⟨Z2908,Z7194,Z2908,Z2908⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),(R (R Z4572 u42 42) u106 106),(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1300,(R Z5725 u103 103),Z1300,Z1300⟩,⟨(R (R Z2291 u106 106) u124 124),Z6717,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7422 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z543,(R Z5251 u87 87),Z543,Z543⟩,⟨Z1474,Z5802,Z1474,Z1474⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6909,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3489,(R (R Z7604 u31 31) u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u32 Z778 32),(R Z5365 u103 103),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1788,(R Z6098 u64 64),Z1788,Z1788⟩,⟨(R u117 Z2737 117),(R Z7018 u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3784,(R (R Z7775 u31 31) u64 64),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4364,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1118 86),Z5559,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2073,Z6474,Z2073,Z2073⟩,⟨(R u121 Z2934 121),(R Z7247 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4600,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1338,(R (R Z5750 u103 103) u124 124),Z1338,Z1338⟩,⟨Z2362,Z6779,Z2362,Z2362⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7443 u64 64),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R (R Z5274 u42 42) u87 87) u106 106) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1533,(R Z5829 u124 124),Z1533,Z1533⟩,⟨Z2611,Z6932,Z2611,Z2611⟩,⟨Z3566,Z7673,Z3566,Z3566⟩⟩,⟨⟨Z888,Z5383,Z888,Z888⟩,⟨(R u4 Z1833 4),Z6162,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2755 53),Z7071,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3833,(R (R Z7814 u64 64) u110 110),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4476 u42 42) u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1151 u31 31),(R (R Z5667 u42 42) u106 106),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u121 Z2126 121),Z6550,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2955 57),Z7295,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4668,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1384,(R (R Z5767 u42 42) u106 106),Z1384,Z1384⟩,⟨(R u47 (R u15 Z2414 15) 47),Z6834,(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,⟨(R (R Z3315 u96 96) u124 124),Z7468,(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨(R u78 Z635 78),(R Z5299 u87 87),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1620 32),Z5864,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2666,(R Z6958 u64 64),Z2666,Z2666⟩,⟨Z3617,(R Z7703 u31 31),Z3617,Z3617⟩⟩,⟨⟨Z940,(R Z5415 u124 124),Z940,Z940⟩,⟨Z1871,Z6250,Z1871,Z1871⟩,⟨(R u53 Z2807 53),(R Z7119 u31 31),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3877,(R (R Z7851 u64 64) u110 110),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4238 u87 87),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z990 4),(R Z5478 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1962,Z6354,Z1962,Z1962⟩,⟨Z2894,(R Z7179 u31 31),Z2894,Z2894⟩⟩,⟨⟨(R u65 Z208 65),(R Z4552 u103 103),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1254 57),(R (R (R Z5713 u42 42) u103 103) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2242,(R Z6658 u110 110),Z2242,Z2242⟩,⟨(R u121 Z3040 121),(R Z7387 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z5204 u87 87),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1423,(R (R (R Z5787 u42 42) u106 106) u124 124),Z1423,Z1423⟩,⟨Z2498,(R Z6883 u64 64),Z2498,Z2498⟩,⟨Z3385,(R (R Z7535 u31 31) u110 110),Z3385,Z3385⟩⟩,⟨⟨(R u15 Z707 15),Z5332,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1736 u42 42),Z6046,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2715,Z6999,Z2715,Z2715⟩,⟨Z3729,(R Z7747 u64 64),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4288,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z5539 u103 103) u124 124),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2040,Z6426,Z2040,Z2040⟩,⟨(R u57 Z2914 57),(R Z7198 u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z281,(R (R Z4576 u42 42) u106 106),Z281,Z281⟩,⟨Z1311,(R Z5731 u103 103),Z1311,Z1311⟩,⟨(R u47 Z2299 47),Z6724,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨Z3158,Z7428,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R (R Z5258 u42 42) u87 87) u103 103) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1495,Z5809,Z1495,Z1495⟩,⟨Z2581,(R Z6913 u110 110),Z2581,Z2581⟩,⟨Z3501,Z7641,Z3501,Z3501⟩⟩,⟨⟨Z811,(R (R Z5370 u103 103) u124 124),Z811,Z811⟩,⟨Z1805,Z6106,Z1805,Z1805⟩,⟨(R u117 Z2742 117),(R Z7023 u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3799,(R (R Z7786 u31 31) u64 64),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4382 u42 42) u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1123 86),Z5583,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R Z2079 u103 103),(R Z6492 u64 64),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2939 121),Z7255,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4612 u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1349,(R (R Z5755 u42 42) u106 106),Z1349,Z1349⟩,⟨(R u47 Z2402 47),Z6787,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R Z3258 u111 111),(R Z7449 u110 110),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u68 Z587 68),(R Z5278 u87 87),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z5836 u124 124),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2635,Z6936,Z2635,Z2635⟩,⟨Z3575,(R Z7681 u64 64),Z3575,Z3575⟩⟩,⟨⟨(R u86 Z895 86),Z5388,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1838 4),Z6186,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2761 53),Z7077,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3854,Z7821,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4513 u42 42) u103 103) u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1182,(R (R Z5671 u42 42) u106 106),Z1182,Z1182⟩,⟨Z2193,(R Z6568 u64 64),Z2193,Z2193⟩,⟨(R (R Z2998 u106 106) u124 124),Z7301,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4698 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1389,(R (R (R Z5771 u42 42) u106 106) u124 124),Z1389,Z1389⟩,⟨(R u47 Z2418 47),Z6842,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3331,Z7477,Z3331,Z3331⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z5304 u87 87) u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z5869 u124 124),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨Z2674,Z6971,Z2674,Z2674⟩,⟨Z3635,Z7710,Z3635,Z3635⟩⟩,⟨⟨Z958,(R Z5443 u103 103),Z958,Z958⟩,⟨(R u117 Z1903 117),Z6270,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2817 53),Z7126,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4248 u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1006 68),Z5495,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1972 u110 110),Z6374,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2899,Z7183,Z2899,Z2899⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4561 u42 42) u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1271 121),(R Z5717 u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2264 u42 42),Z6682,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3074 u64 64),Z7401,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z493,(R (R (R Z5212 u42 42) u87 87) u106 106),Z493,Z493⟩,⟨(R Z1444 u124 124),Z5791,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R (R Z2502 u110 110) u111 111),Z6895,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3417,Z7576,Z3417,Z3417⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R (R Z5353 u42 42) u106 106),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨Z1761,Z6062,Z1761,Z1761⟩,⟨(R u53 Z2721 53),(R Z7003 u31 31),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3743,(R Z7755 u110 110),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4302 u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1103 86),(R (R Z5544 u42 42) u106 106),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2052,(R Z6445 u64 64),Z2052,Z2052⟩,⟨(R u57 Z2921 57),Z7220,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R (R Z4580 u42 42) u106 106) u124 124),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1326,(R Z5736 u103 103),Z1326,Z1326⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z6730 u64 64),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R Z3182 u64 64),(R Z7433 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z5265 u87 87) u103 103) u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1499,(R Z5815 u124 124),Z1499,Z1499⟩,⟨Z2600,Z6920,Z2600,Z2600⟩,⟨Z3538,Z7650,Z3538,Z3538⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5375 u42 42) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1816 u103 103),Z6122,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2747 117),(R (R Z7033 u64 64) u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3806,(R (R (R Z7793 u31 31) u64 64) u110 110),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4410 u124 124),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1127 86),(R Z5657 u103 103),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2083,Z6510,Z2083,Z2083⟩,⟨(R u121 Z2944 121),(R (R Z7261 u31 31) u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4632,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1368,(R (R Z5759 u42 42) u106 106),Z1368,Z1368⟩,⟨(R u47 Z2406 47),Z6812,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R Z3263 u111 111),(R Z7455 u31 31),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z599,(R Z5283 u87 87),Z599,Z599⟩,⟨Z1592,Z5843,Z1592,Z1592⟩,⟨Z2649,Z6940,Z2649,Z2649⟩,⟨Z3591,Z7691,Z3591,Z3591⟩⟩,⟨⟨(R u86 Z903 86),Z5395,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u68 Z1854 68),Z6206,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z7087,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,⟨Z3861,(R Z7832 u64 64),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4518 u103 103),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u32 Z1200 32),Z5687,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u47 Z2207 47),Z6602,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z3002 57),(R Z7306 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4714,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1393,(R (R Z5775 u42 42) u106 106),Z1393,Z1393⟩,⟨Z2454,(R (R Z6852 u31 31) u110 110),Z2454,Z2454⟩,⟨Z3352,(R Z7482 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z5310 u87 87) u124 124),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u1 Z1666 1),Z5962,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2681,(R Z6981 u64 64),Z2681,Z2681⟩,⟨Z3642,Z7718,Z3642,Z3642⟩⟩,⟨⟨(R Z968 u87 87),(R (R Z5465 u42 42) u106 106),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u117 Z1917 117),Z6298,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2821 53),Z7135,(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R (R Z3935 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4258,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1013 68),(R Z5507 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1976 u110 110),Z6394,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2904,Z7190,Z2904,Z2904⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R (R Z4566 u42 42) u106 106),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u121 Z1279 121),(R Z5721 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2273,(R Z6710 u64 64),Z2273,Z2273⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7410 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z529,(R Z5234 u87 87),Z529,Z529⟩,⟨(R Z1469 u31 31),Z5795,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6905,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3424,Z7586,Z3424,Z3424⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),Z5361,(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨Z1765,Z6082,Z1765,Z1765⟩,⟨(R u53 Z2726 53),Z7010,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3775,(R Z7762 u64 64),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4312,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1113 86),(R (R (R Z5548 u42 42) u106 106) u124 124),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2067,Z6454,Z2067,Z2067⟩,⟨(R u57 Z2929 57),Z7238,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z334,(R (R Z4584 u42 42) u106 106),Z334,Z334⟩,⟨Z1334,(R (R Z5740 u103 103) u124 124),Z1334,Z1334⟩,⟨(R Z2347 u111 111),Z6742,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R Z3207 u110 110),Z7438,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5270 u42 42) u87 87) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1507,Z5822,Z1507,Z1507⟩,⟨Z2607,Z6927,Z2607,Z2607⟩,⟨Z3547,(R Z7658 u31 31),Z3547,Z3547⟩⟩,⟨⟨Z864,(R (R (R Z5379 u42 42) u106 106) u124 124),Z864,Z864⟩,⟨(R u4 Z1825 4),Z6142,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2751 117),Z7042,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3827,Z7803,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4420,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1135,(R (R Z5663 u42 42) u106 106),Z1135,Z1135⟩,⟨(R u57 Z2102 57),(R Z6530 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2948 57),(R Z7282 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4648,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1375,(R (R Z5763 u42 42) u106 106),Z1375,Z1375⟩,⟨(R u47 (R u15 Z2410 15) 47),(R Z6828 u64 64),(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,⟨Z3304,Z7461,Z3304,Z3304⟩⟩,⟨⟨(R u78 Z631 78),(R Z5294 u87 87),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z5858,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2661,(R Z6945 u64 64),Z2661,Z2661⟩,⟨Z3613,(R Z7696 u64 64),Z3613,Z3613⟩⟩,⟨⟨Z917,Z5403,Z917,Z917⟩,⟨(R u68 Z1862 68),Z6226,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2787 117),Z7108,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3873,(R Z7838 u110 110),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4530 u103 103),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u86 Z1224 86),(R Z5695 u124 124),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2230,Z6622,Z2230,Z2230⟩,⟨(R u57 Z3012 57),(R Z7342 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4732,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1401 32),(R (R Z5779 u42 42) u106 106),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u47 Z2459 47),(R Z6862 u64 64),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3359,(R Z7511 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z5317 u42 42) u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u65 Z1698 65),Z6006,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2693,Z6985,Z2693,Z2693⟩,⟨Z3651,(R Z7726 u64 64),Z3651,Z3651⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5469 u42 42) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1935,Z6318,Z1935,Z1935⟩,⟨(R u117 Z2843 117),Z7146,(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4205 u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29556 ok29556)
