import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s40319 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3547567) (lf 6789122476433113088020) (lf 90117)) (node (lf 8338730055520019054755) (lf 119852807913479) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416069) (lf 7896125297933001785398) (lf 5436416069) (lf 5436416069)) (node (lf 909411) (lf 1022408384273760268) (lf 909411) (lf 909411))) (node (node (lf 1384593) (lf 3285391) (lf 990900780007997466) (lf 1384593)) (node (lf 15906250917) (lf 1144039658604183652) (lf 15906250917) (lf 15906250917)) (node (lf 53331750412305) (lf 8855364999165921312826) (lf 53331750412305) (lf 53331750412305)) (node (lf 141303419363561) (lf 140752723329050) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 792721505079378060) (lf 138549069389948) (lf 7231979450987862016036) (lf 792721505079378060)) (node (lf 105015777091735) (lf 1080976071359070284) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691792317210438467608) (lf 8412697194487219961932) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 140753999036632) (lf 6644432956) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 12550660251) (lf 963872583899070522) (lf 1044936275599523896) (lf 12550660251)) (node (lf 1144019321196298398) (lf 1080966172666970158) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 15101304993) (lf 1135032458745249876) (lf 15101304993) (lf 15101304993)) (node (lf 3195149) (lf 7010501415318493364236) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335429) (lf 3490127) (lf 855765298430066708) (lf 1335429)) (node (lf 56628003266595) (lf 138547525812308) (lf 56628003266595) (lf 56628003266595)) (node (lf 6107553867) (lf 963870381587464246) (lf 6107553867) (lf 6107553867)) (node (lf 1859787) (lf 1022408384407977998) (lf 1859787) (lf 1859787))) (node (node (lf 11476787339) (lf 3375485) (lf 6789194540624220913696) (lf 11476787339)) (node (lf 34637770711055) (lf 1144046255808168048) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107586627) (lf 9298122885732774887482) (lf 6107586627) (lf 6107586627)) (node (lf 974947) (lf 140752723378208) (lf 974947) (lf 974947))) (node (node (lf 1243006692703223812) (lf 9060384814) (lf 91264834306086) (lf 1243006692703223812)) (node (lf 1515577) (lf 126454441230420) (lf 1515577) (lf 1515577)) (node (lf 121510733439179) (lf 9372026965513663807564) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020088513050675347516) (lf 1044959920871243838) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14832328845) (lf 1144016568994218042) (lf 120959030247484) (lf 14832328845)) (node (lf 13356277955) (lf 1026933971449659438) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 9298167937122211463254) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162391) (lf 855760900383555596) (lf 3162391) (lf 3162391)))) (node (node (node (lf 565253) (lf 3227993) (lf 1153012774138593302) (lf 565253)) (node (lf 3288670245) (lf 1144031961552699397) (lf 3288670245) (lf 3288670245)) (node (lf 12248998395249496195084) (lf 9298140897932261146678) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1974509) (lf 1022435872601735188) (lf 1974509) (lf 1974509))) (node (node (lf 1679501) (lf 9060384773) (lf 87966299422752) (lf 1679501)) (node (lf 3691405347) (lf 138549069316142) (lf 3691405347) (lf 3691405347)) (node (lf 12544308434414017740820) (lf 9371972912422530613306) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1728691) (lf 1022424878693253158) (lf 1728691) (lf 1728691))) (node (node (lf 7895918115861830975622) (lf 138547525812270) (lf 828759092486406192) (lf 7895918115861830975622)) (node (lf 32439015923739) (lf 1026943870946803808) (lf 32439015923739) (lf 32439015923739)) (node (lf 17114603739) (lf 8855419053356566134862) (lf 17114603739) (lf 17114603739)) (node (lf 17249067255) (lf 140754334302278) (lf 17249067255) (lf 17249067255))) (node (node (lf 10805829783) (lf 1035940071326973957) (lf 990899682912272446) (lf 10805829783)) (node (lf 125907840344261) (lf 1144031961552699438) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143297191) (lf 8855464095949909688410) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195173) (lf 6493974567954688507918) (lf 3195173) (lf 3195173)))) (node (node (node (lf 335877) (lf 3375461) (lf 990910675344359446) (lf 335877)) (node (lf 1400875) (lf 1035951068658057312) (lf 1400875) (lf 1400875)) (node (lf 44535523106831) (lf 7600977394952135344186) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735087) (lf 124809334931478) (lf 8523735087) (lf 8523735087))) (node (node (lf 1140973581) (lf 113260301500421) (lf 1153030366995988512) (lf 1140973581)) (node (lf 12349489300) (lf 102265185271866) (lf 12349489300) (lf 12349489300)) (node (lf 119311441649815) (lf 963882476215369804) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783975) (lf 140752723509296) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416393367) (lf 1035927978913873974) (lf 8560145030894435418160) (lf 12416393367)) (node (lf 4228309039) (lf 100061195714606) (lf 4228309039) (lf 4228309039)) (node (lf 17114521759) (lf 1026938369496236116) (lf 17114521759) (lf 17114521759)) (node (lf 3187075) (lf 17181728988) (lf 3187075) (lf 3187075))) (node (node (lf 6509830169) (lf 981897977524863054) (lf 120959433048132) (lf 6509830169)) (node (lf 127007486189767) (lf 1135039055815114798) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175145191) (lf 9372081019704308629600) (lf 16175145191) (lf 16175145191)) (node (lf 3424567) (lf 140747018305550) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155655) (lf 3162439) (lf 8560009907512451268628) (lf 155655)) (node (lf 1315106069458231300) (lf 123154362794068) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 7047094345) (lf 8486421108292781178934) (lf 7047094345) (lf 7047094345)) (node (lf 811051) (lf 1022421578413490188) (lf 811051) (lf 811051))) (node (node (lf 1646761) (lf 3457393) (lf 140752253567002) (lf 1646761)) (node (lf 129754184630436) (lf 1080990363466727526) (lf 129754184630436) (lf 129754184630436)) (node (lf 53331750395921) (lf 981886979388637242) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419347121) (lf 1022418281220735008) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1812127763) (lf 139648581034110) (lf 140752253648932) (lf 1812127763)) (node (lf 135802102669463) (lf 963883580558852174) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384921) (lf 9371927886321861476428) (lf 14564384921) (lf 14564384921)) (node (lf 140753059381432) (lf 127558583386172) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 12550627467) (lf 1008908580172857402) (lf 990896383974686776) (lf 12550627467)) (node (lf 4228325425) (lf 112155823800366) (lf 4228325425) (lf 4228325425)) (node (lf 123709890961569) (lf 1144040757645852756) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326221) (lf 7010510422517748121612) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335431) (lf 3260753) (lf 6493974572352735019030) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 139647037456468) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758980291) (lf 1080963973643927606) (lf 13758980291) (lf 13758980291)) (node (lf 1663147) (lf 140752723230734) (lf 1663147) (lf 1663147))) (node (node (lf 7453250302387237781643) (lf 3473789) (lf 7969786161343779700768) (lf 7453250302387237781643)) (node (lf 91277957943849737030778894) (lf 1144052852877934716) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430134419) (lf 8486484160886587736122) (lf 14430134419) (lf 14430134419)) (node (lf 811059) (lf 1022424878559035428) (lf 811059) (lf 811059))) (node (node (lf 1220755) (lf 119852807602181) (lf 855775194034716710) (lf 1220755)) (node (lf 12416639145) (lf 981902377114878038) (lf 12416639145) (lf 12416639145)) (node (lf 14698504347) (lf 1008919572671791182) (lf 14698504347) (lf 14698504347)) (node (lf 1711436585663037500) (lf 1022425980218163268) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 14832279693) (lf 112155823800325) (lf 120959432949820) (lf 14832279693)) (node (lf 14161600707) (lf 1144027563506122798) (lf 14161600707) (lf 14161600707)) (node (lf 1062977070778040516) (lf 9371972927815693402198) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3293463) (lf 1153029266142167052) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1613957) (lf 3359067) (lf 990893083158052886) (lf 1613957)) (node (lf 7046832169) (lf 1026940570868416602) (lf 7046832169) (lf 7046832169)) (node (lf 12249124497688531337228) (lf 8855446061760190873654) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16980484301) (lf 140754333892628) (lf 16980484301) (lf 16980484301))) (node (node (lf 81605370723237347941498886) (lf 138547525812229) (lf 140748226265120) (lf 81605370723237347941498886)) (node (lf 1466531) (lf 927841589400289334) (lf 1466531) (lf 1466531)) (node (lf 65426780905495) (lf 9298239979323086733370) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852564565) (lf 1044959919260631078) (lf 7852564565) (lf 7852564565))) (node (node (lf 1677910037) (lf 837769595174993974) (lf 990893084902883376) (lf 1677910037)) (node (lf 94905178124557991190806554) (lf 1080989265498603620) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101255839) (lf 8855446074954330406990) (lf 15101255839) (lf 15101255839)) (node (lf 17114783935) (lf 15235514448) (lf 17114783935) (lf 17114783935))) (node (node (lf 87421577519247) (lf 1080976068271767559) (lf 1153030369009254462) (lf 87421577519247)) (node (lf 1026932878448541828) (lf 1135026961187029038) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8781695141208057757862) (lf 9298194960918998990938) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162407) (lf 1153009475066789902) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598057) (lf 3506533) (lf 7010501423015074758682) (lf 598057)) (node (lf 3959775267) (lf 1135030260460388448) (lf 3959775267) (lf 3959775267)) (node (lf 12322920480632667160590) (lf 8265060181606887161914) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16175194319) (lf 1022405086678351898) (lf 16175194319) (lf 16175194319))) (node (node (lf 2214731789) (lf 10603888647) (lf 990910676015448096) (lf 2214731789)) (node (lf 1499191) (lf 1026922980225876026) (lf 1499191) (lf 1499191)) (node (lf 16577650887) (lf 1035940071327039564) (lf 16577650887) (lf 16577650887)) (node (lf 16577781943) (lf 1022421581366280248) (lf 16577781943) (lf 16577781943))) (node (node (lf 14563877013) (lf 1135007170581987382) (lf 1153029268558086192) (lf 14563877013)) (node (lf 69823216705591) (lf 1026920777309929518) (lf 69823216705591) (lf 69823216705591)) (node (lf 1144037465285902494) (lf 1144031961552699476) (lf 1144037465285902494) (lf 1144037465285902494)) (node (lf 3416479) (lf 1152999579327774732) (lf 3416479) (lf 3416479))) (node (node (lf 10805829777) (lf 1026933971449659397) (lf 120959567265862) (lf 10805829777)) (node (lf 127008023044291) (lf 7600896327959819272246) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175145189) (lf 9298240002412830916708) (lf 16175145189) (lf 16175145189)) (node (lf 3309881) (lf 990900779202691086) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 286731) (lf 3375437) (lf 7010510426915794632724) (lf 286731)) (node (lf 1384613) (lf 126450682986501) (lf 1384613) (lf 1384613)) (node (lf 15638012103) (lf 927841584434233398) (lf 15638012103) (lf 15638012103)) (node (lf 1941731) (lf 1022435872064864268) (lf 1941731) (lf 1941731))) (node (node (lf 1812045835) (lf 3391859) (lf 738678305187987488) (lf 1812045835)) (node (lf 129754184581260) (lf 1135033558995271782) (lf 129754184581260) (lf 129754184581260)) (node (lf 101553310987325458780586000) (lf 1080966172667183162) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1085498367919587504) (lf 1130507970812559392) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14161191059) (lf 102263641554990) (lf 8560081975002093977638) (lf 14161191059)) (node (lf 135802505322647) (lf 1035941174596911182) (lf 135802505322647) (lf 135802505322647)) (node (lf 1794139) (lf 9371954907919625748556) (lf 1794139) (lf 1794139)) (node (lf 1007707) (lf 1130512370872401982) (lf 1007707) (lf 1007707))) (node (node (lf 102815008776331) (lf 1035930177802911802) (lf 1044936275599687736) (lf 102815008776331)) (node (lf 4094107681) (lf 1026932871938015278) (lf 4094107681) (lf 4094107681)) (node (lf 843875) (lf 8265123247394833252438) (lf 843875) (lf 843875)) (node (lf 3260687) (lf 990888684440387596) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597579) (lf 3473749) (lf 990879889018322966) (lf 1597579)) (node (lf 8486322021408760414342) (lf 1008923973335646294) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698537163) (lf 8412679167994082541622) (lf 14698537163) (lf 14698537163)) (node (lf 8389533805) (lf 1022408384810631188) (lf 8389533805) (lf 8389533805))) (node (node (lf 1207006482449645572) (lf 3383707) (lf 828750296393383968) (lf 1207006482449645572)) (node (lf 7583703081) (lf 113260301500462) (lf 7583703081) (lf 7583703081)) (node (lf 48933972369477) (lf 8412724206189379584058) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023651) (lf 124809335046180) (lf 2023651) (lf 2023651))) (node (node (lf 10256632912558071889926) (lf 125353251864622) (lf 990900780813303846) (lf 10256632912558071889926)) (node (lf 12416639129) (lf 1135024764445753430) (lf 12416639129) (lf 12416639129)) (node (lf 16980353243) (lf 1144027563506171982) (lf 16980353243) (lf 16980353243)) (node (lf 140754468946140) (lf 1044959921273897028) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 120957017735308) (lf 963882476215304199) (lf 14764605500) (lf 120957017735308)) (node (lf 55531042021443) (lf 126450682986542) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892455) (lf 9372026971011221946454) (lf 1892455) (lf 1892455)) (node (lf 3244315) (lf 140752253452300) (lf 3244315) (lf 3244315)))) (node (node (node (lf 319495) (lf 3490139) (lf 140747555176470) (lf 319495)) (node (lf 12416524455) (lf 1135026961925505114) (lf 12416524455) (lf 12416524455)) (node (lf 1062970472097464516) (lf 8855464076158700388406) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584211047) (lf 1022418280549646358) (lf 7584211047) (lf 7584211047))) (node (node (lf 113810124972175) (lf 100066161770503) (lf 8560145022098342395936) (lf 113810124972175)) (node (lf 12282388627) (lf 1008906382693105718) (lf 12282388627) (lf 12282388627)) (node (lf 103367511405016791359471638) (lf 7896134317226884448332) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523800631) (lf 124806381404208) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214797333) (lf 927841587856785462) (lf 96762392444976) (lf 2214797333)) (node (lf 1126004372998013082) (lf 1135033560538775654) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14698602703) (lf 9298185947122674466894) (lf 14698602703) (lf 14698602703)) (node (lf 141304359002353) (lf 17181925456) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 10671579279) (lf 1135019265344110668) (lf 140750239694910) (lf 10671579279)) (node (lf 56630687899719) (lf 1080987063388209198) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243941) (lf 8855464099248444571744) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244331) (lf 1153012773601722382) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1253511) (lf 3457383) (lf 1153018271965249562) (lf 1253511)) (node (lf 1532075) (lf 1035953265466703877) (lf 1532075) (lf 1532075)) (node (lf 16040714383) (lf 9298077849736501100602) (lf 16040714383) (lf 16040714383)) (node (lf 1974385) (lf 124804905009178) (lf 1974385) (lf 1974385))) (node (node (lf 5436088337) (lf 119857371734106) (lf 1153049058693939232) (lf 5436088337)) (node (lf 31339772698647) (lf 1144016570537721914) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 8043744298613848326220) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249001657) (lf 124809335210040) (lf 17249001657) (lf 17249001657))) (node (node (lf 1269787) (lf 918836583665713157) (lf 120958090870832) (lf 1269787)) (node (lf 140200551866551) (lf 918836583665713198) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843297) (lf 1135026961187029076) (lf 1843297) (lf 1843297)) (node (lf 3383707) (lf 675616913946230796) (lf 3383707) (lf 3383707))) (node (node (lf 1008894837821472912) (lf 1080977169192976462) (lf 140752253927494) (lf 1008894837821472912)) (node (lf 8486466154191170060422) (lf 8264979114614571089974) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241449) (lf 9372026979807314968678) (lf 15638241449) (lf 15638241449)) (node (lf 3473723) (lf 990910674807488526) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548899) (lf 3359055) (lf 1153018271562596372) (lf 548899)) (node (lf 30239724216359) (lf 131948912214023) (lf 30239724216359) (lf 30239724216359)) (node (lf 1044953874296258756) (lf 8412643139197063512118) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1958115) (lf 140754333827084) (lf 1958115) (lf 1958115))) (node (node (lf 5033385995) (lf 3252619) (lf 7010510433512864399392) (lf 5033385995)) (node (lf 26941189316623) (lf 1135039056419192944) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728595) (lf 8265105217603160948794) (lf 1728595) (lf 1728595)) (node (lf 974965) (lf 124805307826208) (lf 974965) (lf 974965))) (node (node (lf 12013756563) (lf 113254932529157) (lf 990893084231794726) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 117658348077140) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765696388194831515674) (lf 8855473095452583051340) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2056411) (lf 1022435875420307518) (lf 2056411) (lf 2056411))) (node (node (lf 10805797005) (lf 1135009369000722439) (lf 882809985133166652) (lf 10805797005)) (node (lf 1441185969645944864) (lf 113255335444526) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1859747) (lf 9298140915524447191126) (lf 1859747) (lf 1859747)) (node (lf 3227925) (lf 855760899175579660) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 747680005542428694) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 1080981565829988359) (lf 2751782949) (lf 2751782949)) (node (lf 8043708269824413548682) (lf 8265123229802647207990) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8389501005) (lf 1130507970007253012) (lf 8389501005) (lf 8389501005))) (node (node (lf 13758472331) (lf 3506559) (lf 990893083829141536) (lf 13758472331)) (node (lf 16174686353) (lf 123155906297902) (lf 16174686353) (lf 16174686353)) (node (lf 12544308436063486623812) (lf 9371954898024021098554) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056403) (lf 1022418281623388198) (lf 2056403) (lf 2056403))) (node (node (lf 100615985504407) (lf 131950455947310) (lf 8560262118987189125158) (lf 100615985504407)) (node (lf 34638710399003) (lf 1035947771666677850) (lf 34638710399003) (lf 34638710399003)) (node (lf 16980353229) (lf 8855401038958056620110) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902529086) (lf 1022435875957178438) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 105014166282395) (lf 1008918475777507404) (lf 140751984590908) (lf 105014166282395)) (node (lf 97926681079912863791333380) (lf 981902372551442478) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563297027211302) (lf 8855446081551400173658) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244321) (lf 7305586271203111387150) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1368199) (lf 3408225) (lf 990900779739562006) (lf 1368199)) (node (lf 15637749925) (lf 1144034161180262490) (lf 15637749925) (lf 15637749925)) (node (lf 8707854107422429315212) (lf 9371981917422762115126) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735143) (lf 1022424877619511318) (lf 8523735143) (lf 8523735143))) (node (node (lf 927820697673220230) (lf 102265185689658) (lf 1153029267484344352) (lf 927820697673220230)) (node (lf 12416606357) (lf 1135007172259708982) (lf 12416606357) (lf 12416606357)) (node (lf 14564384967) (lf 8486430127586663841868) (lf 14564384967) (lf 14564384967)) (node (lf 2089207) (lf 1022435874480783408) (lf 2089207) (lf 2089207))) (node (node (lf 5972959257) (lf 981884783385329718) (lf 140749300006960) (lf 5972959257)) (node (lf 1564735) (lf 1144052854421438588) (lf 1564735) (lf 1564735)) (node (lf 14698537119) (lf 9298239990318203011150) (lf 14698537119) (lf 14698537119)) (node (lf 17249050865) (lf 140752723837016) (lf 17249050865) (lf 17249050865))) (node (node (lf 12819095703) (lf 1144026464598868044) (lf 140752253861950) (lf 12819095703)) (node (lf 98531217821732469624815622) (lf 1135032458745249838) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282160193960348811304) (lf 9298194964217533874272) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3457327) (lf 1153022669206519822) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1253509) (lf 3359083) (lf 140747823611930) (lf 1253509)) (node (lf 11879669925) (lf 1080989263955099748) (lf 11879669925) (lf 11879669925)) (node (lf 62127843434573) (lf 8043708259921224646714) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510992432) (lf 124804905173018) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11879456911) (lf 125354929872996) (lf 7010591500505180471332) (lf 11879456911)) (node (lf 105015777091763) (lf 981896879556739148) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332287348761) (lf 8855401037858544992332) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248887001) (lf 124807320944700) (lf 17248887001) (lf 17248887001))) (node (node (lf 1270064574753816586) (lf 102260219002885) (lf 1153049059767681072) (lf 1270064574753816586)) (node (lf 139650796044470) (lf 981886979388424238) (lf 139650796044470) (lf 139650796044470)) (node (lf 193520556703776) (lf 1080987063388209236) (lf 193520556703776) (lf 193520556703776)) (node (lf 3260681) (lf 720652910220017676) (lf 3260681) (lf 3260681))) (node (node (lf 11208532131) (lf 1135020364855738446) (lf 17181671504) (lf 11208532131)) (node (lf 4899528773) (lf 9297996782744185028662) (lf 4899528773) (lf 4899528773)) (node (lf 909421) (lf 1022395190134030348) (lf 909421) (lf 909421)) (node (lf 3375425) (lf 5903633724897170210836) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 720657308266528788) (lf 155653)) (node (lf 1351717) (lf 119855827861588) (lf 1351717) (lf 1351717)) (node (lf 5973286981) (lf 8043699250522946633782) (lf 5973286981) (lf 5973286981)) (node (lf 909387) (lf 1022413881831981068) (lf 909387) (lf 909387))) (node (node (lf 1646737) (lf 3375473) (lf 1153030366593335322) (lf 1646737)) (node (lf 15906250893) (lf 1144039658738401380) (lf 15906250893) (lf 15906250893)) (node (lf 62127843434513) (lf 9298086856935755857978) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192074417) (lf 1022407286104293408) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1204243) (lf 138549069316103) (lf 855774094523088932) (lf 1204243)) (node (lf 135802505339063) (lf 1135019266887614540) (lf 135802505339063) (lf 135802505339063)) (node (lf 12691792317210304249880) (lf 8486484170782192386124) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 140753999036600) (lf 15234367548) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 14698143899) (lf 981886979388424197) (lf 140749836877880) (lf 14698143899)) (node (lf 4228358201) (lf 1135009369000722478) (lf 4228358201) (lf 4228358201)) (node (lf 17248821465) (lf 1144039658134208596) (lf 17248821465) (lf 17248821465)) (node (lf 3244301) (lf 7231862344203410636812) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597573) (lf 3178833) (lf 990896381558767636) (lf 1597573)) (node (lf 56628540203047) (lf 139646433132549) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107521091) (lf 981884780365381686) (lf 6107521091) (lf 6107521091)) (node (lf 1859755) (lf 1022424877082640398) (lf 1859755) (lf 1859755))) (node (node (lf 13624270987) (lf 3391869) (lf 792721499374354464) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 1144052852273938437) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107586579) (lf 9371909862027747311674) (lf 6107586579) (lf 6107586579)) (node (lf 974931) (lf 140754333990944) (lf 974931) (lf 974931))) (node (node (lf 10182981044251920580612) (lf 117653515911173) (lf 140748628918310) (lf 10182981044251920580612)) (node (lf 3825655849) (lf 131951999451220) (lf 3825655849) (lf 3825655849)) (node (lf 121510733439131) (lf 9372081008709192351820) (lf 121510733439131) (lf 121510733439131)) (node (lf 1711436586065756220) (lf 1130531062570352702) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10805747853) (lf 927853678659469317) (lf 1044939574134423612) (lf 10805747853)) (node (lf 13624713411) (lf 1035941170838618158) (lf 13624713411) (lf 13624713411)) (node (lf 107598678058756990325784612) (lf 9371954913417183887446) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3211543) (lf 990896381021896716) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1155205) (lf 3277145) (lf 792716001816215574) (lf 1155205)) (node (lf 3825541157) (lf 1144031962157006934) (lf 3825541157) (lf 3825541157)) (node (lf 100344827885064449117683724) (lf 9371927874227233570870) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16980484325) (lf 124809334915092) (lf 16980484325) (lf 16980484325))) (node (node (lf 1171471) (lf 119855827861509) (lf 972865486348320800) (lf 1171471)) (node (lf 3691405331) (lf 139648580960302) (lf 3691405331) (lf 3691405331)) (node (lf 12544308436063486509076) (lf 8855473085556978401338) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1126035161941164210) (lf 1022425978204897318) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 7896026202252887867526) (lf 139646903238702) (lf 7010591507102250238000) (lf 7896026202252887867526)) (node (lf 94905178124558541550665770) (lf 1080987066475348064) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101288607) (lf 9298140911126400680014) (lf 15101288607) (lf 15101288607)) (node (lf 17249067247) (lf 118753900298320) (lf 17249067247) (lf 17249067247))) (node (node (lf 105014166282383) (lf 1035940073407561804) (lf 1153029269497610302) (lf 105014166282383)) (node (lf 918844288368394372) (lf 1008926169741606958) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 135805189808295) (lf 9298185953719744233562) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227941) (lf 720654009731645454) (lf 3227941) (lf 3227941)))) (node (node (node (lf 335889) (lf 3391845) (lf 8560262110191096102934) (lf 335889)) (node (lf 3154468899) (lf 1080987064931844192) (lf 3154468899) (lf 3154468899)) (node (lf 43435743043599) (lf 918836584202731578) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449731119) (lf 1044959918186889238) (lf 7449731119) (lf 7449731119))) (node (node (lf 2214731791) (lf 113260301500423) (lf 120957017128992) (lf 2214731791)) (node (lf 101167016476820) (lf 963872585442574394) (lf 101167016476820) (lf 101167016476820)) (node (lf 14430134471) (lf 981896874993287244) (lf 14430134471) (lf 14430134471)) (node (lf 17114783959) (lf 140749300523056) (lf 17114783959) (lf 17114783959))) (node (node (lf 14563877015) (lf 1080963975053443126) (lf 1153025970023153712) (lf 14563877015)) (node (lf 8523341879) (lf 963870381587218478) (lf 8523341879) (lf 8523341879)) (node (lf 17114456223) (lf 1035945568885194836) (lf 17114456223) (lf 17114456223)) (node (lf 3195139) (lf 17181925596) (lf 3195139) (lf 3195139))) (node (node (lf 6509830161) (lf 1008919572671741957) (lf 1044942872669454404) (lf 6509830161)) (node (lf 127008023060679) (lf 1144046255204073518) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404841) (lf 8855473108646722584676) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473719) (lf 990896381156114446) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 286727) (lf 3227975) (lf 1153009475469443092) (lf 286727)) (node (lf 1351843) (lf 125351037140997) (lf 1351843) (lf 1351843)) (node (lf 7047159881) (lf 8855355989767643299894) (lf 7047159881) (lf 7047159881)) (node (lf 614443) (lf 1022424876948422668) (lf 614443) (lf 614443))) (node (node (lf 7379454317793767374980) (lf 3482023) (lf 6493992592248802672672) (lf 7379454317793767374980)) (node (lf 1062946280492531852) (lf 1135033558256893957) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 62127843418129) (lf 1008908577555513402) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419314353) (lf 124805307662368) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10134659219) (lf 100064484048942) (lf 6789194543922755797030) (lf 10134659219)) (node (lf 105015642841239) (lf 981897979068366926) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272265) (lf 8412724216084984234060) (lf 15101272265) (lf 15101272265)) (node (lf 2056315) (lf 17181728828) (lf 2056315) (lf 2056315))) (node (node (lf 14698111115) (lf 1026922976333217797) (lf 8560145035292481929272) (lf 14698111115)) (node (lf 4228325409) (lf 963882476215304238) (lf 4228325409) (lf 4228325409)) (node (lf 141302345474209) (lf 1135039055815114836) (lf 141302345474209) (lf 141302345474209)) (node (lf 3162383) (lf 792710504258076684) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597575) (lf 3342673) (lf 6789122477532624715798) (lf 1597575)) (node (lf 127005875298467) (lf 981902372551442437) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698520779) (lf 1135007169977679926) (lf 14698520779) (lf 14698520779)) (node (lf 9224444023323630321834) (lf 140754333843470) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1155085) (lf 3506557) (lf 990888685782564896) (lf 1155085)) (node (lf 1450033) (lf 100066161770542) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 8855419042361449857082) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 1022425978070679588) (lf 679987) (lf 679987))) (node (node (lf 1253525) (lf 119855693643822) (lf 990896382766727206) (lf 1253525)) (node (lf 12416639129) (lf 1008923974879150166) (lf 12416639129) (lf 12416639129)) (node (lf 9224362949183415074970) (lf 1035941170838667342) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 141304224653533) (lf 124807723745348) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 87971266199692) (lf 112155823800327) (lf 140750642249788) (lf 87971266199692)) (node (lf 14161633475) (lf 117653516222510) (lf 14161633475) (lf 14161633475)) (node (lf 1062977070778040484) (lf 8855473100950141190230) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3326231) (lf 1153030365653811212) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1105927) (lf 3391835) (lf 855766396733718550) (lf 1105927)) (node (lf 7046897705) (lf 1035947767908483077) (lf 7046897705) (lf 7046897705)) (node (lf 121509793849541) (lf 9298167919530025418806) (lf 121509793849541) (lf 121509793849541)) (node (lf 2072813) (lf 1022405086409916438) (lf 2072813) (lf 2072813))) (node (node (lf 9961593105863934074886) (lf 139647037456389) (lf 855771895499833376) (lf 9961593105863934074886)) (node (lf 1466515) (lf 100066162016310) (lf 1466515) (lf 1466515)) (node (lf 12618104419557713788998) (lf 9372026955618059157562) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023543) (lf 140752723427366) (lf 2023543) (lf 2023543))) (node (node (lf 2214797335) (lf 837769595309211702) (lf 8560118009296671146032) (lf 2214797335)) (node (lf 105015911276699) (lf 1135032461027147876) (lf 105015911276699) (lf 105015911276699)) (node (lf 17114603727) (lf 9298167932724164952142) (lf 17114603727) (lf 17114603727)) (node (lf 17114718399) (lf 127558583386192) (lf 17114718399) (lf 17114718399))) (node (node (lf 105014032031895) (lf 1080976069815566412) (lf 972881979022901310) (lf 105014032031895)) (node (lf 1026932878649892996) (lf 1144034160575987758) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076843046387410583718) (lf 9298239996915272777818) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227943) (lf 1153011674090078222) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79791760605869320014184452) (lf 3359079) (lf 747682204565684250) (lf 79791760605869320014184452)) (node (lf 3959775243) (lf 1144037459110920197) (lf 3959775243) (lf 3959775243)) (node (lf 13893198023) (lf 8412634134196832010298) (lf 13893198023) (lf 13893198023)) (node (lf 17114718439) (lf 1022407285701640218) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288473613) (lf 10604306516) (lf 8560262115688654241824) (lf 3288473613)) (node (lf 34638441930803) (lf 1035930179480633402) (lf 34638441930803) (lf 34638441930803)) (node (lf 14430036119) (lf 1080976068271833164) (lf 14430036119) (lf 14430036119)) (node (lf 16577650871) (lf 1022424879901212728) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416458905) (lf 1135007170716205110) (lf 990900781484392496) (lf 12416458905)) (node (lf 69823216705583) (lf 1080963973643681838) (lf 69823216705583) (lf 69823216705583)) (node (lf 1144037465285836958) (lf 1008926169741606996) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 3449251) (lf 5903624713299868942348) (lf 3449251) (lf 3449251))) (node (node (lf 15100813471) (lf 1026933973798649934) (lf 1044943972181082182) (lf 15100813471)) (node (lf 127008023109831) (lf 837769591886659638) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789388489) (lf 9372026978707803340900) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359035) (lf 1153030365788028942) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548875) (lf 3440973) (lf 1153012774004375572) (lf 548875)) (node (lf 15369314469) (lf 126452897726548) (lf 15369314469) (lf 15369314469)) (node (lf 14564270277) (lf 7896134305132256542774) (lf 14564270277) (lf 14564270277)) (node (lf 2056429) (lf 124809334849548) (lf 2056429) (lf 2056429))) (node (node (lf 1812062219) (lf 3424627) (lf 1153011675298037792) (lf 1812062219)) (node (lf 34637904994347) (lf 1144040758115811430) (lf 34637904994347) (lf 34637904994347)) (node (lf 101553901283135817486237712) (lf 1135009369000935482) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1153054011731837104) (lf 1022424878290599968) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10403111059) (lf 112155286683653) (lf 1153018272770555942) (lf 10403111059)) (node (lf 135801968320663) (lf 1080977170870698062) (lf 135801968320663) (lf 135801968320663)) (node (lf 1558312547387064394) (lf 8855464088253328293964) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 1007675) (lf 104460249071678) (lf 1007675) (lf 1007675))) (node (node (lf 120409073901723) (lf 1080966174210916410) (lf 140749837041720) (lf 120409073901723)) (node (lf 4094042145) (lf 1080976068271767598) (lf 4094042145) (lf 4094042145)) (node (lf 1876195) (lf 8412697199984778100822) (lf 1876195) (lf 1876195)) (node (lf 3326223) (lf 1153018271025725452) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335443) (lf 3490133) (lf 8560009908611962896406) (lf 1335443)) (node (lf 1035927981128999046) (lf 1026938371845161046) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 13893197963) (lf 8486466144289054965814) (lf 13893197963) (lf 13893197963)) (node (lf 7584194637) (lf 1022413882368851988) (lf 7584194637) (lf 7584194637))) (node (node (lf 1207006482650996740) (lf 3408255) (lf 7010591498306157215776) (lf 1207006482650996740)) (node (lf 7583703057) (lf 10603888686) (lf 7583703057) (lf 7583703057)) (node (lf 46734814781461) (lf 8486511182484352008250) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023635) (lf 1044959919126413348) (lf 2023635) (lf 2023635))) (node (node (lf 10256777027746147745798) (lf 125353386082350) (lf 1153030367398641702) (lf 10256777027746147745798)) (node (lf 1515689) (lf 1144031963700510806) (lf 1515689) (lf 1515689)) (node (lf 139103322218701) (lf 8043744299713359953998) (lf 139103322218701) (lf 139103322218701)) (node (lf 139105000063196) (lf 140752723673156) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 120956615032972) (lf 963882479503720524) (lf 127550328799292) (lf 120956615032972)) (node (lf 46734412161093) (lf 131948912214062) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273252903) (lf 9372081014206750490710) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277083) (lf 666610814203101198) (lf 3277083) (lf 3277083)))) (node (node (node (lf 581639) (lf 3539291) (lf 855766397941694486) (lf 581639)) (node (lf 15637749927) (lf 1144034160575987717) (lf 15637749927) (lf 15637749927)) (node (lf 990904631520952460) (lf 9298185933928534933558) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523751535) (lf 124804636573718) (lf 8523751535) (lf 8523751535))) (node (node (lf 113810124955787) (lf 100066162434102) (lf 1153025968949411872) (lf 113810124955787)) (node (lf 12550824099) (lf 1026920781202620470) (lf 12550824099) (lf 12550824099)) (node (lf 14564384979) (lf 8043708269816829296716) (lf 14564384979) (lf 14564384979)) (node (lf 7986798679) (lf 138000520937520) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825410069) (lf 963870384875814966) (lf 972874282441343024) (lf 3825410069)) (node (lf 1126002723126591642) (lf 1144040759793533030) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 17114554583) (lf 9371972923417646891086) (lf 17114554583) (lf 17114554583)) (node (lf 17249067249) (lf 120960775381080) (lf 17249067249) (lf 17249067249))) (node (node (lf 12819095707) (lf 1144026463994478597) (lf 990910678028714046) (lf 12819095707)) (node (lf 56630687948871) (lf 1135030259721961518) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273498697) (lf 9298185957018279116896) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359023) (lf 990888684574605326) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1384583) (lf 3506535) (lf 855768595756974106) (lf 1384583)) (node (lf 1400971) (lf 1035953267547095140) (lf 1400971) (lf 1400971)) (node (lf 1071970524325265550) (lf 9371864826031473524794) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 62129856913489) (lf 1022421579353014298) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5436219409) (lf 123155906297861) (lf 7010510435711887654948) (lf 5436219409)) (node (lf 34638307581975) (lf 927853684028194892) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 8265105227498765598796) (lf 1777753) (lf 1777753)) (node (lf 16577798361) (lf 1044959920468590648) (lf 16577798361) (lf 16577798361))) (node (node (lf 50031738707987) (lf 918836587491065914) (lf 140749300170800) (lf 50031738707987)) (node (lf 140200551866527) (lf 927843783054671918) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332287299617) (lf 1144034160575987796) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178761) (lf 693631312455745548) (lf 3178761) (lf 3178761))) (node (node (lf 1335331) (lf 1080977169327194190) (lf 1153049061244076102) (lf 1335331)) (node (lf 8486466157489772093574) (lf 8412553067204515938358) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16175145161) (lf 9372081023002843512934) (lf 16175145161) (lf 16175145161)) (node (lf 3506491) (lf 1153040261392826382) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408207) (lf 855765297222090772) (lf 77978150488493595035746308)) (node (lf 56628003282983) (lf 131950455947348) (lf 56628003282983) (lf 56628003282983)) (node (lf 1663051) (lf 8855364996966898057270) (lf 1663051) (lf 1663051)) (node (lf 2056431) (lf 1022398488803180558) (lf 2056431) (lf 2056431))) (node (node (lf 9597722763) (lf 3449251) (lf 747685504442744864) (lf 9597722763)) (node (lf 34637904994319) (lf 1135039055815114759) (lf 34637904994319) (lf 34637904994319)) (node (lf 5839167571) (lf 8412679170193105797178) (lf 5839167571) (lf 5839167571)) (node (lf 958563) (lf 1022435873407041568) (lf 958563) (lf 958563))) (node (node (lf 14161240211) (lf 113254932529159) (lf 8560118003799113007142) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 119857371365460) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853203) (lf 9298194953222417596492) (lf 14832853203) (lf 14832853203)) (node (lf 2056379) (lf 1130522266477199422) (lf 2056379) (lf 2056379))) (node (node (lf 14832378011) (lf 1135009369739460666) (lf 891817184522125372) (lf 14832378011)) (node (lf 1441185969377509408) (lf 963883575726948398) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1876069) (lf 9371927891819419615318) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 76971183144972) (lf 3277077) (lf 3277077)))) (node (node (node (lf 106501) (lf 3473751) (lf 7305658333195195957270) (lf 106501)) (node (lf 3288670247) (lf 1080981567373705302) (lf 3288670247) (lf 3288670247)) (node (lf 1679437) (lf 8412697182392592056374) (lf 1679437) (lf 1679437)) (node (lf 16175177957) (lf 1022424877485293588) (lf 16175177957) (lf 16175177957))) (node (node (lf 13758472331) (lf 3539327) (lf 1153022670414479392) (lf 13758472331)) (node (lf 131953274978448) (lf 125354929586222) (lf 131953274978448) (lf 131953274978448)) (node (lf 12544182333624451366932) (lf 8486529196882861523002) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056371) (lf 124805710315558) (lf 2056371) (lf 2056371))) (node (node (lf 118208171532435) (lf 138546786975749) (lf 1153040263003439142) (lf 118208171532435)) (node (lf 33539064487979) (lf 1080983767940464730) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135030266232520908) (lf 9298122896727891165262) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1720444884832141374) (lf 124809335324742) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 10805829787) (lf 1026932871938015237) (lf 17181671484) (lf 10805829787)) (node (lf 112713432342723) (lf 1008923970718318638) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407277777063) (lf 9298167939321234718810) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277089) (lf 990874390923231246) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1630343) (lf 3473761) (lf 1153030366324899862) (lf 1630343)) (node (lf 12416589993) (lf 1026943867054456839) (lf 12416589993) (lf 12416589993)) (node (lf 1062970472097415308) (lf 9298239977124063477814) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7449927759) (lf 1022425977131155478) (lf 7449927759) (lf 7449927759))) (node (node (lf 927828394321764486) (lf 112160789856261) (lf 891800692518862880) (lf 927828394321764486)) (node (lf 12013838485) (lf 1144014371514466358) (lf 12013838485) (lf 12013838485)) (node (lf 16577667287) (lf 8855365009061525962828) (lf 16577667287) (lf 16577667287)) (node (lf 2023655) (lf 124809335144496) (lf 2023655) (lf 2023655))) (node (node (lf 5973155865) (lf 1008906381149601846) (lf 855780691592855600) (lf 5973155865)) (node (lf 4228341815) (lf 837769590141796398) (lf 4228341815) (lf 4228341815)) (node (lf 17114554527) (lf 9372026966613175435342) (lf 17114554527) (lf 17114554527)) (node (lf 17249050849) (lf 140754334449752) (lf 17249050849) (lf 17249050849))) (node (node (lf 12819095695) (lf 113258758045774) (lf 1153049060707205182) (lf 12819095695)) (node (lf 113812943986883) (lf 1144039658134208558) (lf 113812943986883) (lf 113812943986883)) (node (lf 13282160193960214593576) (lf 9371981940512506298464) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3522863) (lf 855761998687207438) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1384581) (lf 3391851) (lf 7231979445490303877146) (lf 1384581)) (node (lf 11879669901) (lf 1135032458745249797) (lf 11879669901) (lf 11879669901)) (node (lf 53331750412361) (lf 8265069188806141919290) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312605488510795824) (lf 1022435873004388378) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805715085) (lf 126454441500774) (lf 855774093315112996) (lf 10805715085)) (node (lf 101717107957927) (lf 1008918477321011276) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332425) (lf 9298122895628379537484) (lf 53332287332425) (lf 53332287332425)) (node (lf 17248886969) (lf 138001460478012) (lf 17248886969) (lf 17248886969))) (node (node (lf 10404369013426299748362) (lf 102263507550266) (lf 855785088431390776) (lf 10404369013426299748362)) (node (lf 1144019321196298398) (lf 1008908577555300398) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1585320401054597152) (lf 1135030259721961556) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293449) (lf 7010483400919983849484) (lf 3293449) (lf 3293449))) (node (node (lf 12013838499) (lf 1144027564110495822) (lf 140753058463824) (lf 12013838499)) (node (lf 5436416071) (lf 9371783759039157452854) (lf 5436416071) (lf 5436416071)) (node (lf 893027) (lf 1022398488668962828) (lf 893027) (lf 893027)) (node (lf 3408193) (lf 6789077440436839301140) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 548869) (lf 3260741) (lf 7010483405318030360596) (lf 548869)) (node (lf 1315073083908046852) (lf 123151745449989) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 7047028805) (lf 8265060179407863906358) (lf 7047028805) (lf 7047028805)) (node (lf 909355) (lf 1022418279878557708) (lf 909355) (lf 909355))) (node (node (lf 1384601) (lf 3408241) (lf 140747823775770) (lf 1384601)) (node (lf 15906152589) (lf 1080990361923141637) (lf 15906152589) (lf 15906152589)) (node (lf 53331750395977) (lf 9371873833230728282170) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419363505) (lf 1022408385615937568) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1543675923) (lf 138549069406332) (lf 8560145024297365651492) (lf 1543675923)) (node (lf 101717107859607) (lf 1144026466142371916) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272279) (lf 8855419052257054507084) (lf 15101272279) (lf 15101272279)) (node (lf 140753998905528) (lf 124809065988156) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 12550627475) (lf 981886982274367546) (lf 855785089639366712) (lf 12550627475)) (node (lf 4228358193) (lf 1144016568389681198) (lf 4228358193) (lf 4228358193)) (node (lf 15101272225) (lf 1080990361923141716) (lf 15101272225) (lf 15101272225)) (node (lf 3260685) (lf 1153011673955860492) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1138823) (lf 3211601) (lf 1153025968144105492) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 139646903238740) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107521035) (lf 1008906378532257846) (lf 6107521035) (lf 6107521035)) (node (lf 2056395) (lf 124804099866638) (lf 2056395) (lf 2056395))) (node (node (lf 11476885643) (lf 3416479) (lf 7010555469509138186272) (lf 11476885643)) (node (lf 91277957943850287122169870) (lf 1144052852743716988) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14698602707) (lf 8265123232001670463546) (lf 14698602707) (lf 14698602707)) (node (lf 974899) (lf 1022408385884373028) (lf 974899) (lf 974899))) (node (node (lf 1243039678253408260) (lf 117653515911175) (lf 7231979452087373643814) (lf 1243039678253408260)) (node (lf 3825655833) (lf 138549069316180) (lf 3825655833) (lf 3825655833)) (node (lf 14698569931) (lf 963883575726997582) (lf 14698569931) (lf 14698569931)) (node (lf 1711436586065690684) (lf 140752723623998) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14832378005) (lf 927853678659469319) (lf 140750239547452) (lf 14832378005)) (node (lf 14161584323) (lf 1080977167783411758) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076771388835266596) (lf 8855464093750886432854) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227927) (lf 8560145011103226118156) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1220741) (lf 3293529) (lf 1153018271696814102) (lf 1220741)) (node (lf 7046766629) (lf 1008926172358901850) (lf 7046766629) (lf 7046766629)) (node (lf 12249124497688531386380) (lf 8412724203990356328502) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906676941) (lf 1044959918052671508) (lf 15906676941) (lf 15906676941))) (node (node (lf 9961448974183116652550) (lf 126452897726469) (lf 120957016965152) (lf 9961448974183116652550)) (node (lf 1499315) (lf 837769596852715574) (lf 1499315) (lf 1499315)) (node (lf 1761367) (lf 9298194943326812946490) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 124805710479398) (lf 8389566565) (lf 8389566565))) (node (node (lf 7896026205551489900678) (lf 139647037456430) (lf 828759093828583472) (lf 7896026205551489900678)) (node (lf 94905178124558541550665754) (lf 1135030262003892320) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101255887) (lf 8412724217184495861838) (lf 15101255887) (lf 15101255887)) (node (lf 141304358887615) (lf 124809065988176) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10805829775) (lf 1035940073541779532) (lf 891817185193279550) (lf 10805829775)) (node (lf 8412634141899923931268) (lf 1026940568519524398) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394310) (lf 9371972930014716657754) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260709) (lf 720654011073822734) (lf 3260709) (lf 3260709)))) (node (node (node (lf 335897) (lf 3424613) (lf 140752253534230) (lf 335897)) (node (lf 3959808043) (lf 1135030260326170720) (lf 3959808043) (lf 3959808043)) (node (lf 12322920481182758551622) (lf 7896125300132025040954) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16175194343) (lf 140752723296278) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288473615) (lf 113260301967438) (lf 1044923081460154400) (lf 3288473615)) (node (lf 11946721428) (lf 981886983952089146) (lf 11946721428) (lf 11946721428)) (node (lf 14430134423) (lf 1008918473160163404) (lf 14430134423) (lf 14430134423)) (node (lf 17114783927) (lf 140754334122032) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805780629) (lf 1080963975187660854) (lf 882802289357127728) (lf 10805780629)) (node (lf 8523341871) (lf 981884780365135918) (lf 8523341871) (lf 8523341871)) (node (lf 1144037465285902542) (lf 1080981565829988436) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 3227907) (lf 140753059471464) (lf 3227907) (lf 3227907))) (node (node (lf 1297089471455625232) (lf 1008919572671741959) (lf 140752253911108) (lf 1297089471455625232)) (node (lf 118211393151171) (lf 1144052852273938478) (lf 118211393151171) (lf 118211393151171)) (node (lf 15638257865) (lf 9298194966416557129828) (lf 15638257865) (lf 15638257865)) (node (lf 3522871) (lf 1153025967741452302) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548871) (lf 3260743) (lf 7231862348601457147924) (lf 548871)) (node (lf 15369281699) (lf 125353251864660) (lf 15369281699) (lf 15369281699)) (node (lf 13490512069) (lf 9298077847537477845046) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133264657432618) (lf 1022425976460066828) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1138699) (lf 3506545) (lf 738678303845810208) (lf 1138699)) (node (lf 129754184630412) (lf 1135033558861054054) (lf 129754184630412) (lf 129754184630412)) (node (lf 62128917192777) (lf 1026922976333430842) (lf 62128917192777) (lf 62128917192777)) (node (lf 1153054011731837160) (lf 137999447195680) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10403094675) (lf 100064618266670) (lf 7010555472807673069606) (lf 10403094675)) (node (lf 100617327796375) (lf 1008919576832639054) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272217) (lf 8855446073854818779212) (lf 15101272217) (lf 15101272217)) (node (lf 1024123) (lf 17181925436) (lf 1024123) (lf 1024123))) (node (node (lf 14698373275) (lf 1026922978548154426) (lf 1153025970560024632) (lf 14698373275)) (node (lf 4228259873) (lf 981896874993221678) (lf 4228259873) (lf 4228259873)) (node (lf 1153045214430691488) (lf 1144046255204073556) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3211535) (lf 7010555458514021908492) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204363) (lf 3375445) (lf 720658407778156566) (lf 1204363)) (node (lf 819747502366670982) (lf 981902372551442439) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13758980235) (lf 1144014369366638646) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 1022401787740766228) (lf 1941613) (lf 1941613))) (node (node (lf 1206973497100812292) (lf 3539325) (lf 8560081971703559094304) (lf 1206973497100812292)) (node (lf 3288719401) (lf 102265185058862) (lf 3288719401) (lf 3288719401)) (node (lf 14698569875) (lf 9298140900131284402234) (lf 14698569875) (lf 14698569875)) (node (lf 111830139851395718072385586) (lf 124805576261668) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1237015) (lf 119855827861550) (lf 8560145025396877279270) (lf 1237015)) (node (lf 1515703) (lf 1035945572643422294) (lf 1515703) (lf 1515703)) (node (lf 15101305051) (lf 1080977167783460942) (lf 15101305051) (lf 15101305051)) (node (lf 1153060609606910172) (lf 1022435875822960708) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 990879889287708812) (lf 112159246417996) (lf 120959567183932) (lf 990879889287708812)) (node (lf 8338874188302428700867) (lf 119852807913518) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1044961022799544484) (lf 9298194958719975735382) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3162395) (lf 140746884251660) (lf 3162395) (lf 3162395)))) (node (node (node (lf 122887) (lf 3440987) (lf 82468741283862) (lf 122887)) (node (lf 11342766245) (lf 1035947770123173978) (lf 11342766245) (lf 11342766245)) (node (lf 121509793849485) (lf 9371954895824997842998) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941709) (lf 1022407285433204758) (lf 1941709) (lf 1941709))) (node (node (lf 9961593105863866925062) (lf 10604306478) (lf 7969849211738563002400) (lf 9961593105863866925062)) (node (lf 12550856883) (lf 963870386419318838) (lf 12550856883) (lf 12550856883)) (node (lf 12617969311018801217558) (lf 9372080998813587701818) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 8523800679) (lf 140754334040102) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825410071) (lf 918834384642424837) (lf 1153022671488221232) (lf 3825410071)) (node (lf 1126004372998078634) (lf 1144039660281905252) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101190303) (lf 9371954909019137376334) (lf 15101190303) (lf 15101190303)) (node (lf 9445881521099734106302) (lf 17180680272) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10671579287) (lf 1135019264605519877) (lf 120959030394942) (lf 10671579287)) (node (lf 1630279) (lf 1026943867054456878) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 9372026973210245202010) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260711) (lf 7010510423617259749390) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1106053) (lf 3408231) (lf 1153012774407028762) (lf 1106053)) (node (lf 10994520702000933650442) (lf 1144037459110920199) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893197967) (lf 8486421110491804434490) (lf 13893197967) (lf 13893197967)) (node (lf 16040911055) (lf 1022408385213284378) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435957261) (lf 117658348478550) (lf 1044956070567280672) (lf 5435957261)) (node (lf 34638441930791) (lf 1080966175754420282) (lf 34638441930791) (lf 34638441930791)) (node (lf 16577650839) (lf 1135019264605585484) (lf 16577650839) (lf 16577650839)) (node (lf 17249001705) (lf 101161714188344) (lf 17249001705) (lf 17249001705))) (node (node (lf 14563942553) (lf 1144014369836744758) (lf 1153030368069730352) (lf 14563942553)) (node (lf 69823216672815) (lf 1135007169977434158) (lf 69823216672815) (lf 69823216672815)) (node (lf 1144037465017401502) (lf 1026940568519524436) (lf 1144037465017401502) (lf 1144037465017401502)) (node (lf 3514795) (lf 6051198665889813790732) (lf 3514795) (lf 3514795))) (node (node (lf 15100813465) (lf 1035941170838618117) (lf 140750776565830) (lf 15100813465)) (node (lf 7896134315035445444742) (lf 7896044233139708969014) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789388457) (lf 9372081021903331885156) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391803) (lf 120955809169422) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286739) (lf 3457357) (lf 792714902304587796) (lf 286739)) (node (lf 1876133) (lf 131948912214021) (lf 1876133) (lf 1876133)) (node (lf 15638012101) (lf 8043708257722201391158) (lf 15638012101) (lf 15638012101)) (node (lf 1941707) (lf 1044959917515800588) (lf 1941707) (lf 1941707))) (node (node (lf 2885804043) (lf 3473779) (lf 6494001599448057430048) (lf 2885804043)) (node (lf 26941189349391) (lf 1144040758250029158) (lf 26941189349391) (lf 26941189349391)) (node (lf 101553901350691461298454544) (lf 1144016568389894202) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1153054011731804336) (lf 1022425977802244128) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 12013723795) (lf 112159112134702) (lf 7010591501604692099110) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 1135020366399242318) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558312547387064346) (lf 9298185946023162839116) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 2072827) (lf 124807321092158) (lf 2072827) (lf 2072827))) (node (node (lf 8043618172539877081226) (lf 1135009369000722437) (lf 990910677626060856) (lf 8043618172539877081226)) (node (lf 3825606689) (lf 1135019264605519918) (lf 3825606689) (lf 3825606689)) (node (lf 1892579) (lf 8486484176279750525014) (lf 1892579) (lf 1892579)) (node (lf 3178773) (lf 828739301277106188) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3359063) (lf 1153009475603660822) (lf 1597587)) (node (lf 1035927981061849222) (lf 1035945568885194757) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698504387) (lf 9298122883533751631926) (lf 14698504387) (lf 14698504387)) (node (lf 8389501029) (lf 124804502355988) (lf 8389501029) (lf 8389501029))) (node (node (lf 9731940491) (lf 3441023) (lf 828750297735561248) (lf 9731940491)) (node (lf 11216124826914795094032) (lf 117658348077102) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48933972254741) (lf 8855446063959214129210) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023603) (lf 140752723410980) (lf 2023603) (lf 2023603))) (node (node (lf 84023517546404981246148614) (lf 126452763508782) (lf 120957419782182) (lf 84023517546404981246148614)) (node (lf 1515673) (lf 1008926173902405722) (lf 1515673) (lf 1515673)) (node (lf 15101305037) (lf 8265105228598277226574) (lf 15101305037) (lf 15101305037)) (node (lf 2089087) (lf 140754334285892) (lf 2089087) (lf 2089087))) (node (node (lf 120957017686156) (lf 981896874993221637) (lf 17180524604) (lf 120957017686156)) (node (lf 55531042086981) (lf 138546787287086) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798918) (lf 8412724223781565628506) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178785) (lf 1153002877996924942) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1171591) (lf 3318163) (lf 990896381692985366) (lf 1171591)) (node (lf 11879653541) (lf 1144034161046044762) (lf 11879653541) (lf 11879653541)) (node (lf 1062962225558880396) (lf 9371972910223507357750) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584211023) (lf 1022421579084578838) (lf 7584211023) (lf 7584211023))) (node (node (lf 711647915559436422) (lf 102265185058821) (lf 882793493264105504) (lf 711647915559436422)) (node (lf 12550824083) (lf 1035927980457377846) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748167) (lf 8265069198701746569292) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798647) (lf 1022424879364341808) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972893717) (lf 981884780365135877) (lf 120958090706992) (lf 5972893717)) (node (lf 9224227823600260169882) (lf 1135039058096914544) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14698602655) (lf 8855473096552094679118) (lf 14698602655) (lf 14698602655)) (node (lf 17249067233) (lf 124809335472216) (lf 17249067233) (lf 17249067233))) (node (node (lf 105014031999119) (lf 1144026464464650316) (lf 1153040264614051902) (lf 105014031999119)) (node (lf 98530627489893313900199942) (lf 1144037459110920238) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454227529) (lf 9371972933313251541088) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408175) (lf 8560081961807954444302) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1646727) (lf 3539303) (lf 84667764539418) (lf 1646727)) (node (lf 12550758563) (lf 1035953267681312868) (lf 12550758563) (lf 12550758563)) (node (lf 44535523156041) (lf 927843783457488954) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129454063665) (lf 1022424877887946778) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9731956877) (lf 123155906297863) (lf 792723698397610020) (lf 9731956877)) (node (lf 93696104730989123407855654) (lf 112160789921868) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348821) (lf 8412679180088710447180) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577798329) (lf 140752723574840) (lf 16577798329) (lf 16577798329))) (node (node (lf 50031738707979) (lf 918836587625283642) (lf 1153040263674527792) (lf 50031738707979)) (node (lf 140200551833759) (lf 102260219002926) (lf 140200551833759) (lf 140200551833759)) (node (lf 193520556769360) (lf 1026943867054456916) (lf 193520556769360) (lf 193520556769360)) (node (lf 3211529) (lf 7010456379322219577356) (lf 3211529) (lf 3211529))) (node (node (lf 2617548835) (lf 1135020364117164037) (lf 120960775290960) (lf 2617548835)) (node (lf 8486466157489704943750) (lf 8486340043499488362550) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175145129) (lf 9372081028500401651824) (lf 16175145129) (lf 16175145129)) (node (lf 3522875) (lf 140752253468686) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138821) (lf 3440975) (lf 81369229656084) (lf 1138821)) (node (lf 56628540153895) (lf 138546787287045) (lf 56628540153895) (lf 56628540153895)) (node (lf 5302231115) (lf 9298086854736732602422) (lf 5302231115) (lf 5302231115)) (node (lf 1958091) (lf 1022405085873045518) (lf 1958091) (lf 1958091))) (node (node (lf 10403029131) (lf 3187075) (lf 7969741125347505913888) (lf 10403029131)) (node (lf 25841409253391) (lf 1135039056553410672) (lf 25841409253391) (lf 25841409253391)) (node (lf 6107603027) (lf 8486466146488078221370) (lf 6107603027) (lf 6107603027)) (node (lf 958547) (lf 124809335013408) (lf 958547) (lf 958547))) (node (node (lf 7748434236364146507923) (lf 113258757996590) (lf 1153022670817132582) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 123155906297940) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853195) (lf 9371981929517390020684) (lf 14832853195) (lf 14832853195)) (node (lf 2072701) (lf 124809335259198) (lf 2072701) (lf 2072701))) (node (node (lf 10403094669) (lf 1144016568389681157) (lf 104458973855804) (lf 10403094669)) (node (lf 1597507) (lf 981897974504865838) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 8412724221582542372950) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293461) (lf 140746884087820) (lf 3293461) (lf 3293461)))) (node (node (node (lf 172037) (lf 3178841) (lf 747680006884605974) (lf 172037)) (node (lf 3825541159) (lf 1135024762163740677) (lf 3825541159) (lf 3825541159)) (node (lf 44535388872717) (lf 8486484158687564480566) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980517101) (lf 1022425976996937748) (lf 16980517101) (lf 16980517101))) (node (node (lf 1187981) (lf 100064618266629) (lf 855771894291857440) (lf 1187981)) (node (lf 1466419) (lf 126454441230382) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623764) (lf 8855464078357723643962) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1859795) (lf 1022421580158320678) (lf 1859795) (lf 1859795))) (node (node (lf 118209782210711) (lf 138547391594542) (lf 140752253665318) (lf 118209782210711)) (node (lf 33539064487963) (lf 1135026963469008986) (lf 33539064487963) (lf 33539064487963)) (node (lf 15101288663) (lf 9371909873022863589454) (lf 15101288663) (lf 15101288663)) (node (lf 1720444884832075838) (lf 1044959921408114758) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 88521357582479) (lf 1026932874152804428) (lf 140753058463804) (lf 88521357582479)) (node (lf 125907571876035) (lf 1080981565829988398) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805324288167) (lf 9371954915616207143002) (lf 135805324288167) (lf 135805324288167)) (node (lf 3326241) (lf 1153003977508569102) (lf 3326241) (lf 3326241)))) (node (node (node (lf 204807) (lf 3490145) (lf 120956346040342) (lf 204807)) (node (lf 15637815465) (lf 1026943869403299936) (lf 15637815465) (lf 15637815465)) (node (lf 1695823) (lf 9372026953419035902006) (lf 1695823) (lf 1695823)) (node (lf 7449927727) (lf 124804636737558) (lf 7449927727) (lf 7449927727))) (node (node (lf 927828394254614662) (lf 112160789856263) (lf 7969885240535582031904) (lf 927828394254614662)) (node (lf 12416491669) (lf 918836589168787514) (lf 12416491669) (lf 12416491669)) (node (lf 14564384919) (lf 9298086866831360507980) (lf 14564384919) (lf 14564384919)) (node (lf 2023639) (lf 1044959919931719728) (lf 2023639) (lf 2023639))) (node (node (lf 10268893333) (lf 1026920779524898870) (lf 7969849220534656024624) (lf 10268893333)) (node (lf 4228341807) (lf 918834384642424878) (lf 4228341807) (lf 4228341807)) (node (lf 17114521807) (lf 9372081009808703979598) (lf 17114521807) (lf 17114521807)) (node (lf 17248952545) (lf 127558584336488) (lf 17248952545) (lf 17248952545))) (node (node (lf 7010483411371519295630) (lf 963883579015348302) (lf 891820483728162884) (lf 7010483411371519295630)) (node (lf 118210990497987) (lf 1080990361923141678) (lf 118210990497987) (lf 118210990497987)) (node (lf 132506789404901) (lf 9298240000213807661152) (lf 132506789404901) (lf 132506789404901)) (node (lf 3309873) (lf 78070694772750) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1646725) (lf 3457387) (lf 855768596964950042) (lf 1646725)) (node (lf 11476967565) (lf 1135032459349426276) (lf 11476967565) (lf 11476967565)) (node (lf 62127843434569) (lf 8412643141396086767674) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488242360368) (lf 124809334964250) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 11879456909) (lf 131951999639664) (lf 90165322678308) (lf 11879456909)) (node (lf 101717107957911) (lf 1026932875830526028) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287332377) (lf 9371909871923351961676) (lf 53332287332377) (lf 53332287332377)) (node (lf 17248755897) (lf 124807723647036) (lf 17248755897) (lf 17248755897))) (node (node (lf 10671579283) (lf 102263641767994) (lf 101160438956088) (lf 10671579283)) (node (lf 139650796044446) (lf 1026922976333217838) (lf 139650796044446) (lf 139650796044446)) (node (lf 15101305049) (lf 1144037459110920276) (lf 15101305049) (lf 15101305049)) (node (lf 3326217) (lf 720652911562194956) (lf 3326217) (lf 3326217))) (node (node (lf 11476983971) (lf 117656804573268) (lf 140752254074968) (lf 11476983971)) (node (lf 5973286983) (lf 7600977392753112088630) (lf 5973286983) (lf 5973286983)) (node (lf 893003) (lf 1022405085738827788) (lf 893003) (lf 893003)) (node (lf 3473729) (lf 1153003977911222292) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 90119) (lf 3342661) (lf 720657309608706068) (lf 90119)) (node (lf 10773348921001831055364) (lf 123154228576340) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5973352521) (lf 8412634131997808754742) (lf 5973352521) (lf 5973352521)) (node (lf 811083) (lf 124803965485068) (lf 811083) (lf 811083))) (node (node (lf 1646745) (lf 3441009) (lf 990910675612794906) (lf 1646745)) (node (lf 96768433094796) (lf 1080990361923141639) (lf 96768433094796) (lf 96768433094796)) (node (lf 62128917192781) (lf 963872580610719802) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057856689) (lf 1022413883174158368) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1812111379) (lf 139648581017726) (lf 1153025969217847332) (lf 1812111379)) (node (lf 135802102669479) (lf 113260301549646) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384969) (lf 9298140910026889052236) (lf 14564384969) (lf 14564384969)) (node (lf 135255501242552) (lf 15235514428) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 14698111123) (lf 981886982408585274) (lf 7969849224932702535736) (lf 14698111123)) (node (lf 4228358177) (lf 927853678659469358) (lf 4228358177) (lf 4228358177)) (node (lf 17248821409) (lf 1135033558256894036) (lf 17248821409) (lf 17248821409)) (node (lf 3293453) (lf 747674507984289804) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204359) (lf 3244369) (lf 8560262109091584475156) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 139646433132551) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893214411) (lf 1026920777310175286) (lf 13893214411) (lf 13893214411)) (node (lf 2056363) (lf 124809334865934) (lf 2056363) (lf 2056363))) (node (node (lf 13624369291) (lf 3441021) (lf 792721500716531744) (lf 13624369291)) (node (lf 91277957943850287122137102) (lf 1144052852273938439) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14430134467) (lf 8412697184591615311930) (lf 14430134467) (lf 14430134467)) (node (lf 811091) (lf 1022418281489170468) (lf 811091) (lf 811091))) (node (node (lf 10268876947) (lf 117656804573230) (lf 7305766428382346068006) (lf 10268876947)) (node (lf 1405154423445192728) (lf 139648580960340) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 14698569883) (lf 981897974504915022) (lf 14698569883) (lf 14698569883)) (node (lf 14020088513050675347516) (lf 140754334236734) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14832377997) (lf 927853682484691020) (lf 107757508788284) (lf 14832377997)) (node (lf 13624729795) (lf 1135020364117164078) (lf 13624729795) (lf 13624729795)) (node (lf 128108474179749) (lf 9298185951520720978006) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277079) (lf 1153025967607234572) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1351813) (lf 3342681) (lf 828744800177422358) (lf 1351813)) (node (lf 3825606697) (lf 1026940570734198874) (lf 3825606697) (lf 3825606697)) (node (lf 12249124496039062568972) (lf 8486511180285328752694) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941733) (lf 140752723279892) (lf 1941733) (lf 1941733))) (node (node (lf 9961593089371192508422) (lf 131950455947269) (lf 1044923081459990560) (lf 9961593089371192508422)) (node (lf 1532083) (lf 918834390145531958) (lf 1532083) (lf 1532083)) (node (lf 48934106488855) (lf 9371981919621785370682) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566549) (lf 1022435873809694758) (lf 8389566549) (lf 8389566549))) (node (node (lf 7896026205551422750854) (lf 837769590141796357) (lf 7969822198936891752496) (lf 7896026205551422750854)) (node (lf 94905178124558541550600218) (lf 1144037461258649696) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17114603735) (lf 8486511193479468286030) (lf 17114603735) (lf 17114603735)) (node (lf 17249067199) (lf 118755510911056) (lf 17249067199) (lf 17249067199))) (node (node (lf 12819112095) (lf 1080976068271767557) (lf 990900782423916606) (lf 12819112095)) (node (lf 1026930679425286276) (lf 1080983764853276718) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266394278) (lf 8855473103149164445786) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309861) (lf 990879888481452046) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598041) (lf 3457381) (lf 990879889286758426) (lf 598041)) (node (lf 3154468875) (lf 1135030259721961479) (lf 3154468875) (lf 3154468875)) (node (lf 12322920481182758551566) (lf 8043699252721969889338) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17114734831) (lf 140754333909014) (lf 17114734831) (lf 17114734831))) (node (node (lf 5435957263) (lf 10603888645) (lf 140748226428960) (lf 5435957263)) (node (lf 12349374612) (lf 1008908581716361274) (lf 12349374612) (lf 12349374612)) (node (lf 118211661586583) (lf 1026932871938080844) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 124806918275128) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416393365) (lf 1135007169977434117) (lf 990899681972748336) (lf 12416393365)) (node (lf 34638576148527) (lf 1008906378532012078) (lf 34638576148527) (lf 34638576148527)) (node (lf 1008926177661403294) (lf 1135024762163740756) (lf 1008926177661403294) (lf 1008926177661403294)) (node (lf 3260675) (lf 639588116927201292) (lf 3260675) (lf 3260675))) (node (node (lf 10805829785) (lf 1008919575289135182) (lf 1153049061109858372) (lf 10805829785)) (node (lf 127007486173379) (lf 7527109351664846848054) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638257833) (lf 9371981942711529554020) (lf 15638257833) (lf 15638257833)) (node (lf 3277113) (lf 1153029266276384782) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 155659) (lf 3342663) (lf 990882087907393556) (lf 155659)) (node (lf 15369281699) (lf 125353386082388) (lf 15369281699) (lf 15369281699)) (node (lf 14564270279) (lf 9371864823832450269238) (lf 14564270279) (lf 14564270279)) (node (lf 1958125) (lf 124803965648908) (lf 1958125) (lf 1958125))) (node (node (lf 1006739467) (lf 3359091) (lf 7010501426313609642016) (lf 1006739467)) (node (lf 129753781928076) (lf 1135033558256893959) (lf 129753781928076) (lf 129753781928076)) (node (lf 62128917192721) (lf 1035930175722389562) (lf 62128917192721) (lf 62128917192721)) (node (lf 9445818464107210014896) (lf 1022421579755667488) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12013707411) (lf 102263507337262) (lf 990888686185218086) (lf 12013707411)) (node (lf 105015642742935) (lf 1026933975342153806) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008925627905540248) (lf 9298167931624653324364) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1040507) (lf 1022424880303865918) (lf 1040507) (lf 1040507))) (node (node (lf 102815008776339) (lf 1026922978682372154) (lf 120958627741752) (lf 102815008776339)) (node (lf 4094107697) (lf 1008918473160097838) (lf 4094107697) (lf 4094107697)) (node (lf 827491) (lf 1144052852273938516) (lf 827491) (lf 827491)) (node (lf 3244303) (lf 792710505600253964) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335435) (lf 3424597) (lf 7010483406417541988374) (lf 1335435)) (node (lf 1035920284480454790) (lf 981902375571374166) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893198019) (lf 8043744286519220420662) (lf 13893198019) (lf 13893198019)) (node (lf 7584194661) (lf 1022405086275698708) (lf 7584194661) (lf 7584194661))) (node (node (lf 9887797105876965343236) (lf 3359103) (lf 1153018272367902752) (lf 9887797105876965343236)) (node (lf 7583703087) (lf 112160789856302) (lf 7583703087) (lf 7583703087)) (node (lf 981902380672499858) (lf 9371927876426256826426) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056439) (lf 1022435873675477028) (lf 2056439) (lf 2056439))) (node (node (lf 47832447000599) (lf 123154362794030) (lf 1153025969352065062) (lf 47832447000599)) (node (lf 12416639145) (lf 1080981568917209174) (lf 12416639145) (lf 12416639145)) (node (lf 14832853197) (lf 1135020364117213262) (lf 14832853197) (lf 14832853197)) (node (lf 140754468946156) (lf 124809335308356) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 120957017735316) (lf 963882476215304197) (lf 140750776483900) (lf 120957017735316)) (node (lf 1613893) (lf 123151745450030) (lf 1613893) (lf 1613893)) (node (lf 1062975421309026468) (lf 9298239994716249522262) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3195163) (lf 1153040261258608652) (lf 3195163) (lf 3195163)))) (node (node (node (lf 188423) (lf 3473755) (lf 120956345876502) (lf 188423)) (node (lf 11879653543) (lf 1080983766396960858) (lf 11879653543) (lf 11879653543)) (node (lf 121509793800333) (lf 8486529194683838267446) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 1022408384944848918) (lf 1957999) (lf 1957999))) (node (node (lf 87420906365067) (lf 100066161770501) (lf 990896382364074016) (lf 87420906365067)) (node (lf 12282388643) (lf 981884784928833590) (lf 12282388643) (lf 12282388643)) (node (lf 12618104419557713788950) (lf 927853679062138956) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8523800663) (lf 1022418282294476848) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972893719) (lf 918834388602028086) (lf 855780690384879664) (lf 5972893719)) (node (lf 1126004372998078618) (lf 1080990365010231398) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 17114603679) (lf 8855464089352839921742) (lf 17114603679) (lf 17114603679)) (node (lf 17249067261) (lf 17181728848) (lf 17249067261) (lf 17249067261))) (node (node (lf 105014032031887) (lf 1135019265209892940) (lf 1044939574134571070) (lf 105014032031887)) (node (lf 47834058006599) (lf 1035951066443415598) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 9372081016405773746266) (lf 1908841) (lf 1908841)) (node (lf 3309863) (lf 990883187016384526) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1187975) (lf 3424615) (lf 792718200839471130) (lf 1187975)) (node (lf 1400995) (lf 1144037459715145824) (lf 1400995) (lf 1400995)) (node (lf 13893165199) (lf 8855355991966666555450) (lf 13893165199) (lf 13893165199)) (node (lf 17114718415) (lf 1022413882771505178) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288604689) (lf 119857371365381) (lf 140752253616160) (lf 3288604689)) (node (lf 34638441930775) (lf 1135009371282964538) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804116066455) (lf 1144026463994544204) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249001689) (lf 124806918438968) (lf 17249001689) (lf 17249001689))) (node (node (lf 14564139161) (lf 1144014369970962486) (lf 972874282441506864) (lf 14564139161)) (node (lf 105015911309471) (lf 1144014369366392878) (lf 105015911309471) (lf 105015911309471)) (node (lf 1144034166482518174) (lf 1080983764853276756) (lf 1144034166482518174) (lf 1144034166482518174)) (node (lf 3547567) (lf 666609714691473420) (lf 3547567) (lf 3547567))) (node (node (lf 15100813457) (lf 1035941173053407310) (lf 1153040265150922822) (lf 15100813457)) (node (lf 8486430125394151096454) (lf 8043618185729653817398) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241481) (lf 9298240003512342544486) (lf 15638241481) (lf 15638241481)) (node (lf 3440955) (lf 140747018469390) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548883) (lf 3490125) (lf 792714903646765076) (lf 548883)) (node (lf 1368103) (lf 131950321729620) (lf 1368103) (lf 1368103)) (node (lf 15638143177) (lf 8265069186607118663734) (lf 15638143177) (lf 15638143177)) (node (lf 1941675) (lf 140752723214348) (lf 1941675) (lf 1941675))) (node (node (lf 2885902347) (lf 3506547) (lf 747685503100567584) (lf 2885902347)) (node (lf 34637904994343) (lf 1135039055815114757) (lf 34637904994343) (lf 34637904994343)) (node (lf 101553901350691461164236816) (lf 8043744288718243676218) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1153054011597586608) (lf 87967574655008) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 14161207443) (lf 112159246352430) (lf 828753596270444582) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 1144027565653999694) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558312547386998810) (lf 9371972922318135263308) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 2089211) (lf 138001460625470) (lf 2089211) (lf 2089211))) (node (node (lf 10805797013) (lf 1135009369605242938) (lf 140752253812792) (lf 10805797013)) (node (lf 1441185969646010416) (lf 1144026463994478638) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1859779) (lf 8855419057754612645974) (lf 1859779) (lf 1859779)) (node (lf 3195157) (lf 7010591487311040937996) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597603) (lf 3408215) (lf 7010501420816051503126) (lf 1597603)) (node (lf 1384489) (lf 1035945571099918422) (lf 1384489) (lf 1384489)) (node (lf 14698504331) (lf 9371909859828724056118) (lf 14698504331) (lf 14698504331)) (node (lf 7315693645) (lf 1022421578950361108) (lf 7315693645) (lf 7315693645))) (node (node (lf 1155211) (lf 3473791) (lf 7969822190140798730272) (lf 1155211)) (node (lf 16174686377) (lf 119857371365422) (lf 16174686377) (lf 16174686377)) (node (lf 64327135043605) (lf 9298167921729048674362) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056419) (lf 1022413883576811558) (lf 2056419) (lf 2056419))) (node (node (lf 10256777044238889312262) (lf 126452897726510) (lf 140748629082150) (lf 10256777044238889312262)) (node (lf 1531963) (lf 1026940572411920474) (lf 1531963) (lf 1531963)) (node (lf 16980386013) (lf 8412679181188222074958) (lf 16980386013) (lf 16980386013)) (node (lf 1720444884832141422) (lf 124807857963078) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 88521357615247) (lf 981896878013235276) (lf 120960775290940) (lf 88521357615247)) (node (lf 97926090784102505085681668) (lf 139646433132590) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798886) (lf 8486511200076538052698) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211553) (lf 6124994650483552600078) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1237127) (lf 3375457) (lf 1153025968278323222) (lf 1237127)) (node (lf 12416524453) (lf 1144034160575987719) (lf 12416524453) (lf 12416524453)) (node (lf 1062970472097464460) (lf 9298194941127789690934) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584210991) (lf 1130507970141470742) (lf 7584210991) (lf 7584210991))) (node (node (lf 7600770206283894702214) (lf 102265185058823) (lf 8560172043696106668064) (lf 7600770206283894702214)) (node (lf 12416606373) (lf 1080963976731164726) (lf 12416606373) (lf 12416606373)) (node (lf 119311441748119) (lf 8412643151291691417676) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986667575) (lf 124806381568048) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825475609) (lf 981884780365135879) (lf 1044931877553012784) (lf 3825475609)) (node (lf 8389107771) (lf 1144046257351671920) (lf 8389107771) (lf 8389107771)) (node (lf 17114554575) (lf 9298194954321929224270) (lf 17114554575) (lf 17114554575)) (node (lf 141304358904033) (lf 1044959922616074328) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 10671546511) (lf 1144026463994478599) (lf 1044956072580546622) (lf 10671546511)) (node (lf 98531217785703672605851654) (lf 1080989262411497518) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454227497) (lf 8855473106447699329120) (lf 62129454227497) (lf 62129454227497)) (node (lf 3440943) (lf 1153018271159943182) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1187973) (lf 3309929) (lf 120956614311962) (lf 1187973)) (node (lf 12550758539) (lf 1080989262411497477) (lf 12550758539) (lf 12550758539)) (node (lf 53331750412365) (lf 7896134307331279798330) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510992464) (lf 1022425977399590938) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805715087) (lf 123155906617440) (lf 1153018272636338212) (lf 10805715087)) (node (lf 93696104730989123407855638) (lf 963882481047224396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348809) (lf 8486466156383682871372) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577667257) (lf 140754334187576) (lf 16577667257) (lf 16577667257))) (node (node (lf 1270046982567772170) (lf 927843786880041018) (lf 140752253747248) (lf 1270046982567772170)) (node (lf 105015844192414) (lf 963872580610506798) (lf 105015844192414) (lf 105015844192414)) (node (lf 193520556769312) (lf 1035951066443415636) (lf 193520556769312) (lf 193520556769312)) (node (lf 3227913) (lf 6493974566855176880140) (lf 3227913) (lf 3227913))) (node (node (lf 2886000675) (lf 1135020364721520718) (lf 140751984590928) (lf 2886000675)) (node (lf 1646665) (lf 8855274924974350483510) (lf 1646665) (lf 1646665)) (node (lf 8855486620552901755048) (lf 17181925475) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3350935) (lf 1153049057485979662) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 140747420958740) (lf 1204357)) (node (lf 30239724199971) (lf 138547391594580) (lf 30239724199971) (lf 30239724199971)) (node (lf 6107537483) (lf 9371873831031705026614) (lf 6107537483) (lf 6107537483)) (node (lf 1958059) (lf 1130491476929937422) (lf 1958059) (lf 1958059))) (node (node (lf 10403045515) (lf 3219847) (lf 1153012774809681952) (lf 10403045515)) (node (lf 34637770743823) (lf 1144046255673950320) (lf 34637770743823) (lf 34637770743823)) (node (lf 6107619411) (lf 8855401027962940342330) (lf 6107619411) (lf 6107619411)) (node (lf 958515) (lf 1044959918857977888) (lf 958515) (lf 958515))) (node (node (lf 1220629) (lf 8926167086) (lf 855775192826740774) (lf 1220629)) (node (lf 9076653868811560468630) (lf 125354929586260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853147) (lf 9298239989218691383372) (lf 14832853147) (lf 14832853147)) (node (lf 1711436586065756268) (lf 138003474792510) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14832328853) (lf 1144016568860000314) (lf 972881979022753852) (lf 14832328853)) (node (lf 4765294659) (lf 1008919572671741998) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280644) (lf 8855446079352376918102) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326229) (lf 7231979437793722482700) (lf 3326229) (lf 3326229)))) (node (node (node (lf 303109) (lf 3211609) (lf 990883187553255446) (lf 303109)) (node (lf 7046766631) (lf 1135024762902249558) (lf 7046766631) (lf 7046766631)) (node (lf 12249124497688531386436) (lf 8855419040162426601526) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16175177933) (lf 124804502519828) (lf 16175177933) (lf 16175177933))) (node (node (lf 13758505101) (lf 112159246352389) (lf 891800691847692320) (lf 13758505101)) (node (lf 3959873587) (lf 131951999451182) (lf 3959873587) (lf 3959873587)) (node (lf 102762974708232082422267924) (lf 9298185936127558189114) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1859763) (lf 1130507971215212582) (lf 1859763) (lf 1859763))) (node (node (lf 6715326495144419672198) (lf 138546786975751) (lf 1153049059096592422) (lf 6715326495144419672198)) (node (lf 33539064422427) (lf 1144034162723766362) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101288655) (lf 8265123242996786741326) (lf 15101288655) (lf 15101288655)) (node (lf 14093884496544902529086) (lf 140752723689542) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 105014166282391) (lf 1026932874287022156) (lf 882809985938522174) (lf 105014166282391)) (node (lf 125907840311491) (lf 1135024762163740718) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608413863) (lf 8486529214475047567450) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178789) (lf 693632411967373326) (lf 3178789) (lf 3178789)))) (node (node (node (lf 335879) (lf 3514795) (lf 140747555340310) (lf 335879)) (node (lf 15637881001) (lf 1035951066443415557) (lf 15637881001) (lf 15637881001)) (node (lf 44535523139599) (lf 9372080996614564446262) (lf 44535523139599) (lf 44535523139599)) (node (lf 8523735119) (lf 1022435872735952918) (lf 8523735119) (lf 8523735119))) (node (node (lf 1187857) (lf 112160790339660) (lf 8560181050895361425440) (lf 1187857)) (node (lf 12349489316) (lf 927843788423544890) (lf 12349489316) (lf 12349489316)) (node (lf 135804250415303) (lf 9371873843126332932172) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023607) (lf 140749300326448) (lf 2023607) (lf 2023607))) (node (node (lf 10805780631) (lf 1035927978779656246) (lf 990896383437815856) (lf 10805780631)) (node (lf 8523341883) (lf 927841584031383598) (lf 8523341883) (lf 8523341883)) (node (lf 14430101663) (lf 1008923970718318676) (lf 14430101663) (lf 14430101663)) (node (lf 1157564759124345056) (lf 17181671523) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 1318945) (lf 981897974504865797) (lf 8560181070686570725444) (lf 1318945)) (node (lf 118211393167559) (lf 1135033558256893998) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257893) (lf 9372026976508780085344) (lf 15638257893) (lf 15638257893)) (node (lf 3408183) (lf 120955809005582) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1253521) (lf 3506539) (lf 1153025968546758682) (lf 1253521)) (node (lf 11879620749) (lf 1135032459483644004) (lf 11879620749) (lf 11879620749)) (node (lf 62128917192783) (lf 8486430117691059191866) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312604388730732592) (lf 1044959918455324698) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11879587985) (lf 138549069316101) (lf 140748494700580) (lf 11879587985)) (node (lf 105015777091751) (lf 1035940075085283404) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691760790363645214744) (lf 8265123241897275113548) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 15638143161) (lf 124807857881148) (lf 15638143161) (lf 15638143161))) (node (node (lf 10671579275) (lf 963872580610506757) (lf 972878680487854136) (lf 10671579275)) (node (lf 139650796011678) (lf 1035930175722176558) (lf 139650796011678) (lf 139650796011678)) (node (lf 17248821469) (lf 1080989262411497556) (lf 17248821469) (lf 17248821469)) (node (lf 3178765) (lf 1153009474932572172) (lf 3178765) (lf 3178765))) (node (node (lf 12013854883) (lf 119852807913477) (lf 140753059414120) (lf 12013854883)) (node (lf 7047028807) (lf 918834385179476022) (lf 7047028807) (lf 7047028807)) (node (lf 892971) (lf 1022407284762116108) (lf 892971) (lf 892971)) (node (lf 3522881) (lf 6493974571253223391252) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p40319 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfb29a8d32f0a5618ac25684ab04e609bc01c534f8302485a9a6c2d505a64b329a5c7170dc219ac3a653498e260da442e426984d2081239ec7110e794d1e07f81f0a6434c843a64839913620e243dc65508f2183443d84649043217c41052e58ca61b3c972534590021fd29a1c7e310e3222c43852a18c1a4a843f8529b8e260da494d473d86be1cf29a0c3eb0b894cfe45787eb267b1c3c39c86a506854cee42c8576a673490445053378e260d6c94d5335893e144a999c8a510b1206645888188b7316442dc53318d9a196439b532f8c421af4295532d87a616d2995c5d10cf14ca620a808aa59f1c6c9018353240a0b4c16a92ce8f5b22743d65327a50e01aa901c71b0c5209d413b920290f721ec452881a8fd321543f45325893e133a991c63f0d194c8635a834ca63f194c39b487d90fa183298ec64108624bd298dc70d0d9e1cea3b4c76911454c6623c867aa56b1c4420f863925694c5e362924ca62b060498053118c9a4c42989c27126230304146530f91622122986c70f0e794c2e32f873ca46b1c6c91a5199a3322062984c66924cd2176368873a8ee31c3445788b30ee21da4450884b26111db63b6885ca613145c28a85fd0d3a1c7a983c653260b1b4439b529f8e360b3494f530389ea133a980c71b059a0dbc1a752ffa51a1f4a97ec8490ee24bee441867aa5f31bac18f52f78cc21c3c368836d0e714bd6334862aa5e710cc2178038a5e31c3c38f92ef8fb64bb638786cd0cb21ce2975c5950cda0fac37385cca5d3109c95b47298c721b1c39452e784a609342d552e5a4221cda43cc77110f21832971c60d054621ec45287d4a5c3183445088b110f14b7e2ca8599045d4b763b68850a5b71c6c39952d98c724b5e38792d30e3e4b564508771109222bc91b52d38842197c38786990d3a1cdc6f88512a5a3229442552cf886e10d401c52cd885a10a401c52cb8e6e37c66f8884aa5934aa445a52c78b2e166401c52c588fe4742961c6cf0e6d4b0645488159116205295fc18f032200e295ec6792577228c45288848ec31d843c580c6a573482444152b78c9a499a95ac8b30ed2212c457877111421c7c34e8512a567194c958c70f0e714abe2c9864724cd1fb6375813d06311f6e94688ae8edf1dbc3ed476b8e1e1cfc45a876b0fc222cc3b487ed04ca0afc9458343255b0e3c17a52ab8fae4aa644d886ea54f0994151520fa41e18322dcc3d30b7120ee438888b10754a9607e82baa5171cfc94582a2a547183442792a1911621f294fc36f06994a76060828ea5370afc1a152998bfe182c33d829508cd4a5e13282bf06914a5624d84ca8e6f1c3c39b5293909222c4408529184ca0abc151528f90924a3645888a08fb3222c3ec42a98e1e09941b582a90e7e4a2e3ec888b116d4a2602c822ca50f22043bc528585a21b0c08b831887df0e841f7528380b216ec11752818082055425a8124a4ff0164127822ca4fb1e5c93dc89f0f6d043e088810f0d8501860318061012202b293cc2c7069949de09f86eb028149d61628318a4e7161c349526f821a0ea493744db89a6136c3615271823649be29384aea4db01140b3808aa4bb16fc208925c8b8316542e0862aa4d70164137822ea1af093c1268288a1ab435486b840121c911ae23583a707d94356204840521a949a62068450a4cf1c6c138862aa4cb19b4213862aa4c7004c00084b5076d497602c925ca4c30bfc1bb508b84920914845525f80b20944045525d846200dc1f844e989d2138c361525b80b6104404550f1a1e2496633a90e6a4af165438b86e10d8549560d182e48f83227c3e05251849a4942929c16b03e1494602c81f90461493e02c824f046520260098007000201ac1ea8773113a2022926c7712497228439352498e2a190c39747ef8fde1c9c45087710fd6223c1a186090d591fbe2fd85ff0d5a0d0c449889b0fdd491e03f850ea48b205c306876d10fd490e24d84f50995490645887eaa45b1c3c15f86d10692488439c5227a46215d28ccc8b110ad37c63b488b29bc711dc20e84449b5746647cc843d2339355623b85789a332d3c6f88d1911421dc442488af1aa934666d58def1be21c3c9168d851bc61c7c31c8d18a40f0b1c1724de381821934363871f0c6a378c10a828f04e2489c6614dab9be21c3c32587150e66481c4258769116636aa91fc0ab04060a3a91ec7150c961cba91dc4f50ae948e62c985a8a46b0d4430b8732a45f1e9444c878ea42b1bac3614dc78e3210ac2954daba42a1cf41b28bdc9aab1c3c91a8dc7246e35542af8dab0d9e127c91752378e1e197c21087370d46144a91ac70f0aaa15646d58d550d9e197c39b522f8e6e180c28952078e1e14c46e39207245d1ffe3b787fea467104c3805231a412215a917c5310a72371c68c841f0a2548b63638d84a4571c942ff8342a4530efc01c522786ae1c8a912c2110115488e3879222a43b1c3c90e87711142486c3f687691166488e39d873d0d3217e4390521b868a1a7c90d52219166487e45287eca43b1c3c3f588af068a1a9439d521b868e17fc39052198e1e212442587710ed22284459871f0bf21cda90bc27106a148563308bdca4270b341bf52118c1a22cc907c8a510f54836388920b893a144a904c8b1115d481e24e8d84a40b14ac3608352a40714ac25584ad0071480620e83d308c9) (q (ReplayFast.packedGroup 6 0x10c0d550f380da01ec010822d008e01244b6894315022a4c1bc899f06c2163c32e86d504464494879835704ca167499b936d0b6d4e760228047240d4e663d68176a70725744af86351d454de613293368e471c343914e198bc21b6c70c53698cd21a4a9b1c6650d1d4cfe1b88e66a5df127c28a528d8e424a3499f481f9116207a926c36506be243a3f5d24d0fd53d8e45687ff072d3a8e38692ef0e4121be25a939c89ab1354361486790ce1784546893d0cba173c024870b14fa163c3578ea3250225a436a82230b6e21bc44d87d71ec624f4021804705560a8c130828ea6c3187c349535f8fb21fc2940c045008e3d6e1628f5a9d470d9475186d915491f4e45887d29ec7010c02382909eb70cb41714f5184723b227a0d39900d53cd6035939901653bde021804704e20a3a751c35906ca2a94733c6670e993926332868c9c3319942e34a25a4821fe24eac6690d19212642488b110ae15d24e7d293087d270e36e85050e01219e02180470d1a1e5e30f828e8e17164c385472790de226c40e470b8bd216a2357c6af0e16010c024862508aa1e5c4e7470b8d5e010c024935f0bc2173c9b087170e16189438d86350d8a11543938797138625cc1af92f08e4f1b1431a858f133e27545128357076a1c9c41e859e8f7b222c43347979ea23cd421e8e188ec301343b0478b8cb216d23bbc8990eee01aa3c0c82b03ca1fdc3de473f892a1aee9b1806a8d5f1e5c357937926be17d430d869326c21cfc35d93a90bc219c475187810dfe1e2a420c06b26d2081241ec8651136229a3c5d3831ded1e067a886af27523a8c07887051eb6101c0ac8573092a209c41188251132227444f88410f161e042818501098a20f41f883a11e6a01041da84b51c923d8c93681a901f23864715808f015d20f67a08053098e399c0b0808b01fa03e470c8e2b011e031a3cbc6af26f24d7c2fa861b0d264d8439f86bb27521784338845d1ea23a8c07893ab0e0a3d6c20381590ae61e5c1f993a71e8203e4029808b24da0584724883d1ccd1e5e7a88f5b080e117435c86af098a1404420883f1132227c4138797092e4a049d384f101f24eb60b0808aa5030fbc79a843d1c323d8c0d492811c914eae9d58509011603e426c93a6a757117438c871707e64e9c07c808b0a1a15929b3d3670a014ea6905884b0e0920f608284c70a0204cc41e87a1913a1e829d2c50d01153b36438884e909705ac42546bb8c3618d4312805500b611cc35d86ff1d9a4e9c9d24891914a224435653a79ea23d042308e2aa74b1ae402b805b0d5e13c44ee8f5b098e3d02766c0571ccd1aee31280550c36016c239805900ae1c6438b86bb0d5e0c6c9d28e671d9a0bc477b4ecd80b23b329d2c95912a24b5c4b747798ef201aa9d1c1e526b34d643d253a18532131c493539da73a048c41f939f913e1e5a9cec4030a054e6e03580ad27334e043ba5397820a04ca39fc61b0e7e1a4a9cac163027d49ee93d8780a70f0d7c9c35393999a4e461ad8c5ea71f1b3436a8c5e85ef0bdc45a87e191361f82449c89b11261ab29c4c89910814dfe3da937b913a1e2a9b3c84126b322643dc473fa6be4de439f9358a6cb0d7c1b18bf8a6b317d42f086af0e0a4d9438d832d249e4dec9ac8cc517062fe41b29366a6b31c5c38d837926b14dee38b871b06f22a444a0896b06ca4dea9b6c8710fe14d9638b8aa926b61c5c5f28df30e36333403f833126ca317c1bc835d26f51cfe9af85f50e7e4de438b8aa926da17849bf808b0a124e229c6c6d3099620ec2da53898e2e1c642b485651552189430d8f630a764e2423983f107424e2e0608454a7131c5c38d8ccd03b63c9c9c3c35d17c94dfe39f871726da4de49af85f515521c6c66686ff0bc24d842cd87190d761abc312807f01fa143c5f28f6306ba14ec793845526fe0f1c01b822e8e7f4db439f5385904a4e0644f87808e7f1c6438d873f195a29449c0473fa6be178438d861b0c4a1abc35d870b0dfe1cfc9bc85f524163bdc751938387223c329c0d35926f24d842cd935f0bea4e042f087190e2e189430d822f006e4e0c284808b078e03f422a853b1ec54e0e2b2856907e2076c23953818dfe1c6438b86bb0d5e1c6c1af8f2726fe15a40ec831b06f14dfe284850f06f20df49bec13d0635482e0b6884b81fe022a39fc05700aa016402d899b15220c6c23986590d9a25ac4fc836908421cfc45988a51096482c510537b84463afa9b0c61b26c24dce2f4868ca6c34de430d936126e6096c2fa868ea6f3186c9bbc5f30d194dce30d869326e61c6c9bb8f0d06ae263c4c6935aa6ef4dcc53e8a7f26b54d869b986af0e0617d42f98f0d1dee0e449b05375817a0a329b9c6af1e1a0cd43828ef702da0e44751537182de1c0a9b0cea30c4a186c3498f5126c203fc045925b00aa3d042398e2b08c227aa9b7c3d313d54db62be8f62a6d71e0444f87a2948f2924523808aa6cf088c38b871b06f24d9a9b4c7c10ee94d9e1198ebea6cb0164927822f0662008492f47798ef2048c440879aa50f140c035928710854d8e3bb8899104d4d867a886250092010c22a8f351c3210f44de535f8c361a323e1c8990f854d765408a8301154d6e15c808aa6b30d7c793535782de022a428c6cf093e1454428885f0fe622e41a386050e7d4d5690686c70bfa1c7a9a9c4a50752) (ReplayFast.packedGroup 6 0x13d4458933aa80b132c41c884ca80708fc3bb50eb813e037284ed09d0b6643aa990c63726414d469a8928aa803085416f53ff91664b4494553fda0ae131c8ea53fba51e1c829fcc5350b194fde125823d112922c6968876911614fd61da84f509361b2425c47638ec61e329f9c5370e614fc6324872ca7df027c06b53ed89724fae4198868a7d318e438f53e7a51e1c8a44bc477112d4f9631c93bb27c74a3c38f53e1903e213a9efc76d0ae94f7632493cf8a721cb29ddc49f272f107c289538d84ba17da9aac4210a254d4625c933f905e213299ac8a1261e4832996c63925e14c861da859ea5df09941a4481d903a20e426552e5a27616cc8f7529d87420fc294cd20f10d94a5e96e8512a517107c906527180763cd2937c71926a1498e38792e490f7107443d522d8cc64a62915c70f25151dae1b5876a8fdf1c343f7521b8e1a48aa902c055279d48062c8938c90a31c4c42848b18e1a4d52452c70d243516a62c985a8913f1b4c996489d8e2e4c82154c6610551226e38d920491330da491648978cb6480244ac5912775223e38b933e9117013c9cb478b8b221e2a425c25b1095222638792ee84d300fc13448818e224cd243fc64d253921f61b3929690bb1c3c42e48778806498a435c4d324dd218e2699270868f1c4c1a3459f8b1e167a090c03d024116d62c885b4840f00fc1034205807e08121dcc04107710ede02083b6816300ec05840ad807602b2057c03b015d02ce01d80b2826b013c09a4133809e04ca09bc04f026d04c60278130818b013406240c9809a0322063c04d018d033602680cc81970134065422780a2089a112c051044908a60288228824b00f40924209807e0822091c03d02450f5e02983d687b3014c1ec43d580a60f5239dc70f0e7516de2c885b690bf2294431477b91621dea41ac8b110d520a645888348037220400d4805910220123e6c8810f991f1644087c48f0b22043c2479191021e42406c8811051202e440880c8ecb22643b248039132200a3e5c8990f951e9644c87a48f3322643cc48019132202a3f2c8010fc920ce42f8832902f217c40b4865911621f242ac88b111120be44d882e900f226c43247f78fee201a423c7f7108d20ae3fb882a901f1fdc40747dd90aa21da3e8c8550fb91f3e42a87ce8f8f21543e34763913e1d8a3d7c89f0f5d1f2644e87c88d5b225c356477d912a1ab23bdc88f0d59183643f860c84db1f44136406b8efa01aa3bac77b00d51dce3ba806a8ecf1dcc035401b8ece006a3b2c76500351d8e3b1801aa7b70ed431b86c9088e02ac14793d9840616923fac7f5100222ec958530b8e1e4c2a1a1c71306850d263898348868b1c4c1a2471f8e1a1c7a392c70d0e49145e38885168a271c4428945158e22145228cc7110a3116862c785a08b47163c2d145a58b1e16929d5c64127554e5602b939490cf1c5c4334e678e2e399a9b4c63f26d14c4e32693128d5f1c54357535380b64d4a90bc71b242d4d3e38d934ea4ef015c93b5283849e4a0a9ebc24d25114b9e2c992e687df016c1f753d58cbe4b0a93cc71b24f111ae02d846aa4bb094c92e422f80b208ba118c059046108d602c823487e3016c1f843f580b60fd21f6c05b07d90fce02d83f28e9b1c5c3a6423380b208ca1aac71b06a914ae38c852a8e631c5439842018b3208021d6c5970759036602a80d881bb015406e45cd8b2a17320a0c0570281050e02b8142828f015c0a3414580ae051206dc05501b5035602a80d481af015406b413f80ae04fa2d5c5930b5516b62c985ac8b9716542e545c98b2a17222e3c5950b8d17162ca85c4878b01241e243c380920f0a1e4c04907910f1e02483c6879701241e5434d8e360d321a7c71b069d0d4638d835086a71c6c1a945af8b2616ba399c7150e651cbe38a872e8e5b1c5439653b78e1a4eda9d9c70d27651c2e31d870aa65f1c6499752df80b24b7a9e9c5850a1d4f4622e8494a79f035405080a3814618aa9e6c06b02424e7c3ba53cb87e2165c1d486c2a7931b0c08e93c0a78f188c13b82750d864f1625384a900714f0e86491b50ae646e29e0c623278121be0aa804110dd4f0631080a9258d4efe18b81d906354ef68649183072a45629ddc6590b6d4ee63588700a11b43d41c6908ca76f1c443898caca76b17a438053b38e221c3c6e753418dba19a42ca85e126814ec62c785911bc94ebe20e847708cd4eae15c9368a4671b343678dac86633f9414c912e865f0cc419745a9a46616a29d2c6610cb22f7a9c1d36d0b19034e21980d301514db628593a4a667058c0b08704865f0cbc045531780ae016418f41398dbe0cc409c8318a51b19a49bb47eb8e1a1faa925d20910c143ce2c8865d0daa43ca451d333114543ce11185b69def1c349464e19a5560a8a539c70d2495264636286350e431c3439049358b2a3862433c6d91ccd01b643380490e161abc0368ef70d621654940936d1cce43cc9268f248e731084906422d8086011c147406d90ce012438586af27563bdc39a806d004201ec9269281045a0de470c912f0e7224c448789350c6a1b14457c3571d451ce639c83571322088c4a447398cc21c349c186d104461ce453988af0c6a4c5a9c1c95d0d8a4e0a9d5d39d00da01ec0109281045a3864024870b21e61b64733936d86ee074c0e3936ca74f1b5c3f7536d808a))) (q (ReplayFast.packedGroup 6 0x107c93155c783f24a22ae2c2590bed570e35a82deab8308543238288ab7f217c44255bda4124ac2addc2cb02520b82adcc291051a082c1398038ab6f17442cf55b58d661c1aad9c6df065a49d2ad8d2b90e6d4f661d793d8ab5f05a428755ad831a1294a2f55ab8c8e5242a56c71b29594e56363871e861756ac0b18141272a135c18586f2ab57045408b86f38de61b0aad4c1432b4f045c08a86c2ab4b005c0078461018e0f54ad1c80f0f25566eacd8766ab43183c30e845488b7525c2fb445388b61854229559f85a609d41a9559d8c8e16aaacdc7a102615666074803b009e04143bc55978c2e18a422b47d1896a0e7c1db42b58eea1f4415a559586ca0d741b08bfaab2702240418671057556461db87f70f11563ea75850eab1b0224042850ea9d70214a75401582620054112558b8f1a56269c080acab0f0aec12d825d0e11561612d82baab0714bca35558188220fcaabfc60f0c3a115aabec14d24e155ee8b1915907064532abcc1072a7955de9bd80c4aaeb024c3b0557383520a3a95ec631257955c61ff8776aadf022415d5533858a54caab6c6150c520a2218ec243007e013c0a69326862b0c7435a8314aad7055408284c7026955a626c850eaacf193422c556587960f0c287802b0be24db2ab0c8710ef95516aa29560aac704643615561a1a21024865555f8242557600780acaab719142d5555986120bf43615557861a1b0a3c3c7c70f0d55463c180acaa8b5544aa290ccaaab169c1e35553820e048a050c0a101b1554620390caaa9f4e7c091554d820a048c3ca87a111151f2611387bf8f921efaaa5c3a1253a177c1e3553f811e54faaa4d3810f19551e323862b04fa16aaa7dc12129f604ca064c08f019154fe063953f0f19551637c90d2aa8704240bc81332a831e943d8553fa70202baa9ec091015a05e43d6877eaa77026c07a80d6a67b4824920933caa731afc358831aaa6f1c4ca9b88650fe222dc99e55378d421aa4a9ad2b1244348841a152bda57a1c7aa7bd2f329ed54ce36f8316aa63071ca97c0ff24a554b60a5951b02121e3c3d281329c3f03c40738e1ea6530124994552ba64e01ac3d3880f026a005c1ea473f880e15cc078873eaa53109ca93c535289536b664e83571b59549624f849b1ae1548e2fc92b0aa4320f42cf551f8d4a0d0aa8ec1090261546e04980c6aa33101c7a555178f8e1dd2a8ac3010289176e3ba87dd0bb5544e24f849b1ae5544603f80d4aa1f0994152529d881a4a72a86c1f50409542e1e38450aa131b14978550785fe51e2a82d30d246215e2a81c49b097954060af8144a9ff03dc06d54fd824253ee9cf87a2a9f30aac055828ca9ef19b431554f58cc24ac2a79c47719f1206640c8810a9e3091499354ef8c6e52caa76c7850f3553ae03f82baa9d30ea425754e7883e111aa72d327108613faa5ec6df2979538e367873aa9c318e439254df82260502a6ec6a30c06144aa6dc32d2991536645c88ab261a1cec2fc94d78d321c7aa6acc8108ee31baa69c6e506e21d32452c3571149534616686c2a88313cca20522b8cc248aaa67c66d0dce0fac2e254cd8c160d22a65c6612619532616282e0a98f030c15254c5a5ba530e45594c18d8e1c8a44ec89d0e5d52fe167822ea97b0cb438254bb8bfe1c82a5cc2c5065a0b7aa5bc0e90165526e1b882cd0dca526c3a654b5893a1452a59c3b50b4952c610a82e4a95f0dfc90b54ad858e4f1c93c54ab84e2193493386bf06a552a612a82baa94f10843318468a94b4bcc31554a38e3e1f6c39d54a1a78e0d4aa4fc6070a25527631c8d0ca937187c1a65499813600e2a4bc6db0b99525631c93faa927057409f5491842a16aaa47d2c921e54d0e9a182f4a91b164436a889284ef09dc1a8548b8cc621e2a44c5cf0b8d521e3bd88a0a90b1ddc3c75483844644ba981c49b26055206314828ca8ff127c24e8d64868b0afc1a2547d82c60512a3dc4270acd51e61288232913b183c30b889ca8ef0b1c1705475a73e1dcaa39c2150c8e16baa38c645078d51be36393e9251e4a2aa36c18d259d51ae215944aa8d30634a2f54678c961ccaa32c49b0971518e36784f50e7648c42bb546184e20d32a2fc42b0a5e14aaa2ec2c70d85516e36384f50e46228c2bb54598c9a030422d46bb8d76124aa2bc8b30ed21c7aa2ac6350d8a1c7aa29c5390e6551461389278a89f082c1445443893a510aa1ec6db2879512636386cf09ea51242bb544d874a0f0aa25c64d0182115a90cd2190a2617f4301871f0fb61cdaa21c6c71162486428988b32885512642c88570ed24824a23c71f0bf21cdaa22d2090a26510e3018736a883173c380543f8b9e0f342e2543d8bbe4b9aa1bd2dd0a294b9e2e285cb0c1e4b9ca1b9288a8771f6c3905439906622aaa1bc1f90b5550d61d083eca8674fa423b93dfa7be22aaa18c72126720d12a17c63709ea1b2424d942d876a12e421f942b902a20c29f8c6e10bca50a438045338a664fc2a14c66b0dc2103c20b85c4a84f07bc2c654258c6a4b5aa11d0e721c211847e4542184a64a22a0fc1ff251150769688512a8371b1c9f45419876e1fdc03554178c861cb2a0ac40f08221c02a09d20508e516a62f785a8878319141e09238a823190c91c5351876a4d42a07c09f01a95036089940b82c204faa04c25f0bed501e1388352a677) (q (ReplayFast.packedGroup 6 0x59be774838b1df159ae2638e6290bf217c4365667a1ae08ba768d6531da20e54773565387220e4c7674ee987220e1c77456339e3215cc78a561d813e4b1aa96c0e32a593c8673d85731cf139b6b19864b0e5e1d3c3ac875b0c4608b439985930b2e14e429883c91cda594c1478f21033e0b74094961cac6f015c02c9538ac3b095431086232cce13cc37c966b258e58dcb0e966f1e1158de30c862100aa016c23985930b2e0f242ca963713b6283c5098a1b08fe17447a556378c32188402a805b08e6164cb40963713d659f4524568193e6272c527967f88ee57ae24e95eaac6f1864310805500b611ccb1b89b7134e59f624e847f2bd559aeb2680a8acd301bc15d56678d62164c2ca8707271a020c15d4f2183be1afc2ca81ab05c2536c37d86fd066a4944b3396692cd64b1c0c4817f1e4159ae0c2817d1e430dec7909599ab322bc41ad8adaab330d7cb354f21acda38dc7908e091e1e3c6475e8e55080a12d4acc566b86c62b12b34c6b10c32188435e805500b611cc2788564accf015c08992c702fe04fab29c5930b2e0f2473686bf0352592e13f82e49cdb188c1468289034202dc0d496691cd93ade0718e249cdb1afc17083210df61bf4b3396452cda3d44b358e6d1daa39d476080ef020e0144b254e6dacda593cb358eb71cf639b473784b500a203bcb294eb7820e0e4c75b8ed900a2590c0f1964aac67192c39986232c66069c146963301fe192c399872f0eb2188c0d394a9051d59ee904873aacf319d474c56599c5e055474d56338c961cbc3ac8623045a1ccc2c985950b32165c29c83c91d260104b3c8783270258cc0cf81a9051e0a346fe825505ba04a4744822f1d0a014411e967b0df23a7c20296590ee6053472580572c9a4f02b3dce8900823a6c201815b0eee03b474c5633acf21e0c3cc85930b2e0f2435f8e2f05c21bf474d963302aa0492b3cc5930b2e0f2474996792cf606846fe96771d3159ee35f81ab016e0b9413f96691d0e3a14028823b1c5e39a408385930b2e0f2474986bf05c21bec37e8e9f1d3610140aa964b01e63a62b3cc623033e06a4734828f051a37f412a80912cb202b2b3bc43d01da02cab3ac149020a04c2b39c7ff073559c63c181e10eed59be1c88ef2acb3037c15d551790aa213a7a8d6591e6210047a54eb3aa2e3d44759566d82b20544720566b872638cab34c623045a1af435f85950b32016486b8231258e0b84182811caccf593c2ca85991e123b447738e711c6a3bf412480ef04ae0544083840502421e6c9938051009e3aec7299665860a08c2b31c0f501360352b30c0e92cbf0244056565d81e603947125517848a08fc7524209aa2e0822b2dc041007e3aa2b2cc409080a3caa420c1f510813bfe2d98efeaca7594c3b9565781d203c470756558eee1dcc3c1955fa73e557ab29d39f0249594622783c8ac9f00f40208e3aac9b03e415d564b807a4f32b24cf4b0ae63d5a710c051009a3882b23c09b01b15916b228edd04763b22b22c249047e3adab14c40f2c51590e083886eac830384993527b81d20244056927b03c958fe2ce8e92ac7b052c0994e5b80a6013c72d563b9d3a58e67a485731ea958de24383b51e5558d679984b51eb158ce74984b51d3558c624f8514ac5f0ae4349562d8b26165c1e3562b8b261654a04938d2c351f763ee8774ac5316542cb84d907e1589e90f8342ac4b3d647a785731d41588e2c985951b0636342e88d88ac43164c2ca807500e617dab0fc1bd06313a9e753859d1dd558762c9859514c229742e88a62a82b1ac4a0a5599847e5662b0dcea11dea0e547705619849e08bab0ac5930b2a021c04285f6830f062c0c38038861b013c1868fbc9c57058c270814289df0e841e3430d80a23f440298feb1c5638a4277816309c2103c1868143006a569c2e183f0861b015c189830d060a1c0c2df93ca89df13bc7e480511fa2014c7f596152c1e01447e880531fd638ac7149619006a00cc08a823109ce02241f8561982be01447e880531fd638ac7148143027e139c0df81ff1fca08c412782511fae0e247ec561580a258547e856138cd20aea277c0531fd638ac714961909ce584c0298feb00a2583c7e844e789ce13bc361561980a23f44b0c80531fd60c340ff960f0461586612782511fae0e547ec56178f6e4e7c090561380a23f440298feb2c2a4974b0981610e11585618983050e09584e0a1925d00661c24b08c2510461583e2df85c30e01555e93b9557027d58362e694210b89582e243847f170d582632283bf0b5d581e07e8454ac0b1bc436156038c7e0eec22a52cf831a14bc9675601893e1462affc6d1256157f633285e10d1957ee0e9856aabf31e443d955f78c7a1cbaafac6df06314866367849f2431525628c92dd11724f5234bd49527751a5634b860f0d29227e2c8889eabe7057c0a055f18d82146c293920306a957be9478518abdb1c7c9479354abd721249aa55e980664a22af3d0a721960e2485a55e582c20512af1c527259d534636f94d0abc3107423252658b2a4992a68c71b29a1577e1178316869b0b341a64e498bba3922aeec7bd109d576e40b8868abb310541e555d78bbe1c1aaead3552ba74b744558724a4030f4c9004a25944a0e5aae8c7170dca573e16286c2ab9b194c31984870ced572e2e782ab0cf1572637486c2a4c7) (ReplayFast.packedGroup 6 0x5e8613282bf2f3f088c3f1c2f505461f643f1579d842e0a8aa27c26f289d5e6ebcd835f06b630b2bcdcc9506c62faabccc10b02815e5e06081eb03615e56368920924824ac43029336af2718d436285a0ae33195cb8c57918c8214d4060887f08ae082c966556788560304ab3578f84e20b1c43f820b04e24c4c43f864d04aa0aec023806f269a5c8abc6c03707525d6a100c20b04015e2e1bf83792f130604bc3c2c7280d4f66060959708a64f6443f578585ce55b4143819d0a555e0e320978184e20a2270cc2231c325dbabbfc35704ca264499c9336aefb1d54bbdc6d90e995de61ab8721114249041af86d1266e1814a1d575591421814baa434d84e20d32bbbc41107d94cae157932aaeeb19742e89718aee714b4a3653098c8210c498457718c6e18bc675543ba8764ac2bb7c5d121e55db61669406aacb104cab254f78b2a53daa50c71b294148463879210aeb31894bac54578c62515a001c3fd0005019e0788066aa9f0554aa740b1847202c23e7c23f0f9d59a60399668a4fb054493e55478b26551a39fc1590e7d4f1e38d93c6a797016c9e5487b8c6621ea3b5c6610ed55d76368975ca8cb1b1ca3257198c625c62b62c1092d89572696f95c8ab4b039cad255e38a36578a9a8c6c926a15d6e335975aabff194caff47518c7a1d42bb5c1532d255aae07396aaaed303ac05756a5880a5a92bb3c5932b9d5ace20696b28f0f053c3c356a181ce5a82bb2c14b24f55a0607c9680acdf0c84b37576382a2048aa9fc0e12a7d1f461fe87d0aa971054aa557618c8a514ab82c42d2e090c0e0ae8302aa1b08e4a8656038852580aa99c32d2a65227e32d889e9c9318ec72440c981c20322a8ac1612a294fde36693f6912b1b3444a488b8292222a3c5c6cd0f1521f6389887c90c70e94431488f8dca223a299c75b0a650c36026830c89df1034277564781ea591abafc4132c5950d620694348d5f184c35753d783f24f5a1f7c40d07dd5d761b487f525355d6e370960ca423164490892ecaeb3558c0538194a8af515caff572f85965cba9a6d2cd269a06141a94a078c5a281c6bc86330c623394a298d7a940f5d3c6bd8a09140e18d431c8d752c1233923a8c7510e595d5e0f481e701155d569208342ac13085443f960904e609bc01c82cb02520b92ba9c75924915d46b6685c4ae9f1d6491e574d9be24ac2ba5c5f90bfe54d2ba4c6e90b995d1e34c8722ae8b17a4ad5535784b64d5aba1d59f25111f7e44887df05e954ae1e1955b078d001637385ca8007014c263952b000a000c3d38134ae83022404392890066050ab9fc04f029e1dda051c0890106584a050c0f901b20284051573d8db617129f7c1d127dd5cee0ad8776ae73190434843b78082200c3bb800d076d5cde07c940eae6b4e04b79573380560f1ab98c60f0c3e0a22052c0a7014a18aab97c2c900715cb626c8566ae5719a4213863f0c555ca631c841f087d5c9e3718e66a8bb1c6ca2e572585920b2c9795723a80e499cb90c189030a4b1ab8fc0f924095c7620e843eae374aec33d5719855e19e2b8bc6b30e095b56a8d81092da95c5632b82a4ae2716443288878ae235c3c58685611a695c3e2a785470a962c22321c6430e655c3645d930ca8e351c422b570b91521ef42d255b78c5e56dab84c0f727dd5c1eb4596950a555c1605d970384e602a244cc26511315c0633285c4adff06ec29556fda4ee5a2c36156fb89d60502b7cc161060204fa142c79f108e140a13ec28504f95bde9c096c8adeb1e3c7cb55638236558ab79c08f01c202bab78c1f504495bbe0208401264d5bb6207808aad57024cb5556eb807603c40a5804f2dd31dccb73d3812cc15b963db81e4adc7161c0f84843a64e210c28056e1901e01aab6fc43b015d5b7699396db8f760792b6cc6ef2b4d4f4e207816d09b24f4ab6bc783015e3d0621d83c2852302440768f412d3d0a1e1438617052109f613e862aadab48bc09855c980664a2411782d12b91553e27f954f107d585eb0b81e4ada710541e356d183520a32b67c08f01595b361d0840d07855b2e209850ead3f03b4b4f56c9812202bab63c3fb07a95b160a593a302655b0e0dd81f0ad83023c07080c6ad7f569c0a048678ea6219a3c9c40f07d90c0e08581d502810be618182f90d85019e3c9937b10561ed4248806703c9241e4848907011555c60299570803f007c013808a803b0074012808aad7b0b5c361569d839a5a72aafd3812abd5aeead39690ad730e8c1e256b78dba1b6c1f856b585b21b0ab59c3a1253a0fb4b58c66d0b8d5abe0a89552ad3b1374b4e5555882a5552b56c2a101895aae23080c6ad530c3c93f4779807a1de2b53c03d02aa101c3bc56a5873e16cc1eb56a3839e503ab50c08f2d3f10f4057562f8c8258bab4ec16329bd5a6e3d98785015d5a661d283c8ad2f18ec4ea5695839a537a3c3c4c7026502c605887872a195a4e0838120ad23058c26e81408f9f01441ff85b30eea1f3c113568f807e053c027840b29e15a360a58109274604c2b45c4e5022e0502b44c3f307ea020c01880d8ad0f11bc1f652478106491a103c23903ea081ab42c25f04ae16aaaa6c1492a9900164059327000a0f5222cc63f08b149f60f2927d02455a0e206846f28695a06117802f01b13e5e04980c49f2b3e541c8838b1f313e567ca83871f2d)))) (q (q (ReplayFast.packedGroup 6 0x5c432b9871af2e2e5a339c66d0b8909a6c4497cf14aa1d54c38835d04d2107c5e54269865a0d74363863106ae1c8445486730b1e09a2c38d889058a5f3c363863114aa0d5c39088a90f7a1d54c47841f30e1623e52a97cf06ae1b1c318872111424904304988911521d54386826931220994c475891a48218244328657311f0cb4339c2c528022f6a134c8150f7a18c4363870d26420ed4134843f0ce62192c44ca550eaa62241ad835d16dd622652a97cf06ae1d54bc5988884d309aca599321076a175c1348447087e1f0c2459550b11b5cbc361588b82b249eac44c57f2341621e363870d09364aaa304c6090d520d0ac30c49b30c15e763aa8a552f3a62061ae8ac2af3b6204be786c70c6229541ab872111521f6419b875506fa2b0ca998265055e195cbce5885840652cac40d7cf0eaa29541ab86c70c621c844508adb24824cdc1328ac294ab62042a18a54b10715fc2c390c494ab29543aa8af0b10329543aa9881195d61f62e7987cb1035f3c36386310e3e22849878a550eaa2bc439c97b38a9a321252ad7b314a961fe36f832d0e0d61f61908706b0f360dc8a443b98b3a0ee2bd9c7552f6561a620496dcb0c7310c1b08bcaaf670d649a7834d2f6529563aa8a552f9e15fc3189879195e150c29f9869190a0df4c3158798d8e1c7c450930f25164834639841b289561ce204877694ab61cc2c3857f0eaa2954138818d1136567c0d89407085610dc21a804305aa276401c4a55b0e615fc3aa827130f2296452a8d09289661ee43f820b269961e6be786c70c621c7c450930f296a61de0b89786b0e75f3c3aa9877059a09c436386310e3e2284987928b280e4a7cc3958778eaa619ac3ac3b52e3961ce0c68b3eb0e30cb4a5c9401040652cc6e2586faf1649e2c36d529175155d607384912aea208a153c051009a0a9ac35c6b50e0d61a6c1c8c72b0cf5e2ca2858658cc62192c31c47923995fb6a8d81572fd9618636b87eeb0bf016402d85cc844b08943e687a6b0bb229c391585b893a5f72c2cc41f0889615e0c69786b06f60dc8af5385a70a1242c2ac1f90635614e0fc822eb0a30e4c8ae578fb01e5e3ac27d5ab17894dfe9bf81e4b09b0e241ca90ceb09753f40985841ab5632eab0bc10702a2585ac1ec03d00821302401c82710060ee2be7c75d2f9d5fb62049484af9f1d54c1e97ed0eb65f3c6e798398856549abe7c755307a5fb43ad8aa9154a5f3cc1c96091bda2f942c7862f093a54a46ae84210caa1c4c132860d16b24b74bcb983f82e21462955c591255560f63ad8df4b07711e4b8e57ed8eaa60fcc1e858b0a5a14dc6e787551a465f3cc1c97ed30754fae9f585a4afdb18cc20f871304ca195cc208633083e12742c786c9076a6124bf68879106205c440884c129ce047c05581aab07b1d6cc1e5849876a1b242c7841f0c661ef440a8865264219cc21f583d8eaa5f3cc1c983f1a4660f46e7854316b1611e21b84352e5e00e4c22c20b05bd610e37896b4b07b60ec20f86330e26099432b983d308337b4ad585cf0bbe19e46f99713110560f6389858f0d920ed4c1e97ecb07f1d54157983ab07b12740b88b5903d606c40d780ab023e539ca15d42b098160ee3ad8be4b0731d6c6665837871642aac1ac35d04ca0d1ac19c871113d60c6060959726210d161ad8344b05f1994b9c582dabb6539ac15c4b9305320cc35658278b22196c4325825894a1b0ac11c65b10f149b6a3995ab042a52c4a009685082a0a1c05e926c85a30b4401c58218dd2172ac0fc5190c160d1ac08c655302160761e38452a8a71924a29581b875e047c2605819871e0e54863581781e25b12c0ac3af08a1604e9f584c0b02311e433b55bfab7e19da955c6d3112516de15192ab0b6d52263ec8855054619e410b9488b01f14d4060957e944b09941578a2506855e5e29a9796b01b173cad5420185920802c05c66b0dc2171ac04c26110c9601e20983c29087055442157ed883e5fb2100c26f0401601630a8629051d600e1d297faaf5b5eb40ca5801808e010c14357ff832a04340da433b8676224abfcc5af2ff216aabb3d4732b565d9cbfec3a52ff15feea3995ab2ff310541e157f78c6618bc68a57f5806a0652bf9d56303295fc61c98385219d5fbe20e8446afdb4a8c8a157eb833a0a3abf4c20b051d5f3e3aa97ceafcf0674bf2c2dd050d5be608996f8afc7316c1578b6cafc32d541578ac0afbf14d406081b4afbb108428c53198caa4c62886c22322195f6e5a88ad904462b02be7c75b2f9e5e1abecc8550cf55f5e8aa9149072242aabe8c6c9076a5f448a1c49d22855f561638352a2f71ef440a93daa287107c28c50b3a2f6450c1c990b2afa71dec43057d1abba1692be7c18116b15f36307861d08a15f2e1d183c8af93104c1e357c78cae19e2be2c5df2f871b6c2e352298c8a48e491485aaaf83083c01c57bf87460f0abdec37f069d5eee035882b092116b62d585ad081a0e8432283c2af73016c1f48038a827094411751478ba237ca41ac835110542de30f86230c52504a854d0b707120e2c85450b7a28e0e3485b57b7893a1462bdac3ab095d5ece561836115b55ec60c08350a2a7454c1c390a8af5f114c22b804925995eb601884aeaf571c4424e8890a453083c91457a98eaa2d62bd3d2c3093e507445957a590f2220abd1c6410d25) (q (ReplayFast.packedGroup 6 0x20f4a2a59718c7e1a4aa5dc357297565be20f8864b2db127c9d354bba43e1da4a5d9336b0471c44c11596b8e2a573ab88c40507715c3eb879710ab4b0fecad258ab8c7662aacb4c6cf324d53be36494eeb2cf18fcc5353218d924c82bfbc6312fed6576298818d32ba226aacdc0512b35527e31b9960a543099495093788bf71274a4f87210bf617f4449884d241962663709898b2cb115c229957f08525b4c99145ada7ae16b2268c053009e1342cb1c49d0936366acb0c3b52e39657e45488152e39491620e9244ae3b11dcb8e595d8c2a1ccacadc85532ad656642c8574a6734ce49bc59578caa11fc33b59558ca219daaa1c0932a85654e0608286a8230ebc2e79410b2a34c3c39c54fb829253eabc7c58f0b22370cbc78dc8a9f70414a7d594f84ca0d0a98cc633263165360c19914b29709bc94454cda43e4b44a6640d181a20402ca4c66908e5651e3539396b28b11fc33d5943890e18cc33d59418ca619daaf0c4772bc162ae33298aaa94b19a4a52593f901e0f5aae5d5ab2b965702a66d4cd0a3164f62c7863732771c4c330826510c9641615f8713320964e6904930ab20b1274c82593788fe121c66b593582e262dac99d3ff256164c6c629926b25f48bc7cb592da5624bb432f8d56b2574d1445d87f325ba127c95886030a3164a623f8574b24f197c95859218cc26482c64c2bf06d26322c92d5ab1b4d648e13c82810c55648632f8ba6b23f0b740da45c98cca1722c8ec5912ac243cac8dc87121e560ae2c783b5305522663308898841f2b7ca678aea8277191491c83bf0b56083c91493c52e5e04a40be813b0239646605c842d08ad645e0ae8142af8318ecbe05885ae9650eaa91c49d2a4556f613287ea8d1f190434747eb8fd60d0aa91d5230bf61804ade871eaf0b6214bc259158a5e62dac89c6310e3d521e2c7948728a964461f283acb21f194c32f8d48adc3015c02a81dca5cf48e4b6692e6ad8f5b84b634d91893a126c6c8590d883a19dca1f8464a93f229c4508893261e527ac85d3e932131f6c9ea54578ca6515ac83c26531ed64169a498cd116a1804449590384a608caa91c70d1122224c45988a72a4564064448df1258563fe32992c2b19b1c4439b88b5319a22ca339c6e90ce554d61b5866104ca54d2c7ecdf10a2963ee449884d0a2563e625e933f0a2563de331841d10f161962109864b1eb1b94c79c74d0cde159ac78c61f051963be31d9238b1db229c41784bcaa47548c38f58eb86d653d2ab3c52f2acd63a694794b4b1cf18bc43258e587921062b40c24f2d01035e07b80d6b1c7343c6a584791bb96386166818d280d0b4616782d0b1bf0d5c5a258dd86be4872c6dc629086a10dc1168038b1b314c4a3346e38dc61b0ac6bd0a9230d5f06bfc97c0a46b063429892350e8e1cc2bdec18d058e1554bde58d58c5214aac69c047008a0b92bccc15d2f310fae1f586e70cda5832c09c36529e9484632c9210b0134ffc39d57518cca5d42971c5910cba088c97153db902a1ef42c7863730124f6a965d2cb25155f3e32397ceaea31774ba89238a96718dcc0994b2b1a34b7494558cf9be21ce254fca9f280d633644992d1293d632e3348690b1935d2cbbc58bf8cc262fac63c6530c6250eaaded5bd114163166f89354b1875eac45958c1b17232e41b28b7ab17f197c5cf58bda37246ac25a901eb1771054b1658b986be0d745ea58b7818206c2c5ac0e32d19608e2c88421304562ce0c69216aadf020cab758b18302159a901c18d240562be1ba86e50e9962b637283751ccd62ae2ee8690b153126c9d35711ae222c342ae8b2aae23158cb8858a7884e1152c52c427289561ee163827130f65c8ac51c6391a155f6623f86552fb162863a381dcb09704140a4984ab13f5ee4b06589d86ea1fb2c4dc16d03e10cae162812b06560b82c4cc66b0b895f1e15797c6b12f104c1e55245a48a5c72c4ac85510b5624e15786570cf55fe602480470b5d5f06be097f8b12305c408f81df0355623e1b9934eb113173ca675885850e06a41735351893a4d42c38c391219d61b6157865725f9019e3ae8066b0c30b14a00581f8856115ac0dc82f09714df6375937caf9f08542d7981b29615e3e2ee95aa953f06041bf4a5584e24a7c59f434781da5952033d7cf00ce1d5454f8347307229529d3c3570e1a0d6c15f93a6aee749043044a5599960d5c3638d210e4622a4bb98c5d0f7a18e43638a54aee70d5c1ad8be30a7a36c25f1c2bf0d8e618254fc3470eaa019c54f8aa12ee50d1e0338755068e5f3c6e6978f19962f8c36383570e4622845ab9241261e348424e981f2f3b05c4bcb578f8eaa019c1a3978f1a412f8e1ae8be2868f019c3aa97cf0d8e18e438f88a90f7a0d1c52ac2c5065a5004a5c98851bd50d1e03387552f9e1b1c6e686390e3e2284987914302e25e1c66583572482317499b826517c509a636e82c72941019e03385432f39019e03397cf0eaa29541ab86c70c621c84450930f04d20d745cb8bcb0e7261b2033c5712f9e18c452a83570d8e1c8445487d910aa22b43ff979d04d2622445092410c160d1c04c806702e21d54c3840678c06182c15782a5073219ec071845f00ce031ac44c2692f3a5f3c363863114aa0d5c39088a1261e1d54c448265241a2f2ac44c3570c621c8445092410c1222a4386834710ca) (ReplayFast.packedGroup 6 0x1b24c155a1188ee47e2d07c42111023b367669a06b41b0584b4a593fb27e01aacfec65d33f9682e3308ef6b2570c5c0e5831a84ef0354a078276a99b127cc9594cd069222cc30292b0b3a7674c45b5a098b9e227ad03c6d30b71623638c8621086e6232c73c58f31cd210e0768842aee70d748b152ab893e1c4c955834130451fbe389872111522284bb999b68d53163c31a92e113211126353869b0d421aa43f74441889217f42205a05817a0a1acecd9d911415de6a0d883d29dd488636297789def3bdcd02869f2441681695886991ded57fe1b495feb4074d2c1175a018c621c82cffd2dd1172214c9a299c2b3fb0d9c9bc822326be0a8ac42d3d72512094416f42d385a609d41aa45b98cb616e2c12c09d0071542631a9508a5df1c64c1247f58d561a8c1b587f525dd5d5635586a30d3a0d5c1af974b310a5d5439059fb808e011417159f983025f52cfbc4870c66624a2d6c6e10cd662642d685c6a4db191c936405d8f321d9402e8120b35b163ccd659f5a1ae08cacf9cacf0e722b223e4c1f50f925432cc2c051330967c63ab8e66b3df199c9914cb38c6a11dc6595325825a4c92cf6d91b109d67ae32e85b4abb718dcaed9320b20f1c4cc8355218c6a5484a2a59e98c6a667aceed9dd26415216453941aa5ff195ca42804d25fd679e1ab8c94b3cb093c15d5709836e5c22cf1c3cd313167861b98af4b3bf0d5c1af943aa8cb0ed4a0d943928c9677641e941ab3b70db4a2b59d9a4124bdacebc383132167561219792a88b4c3ca224df18e7237c4ba659cb86d6672ace9c7bd264167460b894aeb39f0d9455b58d58a5a6352ce6c65f0cc22dcac6ac18d31aa5f52ce5c2652455672632986611765671e1ab8990b38b0d8c42e59c386be547ace0c66106ca4c32cdfc7db261966f631a9394abb7576ccb0550389ea540acddc36b26194f6e20f865f0e724f6c42759b9a41a536696e94d8aa3f4c3439d86052a3d49161da9244b36f0994c3259b5a7f61ce29ecc53527b166b61da8637335966ce04381f0b35f126ccd757918306517aacbc0c12f2e14d4acb817d2f2166c624e83b5098153f6082814929f966be27a84b8b35b11dc92259ab883e127431b83b50e1e163c575928b26a2213c42687bd102a21944179321088e10fc32c84c1048a102407681550bb160b61da982d29dd60ee31783b53076506acd4c3570a65669e31783b5083e4a2c24389ceb20b1b44c8259a58d9e510acd1c65326194bfe1328357055e264497f82a4b34311fc9ca88a32475323e64793e8b0774b04c1d5955a64220f4390550f8ba26552a42c2af0cae1c34317858f06ae0d7413289911152228445687d910aa219492087ff254e543cc4997c7306a0e5c1cc823f01ce117c2ea951b02ae5212ccfc49d2bd960cec19884eb33b0f9cb06599b8ba2655accbc6d13191064e0c99786b31f1934cc759938c624e52947d143251e506acc8c26517b51a1e343862ab31f603cc3d4803893a229c450882f261e12e49aa920d0802124c2118802a7334e643ca598b8a6a0304cb2c64d32c966261af835725621f6ca60574d8cbe1cda444d74d111161062109840afe713bc239542f8caa195c5d453e388ee1074a1747dd8cce32ea2ecc7dd0bb12bae94595dd29dd14ce2998aeaa6eb103c1f85373855e4c6295dc6dd0e0d331e31c86a30d324f8c9cb4cc3a56a536439d92dd0d464e5a65dc63b26e532ce362871f114615e2654c64126e9327605297f2991f4aecc494c7f813e0652636c46120bd14ce65d8c8f196631fc2998c6c98ff330c654841f191e32cc5bf8c9d0a9e15346638c7f3083197cbd353cf8ca65e9a661cc8f0a8632ca647cb7f193a330c6478c7f0ac615646638ca9083e6624bd34c8f99862dfc64e93cf19524eec9878857191d4f3e6618b7f193a156c66393d511721db4647cc8f198b11dc91d4cc398da514c65dcb7f193a3314c208cb31976331c3678c8f09361b1ca2184f51952330c41688a109724fa41d7956718d9330e65d93cf198d32ee662998f1986662c31a97451975663e318998b96fe32742b1855b18fe32a424f99912bd96106c20854f198d61065bf8c9d0d9e323c2a1944319514f3e9048b7f193a1b3ccc94bf58eba4ed25bfcb7f0a9232ca5bfd98f16fe13cc64799973082331439c967f261e31b442b86493252330c3ac93ce96ff323cccb8561198e2fd42528ca90e724b7445c930b06ca2dfa5facc8f332e610466286dd0ac2331ccc585551952108439c999d109e4b7440f88b90e6e1b445fa813d09e20f34232847f3335667664799973082331436e8561198e662c2108739109e4b7440f88b90e6e1b445fa813d09e20f3423284770a7231b2ccdccc30e5b18f43ac872cb083665c2b08cc7308222849879209246e663ac20cc8f272a51543188cbb198617a4c2059998da24b2a9ffd3ff2619665e2af8c7eb32b4c3445888b2b327604c5bf59918d8e323acc7c5551951663634e871eb3172dfc3308561198d66263308b7eb30f093cca559858472210200ac7a50f960052b09c08f0189036e07c971f2c26036acc1c145027e1b74ad3535983ca4d64b3a59818826012402a80f926ad65fe8ba9019096a45a2cbec38d231965ee3cd8122a5334a648795203b2ba14c4901597980361ecc0bb4a9f953e5182cbbc49f26a965d62e79973af26))) (q (ReplayFast.packedGroup 6 0x3a2a18bc6230c220a2a0fac0b503ea0c5c3f44ef5816e0a3a18bc3171d3e1a2c7504317a44a0e44779868b1de902d62ca8599016a586418b52259e121a2c7854317816a54e4b1b86b10c32188431186bf0c220c5c0df837d045a5c8a05ac0b51da3184431182889d4f094c11747cf82da1c1205ac32b0fd21ac43e787050e0e1a2c2f980472c6e1afc170812901691f3e02396370fd21ac43e787030eba3b423e7c0472c6e1ac430c86110be617d437c962f0d26022c999953883eb48943f486b10b9e0cb4381875d0e0e58dc30c86110d2254e40b187cf09c23a94baf81f49d4b011c12a935a83eb186430885cf0fd21a4433885950b32586475385cf1ea254e417486b10d7e0c5c75281f489c316542cb84e107e13a9607f9a448f9f1ac42e7832d0e0e186430887e90d2254e40b192250e061d7433882e90b2a166403e808301120fdc2838413081e577cb0c9a450f9e07d475347cf8b2a1664b0c95392c6e1ac435f827f05c2042cbcc830332564f020fac24b2cb6587c0ab8ea500a207d47568eab01e216cc2ec41f58b3a07d47958f2901e21f3a752cea50b3a3b02aefc6b10d7e16542cc95dea44b1fa435885cf065a1c0c3ae87072c7e164c91285071b0636a430c86110b9e1fa43489539025a16542c98de70da6375454094c1114e20e49815225865a164c3f486b10b9e1c1c30c86110d2254e40b19224b48316542cc9618a44b0adc15c935c816b4b1c30885972b7202d49124a818b262a0c54086190c421afc30883572e4633027b1cf63132168ee30c86110d1958fe2e787e90c321844b1f868caa7316542cc96192a7158fe3f485cf0eba2aa45528ed0ac3f58fc7414ed1b0fe0cb435886bf0b2a166417082df02d2587c12a827f1da20ae4117810b01160c5c283830334765e62b0fc6bf05c23a2cb0f95bb347b068c0cb93c0a28f451c6f6532f8b32165c9975a2b83ae5a42b0dc07d00ea1ac435e86bf0d6e06940cd93c88fd30cb435886bf347a5854d2096530fd21c14d158417062e0c6cb0d962b348b06fc0f8561b8d621c142c2961ab48739b43af5a378d621af435f86b7037e06e49e447e99cda1fa2b29c5930b2a3b6604180810bed1fa63af8ecf05d268dcd1e9a411db21fa43af8593347a69040338d830b9e188c3089653100e5e4c1018288aca7188c35f8611114e26441c79653051a3a240d182e09db31d7c2ca80671b111fa63af87e91d9f019c6c747e98b9e19443188679110e201c76786f91db23b5c203815b0ae2164c2e780670a0621143f4832704865e4c6c15a418b2a164cd1e9a370d621864310861104ba4e34b268411082a105c23987051cda1d7c2bf845100ce33bc69884791e914cbe0c3932eac3f05b407b86b10d7e07c40e1961eb47f19d47705a3d8d6239b438187070b061d7ad1dc1cb27813b4631186110b2a1664d1d4e8b9da23a2c744838f1d0d59e674f96791d0d68e630c86210d7e1844b915a378d621afc1969a37347268ac38283170636105cb1581bf16ad68de7369a36b477599ca9c5a398d621c0ad1bc75f346b019c6c65a339d6216747975a318c42164c308859708ae0f22b74ce931c1639d407481512dd168beadd80b7258d68b6382841727195876089961cb4571ac42c9859504a668a63829a27882e17dad12c75f3447019cb115a2180ce1d7aa56d8d32959687e31892d6b43b43bcd0cd1fd0ae647e2cebd17723b20e34877599b8c8e177c2d5595986ae1c9290ac2d124295d4e44b8727113d576e2f985f501155246111891096ff11dc4c7995893374cc4299498fa5a21da49cb869d27d1200e03a80710a1d1d46334805b00aa172621384728b37166c4bb9a1900e201d4287855f11b1166e2e4899b0b361b1c4be45c98ea268644c4807100ea13cc287897d0b9215d442c92d10e72261c2aa88d88b9311fcba989928b3713ccd0c8989286625d43a8859b00e2016c02c8075131e228445592090eda15dc2ba80f108fe264c2f485c90a1e25f429988032662261c2a989a0931f191438f8631132617a4a484751931e1d444cd8b7f00b224d429995db0ea61b14d0c898909e650cc4ba99ef0b9e656c436889f1302154c4c399e912f9656e3b49454abb718d44d0933111661da49ca897c96ff263c3a8899b0c6a1c342c79a191312016c02c80551326195423f8b7f1342464429986db0b96173c37c99571fde47b489b8911110a118c14e920ea32318d499885d132b622da5bfda191312264c23f87511336263c31a807300ea686c29985f70ba2655c8fd88850e8e1bf43b491cf33ae46423a8c98f34322624039807516fe2684d0d85330e9e1d444c985f708fe17448fd4751b43226243a7863d0ea2199c34685cf12fa576c29c897496ff263cd0e88d93432666c02d80590aaa261c4be86f91be200143668b7eb337262402d805913024f5437c87590dde22dc2e5899310aa14cc317999ab43b23644c79a1900e201d4279850f12fa15544c3935127ba25d2d0dc66b0dc2617ad0cda1b343225dad0dc8d90a9e15242a189a1130261044c35a198a9a2362d0bc6690c2a1a32d0ac5e12e7938ae2078e2b09c2684e01a83ecaddb094494449f193e627c401c45ad8bbe16b2a49c393071a469243ac10b29251f9602d96ec8edf198c15f835b0dae088cd03886d10ea487c3b787e526f24ab695692a6b057) (q (ReplayFast.packedGroup 6 0x1f0408f803d0d7a1afc2cc85972cb63b040289a232b123b5411d9a251d2605441c68f0f056a0a6471180551e623ccc02180f5013600e472980d49e673cc4d12965b1d82562476a823b00a264ac01e96e89e63562476a965b1d8200f402884e10f82688c11d9a251d260544795838d1e1e0ad414c8e231e62073c875845d0e7e3cb437e8f32856b3cac798992b05693cc67988f32b44b13843e0965b1d82688c9c09a251c16069c7975a25acbe39d40cd8f2eab1368b47119a251c16023c27087c12cb63b04d119588b44b09fcd125635820e58d2d16d65b1d8213843e09a231d5201542709381008e09fc705955f2cbe052473a961d1cb1689627087c12cb63aa47605a239e5603cc0768ed51c1609fc754d50d1d51596e12892de9c6b0ba4b3a44e18f461384b2d834689c3047c01e8ec100a2138472c81491c6a64ac3b98f2b01da382c35f80f32c963b52cf3c4c5111564aec958f2ab2ab0384b09592b880e3d4437f8f2c89c31384787832d32561d1c799592b83b20dfa270c4e11daa0e1477e4f318cea1bec7985723837a07c2270cf331d82014401e86fb09c23cc437e823f1e5a05543b98f2b0d7e03c40768e931c165c2e13f9254acdf03b43b94e35847e38d4798565b860a0ba4b3a8e58ac9f014411f87729c6b1bec799419180ae042c0c881bd268d13862c9859507ee1384b1c8f3089c30fdc71a83ff09c23ca2b1fc6bf05c14f3608293ccac73097434585f6ac6b054409052bf868e587c77583951da93bd60bf92c696b70d8c5ad4ee78b2a166415082351d812fee31186111de925be774966f1dcd06460229a3c816b02d40c8836103220d6495f8ac2831f0d6c57840b5816a2dbc05a896d12de06441ac86230d7e56541aa818f15b50646b1c8bfb016a06444b6896f0c221cbcb1a8c5eac733c2c5fdcbfb016a0644b1f85cf016a165462c859318aa1b14cb982031da20aac3458c5d0ca24af25fdc0b50b2a064462c859318aa58e42e88c5d0eb202d40c8896d12de68e405a819118be2fec1ab83791df158e605a81912c7258fe7368c5eac7302d40c8896d12de3c24b1ac35734722feab19d6331d1d588e35885930b2a68b4381561f8b2a166412782309d7701142cc8597013e043401c4e5383aa0472549c253046106465498ef9032202d41bc41919526064405a86bf0c460d4c7738e530b2a67ec16f82e1031e494475d4e5380ae01647294ebd8d7e67ecd174a939526251435f8a930c463af41a9961f06ae2e12b0fce6d15262f9275ec1910d7e0b843088ebd033e1ccc5f24ebd83221afccfd83572e422e1275dc8751ca52a4e05a85950b3208d454983791d7a088cb0f8ef906ae39b46f94a938d7e501c2ca8599016a08d40c88a931d723af41bf81b91d760e447424a93816a165475a822315265c82729ce5305e23aeab0fc53304462e12aefc6d50cba0d9cbd055738a9221d2a93c6c527c95466a938f36a7174e2c74a4285850a102c2048f44850b54647ab41918b2606442cb83c9050a188c43f55279e9616cc762538b9d0a16cc74f4eff88760f22142c1912ebe0a14b114ecb810e58b2142c191050a164c31085972a4e0f22142c0b51cda080c0c883af068e16543af8335050a2a046f98c5f17ca088c1b0961f1d792a0631a86c52e165152142c59304ae39b40c880b5068e577c2ca8a831bce37b477f8a81081a0a147844e35880a102c79643478b2a1664b084191abbe1ac4ab9870103220b740c8938b2ae63b2c2c98f050352068cd198e9d2c7237520c8c6bf05ca55cc0c887591d96577c05a86210c221654928965b04fe3d4422a83471b1230b45db8cef044658d476243478c42184422a9723068e38d471d4347ac9e38d47608f2d1e56014411f8155068d38d671a80b50d7e0ed454f963eae47382c70884b51bf5596e30c86112bbe1a440c84e358b2637b46c18a811c6958fe6918cef18e60d5c71a538b83221d749c55623abbe4ee2ab9c6fd27170644aef9a3a9d97577c7b286fd2c464e2c03e80751d96577c7ab8f311e124d6c16e9572a6b7188c35f861105ca4d6c14756238c46184412b825b05114e2eaef8f311eae06447658595016a166411895df1d924e2c31186111e1208b477f81672ae7391425a8d8f3472679a9c5c0b50b2a3ad277fc6110c4608b430c808b05725ce2765d5df1eca1d640c84eb592de2a541118944850b3bfc75d4191832239b416e95df1d6a3cc47228f650ebe1bf42b88f570806055425a828502493ad60c88e6d008e165475a9a251d963c2c1ab8a810ba22a54d1c85329d97164c2ca91469d6b164c7368eb52c4618843088deb076a4e2c6904eb5b44a3cca0c8c1911d6a688cd214eb5abbe188c3088f5d2ae61afc17241918322165405a859904b608c4aef85931eca3ccc75a8ecb0b3a379c62a822317b50646aef85931eca3ccc75a8ee10b3a37ac1578bda831f063c0c892c69e0b188c308828e9c6b3c1477e84b51c691fa636487e89d03391cb218e80ac6b3b0421e8e00a57f02d431186bf0b32165c4a18b6f128a0d6c5c292bf06a9577eaef80b52c3f0de41bf862333f1577eaef86fb016a188c93c95951e49577e37d80b50c462dbc93c8b8506b63c9205ace6d016952de9c094b6a6b7010c05b8129258d489630c86110d221bec34947e98c6a65520fad6351c8d02d619680b503ea) (ReplayFast.packedGroup 6 0x2c47a280f1033e59b479a44978162125c0f180b1092e596c15a82851cb23a8c79481590b26165c415803d0ee601ac9c0939f101e0f2415a8e851cb202c42b98f370ae2056402486b10d7a10ec2278e0f1c5e02bcb79851f001e004c712976300aa58740e884f509e21f042b3482b8162125c2b9965b056a3a141428e591d46056419085930b2e59441e48ecb1bf6383c21d8809adee1dca24bc2b50b26165c77f82b51d0a02c42c985971e563a1415a82852cb63ca472c88091d4602c40ac83211c1a39746fd8e030ee601ac9c0882b2d92125c71e819f1ced125e70d962d1d96067c0418089092e19c433a82bb1cdd386e22e8e3f1c5a125c23086751c3638cc07c93ee9c073a8c0588159064237ec035882b1c05397677782b49c1b0a14b2d8e591d4602c40ac803d0eee37fe3dc8dfe9c07383c706849708c219c433a8df91c0603e4ac24dff83ca02c2404cea30162056419082b50092164c2cb962d079201d422796571bf61dcc03593811056124479b8e0f2d9239e405796f310123894263961d1cb937ee01e803f007637fc6fd4ea39d464afc72d4f2baca2595a794c2b50b2613bc0588f4b01e259240ac82851e7a014c7908e1500765b72790c2b51d0a3bbe2c985972ca13b5e08387789d9738fc0cf8e789cb3396415a4e2f81620ad40748f211e52024401d85930b2e55c43c18e2e9d87097c9944eab8b2a166416e8eb31d5608c426383051c9937fe6ff82dd1c093ab612582451dde0b747564ebb80ae3cca75bc1590296397a754d4af06f53a8e02980511d853a7e7978f3a9d0f3a8c15a4e859d520ad2741d37f1f2d39fe0788eb6836f076c06a40b99cfe3d2c73198171eae59ac79e40b1856a3b5c05880b91d0606dc0d19a30836f03dc0248ecb346206dcb714e8381623b5c2c582b5017258b404380f71cd307140f840b981623b5c05c82b51c4e162c0d3962d0106021cb0d81c103e102c676b80b9056a164c2cb8e1d2da602c218bc5930b2a58e2058ce9f1e563a0c122803f0b2a166474c8409062e5d7c74d80b11d0e3d940798e690f865cfc7258e8504a25992742d50d1d0939a675d8e690f063a742c985972ca20f246fe843b01225da2058c5971d3202c40768dfd0b26594474e40b19e563a0cd208e8501f20c5cbaf8e9b1d763a7c74c8409048a00fc02a80490c461afc2cc8597016237f404d80390206042c725814f2b360bcc17482f11d1e3a2412d82bb06a61d4c1bc40b181623a0a717d6df079102c673480911d0a3a8c21d80b0862f3a7c74c84091c5e4b1c6fe80ed062e54640a981551d12660474d55199e563a0cd208e8500a23a7c122803f0092164c2cb8773270254647348eff2d915466d208e8501f201542cc8597013e587401c8e4b0206566c17996a31d1d0c5e9638f2b062d4b1e02a85970b32012404d803901ea1af435f80d503ae3bd408e4f658d6213cc3834f2bacf23a7c74c85930b2e095c16e8e2f2ebe3a6c0aa8ea92ca200f42048dfd01da557cb2792df1d093aa63108ea8836f16642cb8055013606da76bc2b52ebe3b5a0dbc0390d7a1afc0de81b702393b5e15a98bb27712e860de979881730ad42c9859717423cacb69975f0172161c9dc40b9856a58b42cb85932da6021c04180752ebe0f2406182b51dae012435887070d621af435f86b724a63d940e093c9023a02e49634f659dea07c2795c59508ba0fbc74a84611d312e8615a859317423cac2778e949deb05f477a4f298b2613bc79b4ba1856a3d9474c8ba11daf068c0d29a30974362ec7a583ff0c420f3430c80c308e6165471f8f291e2a58fc0b58ba101fe3b5ca8c8ec505422e8a76bc04924be587c20982e9060a3d1472e956b0f464e04b744ba19e2a3d2c30c85930c2216543488ed705362e845d185d117493ca671f86210c32030c23985950b325974b0c95192c7e16544f780ff0092164c2cb83c91e923ca429a9a3724a5597601e8f4b009a030c76b965d04925d7c7a281550eee1e0cb74c5930b2e0f247a4843b089e5bcc7075679aebe596e3588706aa43057cd22549987fa5cea95fc305068d3d9615a83fb1e563a74c5d80e70b26165cb1683c90876113c6fe808f015e1e2441584930ce255bcb3c4f2b9e560ad2797cf55098e3982796c49b09813cae2c985971e520f240619a310a6a58b4043961b0c464c440e093469e5318840d38ea9a8963a8e2c9859707913a4e31a86c51d4539d67b29a3f1e9d39662c984ee9c77161c7a74e238d8a5482705c0570226394a3d5c1330f56211c28042b5856a38ec71184c51d523cb472c84eb1e520ff4797819f034a06a473a8e931c160564b308783271214042b98f2a9e1f03a4b624efd8d621af4773c05700b613c2760c10902653aa671184dd1cb1388e15a8e3b1c465e6472cce591e5e0ad471d819f034a39d47548e929c47388c0e081d91d263c3c1c38efc9c47396471192bf1ce9388e15a8e3b008a1ac435f810d1d7605fc0e992c71c463c3c02c93171d823b9c179890ca57f0ad471d92bf034a3cba95fce931d523cba775c05529313aa60a58109056a38ec0d48efd1c1659843c187a50f8604c41748391257e3bac76082dd1d5156261fa84189e67042c9634f31821668aa75dc0551d753b569c0965e9ca716642cb804330490ad615a811f2c7d1f0622e83d489c30924ab842b589c2))))) (q (q (q (ReplayFast.packedGroup 6 0x5ad2737c1690826143c37b86ff2d6a0b74253952a9cd763d42b44e2580a613f427a96c6954b1b7c3834a998dd613c409e856a8b6b16d4393c72708c90c6618a94bf06312a368e38fe308c2473253ec0e92d912996200840923bd287e01e803b1ed5285e32a8855103e11e4c864a0d883a195423249f785360a6489549bd9fa63f3c14b8fe290bf5e4c42f889e933f267c86983892175267e1ca997c92db0584cc149698602660a4a1c1cb2df124f601f94f092030b2c1724797829e04ca261c48708f231ea25dc4c30d3a12ea2d7c7f3268a4b7445685190b5717f439240cb8eba1a5203ec02101164d5c12e870280f718ec2f485aa80f3586418d40778042015c9d6406d81ce11840654049a39a3e8c21e91c0808b010421e84012831010e30787968047152c1f64021804201b47514021808601e403b804900f601f4a39935d00420aacc0040218086250c9ce899f06ba00841ab80231cd63892011c021273a010c4cf89432efe25b2010c5af00862a940249473004201b454c40218b5e24f4157867100ee01ec15d85af2502010c55286d914fa19c4010807b00fa25a42fb866b2c1a16bc0218aa50046158c48040238b5e010c55280450046012403e89f707da287c2a38a6508fe459480b9173096a1be48b749698b5e25a403d8021251224f40218aa530162a342e882232221265e7ea9161054244424c6cff723b60a8489f497b8c521152036c5af0ea601b24a4c9350bc21b7c3a9886705fe1c0a495c26533f9247ea4f92930e7124561119a06921f10849518738808701dc03d80431d0919163ad93f2845b18bc1b2866126564ae49764047a6ce0792021c0432e9e600432082ab045a011c1388996808f5d3c322866100860114010804700f60dac94082e7251225a419089350da25e84546490ba68a5c32322c043127a16beba78ea280874a0402189150c8a01242d7891f121e242c15f86d106d2548cab3892a8b5f010c4a485ae808724542d786710085191636386c50c8a2832021c0770086011c03d864d04e20aec1454915a73a24524aec8a12412668a48ac97b122a247ca0d88a1241225724bdc5af250225264c6897b12921b1cced498d8b5e18c44c2c35712c70dac4c2495d8b5e243caff9281121524c63b49a008b5f258c0228047240e0124a3986410b5e18e44ae89bd1262243c4c6866106ca1b14a1d86d125022522498c5af0c7249340249473045a39bc1309a0b126126f61ab897a92e71994d0a406d8c8201b22d7c0470092258c32085af142e24544de8365273a39bc1ab8972942f011c02486410086601422a498584ca682a4b1c95d142d257e36399b492bb258c4c286c72502242c330807b00424a24024870b126a25744af86350d9a677c9ce894892c726149408962930b2614751c07700f63a1615d9800930b26143638e69121e09c4320822c930b261436392f711661da4a0d8e850092010c2158e878c7e1152742c045008e39a49038972930b1b443638e8506c64e744c29523057a634a742c6c71cd139fe363863927f64a2a73dc7db322539de45b8855328139be022804730020b9c1558e6b86423d8a734c6d106ae6322731c6530cf1397e15f87ea9cbb1b24cd54e598db617843804e4d8d8a4fa2722c36328ad390620f97a69c7f3e7c2ce8fa49c7b1a8c98f4e3b8c621c92719c6c7315138c63638631333d38be27a88489c5b18c4cd04e25858a67ea70dc6c732d9385636984f51c230f4c94a4e0f811e0384ac596128c8b1914bfc4e0d8dd60b149774e038c624bc2700c05900ae1b04359831e9bff5bcc23093849bf700ec02696409bf34cc43ed99bc97f71b54c8e41b7836e026c5fd81a303523a725fdc1b71bf6066404d8bfb1bf137ee0db809b0d7a1afc08e882b1bf21af435f811d036e069c6fd882b034e389a6fdc0e71e9137e670e80e71d312fee0db804301be1af435f80551056047477a940e9057010c2cc85971dd506de41581b701c203b404d80df1d3238945fd8e6902ca58fa5fdc16b1cd120ae0db80ed013638ec74c41b7836e026c6fe882b1bf207146fd8bfb0b02384a6fdc16b2c7d2fee04d8dfd01be07c2415c0e71c1d06de04d8dfd034a384a04dd65701e239fc78180df01360e1c78a409b813606da3e0c39f07a908961128130868f53b4b6442b5820e49f2142c3fb264d02e61ff932680c70ad4baf82b5317616542cc8285046e018c7ab823f045e3b1a031c2b51d0a164c2cb965100c502c6b22827f1d65018e1428347047e02e405887c11d8a15cc03147c1850a08dc96f4065a45e59d2031c06500c638c43e08e00868f02e4142806500c602c4b248e45068e38543e0d55f2dc9125e07c96a2868f02e472280b12cb60a14b2483471e1209fc1c98edc868f019403180b11d660d1c174830526b2398a05cc2852cb60ad474280b10b260b742778eb3033e0d1c18284970f82592405c47c185ba3acc1a3830500c608dc1228ead1d56393473585732d89125e7ab82451d5d0a16b2d82b51d0a0a1405880490b26165c24b8f450f82594416e8e11033e39ecb758e5f17f63aea3e0c4971cb23ce43e080b11e8a03c47ab966d1c8200f4ab88dfe8f830ad42c984ef2cb60c847908dfb092e38440588f4501e20a147518e8708761f0473d96712d911f067428285092e3c84708965b064237ec7518e870876) (q (ReplayFast.packedGroup 6 0x168c54b8a5f14f656ac2e78a71150b0cb4c304a5f8d9256da2d1c03f00821d74508866914f61b24a7785a3139a173c99149678a964cc455145b9888e27d452f8a85147a4b244b38a1d0b724c24551806726c71b64380530986c665a22dcc6d3116e21c42dc822312754b2652f987e951700ec020841d0c6611e42214a858a9223fa538c96721e624ea52fc5cf13ea111c52f8aa311fe152451e889f25924f5252fc54f11fd292e32c9200942317a4b4b49ed86da4d8a321c6c70c8620bca4249c180760104a734643808200f479644bf808200f42798505097e126c51e44478c86292c22398d91515190e2238a8b00760104a2989c113da29c4321853714be284422084872e9e2a12508c44715162844a2989c110224c3c94549ed888e2a2ca2989c1007600fc9178a10918b1274c1e4447918a00fc02084472ae22702223c44713da18e4960881511524e54508483d8c6a264441e9596a58300ec02097ee946b4ddc12e93a8888f00ec02084472612270431c8a352582292a51aca112612270431c8447008200f43638721114e20bc796855114694c26ac28a11088e1b1c24e983d105e6172223c447150a19a402080632612292c508959b13824ba4cd4559b8d8e1274c1e8831102a00ec020863929cd565e01f80410d8a1692984c447150a010403193093351111eacb89c11422506c45488152b2e27042238a4b0076010422084870a7e297aacbc4472b0b560c52544478c6200ec02095851382107c22388151152506c50852c1883e1c949608446ab0b231401f80412ae3521c5408a70aad704240bb5565853646424b4c161037e25a2aafd50d0f8a1e6c0224ef58da60f4c32d8421093e2074232402180423bd2aabc0212e41548e0109a38a65f008499755198042576aa85c021311953de01097568fcb00843f2521580424852a36c02128d953c60109596a9db0084cc752038042480aa52c02129495336010989e8277008409d42d180420b42134c02104d152fe010987aa95f0084c2354a180425ee2914c02124514d36010934ca9330084b92548780425822a3ec0212e5d4b3e01092ce830f00840c3542f804257c2a0cc0212b714fee01095e2a7df0084ab253e1804253da9e4c02129414f1601093c4a78f00849e353c180424f229d6c02127814e0e0109382865f0084197536d80424db29d4c0212751482e010920a90970084425526f804249ba979c02125e54b3601092cca4bf008492f525b8042496a01cc0210071022e010808aa73b008432095b891131984444485f832e06e4a6d837f0372536c21c885f0ea658ba42fc1b910be4e743a986d90e061c042c29252a73b06e49c2d4db06fd217e01081b929b6217caed833502da0b84a3b86b506f61d4c382485f8372536cba785e90bc2173c012802700e207c49c2820306fe152c2a388fb120a23e4472885f11d94e160dc920706f615040ca536384464d8a21cc66706fd029e0538438a6cf0084d1c945c8dc71c5c3715363b40e4b24cb4535d846651e41298708a6b366fcd0052318cbe1b3c39b923119894d5e335822ea6570534098405d807a017297fc35d25fd323e31c8c8e8bf71c342fd428580a60a12992c05329314b7e16394ac832305940c846a98e1a1aa2963c6cf29994afe01f9984a54718dcc3a52938d9267a2444c6cf11114a0638899b6a4fb1b1cccf513f8d8a44fa85bc627216d405e31790169d5b014c7564e6faebe39ba506c4791419488631a9220831f0d8c0c747f58cc21fd23e4c2390f91493636499b0a45f18dcc1651e18c6e5f42022c14900891f061fc87c0a3bf0b1c16f51c784725bc28c8c0e31f2d45be2539910a2cb194ca17513f8e1a521a85bc617216d38663288e18a02f19449954fd58c2a636a7e9c71130c93f3e31d97509f4b1c44c244f9fb09a60da7b5c3632f29000e0a780029ecb1884bac476b8da21daa1dbc021082e09749054045820a0482009c43d076e1e0c0578007002601127abc3a52da53d2eb4595569e730c14a05428581e20a1279ac43d14f93cae864838b23052426cec93e8800b00144848f351e5615a244dc18d11353cae47b88ed00b6015421884730cd223f4c7f88b7119a2154cfb8f2a9e6b242402a805b000a0f142a88f3511be23c43998905198e4ad4998873711f6193c79bc6e730bd3cd6c5280049e6751bc5144f2f8bd22a0a1e2c60f0c2a11ca002c9091e5e23dc015807511ca23e400288df078a11dc475845b876a4782002cf2f11f2239447b856b1e66241431a8f3511fa464447d800511da668447540058856016c02c802b00e601d4002845b0c1e542a79acf2f0ad610ac01580750c7e542a799c56b005601d421586492a153cbe47b85930ad6016402b8f2f11ca684423b905d226a15b470688d305e2463c37e8f209e5f15ac795d58311bd3ca61b288cc9e43016c02b84a51e2b1b742784f0980e201bc0f84effa51657749904eefa7764f8444b4eeb8c7e19a42138451075e018c974446d88e211b43154edd83b20502765c4dd28f93b1e37895a69d8b03dc9294ebb82c25a2caac99829c13018c704843d1e293ace27993249d5f18fcafe45e38bc64d8a756c3ff12793aae368865306d25eac45992b0901300ec40442b581c60ad2741c0e31d050f563c8880b018e004c1ea4ea383825bf2742c2dd08261bfc37b952b074a) (ReplayFast.packedGroup 6 0x1954354561386ba4d14ca7548fa91e4bdab04c711090e107c33d888525a2651c90755f18212101c3d5461b8c36189423955ef8c42186423955e38a7612bcbda81a9074a1152aeec4612d56568c1eb55db807a5952407c57331151e261fc839f08c25a841eb880f0f114a0e0fc928300b210542d39923259a5ae2aa7c4c7020a553aae9c16d0a1d46fe1af9462a0fb13d491398fe83ff07fc118507ba39e440c2ce91be98671b4436686cf18653dd683d907d087a3dd2adcc0f901150c5602b805906292d861b58b6084a70164129808aab6f135c18d4f2d893660a47964eab857e3aaaacdc4f33035565e91399a2ab23194cac5c6cf32652e8e32b86550ca22e8aa6acbd108f22e7a99fc6c90b41441699f928aa20312743be50f9a11e535465a508f898631a423f8c6096c30da45b04f83808200fc01d8f82a0d31b4417a5037875e12ea7c0d105211e43e488091031f0240dc83484052b0b092cb755571876a21a441984baaaa3167420285daaa1717f434e85129aab22e43b68d54a9bb173cc3554d7ac8e0772a42c4a50dc551ae1968702a86f10d4a85542b8af2228c39253ed86e2219a9d2d4ef1b894ca662e8c0f090e3132991d323251121e632b8878a64709441298702a6130ed49f694eea5930d8c3688357057e399e7b5974b11426562113c6d91cce4d2cd1487028033006411352c198e6549c660521b86ae4032807c17f0355403631c95d327753e162ee98ee9edb36ec9cb8d0e9dd71bac374929c87c70e941e3405d812205da006c25b04ae0a1a005c24f060a01dc92783e32e810026006800b0012001c02e95509c470314a0f82de97eb053c1fe84c70a011eae0a787aa954703b4b64487b8b220f4c43d46018c061804c7d4a8bad3e10f4ac84a7b821205e253bc5930d85297ea1b871e94834c54bb686cd1642063459c8a41157a198452f999516a1297ea298aff1497634438f4a41a62a1b341b28abc947b1c7c39d930d25ba5372515ceff28824d42112c24b33a9031616282de802b08ec00a878f018a003c0088224944b05a4b654a1d89ba27d60e0979893d3071c9a349c184aa0b7a4cec6db0bbe1c0a4c1c4d90ac91c7e38f898311725d3cce4930c8e3f22e4cd188ab133a27a4985873b261a1a642fc86610e3e27024f4c8b929c5277e36d89730bc20f3438084f3099527065f08ba726822efa4cec8b9261a22e445585f9274a535c39d4983917222ac4c1899d0e764c3436789c1274a19845df934132412706ba7899d9172668c985873b261a1b3c3308ba5177a157c55f498b8cc22f824c1d9950bf24e523f7c35d0fdd25fe20f95ef27d125e634f9a008fdf0d5c3f7482986ba0d5c4144967849a614a31ec63d0eb257f22d7c357306a4d142d788ad0d3a1c8a462d6c1011e562a069c273016e05fc069488daf0e09c416394b10c8e0854bf545bd8b7a4942414c44904ca1c343188657055e1c9445488a1115a1f6442a886524821ffcb8a82a331265f1cc1a8399072e039c22f823f2fd918ee31d85e90d212066388996e8e5b00ec01f8041007a403c7b6844f2019190eb8e8819112d12fe25f872d0c85204e36e850517e91cb6223888d0e5a204c01f88290b9e23144b386cd12f25d3445b897f0f7a5e4c4dd497992ce1964366881312f226a44bfc75d331525e60208e23331226ec4f4898b0a6a3baa4b3c75d1026662c4e9854f11b52316223888d0e5a2312414c447111a1cb441488c594ee18d4362959710d220cc4628a149053111c446872d0eba20a445fd80f264520a640989bb0c6a1b14acb8869106623144d4472d90261cb4a439745118d1cb64d489c7117e12743ae807b0bd21cb4414821326d92236446844691831b64382488d9026251c4d488c1111a0d5ca43883d1415251e36388c52872644a446c8c1135253b44bc48138e1a18e420f959b1382204c4088817100e2234acb89470ca25c4c13095cb1415251e31c89c11026201cacb959b142a5d1450548c986ae0d7c95888b3243e230e3b487230d3e486a321c64313fe150c4734643888e12fc46483571186190cc2b8541133924a623c8c8e8c8714b4363804100c6259c31c864325e20d641b198b3128e38344bf48c38d8e230c4c182c729da51844da83590c7224a49788a5292530104031803d0a961b644ef945d25821264a1548c98d8e010401e89f52982229c450882f248212ecc1e8f2d09e62874baa8067119252f44aa9379125127d63638041007a2894796882f13e9289636394c1114e20bcc1e849931aa230c51586dd26cd28764c1853d12fd27d645394c092cf615ca358970929b0d7451248c98a7a150452044bf8c8a12fa396d3b514221f7436586df1346274c4a685b986c664c22d1c5370e5912fe2d184bf152e1d7422388c90b7220a49b682b70d2920a615c86948b73232428685b913ea1d7450e8505147a126c27985cf2a32292cb178667154516e6320875d275654644ea44bf943a14344648447008200ec01f84bf116e1ef452f8a7b2b560854a3986f90be24ca405e8f84897f141451e8a1d088e16e440984bf12ce27d225fc4470a0a28f43698a1d09e60f4c54589cd259212fc416882925294b2650e88c90d92521c53d45b98082201c9548a5f14f6259c4fa9a092b55168e22385b90b462872538d40724ce0b5497945a38082259c45b87bd10e2))) (q (ReplayFast.packedGroup 6 0x170613d82830b81265eac68671132e06840cc92a51f89265e92389970ac6155c29d989b035d265e90b8717132e3a540d7851d1c7d3a5629d8fc51d1f09fc17349978e2e3a3cb71958d248e077c0b681f1034e07040e282e729b609fcb7e89970ce2535487c89f706ba457a747d8972c82551a71fc2e105ce1afc13e4a1fa07625bebab918b08f22c3200ac2f100291f2685590c5071e42e2056c6710b06491cac680ad057647aa3c4cef91dd23a3a0ffc96f1d3902b62c1874f0e821c5c50f8a25021e02b432684532b061154af19111300902b62c18a1f02d2143c03a86f92b1a491c3f298990e2e56ac3a394510e82043c512874f0dfa1e247be855b0aae52bcb5d9275031606c428d86c3075a0b6c0ff947d011a02b481e90910f9102b6bac91811d2a3e0471f80ad0f061f0ca86912d0b3a44920c5c18b0a4e59743614f7d8ce20aec8714789b13256ac3a087470ce2077c4fa81a503e249d4bb481c505760a1c9288789132f40f4af391708f134604a6a89bd13ee265c7c8916b22ce17443c44a1f8b061d3c37e86f92b1a491c3a187410e8e19c4b7797bf0a761934bf781ab2fd619c429d97ef2d3a3a6432687172ac610ecac6924708964adc31582bb213e5be47c79435313249ac8859009143e40ec7ca96712295287e7c78a1f200e3df48a890d527995fbe326958d248e5b2cbf5c45505763feabdfd6ef0a3e156cc4d81aaaddf06d40d996c382da5b0ab38c40924e13ee60278fb8a1831ddc86096dcac83104cbdf5629b0f23e7c1c69188a1c714ec7e2cfc521c54d5e0fc9356aa7b0414a9e50edaeae1dda235d42908d53f167cf8fc5231d438e87690e2abdf0974adc49f793ee26f28a2d6292bdd40ee8a2903aa16b424485a55e78ce20abcbf18b5d16d22d7c6598b669c47093c7115481a122438a9c5c27b050618aa8c0d9371a8a64dc23c8d0aa2975fac8c08393229547ae308862305194776b20903aa2fb0c3c1184ffb8c2a52027fcc60f31e13a667fd8ff89d2b423c1ad917c9c3b103c1f94dfd80c64e2c70e8e991d2a1e246fe51b38c9a115a00fc58f0b22379a00ec01f003a06528d3d2f308e50a4e149867aa30b2d742438b66a2fb5d5c56850fd92b611fc4a850e5a1fa46cc2ce91a6a1b74244af350c1880a0ffc8ee509bb12a19ea848d001230a0e1c8be4fc5b0f219d48604295852a383a76bc1511dad3df684d8f7d219659c47e247c9a136439484890db0b661f228f1c25105f607fa7c7cf8f2ddd40ae8f583f923c540061c5839123393ee60298fb89ff340ac7fc814d2001462ebab8afaa1830e341ca918aa16b432c85a838321813e3e0778f8eaddf3e3c07980eb1ef9445e01897f4a08f0d2c3614a6587f6299281ed03d230a414c1789128a07b445c82382ed2079445e17782f3222d446617782f322315b96b3185632c8d5b6e078804f02965bbcb6d5151a05219d481950eda15619d48764fb7809e3eda8a2d15122fa0e4c8a2503ba14e5b9485a477781e207943dc87bb0eee0a145325009809e40ea803d009200d3fee0a88ffaafdb02f404550099ffe19d4804515187220e548a857ebb0320e448ab503b80a6014481d4fb780a201347db50df80b2093c04550d5a1aa10241fd96b321bd3eee0268fbaae4703dc0af9722afa3121c23f89a6ae7703b40708feea13f19bc2b18c9c839f027c0e78194a12703c4b9d502b82a605440a4902aa06b3eb4b678feea017402c849909f2abe40d2bdcd677015a023c7f355b980aa56e2bd2d0711f263cd48b4446b88d66262bd0d0af2f2b4564bb6c39122995da62b1875e864f0bc419351f3a3e647ec1ff91eca3e710241fd91f2aec70ccc3835759891e122c2418cd49f1f5d6407480f11f1d5d667bb80ed214d5d5e243847f15e55d46245848315e551ae36f946a9ff7055c0a58ffaae83015407a808aae77038c7f7467f83da07bc045467d8cfe17e433e572f98664ac215acfd7215e406415a9070ae4b0e4c87354a1a9420eb2b90c2ab277a5c4e1c9838f2175464e8c9839521cd582ea8b93baa9ab19c4b0594d5171d5c3602d840d01155bf60ff925105c95bde0b096f6adf3074463f56f7860a050ab78c5d52bb53ee60268fb8826b041409a56e98536383ab6cc7172ba25b640a140b980a602e2b72c38f21815b8e3239238adbf1e84cf3850ead9705b4b6556d383460a32b63d6b917de0db45bc56b986d20dac5b256a3995e0d6c62156a1982a4b2463c429188020a42545c401073e2a2aad1c40f0a1d446e308862108a91f0623096ab2b461f02888c2db0d85442e888910b049208ec88d510ba222442c11f914aa22308f412582472221447688e823b22995a5e1259872896b127452f40158532005200bc14b02923ffa007c86f096a003c00b8a8aacf3336c67587391a091f3e92987cf03e159c61508e0e9f6347e47d8843d23c959ae0e3874caccb1d3c91e565d875a51f2b2bcfd708c245b27d5cf6908c23eaab2ac243048e43da009c4010025594669c82af173559268b1958f23a959162e79898ac830e4c1ca917cac7311147078466ac5b1c4c13286572f4a624a43cc26510f1180630098ccac3f25cc29952fd88fe195431895d526aa0e1497e5411910e655a900c65b2401501624f940532ed19de3198855102a10fca0886768fbb1d4c3ee561d8b2a1ba4ae7561b8842) (q (ReplayFast.packedGroup 6 0x1c5c05686d9033e5a74338818b0ae2142c11386ff2d6a0b74742902b10d6541c8fc8a651f723e0c8b342278e2e1b640e9818b0a1615043a5810d0e06089c64e9009222e191c361879305b60a1c71185cd2719089e36c870321222234ae291de831704349b88ef920125ad208cc01d015a1b643a6861f0c1e3fe4147825505ba0854113409da8fa0b9203ec749208d007650f969d015a062c2a0854b0a9e16142d3807d222e1e4cbef87170db2142c286809d032a007401386ff1ce9007688b87170db202740ca8119023629dcbe480270a1a142c338801d0de61864b29977d13ee0dda00ec09d032a3a64a9d8fb9023200ccc4c899f097e03f413f807921be007411b8377216a43b4805407d84a61bfc056818b0b4e1434285857d0db219c403e90d484a7062c12985852fbd094e0c5854b0a9e169ca9d850d0a1615f42c285410ae2287cb4e80ad0ce238fc885834b200e5df4b15903b2122387476c85f71f72094c12c916aa00f062c2d380ad0ce21614885874b22490d2e33880ad1c7e062c2a085a70b0a287c88586d90e2e164cab191250e960d2c37997b5255d38fe05686d90e05267e89a90068b4f062c2c2857d036907ee0b7850e839f038c0748f688317073c4cf8a1f03161c5c33884170a1e5854ac688030dfe02b40fd874b0b4e14a471f45a78e961b6438b9563013a105c2b3819506964244b7286f327965ed423941fb8dfe1b6438b934b31e61d3411385270aae14a4307861f14ee387495282890b4e07ec1d68186a013149cbd6499f943e267c28f852923664022860c47f091a64fa804c18b082e143c4cf80ad0dfe073cae985570ce253ac804499f8db2062c50f87170ce2105c2879615039e159c337899f2182193464e50c18cde4ba24cfc0ad2296267a848c6d90e2e558c1a583710de63d96bc684ae933f062c20b95d30369073e0c58a1f015a074c0dd86ff082e13cc338958d248e0aec338899e8317062c06081ce9ceb558c86d8e748317287c0e786d9015a1c5c401958d248e45440d08f650e0605bc3f2818a9ecb073c0568a1f248e0684398958d0ce23d920e7d3c121221b6450f80ad0e2e44b4860874b1006563492381b50a3e159c0e7955725d144b692397bf248e56349f7874b2782424436c8a1f015a159c0da853b0e5e1c0c30a816f0fca503c2394f65857644b20e7c7031eca05bc3f28473092e073c73a9562a7df4f0436c8a1f015a1c5c9a598f30e9a149c2ab85290c3238744019151075a061c16486c2a7834f0406093c1143e02b40e986d90e9a424427986712b42104c287816f29d6267a9e0c6d9015a287c0e9874d0c1e156c338958d248e0aec397912ca18363cc3a6851f2afd424650f92472d85287e50f90910b0a15f4c5b502b8e2e62641f683a921e11dde3bb96dd218240aa9dec3a5095d464e47d822311a519262298649282e115c21483c6a31f10aca3d5091a31e491cc4d8a1f212205bc28784130182464c2978567084e193422a5091943e030484852b78f3258d2848d18f248e626c50f91930a5e02b450f958d0ce2491c15d9091231e1b6438b85670cde4adc3269204a6e305a428784170e054ade21384730c9a1154aa58702a31f463c0608a1e9fdb3fb48bc526b834e5f322fdc6c70bf5267e4cf9649215e0e2c8a6518f943e02b4ac68671248e0aec8c781ab0c9a28947fd8454a327114c51281aca31f1b64b6595a12cd5462e35f86bd278145c6326828ca26b4ef4b90976c9fdb444c2d9916c8ceb19d48ed4015a2e200540728feca217143428586d900f9287e89a8a1f0b0a15f40d797990a9606c4a9d80ad0ae2442c07e850d0a16437c7db827f23f245ae88490ef20ca44f401f82392db6459c8f2840927de47fa8b3d751221243bc832913d0472052cb6e510ba1de45dc1c991ba943f19c4ac692470576287a878d6b50e05287e056923d226a442c2ab9247313643c437f8a1ea1e344d4923989b015a401c885855712de43c28a8c41326e2143a885d247313602b429d910aa26b02b4338855b0a9e563492382bb226a05a428784172296435289ac55b0a9e19c4056958d248e0aec89a81af229748f429d5135815a574cb328417225b14ec86a5125ae4255ea887c391232d442e86a86ff23765c4c8bb407d81fa4a94039807ca1e346d41c99172a1c75c84bd04015802a45c286dc0fd00f943568fc91770cea47fa84fc2af2e29424633885950b26689c73a500992de402282ed247313540268c9917293ef0cbc168870304a60c6a4dec6c52865179e2f3808a83ff27dc4de81ff22bd401e87890ae9f8b14bc64e4f958862109c29d4015a0ba463c89a8fed029a00524bdc61712f53e46baf89969f03114c018842d28e1062e997852903153df628f853a9df30634c584ee9885a02a274ac04f20b1265e308862108a111b61c490a283ff0a8488740ad815a03040ff446ba8fa0b82141c10b322d07fe05687550e9e11ac0d49247034656340b487e510061bf437c87170e8e1d0c4cb855721c609fc13d82831d2a07fc2364e958dfa11cca4c82de932f02b423587470eaa06a40d186fd132e25bca404997815a11ac0d187430e8e06742ad94d702d21d5440186fd0e2e042cc8b8ebd2db252e4bda827c88d71d543a786fd0df202b438b87470e86265ca149899301611acae985c121b6438c2ad855712dd) (ReplayFast.packedGroup 6 0x149e93493528677550429380bf329a156419d8c99197232dc6348c7b27aa22cc3b4941b19150ceeaa080bf030606c405e81af0ab26534293833b236e431483b9559209e5204b148da31a2235f426391ad286a4d648d45629a5925a3407891b0a90336846878d7b098e46b4a1a91a90e16520219dd54106ae0ceaaa0c52715ce149caa0837d31724682aacc28302ba5464c3f433b817e15642938da1196e37846a586cf0e260d7c32f99692e8a22dc45a994d1ba6343c6bd858f0d92107431b849b06762192aa0c5272c514d3619a934ca63b61ac16f50e98d661c02833d5190e0140c67cb8fc7abf229923e4c2490bb51a061bc81dc8a4f02fca3687e90a4e6872294c3930f91149e29380bf0d0214a40d881af0a4a14a421a84370ab21c6428896472ab243a48338fc7263a07641bc903105d2053c0848a652a8204c298ed7f103ba42ac345931caab30e1caac83790dbe0b443615559aab2433aaa8c2452aa11a0605f86412c7a49bc34081aeac7b149c0c180be8a4f190405f87190ada10c433492f524de0df429397f12ab2433c85583832b3209ec85c86df0e325ad40da5559870e474c2b991cca74f09bc01c537fa1de0e1c8ec46818d0a4dfc30e86812e6214ac16e95b4a6ff190438c926f2e721494ab686ed22214c76141955915494b06960838507064282960d0b3071e42923c0c719263902fe05f97890ad112563c08494a43b4eec7efd2dd0e3d02fe7ef80bf195a328424f8ccd243a31c420f97a70cc22e0a90ed935243902fe05f8fdf0fd2297e9d98a5f1b32373c1af86cf343a1cec3af88b51ae25494bc7974509ea370c8e986c90ad2074c449833d210d297e52f8db306be1c7c6b392dd093a292c9aa8cfb314a34ea52fda1d0ebe297cba28d8f1bda13d49a88d23314a159252fc49f06be1b3c38f8a5f25ba05c419e8881277606c430198cd018233b436497451a294876c528b8319060d94210871f25ba146289ac5f322693f7e05f87e910a32144d0e875f1fbe325c65786cf2e8a329c362863529460e1c1c1836321720cb45f74fdf90a268743af8fdf1946127cba28cc125821b1431a98a52bda32127efcfdf2e8a326ca2a88a1241228f41b28b769fbf4864cd286c52e8a3232428c3570fd346dc8628573236102feb1591b7218a056405f8da1196e36ec6f086cf093e0d7cc9891a110a215a40ed8fdf01c64dfca8d40bf817e3264b1e8cb8817f58ac86291bb0ebe48746d18dbd093e35f436393a7189a61fc19585cf0bd21fa42f980bea43b0d7c96491a1243a15a40ec81db209e62d47ef562bac56326465c8cb72c7b3294cd28c8aac570d5c6d08dbb1bc2127c367835f32621cec6a588b3314a4b447b65629b1be2b9a97ac64125e9585669084771ab53e7e7cf96292171579e03183af132d180624e8600abbb32d41af8ddeab8b105c34855bf882e1a5279ec063080a0fe479e55b1941229741da89b8aaff66e4458860311664c32abdc22b0071555e24e98f8aa9332445d98d7f2efe30a2aa3c6690b9154fe9a08532aa0f0adc15c808aa9af4b7439c54cd8cce5e8aa62ccab178e4de461f54bf86ea46caa44c35f06ca2ab2a40c3b51ba551ee1b28ab0a8e30ebc38554178e4a542c39145b98da216e274cc6591d31503e63a92c918214fbe4b18bae8b575d541af8a3d33fe22cc28987690b554f6e95a93309b7f340c1da8dbea797604c5bc5369a6d21be49e040bf8c7e17a4a8c80bf22594f0631f98caa6e30d74ca75359876a1c2c6ea5357932218d494088a8a69b0ccc04552d5a98a1ce2969d2d325aa1c8a957d209246d46ce09e95b2a2df15dc3b6871ea2d70d7c1b28b80a2cf22cc51e51519cfe2bcc57e863512bd1fa668887e91ba9452e58084771625451632f99aca26b17a4b999518a25b44b422b510bade65524caa4ed9a2163b6423f8cdea25b10a4c0e51178c625c6c71d510b890e3b62198c331052e0a6c7e850ed87f65772309c6130c4a1152875c4012f75437eb608fd6a1ab222c1ea87a6a12304cc823d6e70f4540fe084963ca0570abc4954dc7894a371a009c0ed0025402e32993589d0b5d7c7424dff87f637fa431d47910c5401e2c296c2801303a40044a118c62655a09ac149026917c63ae8a10842717c4109424d849a4d5a7dcc42f22dd3e4632b94889f071c3c9ed45b58cb616d2404c0e9101137fe0768dfe8dcf1b9ca664f818c9a52fa77cc62926993b666a684791a2119d633a91d09d331b349654e9586c20d745624e7595622acc7188ab69c7f014c74a4e238e4a1b1cc764e1b84de4f1253dd163208a0bbc8a64a65812629ea176c2ef05da40fa50fcfc92a7e3dfa1c4d19722ee0e248ec434781da0d1a4fbd5bf0b41267e1b2835f16e121ae95992b91cc5218e9eb823505920b7a379c4332e05084e109959c8b4f56c433d434b882e143a129ce1b13b9089e07380f31fad065637f90e2831703ac07691728233355c2108dc8815b5554381401d943e00740ce80ad143e00740cf810d0232289422941198db215042a7850b08a63e047c8886328ba0652056ca1f003a067450f80ad03a2027c08c854b248e035208cc1d121d502b600e8a1f021a05a436c80ad0e2e046433785570a965634923850f0fca105c8a284732f6a43c208cc01d015a19c408c8f0523d60b74b114119943e04640e9801d032e)))) (q (q (ReplayFast.packedGroup 6 0x3b4412b8e6d017a4c443af853b00ee154c2ab9588823b07d472581ab0c461afc1a9922501621af408e882b065a39b43af874731423a54b194e4b83ea188c35f835301620cb475b87470e9e4c44732853b0ab63a520fad2250b26165435887012812589405886190c461afc30881f506a61cbc75b93110e9a14ec2a98e0b83b254524d9c0630b2626cc4fe83b5146502c635880b10e0a596c3ae96210c461afc30882df04b23af4b23828c8163382c16e80b11e09388616e8f048163382c20185710b2a16640d4858d0df60cb40949611105602c47108e4b2ae60a0a725c1b71c963d12705ce0b1c9e4ee42bf81b49c9f15c470586fb1c8d382e78c84030ae216542cc8e811eb2382c0db832d2c2202c472781a11e89390e4378e429eb33a049dc87550ae2188c35f83531d6f0cb4a0a4e818df616340d085710df6018c7408f589c973adc7254f4580c60104b6e8e9c8807018c20084031e89505605a837916b6399278cd66d2cb1003e0318f551e92390c0078e129ce710040074e4780c63d6420180631eb23d3c723800f1c2d39960318f191c6e590c73941f5a82a0fdc03183af1eb207d479f8e472a9e399274dc259344d392e74d814f1c95393e028804f1c9d591eb2982baa94b46145b54e89841609e4a524681ac8e1a02728ce511d1205347254e518296055c728586583b25e624cdc35f133561864cf8b9706ba31cac2fc6eb2b9e139493a585d8f4e1e5ac29d1d10ae64752c24cf7f30911a1e341868689db13b414152058c4e093ccc381fd2c3a08ba88ed2052239371e2b58dc70ad961360178025005a09cca52581f8c7e607ac24c96f1685611e33386690ad55a167fc8ffb08e50d569e38354a6c308fc05c5049a09245ca7d7c66105490cc6198916322260a847eb45ed8bda3eba88cc6dd2e2e13c2824d16d1fae45a43e09070846b08d494445e38c2e4d8211ac5e304693a9e2df8ea685db44641769048a8435084c178234abaf499c1bc43ef89de5c341f796852bad60de27782132e1960b60318e431cfa590c7aa44dfa1f20d7c76c44d589be1352623cc47189208b462258298a12141c04558258bbe48e217bc3630da20bdc98245e78bca179ac0cc6d11be146b6736981896b70d7c5ad4ed99db246b2c0ec1c109e1606e1b98866b03309c43258ff91ff618aac0bcd0508ee3502c07ccc52332225ac00c7a7026135566aa93d4a55f11fc2bc885910ae4b449574e118da6384284dd09b0af1504695485fd282153cea798cd1090e34e2a79c47f29e55fe623f907cafeb6264299490b86d6242cca743c18bde0f024fbc62f13ed5cce657973318855fc695c93d4afdf0ea41fa43f1806e0fc2b58c6d30dae3162abdc6e90ce65ac41f3957aa94f0f4ca5344578c7e115a9acc6cf26b15fae23c8676afbf19dc42752458b1e4912a9bc26506d654dabdfd9e504ba602a9c8d36527215eee36999ea87c319b41f085e52e795eb608b97b4a13f09941ae909eaf434d34382578f8cda1b6c7c8577d82c256a25adc36516b54db69b68700aedb4e2428054a7b40e0a84a53575f8cbe2322bacc7f126e15d5e2e79238aeab65dc766c2231d995a6e2ef969b28791826920835d0c12641aba8c5cf2dc5117e1af88550fb2099415798933276117cb8a5739842a666ab99d37917955c962c79356ae431b1c3628c8cae37221cbe353438dae088c1b09343340d5c4e8158d76adf3193413e8454addf1024aba56e78cda5f0ab6dc6b50e095b66106870b077e00e2b61cbaf19ca4dcc69456bb8b9e4cfa50bc633142d16d61e985b4aac3126cab0569ba86a5b8ab38c49b0dae0afc89f55d78db6575ab2ec6d7057e224ab24cf2b234911662158458ac83185430e868cac7b1acc381562bb42e652233ac67522c558a607096d4a40b08f41239112a2bf0524b49514b8126039c9028a6508ee5a6a88dce3b29822c8a804c063075e446a74ace95155a0d6c555411b82364022855d7f122be0e1c8554f7faeae452a2f6cf7f0ae63eb20bdc7ad02f517ae2f685eb0115579e04880931ed155662f08ea6a19b1b7cae750a9b1ae42a4866839522b95506399875ea93b18c4a4e52c18dea1b0a85ecff92e7142c630b861f0d2111b696090bd08da42c2a49c6f102c25afa995d49322b20e1c8b1520581c2461e53295f92a3545fe8c3919f071645fa8c3c3870722461a238c47101f21a2490242ef85de4caaa4ac635314552068fe9065098e47c23c3c1090f0d437624f84212929427684e90dc8ddb1bb43614e779cee668a9bfc76d19893b6676c961486331b7c18c532f98661cea52fcd2f14be2ed2867c2df2b861b04a1b852a94bf359c61589ed1b0d21468e991cd0ae6433a05fc0bf2a464cbc42880bf0c221cccb158f0690a302fca9180bf2bce02fc3088733265e3c1c4288595016a48cc74e8a5f070e32b4638980919254cbe99780bea6b3194c96551b7a60646a6c259502a0ef121c83e40bfa8ce02fa19dc6df32d502fe05f946d23520cec05f91b720ed49a63639a00a36f1d7c2ac91b7237615641ab994d21f247e28dbcda1196e37846ee8d4b06be4f5445b881f10aa46dc8dc91a503b265348288d0f098e28328dbcd4b1bba6534687931908f25c9283bc33b0ebe46ec83b937ea35b3b646ef51a986761d7cd0e5077a97a0dea19dc0bf28da0cea106c20d00f5) (q (ReplayFast.packedGroup 6 0x3c3434e89801e3a22751c00f2bad135600784d49d43003cbbe4e9f801e5be274ec00f258111c600784709d27003ca494e8b801e4442740c00f21991bb600786ec8677003c19d4e7d801e4e2a3c0c00f0f0139e600792f49ce3003cae74e6d801e5812732c00f3085398600796be9cb7003c7e24e55801e43c2729c00f2b5109f6007827c9ca3003ca424e4f801e4a0a4b4c00f12d129c60078a709c97003c7a5496d801e25b2723c00f1d8d390e00799228dc7003c3714e37801e3a8a706c00f1c1938a600792149c4f003c9774e25801e660a06dc00f01b532760078c9c9c43003c97440a5801e029270bc00f2e3d028600780a09c27003cb954e09801e5172703c00f2ac5381600796bc85f3003c17c4dff801e5ad2273c00f09cd37f600795a6998f003cae84b53801e5342185c00f0615043e007810e9667003c94244e9801e13a226dc00f09b5296e00792668c57003c31546c3801e1b0a4f6c6dd2f4127a61578661093a4c3445b88b30fb221549689715296a144c2fe97c72dde624a4d9d6b917de4bdc5bc4355858e0d524cbc6170c3e1a32485d5ab042a1bec17348c5b06665da03ec00f0e2e01f23edc7db27d11a463488b5880f300cc03c46bf99961afc5c0482b967e2ccc56d8b0516a62b0ccf693ba90072b9455b8acf2bbe2ce23c4d67b10591afe5fb890918dd1af636398c68d6f2c5423c8b028d6310449a94691962a2cc45608ad913da2d42311c6cf165918860078eba846b49fc11a4619a4fe5082308c0812f7d16ae330953685f7198448541b785f606da2cdc0e1118916661ab98dc8b2b0d5c2d5409b829a026a03bc65700ed164e36796b088074ad4663931e864f123c860431787f63892148c6332c11093e08895e2808f056402341f5807a0a420dbc24f283d064601f9550816b0aac8ee409b847a0c9a03bc35d2521018e36493088043339c7498ce8801f01dc05a81b703ea065c04d8021001e016c02a807500ee064403141f581360084007806f00ee401c0d941b78136018c010800f00b6015403a807703320646ae98e7d1e76389c7a484c50f8102d6010858500ed026e01080770d7e069404d86fd05c1026e03b81a50d7e0b8431186bf00ee066c1a981a70042003c0d2858900e2015c03a86b10c3247aca97966b016a574c26289e9262e2d6c71b94fb1ca9008604d800f00ee018c77e81a7201226cc2c980212b62188c35f819b06a6077c3588f09038e4c5c736853b0ab602d45ad94631c1226b2010c0210b0e01da010c0210137018c1d78997001e015c02d8efd1d3e26ca010c0210c4601dc0cd86bf06a6184400786b10e02588438286190d2654bcb3580b52a624c5c5ad8f248043160403b400f80ee018c1d786230c2216542cc800f02da026c0fa802101fe0edc7a8831726b658fc13f825503221f940db8e5b2cce20ac7a48ef11c26398421e957c8043026c01083178136003c37e8f6083eb01dc2c2800e813701dc00786bf033606940d3831705c201dc2c4809b2a5d003e358800f0e0a596c0fa80770d7e0b8431186112da500867838ef1071e3b6a007c07702d6166c31095230d22003c9a380210d6e38840d9400f8b361884a918691080615c435e8f0505ba003a35ec0770d6f1afcb8546918df6184430c86910d6e55047838edb070a1d1c78e46b78c22188c2b88755051a01dc0d181991d6d18867b0859b80ee05ac2cd858b033606940d3831701364d1a2cdc07702d60c5c2cd9347033606940d3809a8b3701dc2b881a5034e391a18bc61100ee188c0d3828c81371ac435b809a83eb0c5c345956e813707140e0918a80ef188404d86bf05be09fc03b859b0df21af402c882b00b63cf402580572c7e01546fe81f5033e296a0fac063008206dc7288773270207d440183911c091af635e809b1c851af603b87890136188435f819f03520b7cadd8255275a690407c982906061af2415c82b049608fc75c482b9de608f476446bd8c42188c35f83532c9a188404d95390b361d4c1bc86bd0169200e0318f031c0e3cd47384789813658fa35ecb5b0f11166e7b0882b0c42026c35f82df04fe188c80482e10d7a58dc308872f00ee067c401853b06a6154c2aa859b11a6241496480b49057188404d86bf05be09fc35e805b00aa01dc2b8857d00c60ebc7a78f3f1c2e3ec46ff8e288d7b1884358809b0e0601dc20b96230d7e0b8416f81691d49026e03b86fd1ec2026c31086bf05ca09fc0da86210d7e0b9413f90090d7a184403b86fd0e5e188435f82e504fe20aa310c0770c421bf4745482b8a76147c0d546218c423a82181c283060654ca35ec57d00ef01dc72186bd033e20ac03b8e439d3a296e77883911e0d20ae03b86bd105606a4b2d86b10e0a1a2cb10825d025259349d6482b80ee3a2a35ec0772c7d026e0d48e2080ef026c71080768163075c43a409b813620ac74e409b880601dc16e80b100c601042c9809b0d7a1bec415963b1eaa3ac47ae8159048a167452d96dc905706a403b46bd80ee06a47b046219dc20e4c78540778162018c1d7840300ee265cb1d8621001e018c2c995b11ca6040c7218f548c4360b403bc0770162018c1d786210c22068422a8e6d1ef9165e275814483eb018cb2f96771cf101de03b86bf2c9606aa08ec27f035501de0fa86fb244a02c403183af0c4616542cb81ab023a) (ReplayFast.packedGroup 6 0x1274c988e59097e24242f88b033266181432c8de5151e3972484c90919b9262e457882b0a5a14dc59e48af905616ac2968537115e31043ae854d183a1ce496e88b91cb2315c9768359269e4d92457c5370a6a20ac457854d093a1b441b1993119ba6484368993292133b446ab48af905616ac29685372f121d741b18e591b920de45e4935d29050db6368866106d920ae2d5882b0a9a22bc484898b1446325469883572f3611245db93572e8a360a511c98b115e288caca8a2796de0d6c5c24a238b5620ac457898b121219043ae852d0a6e4ecc29a85492bfa5d14516801f0c82107c31c928b16c2213c2e7868d0c3e193c8bd8865332233024eac0370461262e48485350b5620ac4578b5b1316288c76d498b8b5620ac48486410eba57f44ea49098a6a22bc296898b0a5a22bc29a85ab1056289c36396c70c821d742a685492bfa3054619975f1211288e3ae8e59144528b66398c0f1d7a33f2511c54914ad27562a48a229317618c4c548af90565e2c9a7482b8b5614b429a8a2d10561904acc898b144e1b1c48486c70eba57f49648c03187a18e4457490998ce2fbc4848b78931734246b98c43195e262c5e5482b945a16ac3ae852d0a6a566432095fd1056294c76d8a570a8a4b64a07482b8eba1904afe8b27105615bc58288130eba1904afe841f251639fc5b0884f0b9e1a3430f917b06ae3302415c75d0a8a27542e7882a96c34a2c77f884f1bce2f6cc8d8c5494a712745b08a53083e66e2516c5ab0eba0dfc5164b6586c62b3a5b0c5451445295e95a932e94a73c145ae85b9170d28b63208271153e485cb6d82d703420a3a511cc3328851ade3688c3c8b571adc2a785aa93d33adc6b7498b8c721b1c1ab82651cbd255e414804d213d16ae35b852d0a6a14dc2d58b6112ae373c6e58cad1316372c75d8d070c6627a42a48d9893d30d7c367886b0b9e61fa4c5c52d0a6e14d46838c411446373a4abcb610b561adc29a853712ae37d468f8d8b19920d7c4c585491b5d262e4c5958a92af27a45b085ab0a6e1adc29a857112ae28b45ca98611252152467d4a2d8a6e14d435b85ab16c227a44ab8a2d270e3bc2516d3590a9232824abc6530a92255a4f4c9e90b5614dc76794bc93d314dc5b085ab0a6a1adc29693b3145a4d942b88a53093a295c6068c71172a16e413289e894af14dc2d58b610a6a1adc29693b3145a294c2a493652b2218cc61a8bbf19421b4498382af04ca22dc4358fa50b9e6492529c65326ca33b46158bb51926107c319930704ca22dc90898e71b0e5ce46c04a2d999a363c6918c5f27262f94132841f0c66195c15792e31be61b6c2a68d5d08f249143238dec94474c1c45b885517924dcc2a68d4292536104494495799da39046b349298ca65e9c30589e88b571adc29685350b5624a46e68d050c72255c655835712c62f1a4abc52d1ade1b1c29a8d0512aa4c5461f495592122f1a494c5ab0a5a1adc49489550a923adc3298f0712ae644c453882f14461a8c367983d1459288e32988c892af194c78399131142482464b86cf279525566578a5314ae20a45e54929925216ac35b852d2f12288c3298f07322622849048c0b2bfe25544ab882916c9302e9838bee944f308c9648c88944732bc6b98c4306b63af42a48d9a8b571adc29a85ab1816288c5138e4519d666942a48cf89c8b18e472285490c72669464f835712c62ef2722cc9106ae258c5d94a27b46a52f2511cc0b0d6e14d45118a271e1666944a38549136326c45c5882918c9289e2018a23981614d45138c0b28de288a605c5ab12534c5435b46478bbe191c97346bf8d8e39122d5c53512522d8477e8f190d7e302c5b58bf7083e18e41ab85aa8d7f1b1c96486be9e3330a49648c909dfb332c6c68d2106ae39fa161c2c332f13b6e5ff92c918c524a635b853516c23bf45ad8edb343e3c2c2a689289dfb288ca378a27972e275c4e9882918e5288e64a8a23144e20a45db4b61af121ada494d1650c6234c463a8c1117322d84aff945704ca22dc34d88188d6f14b429b86b712522cf275bca0113fe380e6448d3390522eb2494c6b7125214b459d49298d6e380c2968b1b0d8e14d457c8ab71252152c5854c15982a34cc75e8c788d6f380c77e85370d6e1cd4bd494bc8d6f14dc5aa85350a6e3c642a38b311606152c58a86b70e72213c40a881f25463adc5064f198a6e2c9277ece031dfa14d4591946f16013bf629a8efc9e17318c4d489ab1e0720a45c44efd8a8e152c3188efd28de49f45794efd95ea18c45838b19156611e4c3699769c0714dc2968e03167a15fc77e4a2d945a20a45dc4efd9c0614b459d8efd1c063c0a783c6990d8e23246444f038ca614b429a8b1b15f2506c4509209260a52f45674efd9c0614b459f4ef19e064a2a701c5350a6e3bc477e8b0315ea2c0455786c7334a194cd0f8365055e380c57b8af3257a622457f4f058cc2665277ec5371dfa2c945aa8ac125160d94781d2dd1172668a77ed46f08062c8a778c5351de22c12779d46f164d3bc6593853728de2d62770c6dd278a382276dc65333290db61b699329da31964c994ec9893e64c2763c6330c6e35fa306c5910cba183275ec35717c53aee5e482af1b953ae66ac82af174d3ade5a583cd07a650f45a845b58da616d2758c59104ca4a62007c00f30bd3a96007984c8d0f))) (q (ReplayFast.packedGroup 6 0x35ea489c52f1b8d1fbe36e8e268d3734a45038baf0b5b0d5c13287ef0d361a7c7e997588a332ebc61285ad2e250cee2af8549027a15542b084430676643c28c8d491af210841af99b91bba514c9ff8d0c8a330d7ccd188b325a214646a287391ae91466489862f0b1e0d7ccd188b325a2643c28c8d292516514c66a451986be668c45988b7103e20542109281125226ba1a0c3410a3126bea298ce508f258e2494d2d10e71244e1af99a311661da4489892906ae6802494c35f334618bc2c788b71a964a045e949138d8a1b246bd433b8ac215242aa855f027a110c6dc8db506be668c4598769067636ec1ab86c534010cee2a48555027a36e41af99a3116e15842af84431b6a34fcc87871310aa207c40a862f0b1e514c6b58cff083a11e41da931906762192221d90f088634fc6dc835f334622dc45987691b7235ac2688dbb28a633fc20e97ea89a30d5c934444386be643c26884431a9235e4c67930c8887643ca29930d116e22cc96884431a524a2c66a444388421ce422144d1b21e13441af89131a5266546a5491386be668c45992d10842244c39c8d7a92270d7ccdc84031412521c67244d1866e3524aee8ddd084266e46bc44439a525d84bf58ce48677110c14a8466827b15242b085550abe1344626813d1a9a36f42108a6b14da0cb4162937d17aa085c19d8de106ae20a4b928ddf2e8a375219dc2c5065a1c5419d84e909b6126488c87591bbe01dca0e87d489a336f44898de11afa35342108739109e2054a298d112e9e377c76c865525461342489cd4d1afa22461ab873912be214c2ff9345266d1d9638992a089a319dc6ea43d78c666042110c73925ba4abc1c6871e82e70da415f858f0d92224c45a92b2813305d431686cf02e626bc95988b325a20264138995d28ce5e1c29b817119fe52d467241758c96088404c81750ae205cc39a85690ca618b4bd3841b09a2296a110c09902ea18b43678173135e4acc45a88390ce2338c921907d079a35fc57c81812b3e08841eb84d18c3e67e21ebc9b714e1088630b83c503b65ec20bad95d0a62185c96d4173813226bc316974f066e272c9018d050c8a3434367873b11721db445992d1116a20e424f85153082144c675842509ea518c98192430aea078c08483fb02ee124c40687b28133026426898d92e9e519c4d7862d0d9e341439d88b90eda22cc96888b51072127c4e389c90a6e1454c20851319d634340ba81730c16108c27a9463248615d40f181e107f61aec2498b93104e0ab44008765245608841eb44d1813226bc31686cf256622dc3ec89130b9e1344c6c95ab19c6339cc2085d1199e33a4b73821700ee2e22268c9af0c5a1344c6c94670a6e33fc4948b8e89a318b424d85cf0d9e26bc95988b325a222d441c88b70fb213d492184d131b256ac83e9463112207846808b91137622042118af700ed244e31689af013248f4a3398d90a6e244a448c8b510721b3c981849b105e22cc387858f0d92224415f91a892271cd436792b3116e215432989132f8e17f431797a71a02338c67f8a852b56518c27a83790df61be48bf49138d9e4acc459921f25a222d441c8b8f12262e245c6907d2606490ca3184b502e622040a5860b0bfa21ac1588393050a4a6cc004af7847e16cc19349718d3e0d0a04cc9af0c5a2dc433089710d9e1914ba78c6318d231bc24d84f531fe0abc45b88b5116622e43ec885510724b443b69303252a519c298857720fa319c0f181e107f6222428980990212182c2fe817705465f1c3d7964e936305c425a49af8e6a0d8c1b29861155e4c545ae482b839a56ca0a3c147022a20aa316caf70c5a33f44d7978918c926be4d78ebc8c5b26c4316988f15ed26c63a78c00935f0cdc3168b8b135e5d3c67c49af935e33f43a7801d297926be15786df06ba0994162832d31b250046788cf5147a163c317822d116e3f4c67b8f910cda3342316cc65171626bc67d8357136233d431a896319fa2bdc97f862d0ea633e2600c62d15ed26c667d8c65171656ac1ab85cf0bd233e4b8c888512f3487c3b4897926e118b65c5862d10ce62b43ee8373180233d4632977f2e9e33ea316c56319a2153c679855b19e210845c589af19f253cc7a6988f18ca26c4b168cfb0c5a1cba75ecc0119c24b2467d8ebd31b233c275ed9050d9233d4ad597391716173ca478cf682730b14a5e946b02720d2a75bc20b1dc139fe2c886d32ac2227a306c60d25ba4eea72fc35727ce144a722c4f52bd513b624f930309ea612c25e4313862613b26bfd817090e11fc6694c1585926112513d595144d2fbe0a5819096df1a143154259aa0e19041389783051a0964bf64a2796b6289a5b0c273274d0f56073846107a92a3ebcc81aa94af22bc529c57d0b5520ee41d8e10945b18e431a8d1294471b1c3628d7e93171b7c73095b292130f4ca0248af8afa22ba460c967063522be3ae94bd097d20ae43a95e505c117c63208a5a897f12fc2d587570cce1b6446083352c5e419a2dcc6410d1912fe29b882b097e2d6429b852d105612fc6e78535276616ac6918d8f25161d7472c8df31b1e127462f85b92f1233322dcc84d057e523436497451bd912fe4158537097e2c944158537097e30ac2968d710a9a34bc2dc95250a92359a25fc82b0a6e22bc56c8537105622bc1b186d10b5619c429a875d1316) (q (ReplayFast.packedGroup 6 0xbbe8b6917322d20e7c87641bf837641c404790450212071c8b18081029e06fc3d382ef02624534174928928f20b4c113d34b144d06fe0c584c5011e4114263916d037e45e40a781bb20e204240e381c51fae020406a8791067245cc113968f21ee07e49eb82e9340604c43d187af0aca144453243399fae1174a8d81c3844e45ca0dfc4111d4e16fc1f8418b837641c404790450212062c8ba87970f4645ccaf881c51fae1e9c3c88093044e031c23b81c283730204a7b418b837607140dc80810316016ca7b418b838a45cc113808f208a06ec8388109038e458c7eb80d51dca45b482481bf07f6062c86a87a720320bbc737914c8373104c207904883171e443c340818672023c822818b20e2020419081b9032e29ecc259018901f077c8714475898a53ea0e1d3810f5e203c7c996f31fae070c420418b8102062c12fc25f215d062e040808f0316411423a8fd70386458c17787a3273e1ebc4208f9303465dac80c4841a2c6023c822809105e511d6040808f208a05340c58321046e203c7c981c722c629ec17796290f461e9c9c08dfb2de611d48b9480f834e45da3c3d6ab22e50bce179915884bf077c12f43398102097e19090e2837f0714b2b4081a29a06fc857833922e6097c2c0825721ee0204044808524be444c8bb82370f0e05440d490188f0f03c401f8051108116062c09178867345340df90af04be45e47c9833903b2074c82290710b02165e11b96eb22e516062049172867306fc15ad32b215d072e0708064837f023c822825721ee0204044808524be444c0df955f203106fe0d1800c8317023c8228109020a33cc838408f811e33c4838408f82be0354b91808f037e54840419173056a062c80c8ee512d245340a980df1fae546c0e5878e856b1174b2b96fb09d6684a047c1c101aa5c8c7eb808f02be07c407d91731f26165cb2b859a811f07048b1818b2032057c06a81f101be03ec7c9808f19e241c4083915906720e0c0bb914d0f660c143c896ad2225062e0d2917681ab45dc06a90af0b12066c0d381a522ea3e4c80c818b02aa07568388f9301ba072e3cc969281bb1e0cb2f40d58ae2072c64580d520e206847c980e903ca1edc9c08ce5039603548388581208a027ca8894df0a8a037206ac1cb191615c493d8f93017a02dc0ea80d51fad07560e58c8b0ae249ec7c981a92032038cb0b41cb8b0241140e581d52655072e0e59071056a45cc0d4857d1f26203c8ba42b59fae072c83880e303be14d42b89019056a05440f287b526f6546c8b996572d9a15f4cbf41cb8b0241140e5932a8b0345cc67c917703523e4c67c8581215e03c40a5857103ca1ed43db87a1270233ecb4f80af22d210ecb66916d22ee067c2be90710f0e45d267dd1770122067c8384cf98b0242bc078814b0ae24064538ca7103c933de0d090708b0316048bb4cf58316597a679c197203133c60cd917697eb05647c980e903ca1ee49c48bf522da1ed49bd840d074233c426294352d0e117486f4cf182b23e4c07481e50f6e4e043da87a12aba1e5a672d6cf1fad3356b6f87b48b77091411f90f722260bfc9eb4401880e0fec200917522da45a423784d928690c3e8a68237223a092cb2a81f922fa0c3c8bc85bb2c193346078917299173b940ac8157029605448ba914d208a406443a979918cb0c2417e84d70d8530960d0917698031904752431d820a0c74cbd4baf84be496a4e1d73b206a5cecbdc42d585aa0614a0349b186b226c2457c6d12945204e3ae89c30be6204c2fa867f102614143ae88af0b19204e2e788130a0a22fc7908549172129265248a4d1406674c9764b938daa16da5c8c8df11d623c477f88f8971f29fc5108a511dfe27425c5c9d91452296477f8a8296bb24744a08945125a4b6448b425384a627e258ec8eb12be23c2129c95113c225dc12989da917f030445f85e90eba14d4cb248bf8eba22fa57bc0f130d12a4e54996110e0d29c63db8a6da73e0112179c3392ad5019617980652d5929ae624835b1969296e73882c52b6d16de32e82230b6d28d67e882f11f792826282801c8047151c01147cf94121f3c07f8692941349cc51a868c940f4ccc7304a05b09242d24e4d4bd28d63a6ca5c489d883e3e94130917a9087229c41788a9102a1ef424e86390d8e0ed4a779321249a5ca4a7384b9048a102442147658e9e1b643b2923527ba492459a8afb14562d023b2c3731139146658e85192f12322a34dd4072426485a2d0d5410e6114662d08c250a3235f436882bf0eca35e45039307116e1f6442a8baf2a6a01dcbe38357042e088c2e78d7b1aee514cb7396c28a3359946bd83570b421d946bc8a05175e146497f8d748b431d946bc82c5163a16842e7869b06ea0cb4c3f87ed00391a6e2d085cf163a1d946bc8a071afa51ac3af869b1aea163c5d7826528a663646728d6b24c60cec6af469bb01a168658e82c5065a16841ba8563313a04e43a78d7b0ab61a6c6b545a19afa0cb43b28d790b420abc5d749c7a8ce192cb6845a1858a0b7c10187651af20d7c5038e6310d6221c34c88070b4250046ba49af89a600723b2c9af1afa1d4c3b28b1c925351aca6d94bd0be656ba3b2c92906ae26bc6be8667140e62bc2ad8c251ad61f742b18d751a522ebc2c784210cc61d924ddc16912ce3d6a4d7c929140e0d5c9f74929ae9e) (ReplayFast.packedGroup 6 0x203c8bb8179208a01348ba800720e2067c80c816f00ba3e4c074801b1916035408480c7010200740f2850719a90426407804d22ea1bfc8bc8179208a001c838819f203201747c980e90076006c64580d50ad2131426c888b22da1e9c05c85bb26550206407917702f241140269175000e41c40cf901922e601747c9801b1916031c243801d098a0202063c80f22ee01348ba86ff02f241140039071033e406423a869522f2203c0bc9045009e01348ba816f00ba3e4c074801b19160354287958d0ace104c20783e10dee45a45a798f303223fb487b82ff2b8d02060828133296e1e8a02ed17719ee001e003880f02f24114084804f009a45d40b780c719a2006c64580d50dfe45e42c0805d03f61314b6281330f4e1e4449e90f704ae5d047eb80932a8654b428880812bd501768ac80c7101e01348ba86ff22f2001c8bb801b082645a40d49019096e12cc02e804d22ea104c8b48041081e45b48b98179208a0424027832119a2006c6458ee31dbe06e43e096ab08c20e1c264878f2daa200416096a50fbd05e6026917500363b940e1413188f64c9a063c04d22ea006c06a8ee51f2605e40b48177208a04c48a6818b018e143a0c5c04d22ea0fdc20b91732b0a45e2098cee5003601348ba817902ee41140848f931916062c04483f7082e411c8b9917902625bac122823f05d243dcae39112831701348ba80d5018e07ea0bcd01902f2062c0b897a522e5070e0b186f7140e319471241799f2605c4026917503be006c7728179208a05dc0d54179821201348ba841319a2006c64580d5018e56340fd8a25229a40640bc813105a60ba4889818b2d9210ecc4b83c3133a27520c5d2b70f0505e63d1939f22bd031e084801b1916131484840078036001c07480e31f260176b318fd6800f45dc00381a91dca006c0269175000e05dc82281091f264564063805c82ef05a4bcc8875021649dc26b8e70818f45cc7c9801b11d6035428c80c7009a45d4003816903be121424381010b2e2c8cadf808a818f001c0269175003603548b991770a323cc4822810903523e4c8ac805d0876121c21e8b2322d21a542f4989680bb29f457a877f0a721eb4592835700b9001e0ef9019020e5abc3ca937b0f421eb43cd803d009a45d48b980c702ee001c04880931f263f5c07a805508023b5c99590e3046e05bc2dd808b082e45e20bbc04d22ea006c64580d502ee05e428880811fae159c237916d050a062c0df90451d9639ac1889515061d062e191835b229a458c2dd86ff22f1031e0269175098a1374aa69044810301348ba801b01aa5aac063916d08ba5cb2026c04d203202048388cd103e6585a040cc25101e45cc7c9804d203215cc739932b22d2250c5fa9044809b45dc0ef81a92fca438a00dc18b215e006c7eb81db2655006e00d907103a6062c15a401b84564114084818b215e052c0b88227043e070c04980e3009a020406a82ef0f621ecc3d787a50f221edc81f81bf018e079426282e904be45340b382dd21ee00fc00d91132e8608cc179837927e2143a177c18b0456411408490af0296089c10f809301c629940bb8511066e0bbca96951b2daa13143c782e90f860de43a490e31dca043c04082dd05b243dc19c86c285df062c857822b208a052c07182ef03ca070c084809302ee099419b8a650a22089c1ac821f1dca1174331825f229a0b7416c90f722b20cf418982e906f21d242b0810f0d860f3c81f86d70fc64afc2c084f70dfe45d21e7c0810f521f1c19cd50d22263d94119431385ba43dc16c904502e2062c8578081037e1ea43d187c727025434b2f91131f260bfc3409289046615840198f6524ad0bbe0e1822b208a0424049817704ca062c857814b044e0d6410f80e3009a1ed43dd937b0f42031c81f81bf0cc60afc17786d70cc645343f182dd003600fc87b42ef837e0afc1698391254e4d7cca7422b83b2089e10f81c302e2030c0c58ee522c607741509113224a0c4c08582ee843f070c0499019020e087c82282270f2a1eb40bb81d92ee5087e80c8107031642bc0a8809301c608ac3c787b1018e05dc10f87a3273e5a4a10fc1c304ca198c0b880c3031604b40ee8359020e42bc0a8803d0126038c026903f037e1b5c15f96350f36006c95387e30faa0e44b13401b898a117410c821f264e006c1fb83cf073a0fb48b641c3831642bc8c8878f0f32070c822814b06725a4c80c43398672453412fc18b04bd0ce60c590af2322070c822814b26f6038c0268e8305ba43dc01f82f30dfe45e42c082450ecd0bce0c590af22ea07ce2b99172838707640f981c303164494189810b1dca0bbe16c96f709ca1b0a0f9c18b215e46443c7879903e50b4e17881be8387062c85791912226070c87b878f0f865432115c799044f062c0f990ae8387062c85791910f1e1e640e181f3ac6a40620e1c18b215e0b74bca41bf829654720c5c08f208a06ec0e281c720e23f5c8b1809303161e343d782f2831707140dd9071038e458c0c591131fae0a840e18f9683730ce4207916c831701640e28fd7037641c404081bf22ea062c11785b10372104c20782ee831706fc8ba8059031613140479045037641c408481c51fae071c0278081006e07cc16981f921ee00fc113822b26ea45b4a7b83398126104c8b991692d560e7c3b14227838e458c04082270465)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15fc3ad875d0b622a743c38a4f0a8623f23c3d331116622c450d45b18b621e1c52886590d9a1e944e892cb14411e963d2952913f11e96510849d318a4cc23c3c543120916c6318933111661da445b885510e21ef432c87870f162254ca0867907f618c4be385b1055600acc1897fa8b630acc2d8805b00b2015c03980750bee24cc4c8979307264afc819814f21391e1e366807100de01cc03a85cf0ba21e1c3d4853f2b56283ca218a468f0f17442e786310f0e1e9429e95ab0f5b01c4037807300ea283c93e8a468f5356ac4f547a5ab5628ca3c3c5d10b9e4cc445b881f005601d41e98a0d2b560f1ca2c89be8b6f1d542db40d58eba03543aa875b0f0e1e944f78a910a7e15145268a37334a284a3d2c05b00b21b6c2e685cb0cda173c4f989f9123a0d94b8c878da572668a3c3c05b00b227ec54a866d292d035606a875b0eba2a4454486310f0e284a06ac57f3436016c02c875b0eba1b6c2e685cb0c1e187c30e85cf0bbe1bec2db806f00e60aec22e80d50f1a1e94486893324422444a25889b16b91e961b2930b116e1ef442a971912ca29e491097931326080cbc0478d953a29fc4b58363128218bc36882af10d5035602c805701a91e1e93e8a4d0a8623ea3b2c5cf2e311d8e2a488fc8d7f14647188a628d3725cc54846818a5e0012308d83f0d351836a2997d08b7728ec27a8a1a8b6f019c514459f80b601643329748811f19c40378073055e023a2cbd3df0e49160659f853116b1135e31c995f2729132632a9944896f107c30644b38d1218aa242d80328e511ee99c87228803612c98143f986ae25341cb869f12621fea1f8c2af062661f4aef43ed8c220aea1ecd47d0d850f3e326826f0c550cf6243841f2c590ce6326862b04e6386a189c6d5055e43cc2db92a90bfe5c6a188d76f106a405a187c6d9299e0074383430b884e193431542f3867e483a14fc6390cbe1c349f488a91142205440f92091bc64ebc98587371c1e0a7c35098f685df3874ac0870085a70d7c52542b5893a107ca16425f87a6472212bc65108fe608c97d422b8fe222dca8f4227909e22dc71e8512843f108424f99771cbe214c34f961280330ffc2d9801907b107ce123824b0cf107563758ee71c51073e865874721cd06e6c2990d2831703ec0f84179909e22dc91b4135826a05e4ba78b4282f304d40bc9665168d05e609a81b931b21464a298b351de22bea09acb45026a2b9c47a88f3157205e40c58753039d062e09a8ae7157205e40c58b4511ea23cc0e181cf90522d0a0e1c6d90e2e219c1bb832d058a51aca5e85f30616136c18d89bb0a1d06e655c813506ba2b9a0c5cab90a322d1409a8ae703162bec31c941b11425ce45a0858f2ef26774c8382030b9e2c34a5c94cf15a259c4595418b968a04d457388f7031622a4a4399c71681062e55c81790e2e14645a2813515ce23dc3de94870c9a062c5a08b350b1e18d424e9281161a4994139826f03722b441f582bf16561b5c89f41b9865a52e4add820332ea55ea0c5cb450a321b1c47b94872ace2d041d784ef0c6a59142cf4179968e2ae45a285190d8e04d45738e69130a2b4431a832d058a50045a0413591ee05e436c8135166a4fec9b341358a3205e43b2818b2b3e23dc09a8b430fba2d043a986670db228ac57d8ef92955062e28c81790eca23dc09a8b430fba2d043a986670db2063459a8f8114562bea0bcc51911ee2d1c0dc8b430316480c59a945315f64d6459586dd0d3605e496e88b9260e2b4416694ad06b2668a0dcc69b168e063459a818902e25d3c5a2851911ee66949478b2b15f609c475b887e826b19c409a9450831719c439a875f03162b445a286310a321b1cc8988a910aa2ae40c8d7c70b9e51aa0c5cb47168a1afc28c417982e206348a18b34826b09c45a18359168a23dcbea9857111a05c40c48519166a4a3c57d93131f0221fc75b8ab9165622245a387450db219ac00e956f271a1c02084c4e725f1026e207857d2ad1020604d8fc90102069c7fa408181363f240bc8fb5021200ac03a83c71f6a015c7de80591fa2557c7e580811fb20b5ca58410980ae3ef47b480450f361e144e140b38726006a04dc0591fa2015c7de809b1f6a02cc0e780ef003609fcaaf8fca8167015c7de809b1f6a01143cd8785273e00f40a5805b1fd601647e8802b061a4d847fb80b31f9604243b9955500b23f4411d801b04fe270c7b4410980b63fac01583f9021102ce02b8fbd01363ed4022879b0f8a0164a868fd08137015c7de814b01023f6402d8feb00b23f44015807505ba3f2c849809b1ed2543495f87c307f21e0c7f38f410165026e0d48ff48103016402b8fbd146a026c09a80811f6904d609a8179834a3fd209ac1351f9105361c7801a826b0e447f04109aaaa3f9a04dc10900ae3ef402c8fd1026a1f9c04d413580b63fac7f783fb00b2015c51a88bd1f7a131c7f98fd1047a05341868285264e3f242c2895b0902123c244895112ca551c4a7410980ae016419086df01ab0b1418d40c7838e3c22047c2bb00350206a7e813480d70e7c0208053048a01ac3fb9711090e0642026c0512805006e8bb804d215e069c7c9819b20e2069480c801b229a5dac3cd878519e9006e02690af22ee069c0cd808f208a035400d81a52032052492980df03a9017607d989a809b001c83891770a3e) (q (ReplayFast.packedGroup 6 0xf0c7d842538cbe2944c998a20800b016c4b983590ada22cc3b492d101aa01c4037802b00e601d4002825328aa0f0c3858a4713d61ce450742539026016c4b983590ada22cc3b4802b00ea14b41e1870b28aa47c4519936f14e905d613d889b06f9001606a87350e3a001402a808100b600ac03a85652bf6131429d83c3211247c48fc87c123c90356038806f00b600ac039807501aa05d438e82530ebe25cc1a88359000a0f1c33b81d30b3216bc2b688b307861da43859455148e330c4df45af80b60154ca4855f083618a42dd8a4d2faa16ba2ddc5bb29b2144a2ddc6a3093e1cec95a862c8b33296479989d8878f00141ac805b12e618fc3a880c1078e1c2c22a841b0b3218d4a2a88a1241215b452c89fb24fa28a22ccc07100de01cc03a8a83148e66e450743c780e201bc0158075226a56ac1e3456da6624c2c4f74005ab060d6402d897300e201bc015805500e601d41e1870b0b3216ec002851d329215b479084f3120e23ac36388df265a50cc4f745bb8ab2155434085bb13de28dc50989c527c629d2340c9fb148628a44ec93e3150516ee99895091172283c4df89eb26fe28ca2ccca6f14c21464a4a86c725e10d4606a817504a61c743af859900e201bc0f881bb0b760d422edc2cd262d16ee06a817504a61c743af85990b7601c403781f100b625cc2ac85db0d0227bc366865911924d3c4bb468180b60154546835f06ca4d3c48845db80e20354037817504a616640f885550ab2144438e875f0b7606ec02d897300b2015402b8a95148627ec1e98a8d226241647f491e921020a8407390308b7701c403781f10376077c02d8973005601d41a885590aaa14bc1e1870b0b7629bc4ec89fb19662a0a2ddc5bb0a32276c4fe8d55135916ee36385bb14c226e43ed93308b7751244ee862d196628ca1a8c05b12e60d442dd85db14b227ec51484210d8e127472f934f1341176e366865911924d3c4c3944312f916ee54a8a4d0b2a4d3c299435180b601543a899490abe18a41a885bb152a29342ca85328b7716bc52c89a113b2486c52145af8d9a196499888c9130e4ad44ba45998e3a1d7c2cc805b12e601c4037807300ea241c47d933111661da4a2a974511f1166602d871d0ebe25ccb708171030606042d78a950b3214ca2d7c1710b7629644d085af128916ee2cc93310ee2261a129c17501aa094c2ad85570aa61d4c47e813511ca23b471688ea84a71d0c0ba80d50ea6094c2dd805b00aa23c447288eb0aba11cca37918f11bd16ee47e863111e249f447542538ea61d043a39a1b0e2e05d438e80d50ac2158c34086fb0bb60ba4c4782530b761afc5318a89149e120451d46bf804e00ac03a86310caa12bc702952b2dc61eb4a2a90e520f622a442a83850cf5176e3a3856300ae176cad989508bb703540ba87470ea6158402b85db2b6625622edda1b00ae176cad989608bb7015c2ed95b312a5176e02b84812b66256a240c3d30da6196c210804b341e65dca02884f25ba13e427b881f10e222ac232889f28aa11fc240823f118e176a340c5633436016c18a868112ca254c4a8896112b6256487e83d3093e4bf48e24681862a1c742b19a1b00b2015c81e85bb311e094a2ddc6810d7e16ec51d847f14611afe522847f149d1a06544847f14c116ee35f83d30dae11fc2dd94048cef14ec002460d9f9a449c23091288b9329644c3836b12590756012802b1c0207520bac6810b921d3c0ba945301aa00ac0148025004e18344f8946713962a84531802b00ea14c43958a4f14360f0c48f8df114f21b34c128d188c1b2a843ad8a4f28a6272c50d8a4b06ca24e20bac0d50e9e05d433b89e70c1a11e4a2989b88cef29bc329875b148a514c4dc841f2f4e28c42af81348c1b29bc4f3865328a626e420e864b31b214645228f8302f219dc52e41758e9e18340ba94530f0d05d606a81750eb629643d2855f14861ea4a2989d88f53582c3d447a58eb61e942b4475b8a621d6a3d4c633312625123d2c07100de01cc03a855f120d1e1e0ba98d90f0e194c3d2855f11e2107c2d8c5b1044d1e963d2841f140641f451747a58ca616c445b822731fe28ba2d8c63300b6015440a8855088a650c05582ab2d0905d6a29817513f6269c32998d913b62784cd3928b083e5f7c4f54175a8a603542d887a502ea1954c6c85650f5226b44db98cf0e791ea6a3398d90c961c3c32a8633083a1ebcb34828d1ff2098479b87a9044e19dcc1398e714e91ea6526835f242105d6037807302ea18cca3398d90f5e0aec3d447af883a02ac0d081a7088a5b84408835932711ea632586550e2a46b4146897d130e0984110829082eb05d44ba8555262a26b44db9819129d1e964ec841d0caa63645148a590e72669c4278677150518363a7860d090e514c4ec878782ea157c46f45c98d02035454e8a690f0e686c3a18a910f4a29442e489050ac615844fc8a3f1dea13d451045c980b6015423f848713f217244e847a58ab624123c3c0d50ebd1d6e2ac80048d0303543ac87530b6f2884554805b12e62a443668a690b6e28fc3ad875113f237c452885550d011d6e02d897315224cc445b88150cb21b34015807513a20f0c965870b14a229fc2a8949f13f116de99888b51072196402d805509ea38444fc9949083610c4bd38a508b630014298856a81ab03542db85870b06) (ReplayFast.packedGroup 6 0x20402d805906a2107423c8f4d23da009cc0885cf0b6624dc36d85ca804f194c38788851106483c904809503ee4c1ccd1933104520d7c3e5826c804b03540018005004e001c014802b011e245c8fc8479004a2472015c08f0a5a2484496946f122d00a6003808f005214dc4a04029800e023c3988940804f03540018005000e14d4013843b011e015404087312a5203044fc910b0051009e06a8003000a001c0478027128900a602d80551f563eb2013d58300b603540018005000e0154040808f0ae210ec29a802701aa000c0028007011e24b2013d1f923e2687c1fd80e70922208c9bd806c804b15344664007800e2a749f98007153a016c02a8025078a1cba012ca63000e2a7438a8aa1004e0094014802b13e2197c02b8a4f0aca4f744e58a1b259659fc52586d109e60d640ea896480af14c439840079542009c01280290056015c531800713e223f40388a4f0aaa28ec9ea88b90eda031cac189ca818f331450d40718b2a5e244c94007800e157c47e4007954228ec36788fd0ab2001a02bc763154228ec36788fd0a86001e52794431435001600180d5000a001c02b89f2800f081c2b1821a800b035400181bf00e2001402d8055010204c4d0d80071512264c47e856106ea08e451d400780aa016c063942303ba0d4410f847f040e016c8f68055010201bc03981d30ac2421400e82bb000e4e848fb421f811e24ba0dfc54b037e153c472421b811e24720dfc547037e01c4d0d821b043e2a244c988fd06ea08e649c876f12c9087e038854f11b2599448283570c62150458e421b8a9e23b20dfc54f0a8e0014d0d805b037e23b412f88fa837f152c4724071800a686c0df821b00e2153c2a588cd11ca087c11188fa80e3086c0028239269e094c038892f258a2472129da1b11f6086c0df800500b2520a11cc21b037e0014d0d80591512520c49c421b86e623f41b98207811e23320dfc1bf12ca023c48641bf8dca0dc42ed4005837e00141ac86d90bb61d349a7866f343623ec47288d304460d420dfc359000a4d3c46640718cde5dea002c00506b201c446686d90e9a19bc48e9a1b126e15842a7855b124e24bc240892c80e300141ae8359343614cc36c874d0cde25dc46c854f0ab615844c489870902260202bc56311f9012e2b18134800b0014488808f13250016002835d128100161ac86d90e9a183c397400381aa00140df800300ae219c038806f00e601d4025934f1e52241a025c05500b6086cca484310b92012c4d089110cc223642af8e411301012e1af804a80af000c0df8057040e086e4fd83651239081e3a889d906ca245a02bc00510cd000e0028867037e0354001804b80aa016c4fd994908621d44b1585cf0cd232ec5c54003837e001433880d500b600ac02a8075010247448e483fb0006409410d843b040e0f0c8e14003800a03548e8805b23920fec02a808101ce0164897805720ae000c0df867100e201bc025807300ea00f40a480450f2a1e6c9bd880d26c24c9ca8d849323b608ec11c907f1986006c8ec99730d06147c65d8a468437039c2498823104a4dec9c0951b2de641fc0ce8fa6840f10f48ec81a91f4d000e0df800501aa57dc10389f900aa016cb15808123a2039c02d91c900b244bc02b90571282094c4b5859f062a2a4410d80030dfe4752129c059225e016c111869a843f016c02c80550c19081e4a0836106ca2aa41038904837f016c06a800500aa02040988351054206fcba7894083bb0154040805b00ae07720dfc00501aa06fa0eecc6d20b506fe0df835100aa020402d813105422334433835100aa020402d8131054211740ee81eb2dc206044a2835f1221077602a80570aca060c0ee81df124e25144979449124106fe1a880550102016c09882a1119a5c9c1a880550102016c09882a10aaa2514496859506c6244498a890c8263474423091c8800b094c09880052e9e27e2002c0d506a2001409881bf34365d3c5488941120a088c103d8ad12d506feba78aa882630014038806f00e601d409889070262094c06a805501020d6433386d9197623941a881bf06ae23e431a86c5040e3d8c190833706b2016402b8377119a0c6c15e95bc840f0a6446641bf86a2016c4b988d9111e464c466413180b625cc129835901aa04c433385610ab662b41b98cbb037e25444bb891d2efe27aa0dfc351037e14cca48894a837f0d5c103858f0c6a26440df88a912b24a04486420786ae01c4037807300ea28cc523821f126506fe15f83570c6a2644362977f2862229c4508927125a4aac49b413184a600144fd80d506a2015402d81c72846424c0e98973152a232c040804b00ae251475a821b053a088c1b789a106ae081c82d91ed2106052c0df968d02621e9a103c05b12e62a5432d8055010201642308463040e1aa479791fa86a30154040805b00b244cc230913684a70354002805500b66524218962b0b9e17a43a88b8b0ac62e42103c4610b6644da0bac2070f7e471a002c73501aa00149ee88bf0b6e1cd445f83c6800b016c4b9835901aa0154002962b3292173c2f484312e9e2e3c0ba89c5136e26b432c999482eb292495a946f2662284a002c735000a05d4ba785b682eb00142d189f91026001402d89730b4648cc51f89d115220d642b688b710e2035439a802b00ea227c2e7869504a659042a1852d02ea))) (q (ReplayFast.packedGroup 6 0x13d43c4412d8ae21d6c29884571b9a1d443b18dc1249204b46cb84f50d9e1cec45a882f0f13242ca39811f206d1d8e3ad85710a6237343a887710a72341422b864b0ec61ec46a0855f1b2e1b3c3c493f48f631c3c8a2475186b20d7c9a78caa825b15c43ad85310ee214e42af864b0e2a5ce436e8dcd1a82197c6bf85711a324cc436688b7117200a4438876d09e61d442bc84851b9a350432f8a990d8613c461f82bd025a076480082f68f5f0ed43de881529de48fc22047a9b0262f1a3c3c0991a411dc62b885a08a6314c42d0476384c21814305930d22f622da2d0c64b0b411d6e3ad98d916751d6e3ad8b232cca514c5808b5722d6292a3adcb232cca514c5808b5714960d64a2847458c3e1d1493c40218f4a33bc5c483650f16668c3b18ced0f4a33bc5c4878b055e19c445b88550042339cbb8822d1cc633a42e786450a3213243c340218042223463146478db6191a010c7a519de2e241b2878b055e1d8c67686530ce200843b886792ee21d6c67385df19d20c4c5428bfe8ec72bd43d28cef0ec65e2463147a58f4a599467647a595ea1e2c38e87b119c2158c667854f0a3211fc3d2855b08ae14ec24f92fd23991e963c589a913560dcc7818c628f1733ac3d286670f162bd43a998ae8f171e2c6748bff17121e943d78ccf0f5218b43d8c56115e91ea63b787a918c51ebe3d2856315e91ea6cf094508f4b1e2c5c48cef0f4a1ea23d6c5f304b11ea6674865d0d9a0d9467692b111661da43b18c63111a515467347a5ae9e33aa3c5cceb0f1633bc3d2854f15e91e963c58cef0ea61e364b986db0bc2396438184d92b1a491c19a87e48f171e2c631878d262a2bd23c6c63d19da25cc5ff83632d9a1c2c67386350d8a22ba3c5c63d0f151d8e3d28ceb2e8a1d8c673477186be1e323adc35f19d6636422b8a3d116e215401095ab19ce5dc4be38b888043173c3ad8ce9004233ac2e895ab19cd00863ad974500425d3c676402186be0d5c010475bb01a339c3ad8ceb0c7a1dc23add80d19ce18bc3d4875b19d91ea6c068ce70c5e163c2e787a917111e1e3c380988f530264c6c94cf08ae333c22f81788f4b18c43ad478b971233b44c286310c6a339cba28cea8f0f533c667477199da1d8e31a875b930a2e223a8c3cd2d9a5d5c3c5473184020752395d8ad1292070a35fc37710cd115e39b845728ce35c222bc6bf0e6235cc395863908ae338a398c6bf0a9e2c6a395c7310e56322235fc75b1ade1afc6b987530ea11afe3988c8906ae1c7435f475b940227fc3988e028e830d5c4bc47378cee1cc464487630eb61cdc1ab923d1ae11cde3a08d730ec635bc28c8731191227fc5008bad10520abc39b8d708ec71d046b9873119125d3c6b883570d7f1afc395475b8e8235cc28c8731191235bc3af853919c6121c3198bad3126220c90486a88e6f194c3988c8906be14e4671994311061cdc99e47418e6232244ff8a010cee59946b887510ea61d023a8d6651ae21cc464483570e2e1d4443387dd06b235b43628635175a5dfcade8c23057a52f426d89288ea31cc44f447419a6635ba398d78916351cae4c28bac88af0f0c64487132a52349c060853528ce09b46b88d6d0e62163c31a872b1ade115c9ec8bad08362184132948a8e5714d4a3383c30e56322239bc26517591cae6b88bad13fe4bfc39547318d8a1caa35fcd710c6a35b435f88a12482482444699c319111afe6b886bf13221cae1368d6c8d7f35c4a708ce2826f052c9d181368d531984cdd43d982b25392001c00307b10ce600183388d37000c3e7468380062d82340c0031dc109660018258897f000c25f467f80063ada33bc00314ad196e00189ec86ab000c1aa464980065e82306c003234d17ae0018e888bcf000c2f345db800660a22e5c00326d9172600196d88b77000c2f545b78006419a2d8c003269902fe00180be8b5f000c86745a78006541a2d1c0032f5d11ae001846a8b3f000c86d409d800602722ccc0030cfd15b60018ec28927000c9ce43b780060eda240c0032a31118e001943688c3000ca7b4431800651b21e3c00329e10f0e00194ec8277000c09d436f80065f02168c00305a10d460018fd484d3000c134432f80063e0218ac003295d0ad60019228853b000c936429980065262136c003290d094e001947c8473000c96741878006061a114c003285d087e00192de8437000ca0c420780064fea0fbc00327c1077600193c883ab000c9e241bf80064f1a06ac0032705031e001832e812b000c9d4408f8006482a045c00310950206001926e80eb000c979407380064b3201cc003007101c6001808a80df000c3338f8080db182c72f405b855e2aca02bc05715b2152c09a874f0aba155c5668acf159613d49ee8ac72776121c424405989f207842bb40579556152c09a866f00b2015c5634059890e323c3638aca80af233c46888291c422b1202ac35d06b62d7a015c6530b4d00a69138736804f1984151838f20d100963378e20800f18dc15a40058ab604d2001c0d500060014003808f128a00a406a8003000a001c3298025011e01bc03982bb125e24b40158917004e121c20f85b1123900ae03a80c1262624442ca89410a721922014c0d500060014003808f0052560c48b402981aa000c0028007011e009c48e85591199009e06a8003000a001c319808f00aa) (q (ReplayFast.packedGroup 6 0x129c25480b704360aac58280b71a2219c4069817f19be3b64246c1ab0caa077c84d42ffb2c62bac03184f51b350bde2c78519197231346d18d9129de1b2438986d7057e5f4a014c125042a080c04b864b0e6614dcb3294db31b2514c28082ff091a15d442c885725a2482417b87630ca600a498398ff0d464e5c617476385ee192c04b945331b21ccc29b966529b6049410182150a020bfc246857510b24b4442d87bd0ad25e243b1479d88ae4eec6b44763824a085416b82030c961cbcb3294db31b21c5473684990f124e5c9d242f78c96025ca2998d90e5e1ccc29b966529b6049410182150a020bfc246857510b6215417b82d70416026437d8d170ec618bca878d1c891b0bfc325809728a6636439787330a6e599433894db024a080c10a850105ee1bf416b820b0ee21c54243848f091a026437d86f1066a4ca44e989d71a2e394c3b196fd1a3a17448319139204e01140a4821d28e91d8ec4296e687e31b249f584b885ff192c04b945331b21ccc29b966529b6049410182150a020bfc1f845018a321e1c3b186330f3a107c575850085ff121c17f43f18c961ccc29b98d92cca15a4bc48125042a0b5c101872f28a6025c38a8e6d09320fc428c87870ec618cc3ce841f139e4e5a3cecdbd1b6a1e7461c43f1842a080cb3298d928a6025c17f86330f1213d409683f11b36364c617879d8d92169492599c4825b669c64d8da906be04b23c4c0970c665994c6c8457272e213c96e8855144e1c7cc498bb68ec714643c383b50ec636d23c3c0991a211d8e1da841f0a0337549e78d9c87e3115c27a83b51b250bfe010809909ea33f217bc64b0e6614dcb3298d90ac90496325872f0df61bf448582e505920b1435a82bd240e0c843b89665012e5e2c9448a270ec6131417b90212252473c8e5910302aa102ca8687c70f3a211409285010ce21c543c390212252472c881896d02aa13ec95f80df0576070417f42f7acca289c3b892890c961ccc29b98d928a6025c33882f7090e00843c48ed9265231cc5cb92eb07e234723c4c47f090e1e246308c6b0f662dc23c4c4870ce21e246bf8c03171a4bac1f88d028f1311fc24387890d9246043d8c55f15f91e26c828ac70abe2ff217bd665144e192c399853731b2514c04b85190f120bdc67f8d0b180a31a42c786c91d551e263388ed925d61ec217bc47909161e2417b908f19621ece975822d0a651e263878bcd230a2f0c2c786c9113a1b4488042f7898a19c417b8c1725d6311a17bc2af0ca64c1c17b889911765b14b394763acca481c17282c5144e0b243b892892f160cd4325872f0df61bf435a89010e6614dcc6c9453012e19c40a187632ade4a94045804303561e1c2e381710f12121c28c87b11de2329461c889917851d8e17282c512020cd40a19665240e289c164877125125e2c325872f0df61bf448586c10d6a1ccc29b98d928a6025cb988287051255b42e380ab017a1a0c2d887870f12121c3198a270f62194c3b1972f07b622dc1d68815075e539c6528c3917860fc46db47b18ce232e49948bd507e2376a3c4ca270ce2026468e8b9726520fc46394787a042414c894955f22051dc6108877106660b9a3b8d4530c961ccc29b808904220214b3298d9035204a41479805050e0034341825d05be570cad587070d820f2c28783ad1f72260a17fd2bf0566078c85340c585fe03123b1c4792302121ca6a822d1a8d145ea5a8517083e0082322c6330c5e34022d0c5191baa47846884539affe06c2298c5ef0df6118485a44a3821e381c0d544a18e72545c2644267812e19c42d0853918e5098e31984873126221496882af0cae107c14893970a2e098c13384a1094665e21b6c6330ca65e9c2438a4b0e3e565ca82836d1ced13fe94b871e86db4b7440b8159081613fc0f1851730b23b5441f40978c8a025c3b1974f1af259946ef853128a636e46868771262a2f441b68c488ee336e46868ddf1af232d4aee98090d9e0cec6cf47638c8a025c09a443f83aa10fa3adc2c52f32398418482e08ea340ec854857308d9025eba7809686530ca410880c4887f1bac738412d9ac2292c6d44097acca1d6c38a87710a7204b421f80211b1a1d4438f92dd272e1264a3f86a7012e3b1c36e8a772e720b14ad58d191852173ca478bb28ea30d641af934f1921025e6c68a19142a025c2af8d2c812f4e5c25184a1083e145c388865f02f2219440a881f012e378c70793ae89bf11dc32f8028812f025c132826332f110fe09687710a7215c43ad85310ec610fc94587b2887f1d8c3a8812d0ee214e43ad92dd087e34843d8871e887f214c3ff884f102a15c4325841f1dfe4d441da863715d645ec2e784f329ce10fc1018271015615cc36e82870e0e157c155832109be0e6a3b1c751025a1dc429c864b0f0e107c945935115d6213c27a803f22f636c451c82611cb91d4609687710a721d8c2628751220a1e1a3b1c75b0ee214e409687630e2a1e246d886dd2ece1d6c3b88539025a1d8c91e864b0e2a085448594732ff612142af81a5035239941d1961500863a8c85a47898eb61dc429c812d0ae214c43c4862d0f621c7c96e87b38abe59e23d8c35906be4d3c637478994960d641af8365269e2e023b1cdeb1a26292c1ac835f269e32f23a8c12d0ee214e4262878725164b7445c87511bd667045eb4751a47a) (ReplayFast.packedGroup 6 0x36e01481290e2a192c397873303520a1c0558dff28a614dc04b867100ea018c021828f0d0609ccc028771033e5e1cb3298d92f1655bc2b286e701b60f2cad585cf0ad614c451386711db2535484799a3088622dc243847f10e233648798bfc81b751cc1d683f3271a260c95d40ab8d6a1acc73695c280eb09bcbf440638c961ccc014819f2f0e04a40d4812b023e1dc4b32853731b2514c04b86710e2a01d403180db006202ac130861f05fe0c9c1108125040605e41d483db1bfe17dc287931c82f30a1c1b682f6824b05e4092436daade0a1a193cfb907ca0f2c041855f216d088611085190f0e36f41698dd485ff56ac10a94730bde0a1cb6682f7ab721832110c2f70042658c11042f785ee325465799a719810bde319801f0e260bfc17b8c2d05a6310a17fcdc51b52379c25b8bda85ef0afc38982f708ae366c36483b50b263cb217bc7130c66107c1698d89176e19442e88eb085a73e94418924c844300846078d171a1231cc68e8b970d920afc38885d117f502ae32587330052067cbc381a92cca6364a2980970e2a271c147862b0556080c10a8e8b0c9e075409281790442303c63982bf01550886ca1888525a21e7417f928b1b8905e632587330052067cbc396650a6e6364a298097013208840bc41258c961cccb32853731b2514c280809681b71c543258029025201d4399819f03521dc401c821b01a6036cb81406385a61a0c0fb4029acca192c399853731b2514c04b94db005251dc1738203042a018c092809902f2088428042d38cda6672110c487044241f4a778aeb10c230bc64b92092bfd08863298457083e5e9c1138c87327a2eaa0bcc0990ca614040bc84571c8235820bcc4870ca641f46c9999918610496031802905c20af417382150406025c32587330a6e5994a6d98d928a602ac0928dc51b0637546d48173a776121c7174125812e514c325873331b2599429b94db00520b9c101821505c20af403180ab28ee0bdc24382ff1ad2544c3c440ab8a6e008467e8787181e274c4eb8d171a12658c27a86d70b1e18bc364871107e25eac3bd83b1106e2164430924300b215d499f85d10bae0c9a031c02905ce082c10a820305c2025c338864b0e6614dcb3294db31b2514c03180210156303c68b8d091a221b2409286d51a3a0fac66f8ed90caa57ac4fb84f329b90496a29806300426364b3280ab1a121274388802905ce085468b86c9012e18bc2c782e1057a082c10194db0ef61ab443092dd267e1ce42e88cdf07d63472055d45300c6008401482e1057a0b9c10a80970c961ccc29b94db31b2194c055858f0d9204946028cff0da2630c9824125a8a6018c01098d9012e536c014947705c20b9c10a80ab0c5e0af4101812518062b1c2af8bfd02f20884bec41258d9218bc2c7870f0da2180463395ff116e22d445c87bd11261db499f85a50b9e17442588dbf3252533c66940ab8042301c68086d11be21ec466b406380520b9c10a9477012e192c399853729b663640318653015604940b98457184e323420f836906d905cec6c94db005251dc173821500c602ac0b98bf305a630ea0b9c09731b2192c399853729b600a4a3b82e7042a018c32980ab024a121c31986d12596329caff88b710aa5734c4985cf309d049628c8c45333236d2055c09700c6194c01482e70416085410194772b76192c399853729b6636405585190f6653bc1af886124124c32055c58f0ca618cc24380ab08ae107c113881510aa2064c2c994304c253e2055c4870ca61b24a7783b515d627dc4308869100e17449048817110e1104ca180ab05561efc7fc89b30dce1adc9594063812e18cc01482e7042a080c17094770c961ccc29b966529b61dc4c6c945300c6121c0928457192a360c20f858f2c5a2eda092c0970c96514cc6c87330a6e59943b894db005251dc17082e70406085403184870c6604946e294ef100e221cc498bca824b121c1018aeb169a04940b98171035609fc81d41738c66450c427885531262f6a092c6c10d6a1184283986b08226072031c2bd0a3232e46de8c4d0b423754389849d113a48bc0b8858f0d92018c3be80ab035604d427986d508c261ac2f28dda8053025c325872f0e6614dcb3294db31b2514c38e871506420494101821504160b5c014876302e61a8c73681d5016e1efc155848d0a3232e46de8c4d0b4237541ad889d02e21ff40d581df0735123605b8633090e160459380d302fe12346984581890e02dc13987c1188632bc6e287af06b61ff41cd858103be403a3e0c487016e18cc5758b4d01a605fc2468d528f7f00c401680b704351a8e04b86530c961ccc29b872f31b21c54736849903aa129c25480b704360aac3519943110e2214441880725a248249cb8457181653bcaff8c3a8d4714643d986a30da230e45758c448f67194c6588ca517e2227445b93048d470d7c95988b70f7a2154a7793191a8a034c09a4173812e192c39787330a6e04940148763042a0b5c10594db0ee26364a2987150d4639b424c81d5094e12a405b821b0df60cd401081730da21b345f38c0318120d7ca67871f29ae2ff20b9c70f00421ecc6018c6702e634023d9c0b70ce24c7c45992d10a2e05c40d593472ade11823b1c2712faa062433f46a38e2a514c325872f2cca025c3998537024a082c10a82d70052345c3178e6d03aa)))) (q (q (ReplayFast.packedGroup 6 0x90c89190ff03f25aa4b24418f831e43fa183c4dd237213ac8d783fd2192131403093c3008d09de0ae810b1e1a08f47259122815b00f4020803f203e46ac87f828307423bac05641bd880e46d2062d24f12ce03120c7d1831e1a08f4123824b224645641b691bc8223014c1869683235d02e607691b4815f46d420486ff2379018607891b4801746d47ce816b01fe201400591bd175e15b41db91af235646e421e87d1203e00660d291ba8017201440587910f9a46d47ce80ed1e1a022c07f806121fe0914088800b2372407cb479051021625a40cb91a520f2024405791ab081a46bcb558fe117425c8c0de8277098a151c79c818f0032448a057c7852d3d01867ce91b50116018416e80ae80c31e148da8f9d01da022c0308413235610f41834061a35e018416e901e80c346e48da8f9d01da00ec0aa80b9237601840cd907880c31e140308f9c860f5b2483c8255833646ea057c8050f0a03b480f840f081a46e48d5843d10ee02ba005c80501da022c1fb80ff022246e40aa968f127a3ab48288051235e002c891411187ee103c20991af23560e7c21e83b8805b3c3407f83b72372044480f98bd005a460c0b58baf235e09546fe9051098e553212ac3070b79044612a8f0d02225722016c321005a00d423543a982aa00f4203966e868f0d1caa9408f84aa023a1b6d555006a393a19fce4306a25ed219ec301060a54ca193c97b1dd10bfe1578d48801f0cb400742f78842127c72f42db9c5a008214ac6a90fea63f2149ce091ce20dea133c4a509e215543104227883a19543198815103e21544328445275e0a542644221895a00e210dd951114107de388890e82f313bcb9e412d803e2a9a092c01f1b1d036e00f8d2281a3157c66f40ab95de33243ee80d10a9e1584c56855b0ac6018c65680ab190632845fc8cc918e23abcbaa853281a31d4c3a78cc88177192404385b68157320c6568cb7197e247c649409988ee225c8cc8574812f173c2f097530a65018e0558b8116ea03445c1806311420262031c09716ee2ab405d9209261e2dd40558b81012e2ddc0318b850e724cc4a9f8b7281a302acba78b80817715545bc40ab81562de404b8b770aaa2ab2055c0ab00c62e1404b8b77155a18c496b855f16e502d61e6961e812f018c5c2801f17061b3c04b8b810c624c7c4598769272a2dd204bc01f17062ab40318b85012e48645bc855916ea2dccc848098812f1b1404b40ab803e2e0a04cd9bd012f5d145be406380c62dcc2b18aac80c7018c5bd854f1559018e0318b7916ea1ce496e88ab012e2e04cc996651705025e031857108ba219c3a980970ace02644b989350bc21364930870881331d4c2b881c2812f018c5bc8b750fba2df448f8b710ea61ce442688390ac23abc5bb8e150a65018e2ad8aac805302ec10d401f8c961c5404b867128a61ccc29b96650ee200a408f819f03525e1c03a8063150a007c0108e810132099c68b8d110d9261845cb8657055e099405580c32c9a0a943df87d703aa20bca818cfc81570264b32801f28a600a43258733035201d404b8537034a0084031832d31b234245428d170c5e02ac5cb86c91a22067cbc382670e2a3a0436f82c5023e1bcc0ea8cfd2a0620c458287d900ee085c9df40ab9a2219c466f8ed9016a128204cc0630e2a025c338864b0e6614dcb328e81003e1dc45428029035201d40cf9787034a6364a29809903aa09cc3df964d0de602a420d82ab065a0b1433880ab09321fb41ac84d333464aec45b88b30b9e21549688e630a261912055c37d1409007e04b864b0e6614dcb32877100c62a1406d8029035201d40cf978702520694095811f31b2514c38a94b91d02007c05581f707c209cc13c807103aa03442b440ab865a19c476c80ab1e023a5c1c88eec803f018c04b864b0e6614dcb328a8501b600a40cf9787023e636438a801f015718cc09280ab1baa3714660833d17b5049631984571afa325419e8bb681b7025c329870f0c66018c3258733005206a403a853731b21c5406d84570a32107c24397a7044e215433d82ab138e1efc13098e7087e358206dc0970c66018c162864b0e6600a40cf97872cca14dcc6c871501b60cb4740849902f2121c0968bc53126221444192d124120492096c48720fa194c3878633083e4b2c525812d044e1a841ac885510ca1fb41498aba82f336d4c608ef0824b4e5c653835f3345036e0318029023e1c54055c3b50d9252e47408203093252ca031c64b0e6600a40d48075033e5e1c09481a502561dc4b32853728a6025c33880ab0406085416e80db0d0600e410d81790ca6049436e8a272f1655bc03195b90152106c110858f0c5e42d4a6a908f327622dc9864221a30242d20bcc0290252192c39981a901b6086c03a803928a602ac16e819f034a04ac3b896650a6e025c338978b2ade56e43798ed92169036e05582150406192c3998029033e5e1c0d4966531b2514c04b867101b605e4513978b04c2271cab783cb044231cc1328b9684433dd46d5833f192a32bc5758cc082f3036c01880ab042a192c3998029035201d40cf9787023e599429b98d928a6025c38a822100c605e474542218dba1b6c11040db805202ac16d821504061c5409284a70dba1b0a055c64b0e6600a40d480752cca14dcc6c872f0e2a0a3c13980ab00c6036c0bcc1d50ac9) (q (ReplayFast.packedGroup 6 0x46d49e191bb001613d40cd81a720f23e743cb87a30f4e4e043c88aa308ee5b02005c01320a2006480f81050292048c02e91b90026414403484c7235e46d42038019203e052401e804f0f364c9c0059183063a08f412590ff224646f40fc8ea68017004c828804f0032407c01e814900ba46e48da84070f364c9c3ca87a100d2131c8d784c500c246ec9e1800b0036092411d91bd224638d492e403180c201748dc8019203e004c828803109ee13ecaa6403180c2017406e91af236a4f0c8dd81c5033603dc83c803108ba069c7ce80f50136018402e91b90032407c0099051024204140a4803d009e02443bc8111073a0c5a018c0f700ba46e400990510032407c06b953b006202347ce805f01ea0444090c237031e05ac0384111807a5cfcb6b40f581ee01842b899b281bb018402e93c308de0714a7f409b80ba004c8288019203e05248d598bd087a0d1a030c05d2372026c8d783fd0032407c030801320a204143d5409b80ba46e400c901f00c201a48dd98bd00264144b66843b089e46d47ce84070136037483c80f50f06209cb7984911fc21174b8440f580ba46e400990510032407c0a4976c81bb0414b64936b0f2d026e02e91b9236a02b486440698026414400c954d203d018602e91b90026414400c901f020a013c03080692d4e46d2034c01320a2006480f810502920184091879f108e01748dc80690a05018602e91b90026414426391af098a006406e98bc80bb004c8288019203e0524016857100ba43240308a7080bb0174016406baf12018a016d1b50026414400c901f0292013c04d808907ee104c2078417235646f48dd80f52cea0ba4016806b033641e40d38f9d03ea091411f90ff2b8e448a035d0c905d246f48d791ab236a004c8288019203e052401e804f0222448cae390ff048a01ac3bb4111829200f4536964e81eb004c828801929fa407a005c1a7001500b607880ed005a432204dc01320a2006480f809b08ea574a04dd1bb01ea41e48da90c901e2004c8288019203e06847ce851f01363cac87191a5092e074c7f081110ace1174b60878f0f320112088c01320a2006480f81050292131426c8133235e1e9c057c3fb07a9026e8da801320a2006480f8105029200f4027816f03f61bfc057809b098a46f48d781330f4e4c9c1ea823704923f84adc915881eb00640b881ab2192006480f91b5002641440828149007a044426281330f4e1e4426c91af2d560a147f0823701ea176a088c019203e004c828924703f6612c009905123063c3417482f12246438c92799e512e617042df9640803300648648121022241e48dd81a91f3a4f0c009976520a10486090857d2375048600990512192052c09091bb033e06a483c8f9d01d23c3c0f284c50f6e28949c091ab1e6a46d2090d1bb219201840b4801320a2052c0cf809b20f246bc090850f144a0fdc20b91ab236a46f403590ff05ba460c12583952dd6456413f8f9c824343240099051033e41e4262903f0f4606a49c096611f3904460cf91ba8207018486440dda86a4a74aa5960f2dcd02b60788407008d01762c491ba805b069c7ce4013802607040b19183015a41e406e858509ba2874b48901f02a64f4c8d78053236a00b4081805d1f3900b68c1823d048e092c121818f224645648de802d21fd040e0fa96cb2355037606e8103017302e47ce40dd81ba3e74081c121002503760b191832372056c05690790026057c0e080dd235e13ac0de96fb13ea040c80f91b502ea0d1c21e91ab0222063c3bc41758076460c8dc815b317a0444b41818f2d9a3f843b9843b2e69037605690790076058c8c191b902ea4c9406e4175815a41e404881632306004c0e08277236a063c02f416380260704786862082bb0c1412895e91e7104860d391ba815b0954009405fa35662f4545401380264f0cb4e805f1e62075cb3181aa80bf5a7483c90c91fc2017c8d78175203e054408391b52d561e3c3cc812080bf058c0098571060e568a009c307219201840ae91af002668347059079234a017c1848fe1015a054480f833d050502b60f28e830f6a0a849bd91232a360c1422e8e2a80bf43241838013341a41e470591a502ba46bc03091b902b207943da937b00be3f8404995652d5a4564891825b060a57a4b7b405f88de075ca9d8a8e802705748d78307219201848c18157015a46e40de839f08de075cb41953b2f3246acc5e91b51f3a0db402f8012873f02b48dc81bd21920c1c030830d06da6194b2440ada192460c0ab815d235e0c1c03081632d3a02b483c81e50f6a1ee49bd8309061a3f84049951b08ba38743c980351dba4694b569123236a16fcb4b91bc8613103c0eb9687006a5a420aec15d2d3a41e40ba901f21920184b0b4175860e3c34085986505063cc48d282e91fc23cacb7b8e8522460b748d582a10dfe43fc8de859d02e9057618390c923720564184815d2f326194141969503ae469483c8fe11d060a8489183051e550c268dc83fd2192014c183806106da382c8dd90c900c246e40ac8307341a41e40f287b526f60ff418481d71fc25aac8da4309a19201848dc8159060e07943dd880d2bca04d418485ab0a5a46d433899f127a215ba1b6d01f23720db4c5e839f031f460c121818e873f46e480f803d21920564b6e436da19200f48c1839522b205649439183047a) (ReplayFast.packedGroup 6 0x99e10881a9065a52e4add892904161b7c3208a250df242f434282590e320d447214259803e093c29d86131ce1084619694b9065608441628259248e1f944b982672f3225cca5c820b04220cb436f82c5045e4efa133c6df1181096619695bb065624a43a986df058a1c1c05f85f304b212040f495f304cd0b3e167985489ef007c5aa44eb86ae002a270c01f0ae215042a3970f16522cbc7188b30823706c40da811b1bfd137600f97da815f02bcad2985c89ab644c4548855103e18c423f95ed245a1a9c7e944d1834a065c29544b78312501a258c01f16b10c06180896c88db3f7c39c43d5865a536cbc3819f032e5f5a0cac47f08ce11940ca96f48683182c1a043b98cc2018a091c1072732048a1c5d153071a0f5217cc46d05f20ee41c58395229d125e5b7828c861719bc185404daa3601343c74491b126018a246c747239911d6290846288d720ecd0344519cda0b82088c49b0d92044202ac05500c60d845f4444f8e36289a222d6c72d45110e15f82230cba4ab2220c51d086110e606099532c06084423041fb8d9a07ea21bce0729d110561af836500c5101e2e88e7e80cf019c3aa8b2687ff19ec0ab81f315ed00ae367802a87fb604c55f43f98afe006a1f8c6d312110cf639c833c87d71c3420e92e10e51010ea54804287cb00e40ea94a087b7193406080750b450a2e30f824d2d020a2a1dcc321072211b217cc46d21660e1c1c6914085bf101cb9f429985320b7a11bd48905f107764b9828e837f04a40d5419589921384cab41459c1a1d6a08ec8492775043621b8038818b047461880c518aa158456940c595a60314629811d1862155461d810d18a21d6431e93dd189e301c74c8c26818b051462a811d18620434628881301890516569811d0ac230c2062c0c5188904760ca8c53023a05140628c54828b309c0ca8c530d8e2b4c2b18c190ab630ec17b8144832b0434ba78c50823b3114569854f18aa153460c8543308230ea086cad3023a043462a85611862158c60c854f188a38b46134145b11e2fca086cc27003e314c569810d11421344bc48bf2823b007c629410da412668c1b28b68818b03140868c3b0ab22b4a086cad3021a0d64abf8c26821b04349a78bf2818b04345f98c19018a30ec96c9a1f180e3144138832f24f25e2421c40c5983204345f985710e6a063408e8145180e03144894145b21630c42aa8ad2821b0514603811d0219051656980c50b2a30ea08ec6c7184d04369f488a124121aa45b440c5830610ac2ac852f0aaa517c6138c1918621264bfc86c70d9e13d46288313097218fcc0a40a782920e7a03ec07d0d2a065403e80a70d2618fc16385e306a657dc11b8181031a14ec0a240a780fa0b1c2f1835324f2029ca5e81810871029e34a85f30dfe51dc095825880fb0b1ca03811d02561eb403e8181132e51ac1dc407d823a029c0c6810d0cce219c03e84af075617c2053c2c70e361b743f786c3037e077425380c500de157405384db0d0e1c02062c6dd043e0b1c0ee871b03020f9426a897306fe031419680d6869f0b1c38d834f0a361d24361411d823a0b1c1ed806f05ca09fcafb81b50cee3df21edc2c705ca09e41a9411d858e0b9408e82c705ca0f6c13c927887cb52f41bf43db83024e121ecc0e52d9d0f561c290c2879719dc29d43b986fe49e21d9c335025651da1d8c25b13810eb6ad5856d28e50e7e027803d27990e76240869486db18e432143478b4e5e8a19ec63108421954508847f099265dc23384650aea15e412480e507fe0f6219cc4f306110c7624d889707a613d440e4317914e22d4a234313905a20bc90488a7288d0c263ae81550e110c1e326912c85f3620457842f195662b045578ab130762aea147c57f0ebd0666291853a82bf16ac2c641558eba1abc40982ed02d607ac0f7848121d20bc40af81990dbe1b6ca8086952c820a3c0aa856e851f05ac0f784810eba1a5415589970db61b7c0f5974f064222fc409819b0a5a5f54147869110063a54ad591512afe0d5c578419985da05ac0f784810eba1c020afc2ed02d607bc240815e82cf0fd4c7241558a5653fc9ae816703320552178c75d05da05ac0f784810cd216e2147cb21164a008459393db08ad059e17c837e82ab0a3c3ae82ed01160fdc0b382f128a2289c8118fe3239a475c89591d31f460554073823f2bb50bc636f870085db1d7411b428f809e3eea0b3c75d046e1d740b381a5284e12040d18285932e0b7413bc641051d099e1be95f484ab142c2d342518722002a125c1311fc9091e1148e088487169c347423d8a1a142c2d3875d299908de33b858c84131d6c0a341fb8ba221aa0fac369057e1b4473341bd8d9e127ca2288a10e4a17e42fe97a6831f0f4c393891482eb1d5ccf7416384ba4fe42cc80c1082a114a0afc75d0cce16e20adc5cd2eee171a0a9c3b5076608220a2da1d0b1a04d2099c4ab07590486ab894ee822b1c6413341118e265972081c71310f103d61b0831281bb0abc1fc40d78dd6296a05cc3372721026e70697bc80af158c02b40918d720ce2034c631145901860af8e3680bf06ac7be81b480bb18fc2284031adb61ad41db870280270bb40094019827e051425481150dc5004e89582ed20aa0bc48c4400b8016040c00591bb034e02e2005c05d2372004c8288019203e041403080311fc2))) (q (ReplayFast.packedGroup 6 0xcc27886b90a7611c49e040338c4202c4a058f171e223a447918e391e3600cc029803d15261cfc11f8ebe823715acc238569022b0cd429d93c1084e11cc1ef85a6817f15fc03286f10e2e1d0c05f833503e2020c9a3818b050e0b5c70281151ff63a7c29d4115853a0f8a086cacf06b62b9205fc7170afe019405f810d1cda0b2416580730a75043629d8615089a463c216807503a902fe05f87430e2e15fc03286f1021a128c29d864d0122159c9de98a6821b1d1ca2887430e2e15fc03286f11cda0b640d58c9d0c9a017a05fc57f00ca030429d4065821a1bf43788065039e02fc2ad874730ae0cb409a8e9510a102fe05f811b0fde06d40d782c9017a061c08a85b0839f043403287190de21bec23a851b0a5e3814732805f039e1d7c320839b040e0a220e7c51b0de211d438c86fd1cca0194086852f00be0cb4c2b87530ab61d1c3a185571cfa04d4c248e95039e4674c2885730726456a1cdc6851cf9081e30f8e7d2161046e38c8dff094a02fa086c543021a046c37e86f100ca0cb41034293aa9214c2103c755040e12fc85542218e320884001410d8dfa1bc419684bf0eaa081ca289599234100be017810c82371bf43788065065a12fc29e875d0eaa0ccc38c92a50a86081ca28811a840f1c641bd820705250db640e867a8153008458393191645019603280a90b0e0cd40c5934704160a1a086c20b013902a603283350e321bc4054858b03164d1c143851b1c0902a603283350de2161c38c818b268e0a1c16e810d1c09019605486170c3e18a403281bb0101019619680a90c3e615c139855b144e0de437d833332965f0cad5826103be1c6428886f10642162c0c181a503d214bc0d385590aaa146c06c8ea11cda381443282bd055601941b6839b0ff248249978bd5189a12cc6ed436d944e0db41ee880d08c612cc5f683570f990f762c986d507ba12cc0628525227e542424d8c2c87bb0f740109463172d0f7643083b528c62f6a1b6ca2709ae164c1b686d509660f74430802087bb518c1ee4861973235545db46d58a661c4c36a88611b123554695486189ea126ca31982b1bcd1b5601094631a390db62c980c50a4a44fc24d80210d8a164c31b836d29463622292c56d28c61d8a1b6d50906da307a26bca270c5a203423184b318261f3426b8c208967197436a979e88c7018c5e087c125922d8a1b7cc770f724b2460940a98de202a40b3c52508c502a62a1855b0ebe07142ac85550376218419987190dfa1becb7f8461096612ac360832d015249549eb89352e8a4c440b340a9895612b4c0f80a906de60bc0b3486186661c64378847510c2146c7028865834e0a1a430c71901fe218414784b38d0a12ca430c753057507761998460803f007c0ee428f803e0a3a0ccc01f03310bc600f82f08797007c1e5405f803e017a425c01f344102ae00f80aa9093007c7ca4847803e3aea422c01f1d71210600f992c907f007c9c3483b803e3b3a05cc01f017120de00f9146906b007c52f4827803e638a08cc01f0231209600f9768849f007c1274823803e3db240ec01f2fed205e00f97e09023007cbf1480f803e5492406c01f1b59202e00f93b0900b007c9194803803e4eda400c01f26c91ff600f938e8fef007c48147f5803e23fa3afc01f0ebd1fc600f8dd28fdb007c49d47e7803e2a5a3f1c01f1bd91f6e00f893e8faf007c62b47d1803e2fe23e7c01f18811f3600f8c348f97007c5e447c5803e2f7a3e1c01f16611f0600f8bbe8f77007c64147b9803e34ea3d9c01f16291ec600f8ac08f5f007c56c47ad803e37723d5c01f1b751e9e00f8a668f47007c65047a1803e26623cfc01f13291e7600f8b3c8f33007c6564797803e36623c8c01f1b911e3e00f8b248f13007c5da4787803e312a3bcc01f1bb11dde00f8de08ee7007c5b64771803e30723b1c01f18bd1d6e00f8cb68eb3007c6d04757803e2bba3a7c01f16a11cce00f8d0e8e5f007c6a54729803e2f4a393c01f1aad1c7600f8ba68e2b007c5f24711803e36ca379c01f19991bae00f8df28dcf007c6d746b7803e316a356c01f1bd11aa600f8d588d4f007c5f046a3803e3572350c01f1be91a4e00f8cc88d23007c6a1468f803e373a343c01f1b95194600f8dee8c97007c54d453b803e14ea322c01f19b9190e00f8d1e8c7b007c5ca4601803e2c0a2fbc01f1a0d179600f8c0c8bc7007c63845d9803e346a2e6c01f1399171e00f8dc28b83007c5a545bd803e2f622dcc01f1aa116ae00f8d148b43007c6d34589803e32fa2c0c01f1bc915b600f8c2a8a6f007c6c04531803e362a295c01f1b0d148e00f8d668a43007c649451d803e34ba1eec01f17ca2ea426b8b96839703ac9cd41ad803e2b845778aed15be38b4571410d895612b43418187021a00e405b81ad0152161c76240e18d8e0a7a032c06531823e648398fdb2096406c070953c80cb0f7403290751f36413480e91211fba024c0e5406580ca3d9c7d98fbf01da55e2032c0e70a3a3dcc7b88f6f1f0e024c032451d9c1e0a84835914b20710f768ce8f9920e63f6c8a5904a822b0f7408a40af898e02ba281c2490bb114060e39252875739940d543038dd25324bcc826786fa49d2108c32d04225322086c3ab095a0432108d4b904160cb436f82c512520cac10881a50352099c383868b0902556408083030635) (q (ReplayFast.packedGroup 6 0x11fccc988a9115621543b684c90af20aac0ef8f9e850b2b2c5648acd1c5a1eba13ac22904ea2b2c5678ac91c621eba13ac22928a2043413a806d95be1ecc5838b0b057e18c41ab86c7093a01b43f54275826204d4086847f2399086610c92a684bb1d5c5708e3115c904361ad810d0eae2b7c7188ae084532b5c27b8b13164608a459d889128de2bb41978b00845313dc098813516461b1c5898553165e13d47199433035a2c0411494688263153c433825d0262150459d413184ba1d549a585470a961c5c27b8abf169e2c4c597866308420f4c13a881b10da11a4a53891502622b5cbf786e51ce109d64588b2284bb153c3aa8547003a4d2c2a587170db2281c1778a530eaa52042708b18845f08bc1984257ab0e006a118c0431ff1063e1b0910c82b70dc41a6410f8eaa056c33594d30a8e043a0adc54702b61d542a5854f0a82063c00e8e75055e006c0af81ef2b0d063e2a78b4f0eaa152c2a78b130a822cec2a38b2f157e0f0c580949b27763b3456b415b8a8e153c27b854f0f8608c41b887af0f62152c3d985410f3a10840c7874f021f19ac36c854b0a821c5c704978d1eca056c08793d71201063e331818f08f20f0c30042318eaa066636c874d0c3e49e2055c18b033202ac57886c50a8632e49f488a7105e4fd464a41ff833207c2055c67101561bcc0f8c3b9258506660c588b325a206640f893bb0f3107c60cc88b5105e062c3ab81f10a861d6a0f8d3f50a41066645987691c9a062e56e813b82760664637818b17ce073e7068543042104ee63380210bc604ec639899f2afd0666010813b18e6178c0cc862d334a319c0e7855915b9073e2f1813b18e6066431686c718c239ec9ea4199833231842af8adc8333178c363991311424c3c39c8c670aaa2b720c5c18b18d604ec63985e30332656c4594199a5ee018a0c5d739027631cc29995ab0b9e523c03141678d8e008209dcadd0276156c633413b8bc61584316849f0ac631849aa92dd115604ec63787dd28aa31aa09dc5e30276319c0b38c610ac62b720b3c5e30c6249f4010413b82761504634416581fe561a09dc55718c2154c16d862c82371c1c032870081e7115c34780f3195e0d5ca6088a91142490409d8c43065a1ef4a5c95bb04061a3c363811b042a082c6e286352ef2169468483af018201cc743413b8d1e03cc657835705d25cca08dc68f01e632bc1ab84571096002a083c641058e12dc16a82712f0e514438d94db16a652e442f819d0cfe01f4bda849681e72954c3340bf8bd22a92056c5cf0671028e108875e802b02b48fe4013802607bc92340138b0a0054ae980130146219cab740a38026574cc4d80f3017e103c20b85590146186c2398433085e041cb20956e820f1bbc001810f2f6902fe05f80132ba615940d28197313655bc38c8417020e046c37786850d12059c315411bac7a5904b7f410784f216ba079c1c5313502fe00995d3082e068c37e82852add004eae9841702ca069451281a308a6626c00a81df002602fc07986fd073a3ec431680211a423434a248642817f19c43af800b017e006a079c0f30ebe0e22079c417217902fe1c286748027068c14388670db206942ad8a250346114cae994290e2e563416e81291d1612bc01b89f5038a56cc1188012802b071cc4d4013802a004c0ff94a4815f0f24bfe959c815b686405f90ef015a03cc12e81c508c210448f88ff5015e47e2079c0ad029e131400d91f901e607140dd81c71fea42248ec829b325e3b0205fc6dd0e0102b605f90ef23fa1314d0e80ad23f102fe0e090648067041c9cc9692803f00cc2bf832d00ca1bc437d8171039a074c0e8801f051e209438b87430ac2381c29d819f269e06840bf82b50c9a01d403996ed30163edc05f82bd1cda046c17241158d260afc35b40bf8e2e193403a80730c56098419080bf022a381408dd3bd1d3d045632699530e5a0aac22a83af022a1cdc28c82930c62046cb18884f25ba215445584c928aa656463e411b9a4a095c6b141158d8e045408d88a1261e52d45dc8d97192e4bfc6c9411ba8aa644c6d241158d8e126c08a94b5109a214c96e882f310e4d1445599af0a662294c898a6a822b045489f8ca71b8220a4c2741158dae1b4c61e40bf900602fc08a86870f2e171c348811b0f21045640594b5093a213c4268853268a04ec3dc81150ee104ee24e842102761b9c2d08ba331cd04ee4058115018a1adc3eb811b8d92101a08ac6d711261b242c4835b069102fe291851d0ada1e249a1852a814b13d4b3e409f8f5a1a1c32186e70d523bbc328401f806607342bf80650de21bf437d8753013e159400f84f10a7606840bf813b09de184c74384290005007e032857f00661d4c04f856506660cb4271801f033e05fcb7e8730813f00cc2af81d10afe0ccc19680650de21bec04f8e07014a10dc73682c925125acc05f40a58cd20f143069949014a00dc21381990005027e019845d0ea619c40e881d3039a06ec19686fd0df6113c04f40bf8342659c29d409f9cae3c5c7488f231e36053c70f857308121252019c57f065a019437886fd0df602fc3af856b0ad2611c019940d013e0452058ce910ae63c6a04fc09f08de13c435c84a903aa14ec709827518fd00ce2bf80bf0ebe01942b5856926821174338832d0de21bf437d8ea906aa566408d8ec508de) (ReplayFast.packedGroup 6 0x1c641ab9583031618e4978853312e61b6c49a85e10236103c08293532c3a1b0c1648618820b1c64600878107ce09d2046c03500960d5c64a9745011a1464ac18c8d2e42062c0ff829f265a321ca9f8c74811b5d1464698390a7a07fc643403f8e320cac0a2403580960d5c01f8035051e1d7c032853d2b760c542a197070656051a01ac71902c60cd4196896d0aaa3a840a182830d661b6c37a80351202150c2ac97910a6649441fa90f9226e47b42d991fa807f012c0908163065a5e2c02583570242058c196871920ae00fc04691d5029e041416c8dff1d3a1b6c8ed840b10c60b748838129040244bc1a892bf09a2434c07891d0820b47540a7832d0e32409401e8045020a4e7c0a982d71c0a1fbc74e86db23b614cc928840b225e16ccb2791c9253a559c8e1818b10de12248e84153a04a0cb419a82e5220e1ad4164955f0e0244bcb0881b7340a179a046c32d06661bfc37b8e550d86381481282c9220e557c944912e807f013c025835702c6129425584ad0d06023416e817510fe441c00998070dfe062c242803f21a6470c8ed814b048a167465e8c8d23a2122c0a9408d89561acc360851105ca40941058045020a061c110879520fe02340bd4175865a0d5c02582dd10fe062c24296992e4205d4869985302be32e465a945717e105d60d281a31f61058eadd831502c646341c8838f21a6006c01887ef05c21344009971682c7058c38c81c721c605d428d8e8106f105d60c181b104fe16ba0b1c37b058a3834a5c94bd28d60c0ca008e9a8243012c147875f00ca150c2c3837d30e2462204bc37700b7157402d404b8096025c0908753016b1e340e1404b812e012c1ab8aec812f04840258357012e32d42b18c81016a062c87c863902c6154c655927d1921058e2b1855b193e32046558e45192102d62b18c810ab609b465581751979025e1ab8097031618fc06080750cce1c5c36c88670ea659ac0ed81d309465c140d580390256580c1a340b3895201cc0484097816604841ab80970ab6329204bc0b306ae02d40b186d90ea6156c3808561012e325a05ac55b0ac631e2059c56106ae058c0908063036602d436c8753276a158c05d8c9b18ee0ae40598cb2816b018c4c793e510361b1405a856318fa1b643a993b4816b107c23b86631dde02d423241b38ea652f42b18e590ac22fc463d85332eaa32620b1c3570242058c0d987dd0ac232c4a938c98836713cc5bf85630fba158463e952718ed058e2ad84f3194a158c3ee8c79137a329a090c54f06ae058c0c587550262012c1bb82c5065a52f4a6d94b9280213cc11e811f040632440908cbc82c7012c1ab826d2a5215040b18c81197a32ac025835702eb4a4c64841638a820f1c0b1404b85b61c5c1ab804b031609b432680c102ea32340d9851908fe31d4071866f0ac60baa0d9c64d018201d438b81b282eb0d5c025818b0c9a030403a871702ea06ce09885350b4604a40d987491c0d05d61ab804b03160304326826d02ea0b6c38b833908fe664c453882f04b20d143378427314e0ebc27799af08e6157470b80e319350d16cc988a1261e560c060864d04da31f463c80e3241a0aac20d860308aa4af427785cf0ba25fd212cc35705b6012c0c58339332622a442a847f04da158c63e80e306ae012c0c5826d0ce2158c63e864d018201d4ac1863100c655bcbe39775060e173c299866b0dc2602cb9e927f09de158412c94da8673560c3188ca5026a158c93e8c7a85d7109cc538e172fe5012e0ba82db06ae018c2438657055e4af4175804b09850bae2e7854f0eaa04c4a35837682eb0d5c363972104da05d403142db86ae0b6c0c5826d2e420d5c31899131152215424842db8c620d5c21d8063312622143b4941b322605d6b9097392b56121429985cf198e03d45f541638eaa199c3208535018205d4cb899190a720edc0b142b5a5a21da4cc69354853b063429d4293836a396c0d542859fe615cc7f741118b1e0442014c64d289e00a401c427584de0882043c08700fe142432d425d86ae198408688c911425d1a114c35726f216b423d87f325ba542a10cc47f222d02c60588f16835b22fc357870b00f617a49da84130e06513470241959ffa0694832410d84ca0dac330933c81c70304988995312f6080c1d78a8080b7219c02d406da5a21da4a0b405b826204d4114805b035a159c29d80e3065e2b24086806c81c7131423f865501c618c4197825d06ae656488b942b0b2e22a445082b3055e0ac40f0881f10aa4904508840b032a49f447388e929c9065632a88ef159e0d1499b860b0329038e32a847f08761fdc3d7878f0f3a108439c95eb109e4c3c27e84fb0fb2207c42b84670af2038c19780c1021a09747d0910b24e20abc10c41ad80b608a409881350aa614bc00e8285309209d40d6878f0f86180427a8cc51e863d1c113885a835b04c409a8553309209d436c870d0c620a4c3d298b3035a0d6c1ab99590892089c45442938e1a664c71688a90c5a285c1138591165909d63d98b09160e48ec451999280b708a4bbd8131026a09d42a98065003a0a1402d87b316122c1c38684f50dae126c3639993232a474c7a988a105d61dea02dc131026a08a413a8553003a5dec032847f00b61e3c3e184f523e9016e2a98131026a18c4149805b099222143b498b3035a0d5c88d42938c62))))) (q (q (q (ReplayFast.packedGroup 6 0x1e74427878f0e7206162ae8162816b216c2ba878f09ea154c3e140ad8dae1df2034c53b00d100c605a80ad006102d635f806f0c021e3c36c80b50f3a1f743a98a2b0b8102d605a80ad026a154c3ee85570f8617040b1878f27c601bc30040b58ea602d4056c5410f3a1f7445f878f0b82180477f80ad26a105eec9d88b731d5058e0bd8163162d05ee3d981b3160e664c0bd88a082c7054c0c28163020e159a0b1c153030a1ecc0d98b07332622a442a86310ce2058c2528ab1312651a4c244163960e2c2c24e81630385062629d91b082c71ecc0c281b3160e664c453882f11522154318818902a60b1cbe78745065e058a0e1c7b3036f006400541b38f662c4c0db8175003206cc58b41b796262c24583849b030a04d427a81b7162e1b3c0c487b3062e20e426583cd062666bc1d7870b12e62c3c6fc8b10836f1ecc00c81b38ea6002a0c4c1c30f65054e56f818511c623843d9801902a62c5c58386c7156220a423d8b1300622b220a9cadf06be1ecc00c8185160e054ca608b0911421b3cb3d41858f660624564818515be06cc58b81c31cd106ce0c4818506ee04c20c2cb0703122b243d98019030a2c4c3639a0111424824983810f162d06260d981b7162e51ec0c281b3036e2c5c3d98019162605d40c441c38d8e2c1a0dbc371026106ce3d981851626238456f8ab125fe1d0458788850eca56aa0c4cb090d9e1af45834185960e204c58488bf15e61ecc363941b0936229c4178185061213cca3284b928e22c3a0c2c7b30b9e17a4cee8b0e82f74824ce08ab082eb054c0ba853d031205ec0c281c3160d06160a981750a7a06240bd80190e6a530496988a115924c3c9048f6b06c61b449588adf0c066744bdb417b80322d94567845716161b44363865f332e50ec0bd8ae482eb06240c28019036605d49698b1082eb06140a98505038605d42ef987e836700640c292d30d9a2c1ca6088a1241206ca0bac189036e05d20e1c01925a506de0c281b700324b4c58741b7830a509400c8991107a054c2b884c511c62c1c42183c315e506cec09974d156106262a28152830b054c0c284570d8e06244098b3a83130064ce7900a830b14f40a9417b8c720f0c57c415382f605dc450920902a6670455b415382a60614166814706b251820c2c17b02ee2284904930f030a6714ce099f31565061600c8735030a061e3af800a830b05dc4509209266267149a08ad482f7054cc70813502a605dc45092090aa256b4ce288a1241222a440f881515962b2456393310cbe5784a4f8ad5079a50f40624177803253044c88b1f2e8a446a0a9c01902a622cc3b494c115c2165422b8e0d03ea2b2a0a9c15329124c2c2a8817595be097455841538e6a08dc0a38ae504ba2ada0a3c01900da459a0a2c75d0dbe06b20a0c8ad1176488a090c1e3091e15e2083c18d069e10c201ac131026900c63a993ed0e5500660188121003200d43af814107661c6c98a86df065a536ca5c94bd28d605dc20b82cf0a1e09a40c48680806b00d40188107028300c41638019153d048e15c8ca8803300c436c80190cce1d4c433837300fa217c34d86172fa900660188121003200d436c8e09015f09c4bc3888d0342067c29d917128ee0cbc326956f0b6218741f196068153024c09140198062623c00c4069891a47e200cc03128a222341388147030a06240b8814102b60ecc00c86d91c1204840a9867f094e051443f80af055615740348b4923021d1c8fc406980d2515445488551efe02a40b1845b1601058e178896f3125054e0189451111a1b64704849902b600d49de94e91eca05d40a98ad7018a007436281630e8e52020b1cc2f12fe18b20a9c03502a6058c316928f12fe1b146b04175af9a0cba0b1cd951b2e2ee41888d9282a700d40a98b3716762adc1888b3882a758c496e88ab28aa2d24cc98b1e828f5e1c0184141826a04860188121021e19dc3338755047a58bc0aa8309090207b40824121806204840a08031058e19dc082832d153d050601882c7096e5e2416a8271006a0ecc38d857f024261bc36f8e81065a52e460a867f02820c6c4b38147067e19b42b74147865a14a41ea4145af0e477cbf3920682430b1c0258a9e81c717bc1de92388097536c0cb9786806b615c018c04b06ae00d4018812101e63254a3788b103161f54442826d1982515494988a911423214987920d0c16180c0718ccb00c618d415797752f1e14ca071c427018209b4cb3806309de038cca482ab298d048609084571986062c51e826d1166656c64641218d8e55fc0908cab2e8a329c31a99bd2a12528c45085330d9e482464b930d26826732090c95d3325041688790ee815756ec1ed4031809608dc1c18385070e00d402580ab0062006c3af8105011a4282082c08d0c82513c3df95bb007210e429d9148806302ac1c1804b020a04840a2803105c206948cb414580960232090c04b015604141c18387011a42ea082c359144e46cc05140ab87060e1c02581eb0cee42e4046c32d144d00d6025803506b21c64046853d01560cac2a1898a8157150cacc408d811a1d7c1ac8237144e383409c408d846e073c513403580960d5c01a81052e8a33040468cb9307214f40558ca2811b0d5c0258035011a0414ba28cc10c6a4e5445488a7102a20bcac1818b32c24fd464285511945041604686c7006a) (q (ReplayFast.packedGroup 6 0x2d4576863102c62b9493e8ae0816b158439a84eb00a1029e987833c813f1cd40db8050811b08640b14045813e00ec04680452e6d023604680a7036a51447d3804502e23f9428f80190f3a1d5c02882951c1d011602280a7833e4762022c08d21a640948ec81a11f4e03a40e69057008a1e6c3c296cf03a23f92017c037005d027e0d091d8811b066c8ec403b807619dc8ec403b814e006c04f8fa701d600ec046932b21a6005c8ea816b24a603dc8e8830d1fca0f643c1877f27024dec05a845d049603241d482df204a415c08596fa81933c9c124823b23b644bc2df958123c613a205ac30d003603ac01d80c9055a0cc41d482df02ba0652053c09f011a4cac86981e91f4e00ec00b91d502d6006c0dd81c5038241fc1868fe52bce415c707814f055a0cc40e583f724bd027e99590d3034e4762046c14d2319014e0ed994880630d943d8402d890e11fc32240178b0a05b401893470dfa1bfc34a801700a600b400c84f680a7006c33a8385005900c6018850703b900c6029808d0c5a00c437e801703be00849a7813b005a027c00c91bf01b5027e00c8732811b005c9a786fd0062574c2098017011a470c8ec91d1034e10f47d340858dd61d8c38a95df0de501fe41f806306ca1bca029d5832ba6104c01880c10c9a629c2b2404f86ca1a9a018c6fd002e4d2c00e85630dee219cb35855b0c3e007c018841301164c4200fc09f003200b200bc50103d20cb407f80fb0dee0dfc38b80171c0a0a1a00bc4d320b9004617c80090022007c0298085009e0e148148fff002e3e3c1cf800905f2004400f805300fe029c027c0851ef2428c816900301d6013c0a4800b0df601948638249218a620c29d843b24e1029e1c2801b0df642b4845823f27ae4252042c0a7070a006c37d86fd010a42b2053c00b0df61bf4863808588160e2a03fc32d05f1014ebf282f880a3008c258401f80a2044c0088009003e0e147bb801b00320be40b086f1065a04fc0a181c9043e3f04707836106ba1f42028c05105f1007e17c80090022428c7bc801f2dd23f0c0e48051850e0b740d5401f80220024851800b05f21bec8638e8d1c8e05847498e251e720bf484b8109052e42fcc1085b3157900460048387071a3e2c074803b00160be437d86fd00ca455c1c5840b02b20044821804f00a215c48aa801f20de06ac16e853b211a10ec122880880a3013c0f296dd0f6e09149cf90f5008a0b7480a401180120e1c00582f9071a0cb4769896d065a1bc475081cd09ca0eaa004c2f90012006c37d800922b6458403f801b05f21bf48ae857300a642f4004807f229e006c17c80190dfa45740ac80111f1a03a401d805080a7002417c83f900a5014602887ac80a7647c14340518f4e5b742eb8287042a1fc2008c00900360be437d86fd22c2102c8ae400980fe0be41c9800b0012412c042814b009e0e4c00580ef0022029c05a40119f3243ec1208010801301fc1c9800b1f323bec07782f9014e014487d80850012406c08582d90dfa467c0ac8011257e014c88f919b09ce5bda004c0ef02a20024008405185f201fc1c9800b014e0b5c0288085016b0e4c16e901b02a23e640778010814f092437d91a2810b1bec37e91a30816467a028cefb00a601448cd911f09ce0c140fc96110b863a82008c03b03961dd4aed80110f8e406c10282dd21f501fe85290d305f21bec86882491ef603ac143807f205e551416e80a7200901fe14382f90de23a44723832d1c0a25b47508561094e647c249828e804b00940f681ef090216141844025917e204c3ae80190cee02d446e88db0c5a1abc2b8867121de1e2c36394c10936229c417807f0036032cceb80ef02aa009418084f323fe419425e84b90492052420296dc80ff006445f86710cee02d43c594c1115a1ffc4509209055601fc190839706b204c455799c1160901fe00c88bf0ce2204c3ae8677016a18b43c594c1115221c43de90ef11ba236c2b8919702ae01fc0af85cf0bd217cc2f095ef2bb22bf457f91f921264794112889f21d501fe3ae808500fe035205ac75d016a021403f81ed01a902d605a80cb02be17cc2d3415f8196095418440cb8eba465c00d839521de07b40f78481019502d63ae88bf02aa00940b7850b0dee06b4c4b86950b3e3ec204ac639003218245394031a4d65682012c6ff02a9008e01884f7102e1b6401180250eaa282400d8a53042655bc04a858c804b008c0188817016a215427b8135004a058c23f980d0cf900960188817016a215427b87b10cae650c300802310e21f643378427004a1d5c03b909f042e030cbe2874f2b56173c239855d079a5eec3e140238062205c05a88550fb213dc3d886570b8218bc80b86790cf61d3c2e7980b042e01dc3ab80230eaa057a011c03109ee1ec405a87d9102e215432b862f0cf2173c80b874f3016085c03b8757313219ac33d801b29a655bc93f80370046057e09a994308fe06ca05ac0b5026a1d54098803109ee043c1bb8817003655bc1628cc7076216644d7815e816b070c01884f7016a11fc0b184870c0207d466384270cde15c419694c92b061934a258091049d07d63ab878f0e26213c3d782bf0aba155c3e1879d04da1b5c40788810b82181c364877c838700c427b80b508fe058c24380250c0106ce300802502c502d642d80b50f8648ec3c740b5816a) (ReplayFast.packedGroup 6 0x1a842b186a90d4e198c064869304ca0d7404586b706ea1b9438b82c5065a56cca998b33042e018405a82a30faa4b4406ac7390a6102d615582f8809f13dc05a804f0ab21a1a027c0d50dce013c90e86430e6a15c43af808b0d6e09b419594bd28d6272492385e681ab1eb405a853f016a1b9c36786870d4e604c45992d101aa190c945853081ab54a43d640b58e6a1aa406a808b0d6e013c05184f70652002c05a81e90576071c01d40b58d52197c37386cf009e4ac406a87ad11721db405a99150a62331432140b5809e02d435440d58cbe1b9c367804f09ee150cbcb86870c8664cc29840c989ee022c98086b6816b1b9c3678ec90d0d02a62b184f68117022c053d78909ed022e373808b0d421a4c05387ad015222dc45a887110721b5c17487e70c9614c49819243022204bc1e686ad287a1a9c3288223339643cc1e882a901ca1f22054c6a126921a4a053c0a70c86022c37384f70d421a4c1b486d70a861a1cc048530814f0ba404586930d420da408a84f70dce029c3d685430d0e5e7496340a781161a84373843b05d21a4c08a85310dae0da439d88b90eda22d441c87e1116e21c417487e70c9613d408893032486518c2ba86ad025e0f3407883fb287a194470886bb27ee087417a408b89ee153c3d686e7011613d4298408b811213dc2b186a90d261b9c34384210dae0ba4298888107e250144268651079a0444a1e86ac8113156c27b405581f64d72021c23101f23fe200fc01f016a1b643a6866f0c9e219c9a58043003655bc1f980892b0e059401b80fd00aa04c404580a9037217b407180a70b3502a60988d351776623c125835d1931029ea1183870015022e09a87c302c611fc00c91168113219c021801b29d655bc05a81310a1d010e00f80b50db21d3433788672ca2007c43380b5008601560db86e68087007c05a8131055e1f045dd8923124a18c400c80430ab62ee415a8e3b1036216444280a71141010e05a801f156900de07c9586803f00dc00f94bc806f007c064808b00aa02d436c874d0cde4d2c9ae803707a6010c111913b225e13e427a84c706ce41040b18283039a075c809906d01523f42021c0c9006e0f4c36c874d0cde1dc41e6801f26964d74021808b00aa193c60882af09ea1b1c97292bc806f007c36c934b26ba010c064808b00aa1d3433780d5006e44cc8f7822309ea304201bc6d900aa02d43a6866f10ce00da021c01f0db24d2c044935d0192022c02a80b50e9a19bc433803700860f4c8f7913309ea088c614408981de022c27a80c90db21d34337886701120f4c696408990ce1b643a6866f016a015401b91c90116007c02a80b50db21d343378867269600dc075801b02ca43842b991ec806f4d2cb4483f507e600dc044956f045d03be00f80c900aa02d436c874d0cde219c9a591d501de03fc1e991ef2d120fcc7f980830536095a07fcd410ab62c4a077c01f23aa032402a86d90e9a19bc43383f102b60d74640404398360d84a41401f8db203bc2ad80b5003a1d34337861f10ce4d2c098801f01824c44923804281f7563411940ef826202d436c98f3048e4d2c05a86d90e9a19bc70e801d019201544338aed02c60d7412f40c98db21d34337934b10ce02d4064801d011604c407d865100322a1c70e8447248e56346c282bb28b647cc00d80ef071a078428191da81f7219c05a80c902621bfc20b80fb2ba6449207dc4172b1d038e1428fc88193022c02a88672696032400d816503720d74a28853281930abc3288d85019213d48ea40c9871a0e14a2d408b82624d2c045877910ce375c31886d90e9a19bc6a3851924fa00146db408b80aa02d436c874d0cde193c3078867269604c439a80c90f5a1cbc00e83d301c647249b185cf113e21b443992a925a2208444380eb003619e433e85fd0c5e120c23487f1054216a402891330e0a022c2ad9903060a43843d582e920b65a34b0040eb8cde183c14b829b22663facb72828a81d317443f840e3816a219c09887ad003a1b643a6866f0c1e4d2cb4483f507e6560401b80e30e12504c3f885d11319032602a80b50db21d34337864f0c3e219c9a581310192476407485cf01d60f4c8f8968907ea38747fa80370e120a84a09913c81d347fcac091f107a6352400e863101fd032602a80b50db21d34337864f0c3e219c09880c9293a03a407d8d49003a03fe07f90f3297a305a07fc86d25521da444394550cf2351415595c081f7227c436876901ef006439240e9816a1b642e780e9003a1c02074c13110ce1b643a6866f016a03ac2e79363026213cc1f880051b71032605a86d90e9a19bc43381310a3203242e780eb01d24d8c27983f10a5e36e2074c131016a146406485cf01d103ae2e78d4901d300749b140c98d8e015436c874d0cde193c43381310e2e03246a482ff25790326363870d113e2314436876928aa39fcc8982bd1b72374428d8a7680ab02d436c874d0cde4d2c09880c9003a01543948bcf173e18c4075889f10da1da49ca851880ab02d4064801d2696015407480d581aa03ae2e7936281d31f147168bb081ab11fc2da9411113d015636c8199016a032400e874d0cde4d2c38b94bd05de1c1402a8ea127fa4722064c6d90e9a19bc433934b17ba2e940648bc707e2510446240c98ab62afa05ac5610e6a014443386d90e9a19bc2b085530332))) (q (ReplayFast.packedGroup 6 0x120e7c1cf000908461088004851f125c002428b9d0e0012142c2ed00090a0e184800484ef09dc002424384860012140c997000902ee05d800484eb19c4425425f8c76001212cc78d0009095e2f8800480df01bc00242558ce20fb2127c8bf0009092e4098004849319c419d42478ce2211a122c671108909066008004809f013c0024235846a001211fc5c9000908f6b8080048477116400242378b760012119d949000908c6aac8004845f42f40024225a1620012106c20d0009088673c8004843f16dc002421d8ce2209a10dd5c500090866ba280048427169c0024205a6d200120ffd3c1000907ee65d800483eb277c00241dd9f0a00120e6ceaf000901ee03d80048397217c00241c9ac8200120e1c481000906ce4b9800483331f740024195b15600120c6cfcf0009061ecb38004830362b4002417f8ce2205a0b6c671102105ae709800482c3580c002415fabfa00120aed3770009056e724800482b319c4a754155a68200120a9d3ab000905463858004829f219c002414da51a00120a5c93500090526357800482871774002413f8bd2001209dc6710ebd04ce2f0800482631d4c002412f8eba001208ac68b0009044e3428004821f19a4002410d8cce0012085c665000904263208004820f18fc00240ff8bea001207dc5f3000903e615c800481df0adc00240eb8d1a0012072c6950009038e5dd8519334a2f0a057c239015d03765e18b9f32ee2eea057c10f0db203049898e0904da55bc0578306813f51443a3809e811b04d40468050813f007c1b9809e81ab18bc0fd40cf8a6a0f6a064c6ab0681001e3648006815b0d7406e40a78eaa20ea04dc1070135022e38b830a811310d4099402786ca009a027c2810bd5003e15f80ac800b029c04485610112013c002800f1b1a032464893151852022c03688b325ee2eca064c04f0b2a003a05ac17f019e5c12053c005164602d4c4780a6816b00146b280051922029c2b180051a5a003c0278019201a0bdc0078005144609b43c540a7809e003c0538db1028e0d945de40a7809e003c05380a9803206f2053c0051b19013e027800508ad013e02780051b1a156c5914089800a2c8a027c0050e6a013c3af854316450016044800f0d8e029c00c8abf08f62b5c0bb88a1248202a40028337261e4dc43558e0d16764d540a9832d198e129c25482bd0e2e229c41786832802536c1858b49023e49345804005801e02240028177114249044538839105e006405386c7165e38cca818abf26e21a942004089800a02d42b88088816b02d406a8bc701aa003c00c80052982228492088a7107220bc06482e9016a029c36393710d4a52fc8db8d9681ab003c00c800529822284920930f114e20e441780c906ea0ba42b180a70d8e12749aa8ba526e21a9427691b31a7103262b180b5001e0064a6088a1261e03540648c3e81ab003c00c94c1114249049878563016a029c19b86c708f6531439c8ba4816b156c054c00f000a006405440a7801e00640538171016a0354071800f000a446c455876d114e20bc2b886c70aa6155c597945b2a0648ec0ef811f309214bc0d740e381aa156c05a40d5816a003c36380d515da32ac2b187230436320206ad877014d032624e9355183502d600280a98ae2061a053c0050ae2061c054855b014d02a6053800f15da2afc88d88a1241267040838b56814f029c00786c731d21c8a053cb3b2f1232aa045c019001d01861968302800b0014030808b014e02a405a8543001e006436387211142032498a80d512be32040868ba481ab4c540078019195604345e340c9801e00643638721114248242a293150192327c0868bbc8193669436787a8816b001405480610116029c05a9529001e18e42fc85ff0032530498a88a118de0d7c99e40b5800a01842a1800f0c6a18e400280a9003202d4064826d1b810326007863525a609b46a740b5801e34149698cda8153003c00c8061011602a42fe854301e64cd4a6040a980c2022c05485431b9902a604580610a9a356c93e800e814f150c00780a72f1202a405a8ccb1c6615246d840b5801e006436392d31cd2153464040a9801e2fdc62e825d16d5029e00786c71b9a30fc7348cab07862554682408b8a9e0186030808b0a8e2cba045c0610a822cec0878aed001e0064363854b02c62afc34b9725160209b45a44061801e00645ab817529822cbc45086cf24120ff2002c061000a36e40308135001e158c6a4873925ba0064a61406180c232d40078ddf04ba2f42030c00f00c2343404481350ab651bc6dc40898ebe013a030c00f0032061c00782391b720064a6088a1261e018400f8135104a1ce46a4406186e604d2027c1b7001f13dc007835900c21a1c05486a10e3e4b74027855f01aa1aa2007c0a70d2602240308687009e02d4350875f06be3c9c00784f70d6e157c04540b589ee02a62b0804e81171aa43688df10a610226027854909ed018627b8555009f018402780a90d41013e045868701121a4c027817106be12d4298408b809e060c27b408989ee06040274061809e05c437386a901121a8403090dd0d0d0186030818d009d022604586b702b60186354804f02e21b9c34984f700c21a1c210960125ba22e404486a101161adc1ba882b009d0226367865f06be4ac2030c183009f0184343804f01121a82030c4f7009e) (q (ReplayFast.packedGroup 6 0x2b14c06803f004a016cb9c853280b700fc012805101ea018a025c03f004a012a028c03f004a0614578804b8046012c0ba8ae28097012c4509209007e07c2025c023007e0064018d4c115c1009601180190016009402d80670062014402589912982223458f404b8e360ecc1048653004618c42b880191152228442a920925864c1c566804b209e2ad4862813701e2624a012c023004a016e011801900b6027c036c13b0015016e0118019001604c40118019001604d402d82c70e36014403687e909b615a2036c3b3268e5e1c0e5819724f251dc37d822480b710c4028c06d00b6026c011805b00da01440bb8175164e09a445080f3093a05c4987851480a30b1c0288e510795016e037806d024200fc057805b0a6619ac04b405b815e1cd401f80230032018c1bb865d00b6157408682af01190486036806f015e00fc0118cc71c1a126457281770a762284987935502c621243378090815f00fc011817515e101be0368023003200c4005406d8cee01bc01f8023003204d40578ae315ca01b442c805902ee2b8445388a10d8e20bc98795032c622204019c425006502be29d80510ad101be296852f026a01bc14e978680df008c0bb88ab0eda229c417803f15c6062c57086c724764fd4cd7848715d20ebc0a84051815e01ba01fc03f00a2048401180190062019c12e81bd156900fe028817f024200fc011801901e60d7c018845716521b1c36798c7004901460bf8121007e0144011819903aa064407941d58046165477980230b2a2c140608177164e229c363849d105e184c1d784c1023e536a0ccc12102fe04ec02886df007e066459f80a3004605dc59388a1093a4c3c9aa81630482008c73881d504de51bc0b58b04833304840bf8051004606460ba80a2830b04c4090417f82421d1c0288cc706565a2cad94121836e008a02bce0d014500fe0288057007e01867068210807f00fc02bc0510046006471d88a1248201840bf86050cae04841ac897100ad018601180191c7622849048051066e008c00c8e0d0242002c1ac875500ce018495992ed0c4505fe01180191c7622a442a87d90c6204d40bf989312ae121cac188da82ff008c00c8e3b1142490445488550c6205fc02b869f0d8a1b1c1a182612b962c7a0bfc05106b2048638c8e0d0656262a02bc057026a008c00c8e3b114e20bc02894db023e540c559405780a2383455a405180a20cdc011801902422b2c0bf87170e46229c450882f10724c3c0c88acf030a2b34cbb81630cde015c084854b026a4cec9dd950309da077c563811f0d960304149418582422b2c0c88acf093a008c00c805102fe1c8c450930f26aa06120c8c02300320144090817f0e4622849208191159a394415e9371155506460c881350046006402881210e46229c4178acb335e0ebca3980c527ea559c56341918a8205fe0908adb00460974555412180a2008c00c9997024205fc1ad802300a20064ccb83370e462284920933704c218140c883772342053c29d802300324c4404582ab0119064601180190eaa002a0bfc02300a20064ccb800b00ce04d40bf80230032002ca5d88850aa61b64098801d0236173c508855702c505fe01180510032665c090c47b15850146011812100a21a7c34c8019066e5664ba5896300461b1c559412180461b1c362801915962c7c0cc9739164240ac559405180461b1c593403f804a008a018c02302ea019a011c051066e00c414d86df00460cb401f826680a31d5c14d98e100630a6c028879d00621d5c166878f009b09c4a3089b106a500c6018879d053601441af871f25ba20cc10c94db0b821e3c08f86c9093a1ce452584c102c618041d780c1030d00c60188601009a1e7414d81210eae0b343c7940702e21ec48a192dd1172213c42a8633053601441b297c726e653d42e78163299e2902090c7b100a20d7c01886010c661e7420f829b04ca48443a794db2e721e3c08f82d30b8100c602886530e1e00c409087b102fe058c98588b711664b44116875704ca639c0c8422d8f3a008c3c7849d0c2105fe3d881210c9a0134028817f0eae1c6c13892650e9e08b444685c082ff109c0bf87b10c9a008c19b837d05421d3c2a2866d25d604ec048801b1e4e481493242a180a208b40c8c26d0b81048614d805106b20d7c1a6875680630144018812100a2194c011930d116e215409d85fd053606443d841218f3a1084a948162809b1e7402887c33082058c150860b0bfa180c20f92c33202180445b87d9054654a43ce87c3093e014436794451106215cc2087f5026a016409087b102fe0d94be3989324565c54204804c85470a6c127821085431f0c3ce80512f4e19843d8429f842e052a14dc29b00460dfca28429b853605fc02887af0da20d8c14d92b30eae22dc3ec87b104ca01dc26e86db2e7217042c7862f08be3e44336816285371ebc3ab82bf00a21b4414d95350f610a6e3d78757057e01441b1829b071e0a7c83487e1116a217214dc7570f5e01441b186d10f621984c7588b70fb24a9c10b829a853f085c0bf829b8296137214bc3a12d6e1c1a002d81b000902be33880ae808719c402140378ce200da0b2c67102c9014e02980048197032c0024145828a0012012c02500090a561cd8004840f081c00240bf817e001202ec05d000901f603e80048247048c00241ad835a) (ReplayFast.packedGroup 6 0x4c84a4f85cf106e533c351404d804200c400e8711009a00142ac86a30ec61c4436b8125063a4f8c375969b0fc50136002803100421a3c0b981248063008401886570e2900c601080310eee007401086f301721d8c00285430d1e107c38986330e2a099415792e30dd61524388849f024a191c3f1858f0d923e94007403180421ddc00e87150de60014018858f0b221f8c37586e9014e37dcbb3403184ca150c34786331032213c94581248043007400fc0210dca025c0b380050ab6200c0288031003e1d643d5849f0e52099443d87790cd6285c4278822803f00140b380970042158c028855b009a1b9431980670f96034400f8069015e213a033c005012e158c016855b00620134319806681a31f049dd87ca80d31f0477787c480cf0d7403340518ab6158c39787b90d2205cc28e4021811a025c02887ab000a121c3e780210f31019eb168f4d0e8e3c4a028c16700a21e8c3e68097000a1d64243802080a301443b9805100c6025c1ad806880a3001404b805100ce1d6c1b38069803a158c016806880cf18cc243986d2775014632b87d10f0e09940b6829080631d6c0188062809b107420f869080631e843cf82630f3100861ad8068800b0074026803101b600142b0862c800b00c40288733009a036c002801d0ac619142ad85f7014a0082002c01d0062013406d8067000a062a033c031009a036c2b18031009a036c09880310c8a013406d80510302179431e876f04b21762028c031009a025c06d403180ce062cc2b8031009a0144607801d00ce07d2028c05101a200c40268d0900ce274c4eb88a1261e58c44408423084a03d416082c281eb1b5c018804d1a1200642fd802080cf00c402680f5181e019c06840f5809a00c44eb89d301ea2e5c41480d1098a0842068c62d003a013401880210aaa342400c94c111424c3c39c80d081eb0074018804d0a86342400c854d00424b5466f4031803200843638031011a1c8c450930f029e03d400e856306ea2ff439c8c0281eb00c40a780f50c5a059e2b0801c81eb0d64010801917c6027c0c540679c660082018c01d013e158c018808d013e062c0b39913115222843ec930f0042019c4ab87391719013600e97890099014600c94c1004101360c5835f0316013400c8141268a670c46188b2809b016c0c5863d009a17941b186d10e7622cc90f88b50fc222dc3ec805126f21dac2218217041101460288735003a01b407a97890315083e01691d083eb4c540c5404d865a01441629401182a536cadd85ab023e008436481f50bee013424e818b06be007438f92dd106613041d787390c8a034c24e820f0a261b3c366841b0c5a0f942ec420f893a01443998df1288a191441695030abe18b20fac7351c1a015cc2b8211001603d40c54051803a085431685430bee01440c586cf043a17942b8863d0cc263ac45b88b511661f6442a8839243e0b1419694b92802080c2d5858f03ea0abc84f80f5103a083cc1a845f0baa55d41b641f5893e08b409781f512cd08b616286df065a04bc18d8eb32979014610e80510bc90876112801d0a8617dc1b186d10c8a0874c9342258a9a007210ec2150c5a22cc96899770c8908562a4801c8413052c2ec40f58032085410e85e504125ce42ec80f50c7908262f29307116e215440e8208843b006410a85e5260e22cc45a86d1057e00842e795ab0b56163c36481112f5618b40b185f6842b006439a94b90406085440e85ab041e173cc3f946b0b0604ea107c021267e201c4438209af8e18f20f8c6db02350756109822e8397043409886d92cd506f613c8224803f1d0c3a5801e8333303c62c8c37112e307a0cbc62704e609bc21f4191865a2a940c2c32d058a084460a823126f900b6016821c810310ac326808082ff0084291851d2fe20f5a0bbc543003905d63c986b12b69058e2aa801c826f156400e4135978611fc5ce41218a3a13d43dc40e982ca006a06bc0e90ef102be23f8655103e2154232943f32ad026e23f8655099219f42fe85cf33c61192012d33b3122009204bc54f003902362ad801c81170dd400e400d801a01c2037c1ed03860a0a033c5cd128e26d202dd78900390146138929f0039012e8738fef20be42147e39190808f194cba58399072e0ffc435403fa72a22b43ff80190732011cb0b8e22806b2e7c63d89e313ca20a2018c18b134626944148b86804b1b1ccc994392a05008e0a195aa803b00fc012805100962bc401a8cc7065a007409a875514125c5a00ec023004a00fc00c801d110a1da4018401d807e009401a832d00962bc438b802300a218c402d8ae900ce195c15797c70992650c2e78163031661fcaad830f003a259c06b4067807e0094031405b807e009403180230032264401a80510c625f1c80b85cf00de61fa01ac03f004a012c57880510046006402d8ae9132222a442a80670316018c32b82af06ee650c01a40678046006401f802500b62ba44c888a910aa014431880672f8e018a033c023003200fc012805b15d22644455876d11424c3c4548855103e012c57886d900a2235446b85cf0ba214cc335973d2f86019c09a806f02365d8c572994b067a022c0b1406f80a200fc012804b15e214cc335973d2f86019c09a88ab0eda228498788a910aa207c46a88d7004600742a9820f067a2b92033c7551412583a02dc03f004a)))) (q (q (ReplayFast.packedGroup 6 0xaccd188b325a2003c09d88b70f7a00b439c8855048e1322016c35f0d22292c01280050bfa09b42dc86c9320a1dc4a5c946b04065aea015c021003e0d7c007857102760054000802b03be518c2af87970f8245bc15784f301d100ae01580c10c9a109c22a801f06be0cdc0078571027601b42af802d0356074c022402d8ae228940dc94bd06f100ae010800f0ae204ec002853b090e47e2010c559000200540109583000a41dc2aa87b88043007c1af8713001e15c409d930b004222da014d58300090086ac1847f000a3d34113401faf12003c2b8813b00d60abc00d81592b26000400a86f300fe007c01280210f31009624e84fe803f00843cc8421003e1eea010d5830aaa001483b87a2803f182c2b8841f000a532c06088b70fb23ebc2cd8fa70abe071c28785ec801f0054000809f0ac6156c00787bb0f32153c3ad80a50ac21e8a007c0150002027c010855b0db21c5c32680c1001e007c23f8029005600b4132835d0062171c2c7862f099258b444388851106106c0128075243e1f4c3e7909f1c32044443e80c30f221e5c0b8866b2eb60244b8183e9000500c623f86550e721084250884f0c5e1f6440f885500ee119433e809b0b661602016c7cb0b7a18bc250402b8052003c00f847f0caa00042ad801505660abc15882470fb61fb42de8739084257ac2c7862f109e13ec27e81f7103e1d9c135957708cd00a6000809f04da008200fc001013e00841368001013e00842ad80970e52003c3d584210db21fc42c7862f0206220cbe385cf007a035a007c0150002027c010855b0ac61a4424e80c10c9a1b64401871d048a09941ae802504da01d43b885b91c32163c31786c90e4e19ac7c8975b001e1ee405986e307d20b2c1298029016a095200ac001002a147400f855908ad007e00097890a42005428e8563003e153428c401f8a2204941af86530e2615c439e871f00da04ec45b88b325ba215400f80050a76145c319841f1ebe0bca00fc26d0c9a030400f82af0f11007e29b862f1cc603542e7852b314e19b40bc401580025e24290802b002a115c210801f0042025c13685190a6e11fc2c7862f2c5a1e2200fc457084214842b68125260e1b4445b8855003e09b429b858f0c5e05ec3c4401f800a4dcc3c4401580025e24290802b0ada0d6c22e85432b0600b4002801f000e4c2c319813b041e22dc7a6845f002900ae22e80012f12148401884570a86560c706802d000a007c00385230c6601b402b835f0056083c0bf81c707264962018c0012f1214842888421004a04941af930b116e0cb416297890a42500429b858f0c5e64ec3c440258e2e0dd466394bf065a52e4a9995b3022e5ed412681c11c860be2000c019000200c4d0088a124125e24012841526150096012803f04ea06da01fc04b004a03ccbc480010c6232542d68bb68063000400c86310d3a5754363804b08ad000602580010062009400c804b000203cc8058035af121052018c6c708ad0006bc48031004a00d4000854d175100060188025006a15c4bd982af0cae006431882650e820d7405687d50ff622140f982a7054a0e6433d867901ce055c20481e52dba1ed40008760806b10543298031003218c401a803f05560abc0358ef704c24c4201fd529082a0064318803f12c6152463b99a518e900fe2b8806b0a92194c00c86311dee246448d8b9b0d9e67fc1158141019221543ff8046806b100c0024031806200960db87550ac6027c0218025000a121c23c8034804b09b400c86310e4a22a442a81b70db21d542b1809f0096009403197212e32173c01e85332eea329c63e84d5196100f6060864d00ea09b438b866b0b8a602c277897b08aa45c486b80732b261184251402584da0064318872511424904453882f11521f64012895726e200f4020883d0d561a7c2608a0a804b09b40608043003218c439288a1261e06dc3aa8563009604d401284c5297e013428c8b9f16ce2f3424e961b30b611f4241835b04c200fc1559170809b0064318872511424904987847f17322d7c24e93370c16144a012c13501ba11fc5cd8b99004a58c2021c0190096158c0db87550312030421d86310e4a22a442a98931142490404f8f9b22163f74021806304da19340608717003202848b899530f7e09844bd820301b24cdc1d7808315020f8c66380c48097156c2a18031803201b200ac1830a22076c0ec81c70095004e00286a30e22004c2798007002a049404c93e30dd6056c3f140158d4613cc00386ef000a049404c93e30dd606343f140138e221a8c0028477000e049427a93e300d202643f186eb028607c2003c0210062001c0098711000a121c2b8812509ea04ec8fb401382c6008401885710276001c00e85710a760052003c0050062121c2b88021000e04ec0574007800e00c40108051009a004ca6d405183be13cc00284870c66154435181250af6216c40a885500a25c741eb83af2ea1001e018802100ce0344706812509e60014243868f000e2a143f140d181a200c40108571027503460108067024a00c42b8850709e60014243812d01a21bfc2d895ab01be02f43f1989700a20ed441890d91f52479c25d81e10bae5bc2068c00b020a14ec2aa8381216902be29d91f880cf008401885710276019a034c005023a1a3a033c04d006215c4195834b28d5014640a87bd0fc6) (q (ReplayFast.packedGroup 6 0x200404c80608027005400940a5802a0662042c0150109028e00a80a281430054c37409f802a03ca04ec0150889026e00a85928133005405c4097802a5e2a04ac0152f35024600a87fc811f0054096408d802a1f8a045c0151859022600a8ca28107005469e4081802a2f0203fc015183d01e600a8ba880ef00546424073802a1592037c0150ad101b600a8c3680d700540924069802a1d8a033c0150e29018e00a871080c30054379405f802a1baa02bc0150d45015600a868e80a700546604051802a360a025c0151929011e00a8d30808b00545db403fac7a005c874403d802a0de2013c49933ba506c2e788a72b3656d2011c03f0002009c01e8045003a011c0858043002a000401f8027007a011400e80470216060cc60802319725ce40258dd5000a1b142ac80951a99008e330810b0306006412e804b000a18e4028943b0d8a008c65840518d9e155464c404b8a5e0202023c0151bb6064c12e8532808b007400a8001007e009c01e8bcf00b6018c5ea8023039e2f349108b66807b007400a803d17aa009c00097893182542410c8bcc807b00fc0b1803d026e00fa01ec01d002a009c01f8001008e63040238019007a542428c86c70096665c022404b843232c201ec015008e32e46d18d4d0ede00f2023c0150cba164400c98b3047267e41ac800504c2146431c86c707d64bc46a64027807e009cc2b875a8087110412b4027802a1ddc39483650cc200fc000826500861e1c15f92f72eba013445b88b50ef21f643f0814b042e009a021c00100c10106084810f02a605340e18242807f00540208337318200fc000801d00861ddc39480470ef2012c3c3804d84460afc330826525da5d7445b88b50fb21f84013404b865a0b149be8967297101260c2946a808f005400081330eee052c10b876b0f0e06cc26c987e808704f412e80470cb2010cc5f404784ba2f0c28c801925a666245cf86cd008705545e74041802a0074035805b19726304652875b0cc2665428c403f800200fc020805b19323294054875a8083000401f80410086097407140458432084406240438eb21ca436798eb04ca22cc90f933704221e1a020c0010032084439487870ed6085c0a582230ef100fe28c80150eee368c02d8cb91c6600f61088c4c806f050c0ee9435047900560008167002900d63398318805b00742ac8225005a000408781090436574c00e801f0a76016c0108001002a08441bc8f9e805b00b4112801d003e14ec02d8001002a043c010807f04fe042413d80351e3e0a6431540358002089402d801504220de2016c225003a007c29d800500b6000400a810f00420424069807f0432625c016840f07c2057402480530dde0de4312842f05a21b0cbd680792f6900b629d850f2ba605a40da401f8002043c102801f02a201ec09f83c1077e07ec512808f0dde00b4b5981f9018200c6069803902fa06aa00fc001084e00b4277801e805b00042138233038a0744060828b144a06aa015c0350039008637e801a803f0304145401b800205bc37f801f01ca096c010857d248e1f9400d80c10055006e000801b0dfe0a04000801703560b7413b402b8a7606a413f8089016e0272010c0010dfe039412d81c9003e052437b816f002e01740028fb101fa09fc3f2832d1d4247e48ff91e521de44248328e3f01e22fba00dc01f0002005c37f81c9002a006c0cf81a10afa0a2c02f4015802a053a00fc6f7000205bc209850f049e06b4c4b401b80021bfc072825b03920a040a486f702de01740028fb101fa02dc13f819d0b961f9411085650112027200ac08b003a076c0e98001039604c404b810d011a005400281cd00aa00040e586d90262025c38b80c12e0a08040d584a3025600e40b082130a1e04043244015800210ec08483cb035e06c409580bd038603aa008c1ef00dd003e36d93230295001e07d850b0505000600e801f001e000400887772f1200dc0034011af1200c4008801f001e0054000802106be00b409d875900361b3c95988b500564d64002826d0fe2564c0ac81110a1e52f43c3402b803e00043ac86cf256622dc42a80110f56560c00293190ab200aa016c35f0a8600fc3cb803d0d9e4acc45b87bd116a18cc43585cf2b5600b4a778111040652e43e7403f86be3bc401ec005006f5e5c0be80ce8043194c3ad87a30a86126c3cc802126b222cc00292d12f2e54a40b897dd0f7500c600f8001006215243ad4031803e0922008c2af003e003c00087150ca6004445a806b107e1ca495886cf00610046157801f00021ca400882af002a00042a180310f964d64002832d0a6a02aa018c2af000200c2008c2af003e00040088729006315243e04011af120abc155801f001e0054000806b0e521dcc1bc81eb0222004417c85bd017a0cd41d6402d8fe2150c2e3402b8e5e150c3484021a5861e8a00fc001003e0cdc0108007001e00542b8813b2b0603cc01586a30e2a0abc00d81592b2600b42af850e805b003c2b8813b0042000400f8337000e0054ac180f300561c54157801b107e030421d803702ca52f450f837930a500ae19b800708fe1ce405295eb109e1c4427988550dba1c042e799570c5e09b43f14021803e003c2b8813b002a00041af80210056668c45b88b30f7a4b440168739006218cc317800504da171a018c015003e0d7c2b880210002) (ReplayFast.packedGroup 6 0x304c5280f9314e000c00d8233306e004c277401b8036003c00f805b0002002401b81ff314a000c213810f001a008c0ed846f036658641e784150161006e00081070182629c004803703fe03e407780d302964a740e881db03ae006c36f8035063e031c1dd82d080370004060800f314a000c08398a70012007c01b81ff084e043c02d800d00462d6c058816b1c86006c0d583a51cca4c7200dc1bf0d05003e014801d001e016c0128639003603dc45092090ab2003404a94e326163492012c01b0a46615c00480a3001a1b3c00d801529c622dc45a87d90fc2000400a85210ada0afc3c482fb08861dac14f852a8037000400480650e32009c740801b058e02848ef86ed0379006e09b80010e32009c740801b0db6052c3618033283d006e38c80271d0200940178005001a1c3c619801b0d9218dc1da803d0406010436182bd0086046c279803b3056126c1b74043800200240068025005e001438c80271d0230cc3648637076a00f41018065022a5e12020c00900ca570a01eca810b4a00549258840804f00040078025005e12ac002800900ca146c218813702ea06cc013801b8046003400d84f50b42038469b40278a3610c40078025005e5a64002800900ca1b241da8027002a00f48e0401b801a031436880230076006c2dc403b89be008a019c00101fe5634bb1402f81560004297842b00120194255805d1eae5f24ada402580020862006c009001a028c000810901320032007c0a300110036012800f0032008c01786c72982229c4178839006601b427a849b2a06612c00084cf099a003404d4033801e006401786c7004a00cc02d808908f60202019c00f1c661b5c02d80010012008c00780192982229c41786c7335e0ebc0a89503023e126c455876d11424c3c02993f5227e001415e803b0046027c440963100b200ca01dc0010e320194297842b05c608ecbe6827c805f0004007802f0d8a0864028402f8116003c00c805b009611ec022402580aa016c0078163013e006401292d50116012c007822911220112012c00f0032011c03f80770d8e11ec03c401b803218e421d859729c211dc45488a10036207c904899b014a0d6c03b401b9152228440f9209265e029402380831c6601da004c1b70011005e007879102320092005c00f0f761e6423685208013000400b80430036021c00e80490dba002c10f870101f6000410980bd012e0022005c001003a010c00d8049010e141c0058213012e00ea00dc017003601cc0008149008200bc19a95bb009e438a021c001003a005c03e80490029005e00e80010086006c0f481e700ae01cc36e821f002e1c0a02bc01b0006003c22e81c5037607040e38ff5211241948ec809306be0d94ab595f90199010e00e800103d2079c0e1401b803a5e24021801b297a00f200dc0010aaa006c923805728d6070c09594c880af00f4021c001001e04dc2aa8259100a008c09c8015108222e43b6804309e6006c8c682510aed010e000800f004604dc2aa8259100a04e400a8841116e20548ea8121008602ec35982192f2220d40029231293e1682021c02303d206e201cc001032e048a01bc001025e008c37d80fb01fe1be408a801d08c2061404b8750806300ac0a34025804a14aa017c33502560b9a009c001021e01ec0a8825f077e09fc069820d047e049c018400f80020864000800f014e023403586c9002601a402d8061057e1c4c00a8067007a00bc01b8043055649fc01c814b00be0214111892b072244ac0d29098808700040338109011a163c0098069050e0a349eb86270296017c0488223031e447c1c787df222a126416b8e6c80730004046801300b60054035800f014e00f4017803700c2019c1328069011e0aac089927f022a5f0c02f808504462e4c1928323202244a47c485d301da576a01bc0c1016e00141da8037007214ec0d380651d1e0be201cc0010182042478f91c12d325f2caec989708a20a54103986b05ae0a2201bc001025206a40d1803923423c7c8e090ab07460a52017c0010046042410582c900ea00bc60a925503521bf4428400f8002004c02d8109001e08040fe815f33e9003e0008013007a019c0348015001e08d4a41805e802701ac01b8137000202a4002803700ae02b403180af0046603c02f810b0086004a057c177006d02b60b1803681575e4400e40a9800200dc36f824f004600742aa97910ab2018c24c86c100ae13d405481b300be480423585cf042e046c01093be815300042ac9791085614bc08385268133007400082c5065a4df41258197013100de00e8001065a0b1401b806304964df40cb81090133048c86b85db032101562af801c806f00dc0118001014e015412781450dbe0014515808c806f015404c800109ea1314364808d065a1b7c05f802d00ae00dc1f8805e8133015427a84c50132008401680570842555c08f94c8813300742b88001032100fe026876b053e1e42006c3cd0365000e0d3800103d607a40f381c50132000c039810f084e061c23984ef2e1a4f4c94e840d046e065412d82968007000c27184a9094e00040f381e9038600fc26995b50d72026408381a7001a10642258683051d000e00081e703d2070c0d380030a0e0752001c55f0dba00040f381e90132041c0e081c50336069c78a83ef05160c9c30983a7000502660f5853a802b))) (q (ReplayFast.packedGroup 3 0x2e000800d002a002c009856d0f1201343b5829f002d004e0008015001a002c009930b11664b4439c87cf007e1f2a009c001001a1a443b8851d320a1b2410c85b8801f00742af8002800b00c400640038026000c002800d003253844509209001e00ac98d400f802600340188013001e000c002801929c22284904800d33822ee2009c003000a003c00680130f2e148c0158a4a8027000c002800f001a006c0098456803700340078023000614ec00284f52462007400d8691005a00aca3191d303c6074c0ec81db210e41848c38ff080370034009c02b2439000e0078073001e01bc00084270012003c01b81ff020e) (q (ReplayFast.packedGroup 2 0x32a004c00300020044142400580061434000800303da0a12001c05b001e007400980030aaa0024005800d000a115c00c94c11142482498596a0800b0014005401380061554004800b001a00c404e400980060024196803700262a92005c00f0006058c0018009006e002cc3f80138a12141c01c832900e1) (ReplayFast.packedGroup 0 0x80030496000c0008005000e0024010857d0426)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40319 : (runProg 6 (evenMask 217) (s40319,get4 s40319 0) p40319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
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
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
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
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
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
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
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
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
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
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6655 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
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
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h46 h64 h78 h86 h87 h90 h96 h104 h106 h111 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u94 := (R u90 (R u86 (R u78 Z1543 78) 86) 90)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s40319 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,Z7071,(R u1 Z4 1)⟩,⟨Z859,(R Z4559 u106 106),Z859,Z859⟩,⟨(R u4 Z1831 4),Z5445,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2726 53),Z5978,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z169 68),Z3823,(R Z7379 u46 46),(R u68 Z169 68)⟩,⟨(R u86 Z1115 86),Z4690,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2039,Z5538,Z2039,Z2039⟩,⟨Z2890,(R Z6290 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R Z384 u104 104),(R Z4114 u15 15),Z7531,(R Z384 u104 104)⟩,⟨Z1373,(R Z4998 u15 15),Z1373,Z1373⟩,⟨(R Z2267 u60 60),Z5681,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 (R Z3099 u122 122) 124),(R (R Z6545 u94 94) u104 104),(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨(R u78 Z628 78),Z4388,(R Z7695 u94 94),(R u78 Z628 78)⟩,⟨(R Z1605 u87 87),(R Z5231 u87 87),(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨(R u111 Z2484 111),(R Z5777 u106 106),(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3373,Z6797,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3686,(R Z7139 u104 104),(R u65 Z22 65)⟩,⟨Z930,(R Z4584 u106 106),Z930,Z930⟩,⟨(R u53 Z1885 53),(R Z5464 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2747 117),Z6050,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3873,Z7423,(R u65 Z213 65)⟩,⟨Z1146,Z4720,Z1146,Z1146⟩,⟨(R u57 Z2100 57),Z5557,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2920 57),(R Z6346 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R Z4216 u87 87) u106 106),(R (R Z7591 u94 94) u104 104),(R (R Z461 u14 14) u26 26)⟩,⟨Z1394,(R (R Z5016 u15 15) u106 106),Z1394,Z1394⟩,⟨Z2326,Z5704,Z2326,Z2326⟩,⟨(R Z3180 u64 64),Z6594,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z687 78),Z4420,(R (R Z7737 u46 46) u94 94),(R u78 Z687 78)⟩,⟨(R u65 Z1689 65),(R Z5262 u87 87),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,Z5800,Z2582,Z2582⟩,⟨Z3422,(R Z6850 u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3727,(R Z7226 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z982 4),Z4617,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1946 u46 46),Z5486,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6150,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R Z3934 u106 106),(R (R Z7447 u94 94) u104 104),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u57 Z1250 57),(R (R Z4935 u15 15) u87 87),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2161 u46 46),Z5576,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2944 121),Z6418,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z541,(R Z4248 u87 87),(R Z7633 u94 94),Z541⟩,⟨Z1464,(R Z5036 u15 15),Z1464,Z1464⟩,⟨(R u111 Z2430 111),Z5728,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨(R u111 Z3243 111),(R Z6652 u64 64),(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨(R u111 Z738 111),Z4493,(R Z7772 u46 46),(R u111 Z738 111)⟩,⟨Z1750,(R Z5284 u87 87),Z1750,Z1750⟩,⟨Z2658,Z5824,Z2658,Z2658⟩,⟨Z3489,Z6934,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3775,(R Z7283 u46 46),(R u4 Z150 4)⟩,⟨Z1023,Z4656,Z1023,Z1023⟩,⟨Z1984,Z5521,Z1984,Z1984⟩,⟨(R u53 Z2821 53),(R Z6218 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4077 u15 15),(R Z7473 u64 64),(R u4 Z335 4)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z4969 u15 15) u106 106),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2224,(R Z5663 u106 106),Z2224,Z2224⟩,⟨(R u121 Z3036 121),(R Z6490 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4352,Z7658,(R u68 Z580 68)⟩,⟨(R u32 Z1558 32),(R (R Z5212 u87 87) u106 106),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u111 Z2446 111),(R Z5755 u106 106),(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3318,(R (R Z6698 u46 46) u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u32 Z777 32),Z4524,(R (R Z7804 u46 46) u104 104),(R u32 Z777 32)⟩,⟨Z1797,(R Z5308 u87 87),Z1797,Z1797⟩,⟨(R u124 Z2697 124),Z5852,(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3575,(R (R Z7000 u64 64) u94 94),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3642,Z7080,(R u1 Z9 1)⟩,⟨(R (R Z890 u22 22) u26 26),(R Z4564 u106 106),(R (R Z890 u22 22) u26 26),(R (R Z890 u22 22) u26 26)⟩,⟨(R u4 Z1837 4),Z5449,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2732 53),Z5994,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3829,(R (R Z7394 u46 46) u64 64),(R u68 Z173 68)⟩,⟨(R (R u86 Z1124 86) u94 94),Z4696,(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨Z2045,(R Z5543 u106 106),Z2045,Z2045⟩,⟨Z2900,Z6306,Z2900,Z2900⟩⟩,⟨⟨(R u1 Z398 1),(R Z4120 u15 15),(R (R Z7563 u46 46) u64 64),(R u1 Z398 1)⟩,⟨Z1377,(R Z5003 u15 15),Z1377,Z1377⟩,⟨(R u124 Z2278 124),Z5686,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 (R Z3104 u122 122) 124),(R Z6562 u94 94),(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨(R u78 Z633 78),Z4396,(R Z7701 u46 46),(R u78 Z633 78)⟩,⟨(R u32 Z1611 32),(R (R Z5248 u87 87) u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2493,(R Z5782 u106 106),Z2493,Z2493⟩,⟨Z3380,Z6809,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3692,Z7190,(R u65 Z26 65)⟩,⟨Z943,(R Z4588 u106 106),Z943,Z943⟩,⟨(R u117 Z1903 117),(R Z5469 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2751 117),(R Z6098 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z225,Z3877,Z7429,Z225⟩,⟨Z1155,Z4732,Z1155,Z1155⟩,⟨(R u121 Z2125 121),Z5561,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2927 57),Z6370,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u90 (R u78 Z472 78) 90),(R Z4221 u87 87),(R Z7599 u104 104),(R u90 (R u78 Z472 78) 90)⟩,⟨(R u90 Z1422 90),(R Z5021 u15 15),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u111 Z2336 111),(R Z5710 u106 106),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R (R Z3184 u46 46) u64 64),Z6602,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4473 u106 106),(R (R Z7744 u46 46) u94 94),(R u78 Z696 78)⟩,⟨(R u65 Z1700 65),(R Z5267 u87 87),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2607 u122 122),Z5806,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3428,(R Z6862 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3733,(R Z7244 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z989 4),Z4628,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1950 u46 46),Z5490,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2787 117),(R Z6168 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z304,Z3966,(R (R Z7452 u64 64) u94 94),Z304⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4955 u15 15),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2209,Z5582,Z2209,Z2209⟩,⟨(R u57 Z2954 57),Z6442,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4314,(R Z7639 u46 46),(R u4 Z548 4)⟩,⟨Z1473,(R Z5043 u15 15),Z1473,Z1473⟩,⟨(R u111 Z2434 111),Z5734,(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨(R u111 Z3256 111),(R (R Z6658 u46 46) u104 104),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z742,Z4499,(R Z7781 u64 64),Z742⟩,⟨(R Z1763 u106 106),(R Z5290 u87 87),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2662,Z5830,Z2662,Z2662⟩,⟨Z3498,(R Z6945 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3782,Z7311,(R u4 Z157 4)⟩,⟨(R u53 Z1041 53),Z4668,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2003 u47 47),Z5525,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2835 117),Z6234,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4083 u15 15) u106 106),(R Z7479 u46 46),(R u4 Z345 4)⟩,⟨Z1341,(R Z4973 u15 15),Z1341,Z1341⟩,⟨(R u111 Z2232 111),(R Z5667 u106 106),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u121 Z3040 121),Z6498,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4362,(R Z7666 u64 64),(R u68 Z587 68)⟩,⟨Z1566,(R Z5216 u87 87),Z1566,Z1566⟩,⟨(R u111 Z2450 111),(R Z5760 u106 106),(R u111 Z2450 111),(R u111 Z2450 111)⟩,⟨Z3331,(R Z6730 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z786 78),Z4529,(R (R Z7819 u46 46) u104 104),(R u78 Z786 78)⟩,⟨Z1805,Z5420,Z1805,Z1805⟩,⟨(R u124 Z2703 124),Z5858,(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3586,(R Z7018 u46 46),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3671,Z7098,(R u1 Z13 1)⟩,⟨(R u90 (R u86 Z901 86) 90),(R Z4569 u106 106),(R u90 (R u86 Z901 86) 90),(R u90 (R u86 Z901 86) 90)⟩,⟨(R u68 Z1854 68),(R Z5454 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2738 117),Z6010,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3835,(R Z7405 u104 104),(R u1 Z180 1)⟩,⟨(R (R u86 Z1128 86) u94 94),Z4704,(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨Z2052,(R Z5547 u106 106),Z2052,Z2052⟩,⟨(R Z2908 u104 104),Z6316,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4200 u87 87),Z7576,(R u65 Z422 65)⟩,⟨Z1386,(R Z5007 u15 15),Z1386,Z1386⟩,⟨Z2295,Z5692,Z2295,Z2295⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6576,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z639,Z4402,(R Z7721 u104 104),Z639⟩,⟨(R u32 Z1618 32),(R Z5252 u87 87),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5789,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3386,(R Z6825 u46 46),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3712,(R Z7198 u46 46),(R u65 Z30 65)⟩,⟨Z967,Z4596,Z967,Z967⟩,⟨(R u117 Z1911 117),Z5475,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2755 53),Z6118,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3881,(R Z7434 u94 94),(R (R Z253 u14 14) u22 22)⟩,⟨(R u32 Z1200 32),(R (R Z4926 u15 15) u87 87),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2138,Z5566,Z2138,Z2138⟩,⟨(R u121 Z2936 121),(R Z6386 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4230 u87 87),(R Z7614 u46 46),(R Z514 u15 15)⟩,⟨(R u124 Z1430 124),(R Z5027 u15 15),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u78 Z2384 78),(R Z5716 u106 106),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R (R Z3207 u94 94) u122 122),Z6622,(R (R Z3207 u94 94) u122 122),(R (R Z3207 u94 94) u122 122)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4479,(R (R (R Z7755 u46 46) u94 94) u104 104),(R (R u78 Z702 78) u94 94)⟩,⟨Z1720,(R (R Z5272 u87 87) u106 106),Z1720,Z1720⟩,⟨Z2613,Z5813,Z2613,Z2613⟩,⟨Z3445,(R (R Z6880 u46 46) u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3739,(R (R Z7256 u64 64) u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1004 68),Z4644,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1971 u104 104),Z5495,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2807 53),Z6190,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z316,(R Z4063 u15 15),Z7459,Z316⟩,⟨(R u121 Z1277 121),(R Z4959 u15 15),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2213,Z5654,Z2213,Z2213⟩,⟨(R u57 Z3012 57),(R Z6454 u94 94),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4328,(R (R Z7646 u94 94) u104 104),(R u4 Z557 4)⟩,⟨(R Z1497 u94 94),(R Z5049 u15 15),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u111 Z2438 111),Z5741,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3292,(R (R Z6672 u64 64) u104 104),Z3292,Z3292⟩⟩,⟨⟨(R u111 Z746 111),Z4508,(R (R Z7786 u64 64) u104 104),(R u111 Z746 111)⟩,⟨Z1773,(R Z5294 u87 87),Z1773,Z1773⟩,⟨Z2667,Z5839,Z2667,Z2667⟩,⟨Z3521,(R Z6970 u64 64),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3789,(R Z7342 u64 64),(R u68 Z161 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4673,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u111 Z2023 111),Z5530,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨Z2859,(R Z6254 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z352 4),(R Z4092 u15 15),(R Z7488 u64 64),(R u4 Z352 4)⟩,⟨Z1349,(R Z4978 u15 15),Z1349,Z1349⟩,⟨Z2239,Z5672,Z2239,Z2239⟩,⟨(R u124 Z3085 124),(R Z6518 u46 46),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z599,Z4373,(R (R Z7674 u46 46) u104 104),Z599⟩,⟨Z1592,(R Z5223 u87 87),Z1592,Z1592⟩,⟨Z2454,(R Z5766 u106 106),Z2454,Z2454⟩,⟨Z3341,(R Z6754 u94 94),Z3341,Z3341⟩⟩,⟨⟨(R Z809 u96 96),Z4538,(R (R Z7829 u46 46) u64 64),(R Z809 u96 96)⟩,⟨Z1815,Z5424,Z1815,Z1815⟩,⟨(R u124 Z2707 124),Z5865,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3594,(R Z7027 u46 46),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3680,(R Z7117 u64 64),(R u1 Z17 1)⟩,⟨Z922,(R Z4575 u106 106),Z922,Z922⟩,⟨(R Z1865 u104 104),Z5458,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u117 Z2742 117),(R Z6028 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z193 1),Z3854,Z7414,(R u1 Z193 1)⟩,⟨Z1135,Z4714,Z1135,Z1135⟩,⟨Z2083,Z5552,Z2083,Z2083⟩,⟨(R u57 Z2914 57),(R Z6326 u104 104),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4209 u87 87),(R Z7584 u46 46),(R u65 Z430 65)⟩,⟨Z1390,(R (R Z5012 u15 15) u106 106),Z1390,Z1390⟩,⟨(R Z2320 u46 46),Z5698,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6582,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4415,(R Z7733 u94 94),(R u78 Z680 78)⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5258 u87 87) u106 106),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5794,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3415,(R Z6839 u94 94),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R Z7217 u94 94),(R u65 Z34 65)⟩,⟨(R u4 Z973 4),Z4607,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1919,Z5481,Z1919,Z1919⟩,⟨(R u53 Z2761 53),Z6136,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3885,(R Z7440 u46 46),(R u78 Z263 78)⟩,⟨(R u86 Z1224 86),(R (R Z4930 u15 15) u87 87),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R Z2157 u46 46),Z5571,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2940 121),Z6406,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z525,(R Z4240 u87 87),Z7625,Z525⟩,⟨Z1450,(R Z5031 u15 15),Z1450,Z1450⟩,⟨(R u78 Z2394 78),Z5721,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R Z3233 u64 64),Z6634,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z734,Z4488,(R (R Z7762 u64 64) u94 94),Z734⟩,⟨Z1735,(R Z5277 u87 87),Z1735,Z1735⟩,⟨Z2639,Z5819,Z2639,Z2639⟩,⟨Z3471,Z6910,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3759,(R Z7274 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1012 68),Z4648,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1975,Z5502,Z1975,Z1975⟩,⟨(R u53 Z2817 53),Z6202,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z330 u87 87),(R Z4068 u15 15),(R Z7467 u64 64),(R Z330 u87 87)⟩,⟨(R u90 Z1317 90),(R Z4964 u15 15),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u111 Z2220 111),Z5658,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6474,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u4 Z564 4),Z4340,(R (R Z7651 u64 64) u94 94),(R u4 Z564 4)⟩,⟨Z1553,(R Z5056 u15 15),Z1553,Z1553⟩,⟨(R u111 Z2442 111),Z5748,(R u111 Z2442 111),(R u111 Z2442 111)⟩,⟨(R u124 Z3301 124),(R Z6686 u64 64),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u111 Z750 111),Z4512,(R (R Z7793 u46 46) u64 64),(R u111 Z750 111)⟩,⟨Z1789,(R Z5301 u87 87),Z1789,Z1789⟩,⟨(R Z2691 u60 60),Z5845,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3540,(R Z6991 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3801,(R (R Z7361 u64 64) u94 94),(R u68 Z165 68)⟩,⟨(R u86 Z1103 86),Z4680,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2033,Z5534,Z2033,Z2033⟩,⟨(R Z2881 u64 64),(R Z6270 u104 104),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4100 u15 15),Z7513,(R u68 Z366 68)⟩,⟨Z1368,(R Z4994 u15 15),Z1368,Z1368⟩,⟨Z2249,Z5676,Z2249,Z2249⟩,⟨(R u124 Z3095 124),(R Z6534 u94 94),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4381 u106 106),(R Z7687 u64 64),(R (R Z621 u14 14) u15 15)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5227 u87 87),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z5770 u106 106),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3355,(R Z6783 u94 94),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z840 65),Z4548,(R (R (R Z7839 u46 46) u64 64) u104 104),(R u65 Z840 65)⟩,⟨(R u4 Z1822 4),Z5429,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2721 53),Z5954,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3614,Z7038,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R Z7072 u94 94),(R u1 Z5 1)⟩,⟨Z864,(R Z4560 u106 106),Z864,Z864⟩,⟨(R u4 Z1833 4),Z5446,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2728 53),Z5982,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3826,(R Z7382 u64 64),(R u68 Z170 68)⟩,⟨(R u86 Z1118 86),Z4692,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2040,Z5540,Z2040,Z2040⟩,⟨Z2892,Z6294,Z2892,Z2892⟩⟩,⟨⟨Z387,(R Z4115 u15 15),(R Z7533 u104 104),Z387⟩,⟨Z1374,(R Z5000 u15 15),Z1374,Z1374⟩,⟨(R Z2268 u60 60),Z5682,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 (R Z3100 u122 122) 124),(R (R Z6546 u94 94) u104 104),(R u124 (R Z3100 u122 122) 124),(R u124 (R Z3100 u122 122) 124)⟩⟩,⟨⟨(R u78 Z629 78),Z4389,(R (R Z7696 u64 64) u94 94),(R u78 Z629 78)⟩,⟨(R u32 Z1607 32),(R Z5233 u87 87),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u111 Z2486 111),(R Z5778 u106 106),(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3375,Z6798,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3689,(R Z7141 u46 46),(R u65 Z23 65)⟩,⟨Z935,(R Z4585 u106 106),Z935,Z935⟩,⟨(R u53 Z1888 53),(R Z5465 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2748 117),Z6070,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3874,(R Z7424 u94 94),(R u65 Z214 65)⟩,⟨Z1151,Z4729,Z1151,Z1151⟩,⟨(R u57 Z2102 57),Z5558,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2921 57),(R Z6348 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4217 u87 87),(R (R Z7596 u64 64) u94 94),(R Z462 u14 14)⟩,⟨(R u32 Z1399 32),(R (R Z5017 u15 15) u106 106),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2328,Z5707,Z2328,Z2328⟩,⟨(R (R Z3181 u46 46) u64 64),Z6596,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z689 78),Z4469,(R Z7739 u94 94),(R u78 Z689 78)⟩,⟨(R u65 Z1692 65),(R Z5263 u87 87),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2584,Z5801,Z2584,Z2584⟩,⟨Z3424,(R Z6852 u46 46),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3729,(R Z7228 u94 94),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z984 4),Z4620,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1947,Z5487,Z1947,Z1947⟩,⟨(R u117 Z2784 117),(R Z6154 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z281,Z3942,(R Z7448 u94 94),Z281⟩,⟨(R u57 Z1251 57),(R (R Z4936 u15 15) u87 87),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2162 u46 46),Z5577,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R u121 Z2945 121) u122 122),Z6422,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨Z543,(R Z4250 u87 87),Z7634,Z543⟩,⟨Z1469,(R Z5038 u15 15),Z1469,Z1469⟩,⟨(R u111 Z2431 111),Z5730,(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨(R u111 Z3245 111),(R Z6653 u104 104),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨Z739,Z4494,(R Z7775 u64 64),Z739⟩,⟨(R Z1760 u106 106),(R Z5285 u87 87),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2659,Z5826,Z2659,Z2659⟩,⟨Z3491,(R Z6936 u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3776,Z7285,(R u4 Z153 4)⟩,⟨(R u53 Z1036 53),Z4660,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1990,(R Z5522 u106 106),Z1990,Z1990⟩,⟨(R u53 Z2822 53),Z6226,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4079 u15 15),(R (R Z7475 u46 46) u104 104),(R u4 Z339 4)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z4970 u15 15),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u111 Z2226 111),(R Z5664 u106 106),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 Z3037 121),(R Z6491 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4354,(R Z7659 u64 64),(R u68 Z581 68)⟩,⟨(R u32 Z1560 32),(R Z5213 u87 87),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u111 Z2447 111),(R Z5756 u106 106),(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨Z3319,(R (R Z6700 u46 46) u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u32 Z778 32),Z4525,(R Z7806 u104 104),(R u32 Z778 32)⟩,⟨Z1799,(R Z5309 u87 87),Z1799,Z1799⟩,⟨Z2699,Z5853,Z2699,Z2699⟩,⟨Z3577,(R Z7005 u46 46),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3645,(R Z7081 u64 64),(R u1 Z10 1)⟩,⟨(R u90 (R u86 Z895 86) 90),(R Z4565 u106 106),(R u90 (R u86 Z895 86) 90),(R u90 (R u86 Z895 86) 90)⟩,⟨(R u4 Z1838 4),Z5450,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2735 53),Z5998,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3830,Z7399,(R u68 Z174 68)⟩,⟨(R u86 Z1125 86),Z4701,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2046,(R Z5544 u106 106),Z2046,Z2046⟩,⟨Z2903,(R Z6310 u94 94),Z2903,Z2903⟩⟩,⟨⟨(R u65 Z415 65),(R Z4194 u87 87),Z7567,(R u65 Z415 65)⟩,⟨Z1379,(R Z5004 u15 15),Z1379,Z1379⟩,⟨(R u124 Z2285 124),Z5687,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3105,(R (R Z6566 u64 64) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u78 Z634 78),Z4397,Z7703,(R u78 Z634 78)⟩,⟨(R u32 Z1612 32),(R Z5249 u87 87),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2496,(R Z5784 u106 106),Z2496,Z2496⟩,⟨Z3382,(R Z6819 u94 94),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3696,Z7191,(R u65 Z27 65)⟩,⟨Z958,Z4589,Z958,Z958⟩,⟨(R u117 Z1905 117),(R Z5471 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2752 117),(R Z6100 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z228,Z3878,(R Z7430 u46 46),Z228⟩,⟨Z1182,(R (R Z4922 u15 15) u87 87),Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z5562,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2928 57),Z6374,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u90 (R u78 Z478 78) 90),(R Z4222 u87 87),(R Z7601 u46 46),(R u90 (R u78 Z478 78) 90)⟩,⟨(R u90 Z1423 90),(R Z5022 u15 15),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2346,(R Z5712 u106 106),Z2346,Z2346⟩,⟨Z3198,(R Z6606 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4475 u106 106),(R (R Z7747 u64 64) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u65 Z1703 65),(R (R Z5268 u87 87) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2608 u122 122),Z5807,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3430,(R Z6868 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z88,Z3735,(R Z7248 u94 94),Z88⟩,⟨(R u4 Z990 4),Z4629,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1955,Z5492,Z1955,Z1955⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6174,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R Z306 u15 15),Z3970,(R Z7455 u104 104),(R Z306 u15 15)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z4956 u15 15) u106 106),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2210 u47 47),Z5583,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z2999,(R Z6446 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z551 4),Z4316,Z7641,(R u4 Z551 4)⟩,⟨Z1485,(R Z5045 u15 15),Z1485,Z1485⟩,⟨(R u111 Z2435 111),Z5736,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨(R u111 Z3257 111),(R Z6666 u104 104),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z743,Z4500,(R Z7782 u104 104),Z743⟩,⟨(R Z1764 u106 106),(R Z5291 u87 87),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2663,Z5833,Z2663,Z2663⟩,⟨Z3501,(R Z6958 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3784,(R Z7322 u94 94),(R u4 Z158 4)⟩,⟨(R u53 Z1043 53),Z4669,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u111 Z2014 111),Z5526,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u117 Z2843 117),Z6238,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4084 u15 15) u106 106),Z7481,(R u4 Z346 4)⟩,⟨Z1342,(R Z4974 u15 15),Z1342,Z1342⟩,⟨(R u111 Z2233 111),(R Z5668 u106 106),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u121 Z3041 121),Z6502,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4364,(R Z7669 u46 46),(R u68 Z589 68)⟩,⟨Z1568,(R Z5218 u87 87),Z1568,Z1568⟩,⟨(R u111 Z2451 111),(R Z5761 u106 106),(R u111 Z2451 111),(R u111 Z2451 111)⟩,⟨Z3333,Z6733,Z3333,Z3333⟩⟩,⟨⟨(R u78 Z788 78),Z4532,(R Z7821 u104 104),(R u78 Z788 78)⟩,⟨Z1808,(R Z5421 u106 106),Z1808,Z1808⟩,⟨Z2704,Z5859,Z2704,Z2704⟩,⟨Z3589,(R Z7021 u64 64),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3674,(R Z7106 u64 64),(R u1 Z14 1)⟩,⟨(R u86 Z903 86),(R Z4572 u106 106),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u68 Z1859 68),Z5455,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2739 117),(R Z6014 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3837,(R Z7410 u64 64),(R u1 Z186 1)⟩,⟨Z1131,Z4706,Z1131,Z1131⟩,⟨Z2053,(R Z5549 u106 106),Z2053,Z2053⟩,⟨(R Z2909 u104 104),Z6318,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4205 u87 87),(R Z7577 u64 64),(R u65 Z424 65)⟩,⟨Z1387,(R Z5008 u15 15),Z1387,Z1387⟩,⟨(R (R Z2316 u46 46) u47 47),Z5694,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6577 u104 104),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z641,Z4408,(R (R Z7722 u64 64) u104 104),Z641⟩,⟨(R u32 Z1620 32),(R Z5254 u87 87),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5790,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3390,(R Z6828 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,Z7200,(R u65 Z31 65)⟩,⟨(R Z968 u87 87),Z4600,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u117 Z1913 117),Z5476,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2756 53),Z6122,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3882,Z7435,(R (R Z254 u14 14) u22 22)⟩,⟨(R u32 Z1202 32),(R (R (R Z4927 u15 15) u87 87) u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2145,Z5567,Z2145,Z2145⟩,⟨(R u121 Z2937 121),Z6394,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4232 u87 87),(R Z7617 u64 64),(R Z515 u15 15)⟩,⟨(R u124 (R u90 Z1435 90) 124),(R Z5028 u15 15),(R u124 (R u90 Z1435 90) 124),(R u124 (R u90 Z1435 90) 124)⟩,⟨Z2388,Z5717,Z2388,Z2388⟩,⟨(R (R Z3209 u94 94) u122 122),(R Z6626 u64 64),(R (R Z3209 u94 94) u122 122),(R (R Z3209 u94 94) u122 122)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4480,(R (R Z7757 u94 94) u104 104),(R (R u78 Z703 78) u94 94)⟩,⟨Z1723,(R (R Z5273 u87 87) u106 106),Z1723,Z1723⟩,⟨Z2623,Z5816,Z2623,Z2623⟩,⟨Z3446,(R Z6891 u94 94),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3741,(R Z7259 u104 104),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1006 68),Z4645,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1972 u104 104),Z5497,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2808 53),(R Z6194 u94 94),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z322,(R Z4064 u15 15),(R Z7460 u64 64),Z322⟩,⟨(R u121 Z1279 121),(R Z4960 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 Z2216 111),Z5655,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z3013 57),(R Z6456 u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4336,(R Z7647 u94 94),(R u4 Z560 4)⟩,⟨(R Z1498 u94 94),(R Z5050 u15 15),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u111 Z2439 111),Z5742,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨(R u124 Z3295 124),(R Z6673 u46 46),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u111 Z747 111),Z4509,(R Z7787 u46 46),(R u111 Z747 111)⟩,⟨Z1782,(R Z5296 u87 87),Z1782,Z1782⟩,⟨Z2669,Z5841,Z2669,Z2669⟩,⟨Z3536,(R Z6978 u46 46),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3791,(R Z7353 u94 94),(R u68 Z162 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4674,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R Z2026 u104 104),Z5531,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨Z2865,Z6258,Z2865,Z2865⟩⟩,⟨⟨(R u4 Z353 4),(R Z4093 u15 15),Z7492,(R u4 Z353 4)⟩,⟨Z1358,(R Z4991 u15 15),Z1358,Z1358⟩,⟨Z2242,Z5673,Z2242,Z2242⟩,⟨(R u124 Z3086 124),Z6526,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z618,Z4374,(R (R Z7677 u64 64) u104 104),Z618⟩,⟨Z1595,(R Z5224 u87 87),Z1595,Z1595⟩,⟨Z2472,(R Z5767 u106 106),Z2472,Z2472⟩,⟨Z3351,(R Z6769 u94 94),Z3351,Z3351⟩⟩,⟨⟨Z811,Z4540,(R Z7832 u64 64),Z811⟩,⟨Z1816,Z5425,Z1816,Z1816⟩,⟨(R u124 Z2709 124),Z5868,(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3595,(R Z7030 u64 64),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3682,(R Z7128 u94 94),(R u1 Z18 1)⟩,⟨Z924,(R Z4576 u106 106),Z924,Z924⟩,⟨Z1871,Z5460,Z1871,Z1871⟩,⟨(R u117 Z2743 117),Z6030,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3861,(R Z7417 u104 104),(R u65 Z202 65)⟩,⟨Z1137,Z4715,Z1137,Z1137⟩,⟨(R u57 Z2086 57),Z5553,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2916 57),Z6330,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4211 u87 87),Z7586,(R u65 Z431 65)⟩,⟨Z1391,(R (R Z5013 u15 15) u106 106),Z1391,Z1391⟩,⟨(R u111 Z2322 111),Z5700,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6584,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z682 78),Z4416,(R Z7734 u94 94),(R u78 Z682 78)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5259 u87 87),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2560,Z5795,Z2560,Z2560⟩,⟨Z3417,(R (R Z6842 u94 94) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3721,Z7220,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z976 4),Z4608,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1924,Z5482,Z1924,Z1924⟩,⟨(R u117 Z2780 117),Z6138,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u86 Z264 86),Z3886,(R Z7443 u64 64),(R u86 Z264 86)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z4931 u15 15) u87 87),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R Z2158 u46 46),Z5572,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2941 121),(R Z6410 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z532,(R Z4245 u87 87),(R Z7626 u64 64),Z532⟩,⟨Z1452,(R Z5032 u15 15),Z1452,Z1452⟩,⟨(R Z2395 u106 106),Z5723,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6638 u46 46),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u111 Z735 111),Z4489,(R (R (R Z7765 u46 46) u64 64) u94 94),(R u111 Z735 111)⟩,⟨Z1739,(R Z5278 u87 87),Z1739,Z1739⟩,⟨Z2646,Z5821,Z2646,Z2646⟩,⟨Z3472,(R Z6913 u46 46),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3761,(R Z7277 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1013 68),Z4651,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1976 u104 104),Z5504,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u53 Z2818 53),Z6206,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z332 u87 87),(R Z4073 u15 15),(R Z7468 u104 104),(R Z332 u87 87)⟩,⟨(R u90 Z1322 90),(R Z4965 u15 15),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u111 Z2221 111),Z5659,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z6478 u46 46),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u4 Z566 4),Z4344,(R Z7654 u104 104),(R u4 Z566 4)⟩,⟨(R u32 Z1554 32),(R Z5208 u87 87),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u111 Z2443 111),Z5749,(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨(R u124 Z3302 124),(R Z6688 u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u111 Z751 111),(R Z4516 u106 106),(R Z7796 u64 64),(R u111 Z751 111)⟩,⟨Z1792,(R Z5302 u87 87),Z1792,Z1792⟩,⟨(R Z2692 u60 60),Z5846,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3543,(R Z6992 u94 94),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3803,Z7362,(R u68 Z166 68)⟩,⟨(R u86 Z1105 86),Z4685,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2035,Z5535,Z2035,Z2035⟩,⟨(R Z2883 u64 64),Z6274,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4104 u15 15),(R Z7522 u94 94),(R u68 Z371 68)⟩,⟨Z1369,(R Z4995 u15 15),Z1369,Z1369⟩,⟨Z2253,Z5678,Z2253,Z2253⟩,⟨(R u124 Z3096 124),(R Z6536 u94 94),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z624 u14 14),(R Z4382 u106 106),(R Z7688 u94 94),(R Z624 u14 14)⟩,⟨(R Z1602 u96 96),(R Z5228 u87 87),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5772 u106 106),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3357,Z6784,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z845 65),Z4552,(R (R Z7842 u64 64) u104 104),(R u65 Z845 65)⟩,⟨(R u4 Z1825 4),Z5430,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2722 53),Z5958,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3615,Z7042,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3637,Z7073,(R u1 Z7 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4561 u106 106),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u4 Z1834 4),Z5447,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2729 53),Z5986,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3827,(R (R Z7387 u64 64) u104 104),(R u68 Z171 68)⟩,⟨(R u86 Z1121 86),Z4693,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2041,Z5541,Z2041,Z2041⟩,⟨Z2894,Z6298,Z2894,Z2894⟩⟩,⟨⟨(R u1 Z389 1),(R Z4116 u15 15),Z7537,(R u1 Z389 1)⟩,⟨Z1375,(R Z5001 u15 15),Z1375,Z1375⟩,⟨(R u124 Z2274 124),Z5683,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 (R Z3101 u122 122) 124),(R Z6550 u94 94),(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨(R u78 Z631 78),Z4390,(R Z7699 u104 104),(R u78 Z631 78)⟩,⟨(R u32 Z1608 32),(R Z5234 u87 87),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u111 Z2487 111),(R Z5779 u106 106),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3376,(R Z6805 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3690,(R Z7144 u64 64),(R u65 Z24 65)⟩,⟨Z938,(R Z4586 u106 106),Z938,Z938⟩,⟨(R u53 Z1891 53),(R Z5466 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2749 117),(R Z6078 u104 104),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3875,Z7425,(R u65 Z218 65)⟩,⟨Z1153,Z4730,Z1153,Z1153⟩,⟨(R u121 Z2121 121),Z5559,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2922 57),Z6350,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u26 26),(R Z4219 u87 87),Z7597,(R (R Z466 u14 14) u26 26)⟩,⟨(R u32 Z1400 32),(R (R Z5019 u15 15) u106 106),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u111 Z2332 111),(R Z5708 u106 106),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6598 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z691 78),Z4471,(R (R Z7740 u64 64) u94 94),(R u78 Z691 78)⟩,⟨(R u65 Z1694 65),(R Z5264 u87 87),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2585,Z5803,Z2585,Z2585⟩,⟨Z3425,Z6854,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3730,(R Z7237 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z986 4),Z4624,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1948 u46 46),Z5488,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2785 117),Z6162,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3954,(R (R Z7449 u46 46) u94 94),(R Z302 u15 15)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z4952 u15 15),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2189,Z5579,Z2189,Z2189⟩,⟨(R u57 Z2951 57),(R Z6426 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z544,(R Z4252 u87 87),(R Z7637 u104 104),Z544⟩,⟨Z1470,(R Z5040 u15 15),Z1470,Z1470⟩,⟨(R u111 Z2432 111),Z5732,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3246,(R Z6654 u104 104),Z3246,Z3246⟩⟩,⟨⟨(R u111 Z740 111),Z4496,(R Z7776 u104 104),(R u111 Z740 111)⟩,⟨Z1761,(R Z5286 u87 87),Z1761,Z1761⟩,⟨Z2660,Z5827,Z2660,Z2660⟩,⟨Z3493,(R Z6940 u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3778,(R (R Z7289 u46 46) u64 64),(R u4 Z155 4)⟩,⟨(R u53 Z1038 53),Z4666,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1998 u47 47),Z5523,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2833 117),(R Z6230 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4080 u15 15),(R Z7477 u104 104),(R u4 Z340 4)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z4971 u15 15),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u111 Z2228 111),(R Z5665 u106 106),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u121 Z3038 121),(R Z6492 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4356,(R Z7661 u104 104),(R u68 Z583 68)⟩,⟨(R u32 Z1562 32),(R Z5214 u87 87),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u111 Z2448 111),(R Z5757 u106 106),(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨Z3321,(R Z6710 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4527,(R (R Z7814 u46 46) u64 64),(R (R Z780 u14 14) u15 15)⟩,⟨Z1802,(R Z5312 u87 87),Z1802,Z1802⟩,⟨(R u124 Z2700 124),Z5855,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3579,(R Z7008 u64 64),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3647,Z7087,(R u1 Z11 1)⟩,⟨(R u86 Z897 86),(R Z4566 u106 106),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u68 Z1848 68),Z5452,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2736 53),Z6002,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z175,Z3831,(R Z7401 u94 94),Z175⟩,⟨(R (R u86 Z1126 86) u94 94),Z4702,(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨Z2047,(R Z5545 u106 106),Z2047,Z2047⟩,⟨(R Z2906 u104 104),(R Z6312 u94 94),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4196 u87 87),Z7569,(R u65 Z418 65)⟩,⟨Z1381,(R Z5005 u15 15),Z1381,Z1381⟩,⟨(R u124 Z2287 124),Z5689,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6568 u64 64) u94 94),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4398,(R Z7704 u64 64),(R u78 Z635 78)⟩,⟨(R u32 Z1614 32),(R Z5250 u87 87),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2506 u104 104),(R Z5785 u106 106),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3384,Z6820,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3707,(R Z7192 u94 94),(R u65 Z28 65)⟩,⟨(R Z964 u87 87),Z4591,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u117 Z1907 117),(R Z5472 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2753,Z6106,Z2753,Z2753⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3879,Z7432,(R (R Z249 u14 14) u22 22)⟩,⟨(R u32 Z1187 32),(R (R Z4923 u15 15) u87 87),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u121 Z2128 121),Z5564,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2929 57),(R Z6378 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z493,(R Z4224 u87 87),Z7603,Z493⟩,⟨(R u124 (R u90 Z1424 90) 124),(R Z5024 u15 15),(R u124 (R u90 Z1424 90) 124),(R u124 (R u90 Z1424 90) 124)⟩,⟨(R u78 Z2378 78),(R Z5713 u106 106),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R Z3205 u122 122),Z6610,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4476 u106 106),(R (R Z7750 u46 46) u94 94),(R u78 Z700 78)⟩,⟨Z1706,(R (R Z5269 u87 87) u106 106),Z1706,Z1706⟩,⟨(R Z2610 u122 122),Z5809,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3441,(R (R Z6873 u64 64) u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3737,(R (R Z7251 u94 94) u104 104),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z999 68),Z4632,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1959,Z5493,Z1959,Z1959⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6178,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R Z307 u15 15),(R (R Z4056 u15 15) u87 87),Z7456,(R Z307 u15 15)⟩,⟨(R u121 Z1274 121),(R Z4957 u15 15),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2211 u47 47),Z5586,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u57 Z3010 57),(R Z6448 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4321,(R Z7642 u64 64),(R u4 Z554 4)⟩,⟨(R Z1495 u94 94),(R Z5046 u15 15),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u111 Z2436 111),Z5737,(R u111 Z2436 111),(R u111 Z2436 111)⟩,⟨Z3259,(R (R Z6669 u64 64) u104 104),Z3259,Z3259⟩⟩,⟨⟨(R u111 Z744 111),Z4505,(R (R Z7783 u46 46) u104 104),(R u111 Z744 111)⟩,⟨Z1765,(R Z5292 u87 87),Z1765,Z1765⟩,⟨Z2665,Z5834,Z2665,Z2665⟩,⟨Z3503,Z6962,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3786,(R Z7331 u64 64),(R u68 Z159 68)⟩,⟨(R Z1044 u22 22),Z4671,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u111 Z2018 111),Z5527,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u117 Z2844 117),Z6242,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4088 u15 15),(R Z7484 u46 46),(R u4 Z347 4)⟩,⟨Z1346,(R Z4975 u15 15),Z1346,Z1346⟩,⟨(R u111 Z2234 111),(R Z5670 u106 106),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u124 Z3083 124),(R Z6509 u104 104),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u68 Z590 68),Z4366,(R Z7672 u64 64),(R u68 Z590 68)⟩,⟨Z1571,(R Z5220 u87 87),Z1571,Z1571⟩,⟨(R u111 Z2452 111),(R Z5762 u106 106),(R u111 Z2452 111),(R u111 Z2452 111)⟩,⟨Z3337,Z6734,Z3337,Z3337⟩⟩,⟨⟨(R u78 Z797 78),Z4533,(R (R Z7822 u64 64) u104 104),(R u78 Z797 78)⟩,⟨Z1813,Z5422,Z1813,Z1813⟩,⟨Z2705,Z5862,Z2705,Z2705⟩,⟨Z3591,(R (R Z7023 u46 46) u104 104),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3675,(R Z7108 u94 94),(R u1 Z15 1)⟩,⟨(R u90 (R u86 Z908 86) 90),(R Z4573 u106 106),(R u90 (R u86 Z908 86) 90),(R u90 (R u86 Z908 86) 90)⟩,⟨(R u68 Z1860 68),Z5456,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2740 117),Z6022,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z187 1),Z3839,Z7411,(R u1 Z187 1)⟩,⟨Z1132,Z4708,Z1132,Z1132⟩,⟨Z2055,(R Z5550 u106 106),Z2055,Z2055⟩,⟨(R Z2910 u104 104),Z6322,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4206 u87 87),Z7579,(R u65 Z427 65)⟩,⟨Z1388,(R Z5010 u15 15),Z1388,Z1388⟩,⟨(R (R Z2318 u46 46) u47 47),Z5696,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6578 u104 104),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z651,Z4413,(R Z7723 u46 46),Z651⟩,⟨(R u32 Z1623 32),(R Z5256 u87 87),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5791,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3412,(R Z6829 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R Z7201 u64 64),(R u65 Z32 65)⟩,⟨(R Z969 u87 87),Z4601,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u117 Z1914 117),Z5479,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2758 53),(R Z6130 u94 94),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u86 Z257 86),Z3883,(R Z7438 u104 104),(R u86 Z257 86)⟩,⟨(R Z1205 u22 22),(R (R Z4928 u15 15) u87 87),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2151,Z5568,Z2151,Z2151⟩,⟨(R u121 Z2938 121),(R Z6398 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z517,(R Z4234 u87 87),(R (R Z7619 u46 46) u104 104),Z517⟩,⟨(R u124 (R u90 Z1436 90) 124),(R Z5029 u15 15),(R u124 (R u90 Z1436 90) 124),(R u124 (R u90 Z1436 90) 124)⟩,⟨(R u78 Z2389 78),Z5718,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3211,(R Z6628 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4481,(R (R (R Z7758 u64 64) u94 94) u104 104),(R (R u78 Z704 78) u94 94)⟩,⟨Z1729,(R (R Z5275 u87 87) u106 106),Z1729,Z1729⟩,⟨Z2634,Z5817,Z2634,Z2634⟩,⟨Z3469,(R Z6900 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3756,(R Z7261 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1008 68),Z4646,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1973 u104 104),Z5498,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2809 53),Z6198,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z328 u87 87),(R Z4065 u15 15),(R Z7462 u104 104),(R Z328 u87 87)⟩,⟨(R u121 Z1280 121),(R Z4961 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2217,Z5656,Z2217,Z2217⟩,⟨(R u57 Z3014 57),Z6462,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4337,(R (R Z7648 u46 46) u94 94),(R u4 Z561 4)⟩,⟨Z1499,(R Z5052 u15 15),Z1499,Z1499⟩,⟨(R u111 Z2440 111),Z5743,(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨(R u124 Z3296 124),(R Z6674 u46 46),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z748,Z4510,(R Z7790 u64 64),Z748⟩,⟨Z1787,(R Z5297 u87 87),Z1787,Z1787⟩,⟨Z2678,Z5842,Z2678,Z2678⟩,⟨Z3538,Z6980,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3792,(R (R Z7356 u94 94) u104 104),(R u68 Z163 68)⟩,⟨(R u117 Z1067 117),Z4676,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2031,(R Z5532 u106 106),Z2031,Z2031⟩,⟨Z2878,Z6262,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z361 68),(R Z4095 u15 15),(R Z7502 u94 94),(R u68 Z361 68)⟩,⟨Z1363,(R (R Z4992 u15 15) u106 106),Z1363,Z1363⟩,⟨Z2243,Z5674,Z2243,Z2243⟩,⟨(R u124 Z3087 124),(R Z6530 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z619,Z4376,(R Z7681 u64 64),Z619⟩,⟨Z1598,(R (R Z5225 u87 87) u106 106),Z1598,Z1598⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z5768 u106 106),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3352,Z6770,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z814 1),Z4545,(R (R Z7833 u46 46) u104 104),(R u1 Z814 1)⟩,⟨Z1817,Z5426,Z1817,Z1817⟩,⟨(R u124 Z2710 124),Z5871,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3596,(R (R Z7033 u46 46) u64 64),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3683,(R (R Z7131 u94 94) u104 104),(R u65 Z20 65)⟩,⟨Z926,(R Z4581 u106 106),Z926,Z926⟩,⟨(R u53 Z1874 53),Z5462,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2744 117),Z6042,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3866,Z7418,(R u65 Z206 65)⟩,⟨Z1141,Z4716,Z1141,Z1141⟩,⟨(R u57 Z2089 57),Z5554,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2917 57),(R Z6334 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z436,(R Z4212 u87 87),(R Z7587 u64 64),Z436⟩,⟨Z1392,(R (R Z5014 u15 15) u106 106),Z1392,Z1392⟩,⟨(R u111 Z2323 111),Z5701,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3158,(R Z6586 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z683 78),Z4417,(R (R Z7735 u94 94) u104 104),(R u78 Z683 78)⟩,⟨Z1659,(R Z5260 u87 87),Z1659,Z1659⟩,⟨Z2576,Z5796,Z2576,Z2576⟩,⟨Z3418,(R (R Z6847 u64 64) u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3725,(R Z7221 u104 104),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z978 4),Z4613,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1937,Z5483,Z1937,Z1937⟩,⟨(R u117 Z2781 117),Z6142,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3914,(R Z7444 u94 94),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1235,(R (R Z4932 u15 15) u87 87),Z1235,Z1235⟩,⟨(R Z2159 u46 46),Z5573,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2942 121),Z6414,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z538,(R Z4246 u87 87),(R (R Z7629 u46 46) u64 64),Z538⟩,⟨Z1453,(R Z5034 u15 15),Z1453,Z1453⟩,⟨(R u111 Z2428 111),Z5724,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6646,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z736,Z4490,(R (R Z7768 u64 64) u94 94),Z736⟩,⟨Z1741,(R Z5281 u87 87),Z1741,Z1741⟩,⟨Z2648,Z5822,Z2648,Z2648⟩,⟨Z3475,(R Z6916 u64 64),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3762,(R (R Z7279 u46 46) u104 104),(R u4 Z145 4)⟩,⟨(R u68 Z1015 68),Z4652,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1977,Z5505,Z1977,Z1977⟩,⟨(R u53 Z2819 53),(R Z6210 u104 104),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z333 u87 87),(R Z4075 u15 15),Z7469,(R Z333 u87 87)⟩,⟨(R u90 Z1328 90),(R Z4967 u15 15),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u111 Z2222 111),Z5661,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6486,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u68 Z574 68),Z4346,Z7655,(R u68 Z574 68)⟩,⟨(R u32 Z1555 32),(R Z5210 u87 87),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u111 Z2444 111),Z5752,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨(R u124 Z3307 124),(R Z6694 u46 46),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z752,Z4520,(R Z7797 u104 104),Z752⟩,⟨Z1793,(R Z5303 u87 87),Z1793,Z1793⟩,⟨Z2693,Z5848,Z2693,Z2693⟩,⟨Z3550,(R (R Z6995 u94 94) u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3806,(R Z7364 u104 104),(R u68 Z167 68)⟩,⟨(R u86 Z1108 86),Z4686,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2036,Z5536,Z2036,Z2036⟩,⟨(R Z2884 u64 64),(R Z6278 u46 46),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4108 u15 15),(R (R Z7525 u94 94) u104 104),(R u68 Z372 68)⟩,⟨Z1370,(R Z4996 u15 15),Z1370,Z1370⟩,⟨Z2255,Z5679,Z2255,Z2255⟩,⟨(R u124 Z3097 124),(R Z6538 u94 94),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4384 u106 106),(R (R Z7691 u94 94) u104 104),(R u78 Z626 78)⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z5229 u87 87),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨(R u111 Z2481 111),(R Z5773 u106 106),(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3359,(R Z6787 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z849 65),(R Z4556 u106 106),(R (R Z7845 u46 46) u64 64),(R u65 Z849 65)⟩,⟨(R u4 Z1827 4),Z5443,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2724 53),Z5970,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3617,(R Z7052 u64 64),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3641,(R Z7076 u104 104),(R u1 Z8 1)⟩,⟨(R Z888 u26 26),(R Z4562 u106 106),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u4 Z1836 4),Z5448,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2731 53),(R Z5990 u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3828,(R Z7388 u46 46),(R u68 Z172 68)⟩,⟨(R (R u86 Z1123 86) u94 94),Z4695,(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨Z2044,(R Z5542 u106 106),Z2044,Z2044⟩,⟨Z2898,Z6302,Z2898,Z2898⟩⟩,⟨⟨(R u1 Z392 1),(R Z4118 u15 15),(R Z7538 u64 64),(R u1 Z392 1)⟩,⟨Z1376,(R (R Z5002 u15 15) u106 106),Z1376,Z1376⟩,⟨(R u124 Z2276 124),Z5685,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 (R Z3102 u122 122) 124),(R (R Z6554 u46 46) u94 94),(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨(R u78 Z632 78),Z4392,Z7700,(R u78 Z632 78)⟩,⟨(R u32 Z1609 32),(R Z5247 u87 87),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u111 Z2490 111),(R Z5781 u106 106),(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3378,(R Z6808 u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3691,Z7165,(R u65 Z25 65)⟩,⟨Z941,(R Z4587 u106 106),Z941,Z941⟩,⟨(R u117 Z1900 117),(R Z5467 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2750 117),(R Z6086 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3876,(R Z7428 u104 104),(R u65 Z219 65)⟩,⟨Z1154,Z4731,Z1154,Z1154⟩,⟨(R u121 Z2123 121),Z5560,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2926 57),Z6358,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4220 u87 87),Z7598,(R u78 Z467 78)⟩,⟨(R (R Z1418 u26 26) u60 60),(R (R Z5020 u15 15) u106 106),(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨(R u111 Z2334 111),(R Z5709 u106 106),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R Z3183 u46 46),(R Z6600 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u78 Z693 78),Z4472,(R (R Z7742 u94 94) u104 104),(R u78 Z693 78)⟩,⟨(R u65 Z1698 65),(R Z5266 u87 87),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2602,Z5805,Z2602,Z2602⟩,⟨Z3427,(R Z6855 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3732,(R Z7242 u104 104),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z987 4),Z4626,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1949 u46 46),Z5489,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z6166 u64 64),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3958,(R Z7451 u94 94),(R Z303 u15 15)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z4954 u15 15),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2198,Z5580,Z2198,Z2198⟩,⟨(R u57 Z2952 57),Z6430,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z545,Z4313,Z7638,Z545⟩,⟨Z1471,(R Z5041 u15 15),Z1471,Z1471⟩,⟨(R u111 Z2433 111),Z5733,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨(R u111 Z3247 111),(R Z6655 u104 104),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R u111 Z741 111),Z4497,(R Z7778 u46 46),(R u111 Z741 111)⟩,⟨(R Z1762 u106 106),(R Z5288 u87 87),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2661,Z5828,Z2661,Z2661⟩,⟨Z3495,(R Z6942 u46 46),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3780,(R Z7303 u46 46),(R u4 Z156 4)⟩,⟨(R u53 Z1039 53),Z4667,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z2001 u47 47),Z5524,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2834 117),(R Z6232 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4081 u15 15) u106 106),(R (R Z7478 u64 64) u104 104),(R u4 Z341 4)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z4972 u15 15),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2230,(R Z5666 u106 106),Z2230,Z2230⟩,⟨(R u121 Z3039 121),(R Z6494 u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4361,(R Z7663 u46 46),(R u68 Z586 68)⟩,⟨Z1564,(R Z5215 u87 87),Z1564,Z1564⟩,⟨(R u111 Z2449 111),(R Z5759 u106 106),(R u111 Z2449 111),(R u111 Z2449 111)⟩,⟨Z3323,(R Z6721 u94 94),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z785 78),Z4528,(R Z7817 u64 64),(R u78 Z785 78)⟩,⟨Z1803,Z5419,Z1803,Z1803⟩,⟨(R u124 Z2701 124),Z5856,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3585,(R Z7015 u64 64),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,(R Z7091 u46 46),(R u1 Z12 1)⟩,⟨(R u90 Z899 90),(R Z4568 u106 106),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u68 Z1853 68),Z5453,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2737 117),(R Z6006 u104 104),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3833,Z7402,(R u1 Z176 1)⟩,⟨(R (R u86 Z1127 86) u94 94),Z4703,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2050,(R Z5546 u106 106),Z2050,Z2050⟩,⟨Z2907,Z6314,Z2907,Z2907⟩⟩,⟨⟨(R u65 Z421 65),(R Z4198 u87 87),(R Z7574 u46 46),(R u65 Z421 65)⟩,⟨Z1384,(R Z5006 u15 15),Z1384,Z1384⟩,⟨(R Z2290 u106 106),Z5691,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6570,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z637,Z4400,(R (R Z7719 u46 46) u104 104),Z637⟩,⟨(R u32 Z1617 32),(R Z5251 u87 87),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5788 u106 106),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3385,(R Z6823 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3710,Z7193,(R u65 Z29 65)⟩,⟨(R Z966 u87 87),Z4592,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u117 Z1909 117),Z5473,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2754 53),Z6110,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3880,(R Z7433 u64 64),(R Z250 u14 14)⟩,⟨(R u32 Z1191 32),(R (R Z4925 u15 15) u87 87),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2131 u106 106),Z5565,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2935 121),Z6382,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z503,(R Z4228 u87 87),(R Z7604 u64 64),Z503⟩,⟨(R u124 Z1429 124),(R Z5025 u15 15),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u78 Z2383 78),(R Z5715 u106 106),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R (R Z3206 u94 94) u122 122),(R Z6614 u46 46),(R (R Z3206 u94 94) u122 122),(R (R Z3206 u94 94) u122 122)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4477,(R (R Z7753 u64 64) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1712,(R (R Z5270 u87 87) u106 106),Z1712,Z1712⟩,⟨(R Z2611 u122 122),Z5812,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3443,(R Z6877 u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3738,(R (R Z7253 u46 46) u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1002 68),Z4636,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1968,Z5494,Z1968,Z1968⟩,⟨Z2806,Z6182,Z2806,Z2806⟩⟩,⟨⟨Z309,(R Z4061 u15 15),(R Z7457 u46 46),Z309⟩,⟨(R u121 Z1276 121),(R Z4958 u15 15),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2212 u47 47),(R Z5653 u106 106),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3011 57),Z6450,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4324,(R Z7643 u94 94),(R u4 Z555 4)⟩,⟨(R Z1496 u94 94),(R Z5047 u15 15),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u111 Z2437 111),Z5739,(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨(R u124 Z3291 124),(R (R Z6670 u64 64) u104 104),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z745,Z4506,(R Z7785 u104 104),Z745⟩,⟨Z1770,(R Z5293 u87 87),Z1770,Z1770⟩,⟨Z2666,Z5837,Z2666,Z2666⟩,⟨Z3505,(R Z6967 u46 46),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3787,(R Z7333 u94 94),(R u68 Z160 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4672,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u111 Z2021 111),Z5528,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u117 Z2846 117),Z6246,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4089 u15 15),(R (R Z7485 u46 46) u64 64),(R u4 Z351 4)⟩,⟨Z1347,(R Z4977 u15 15),Z1347,Z1347⟩,⟨Z2235,(R Z5671 u106 106),Z2235,Z2235⟩,⟨(R u124 Z3084 124),(R Z6510 u104 104),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u68 Z592 68),Z4368,(R Z7673 u104 104),(R u68 Z592 68)⟩,⟨Z1591,(R Z5221 u87 87),Z1591,Z1591⟩,⟨(R u111 Z2453 111),(R Z5764 u106 106),(R u111 Z2453 111),(R u111 Z2453 111)⟩,⟨Z3339,(R Z6738 u94 94),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z799 78),Z4536,(R Z7826 u64 64),(R u78 Z799 78)⟩,⟨Z1814,Z5423,Z1814,Z1814⟩,⟨(R u124 Z2706 124),Z5864,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3593,(R (R Z7026 u64 64) u104 104),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3677,(R Z7112 u104 104),(R u1 Z16 1)⟩,⟨Z917,(R Z4574 u106 106),Z917,Z917⟩,⟨(R u68 Z1864 68),Z5457,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2741 117),(R Z6026 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z192 1),Z3840,(R Z7413 u94 94),(R u1 Z192 1)⟩,⟨Z1134,Z4713,Z1134,Z1134⟩,⟨Z2056,Z5551,Z2056,Z2056⟩,⟨(R Z2911 u104 104),(R Z6325 u104 104),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4208 u87 87),(R Z7582 u104 104),(R u65 Z428 65)⟩,⟨Z1389,(R Z5011 u15 15),Z1389,Z1389⟩,⟨(R (R Z2319 u46 46) u47 47),Z5697,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6580 u104 104),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4414,(R (R Z7729 u46 46) u64 64),(R u78 Z679 78)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5257 u87 87),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5792,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3413,Z6830,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3718,Z7206,(R u65 Z33 65)⟩,⟨Z970,Z4604,Z970,Z970⟩,⟨(R u117 Z1917 117),Z5480,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2759 53),Z6134,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3884,Z7439,(R u86 (R u78 Z262 78) 86)⟩,⟨(R u86 Z1221 86),(R (R Z4929 u15 15) u87 87),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2156,Z5570,Z2156,Z2156⟩,⟨(R u121 Z2939 121),Z6402,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4236 u87 87),(R (R Z7622 u64 64) u104 104),(R Z518 u15 15)⟩,⟨Z1447,(R Z5030 u15 15),Z1447,Z1447⟩,⟨(R u78 Z2390 78),Z5719,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6630 u104 104),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z733,Z4484,(R (R Z7759 u46 46) u94 94),Z733⟩,⟨Z1734,(R (R Z5276 u87 87) u106 106),Z1734,Z1734⟩,⟨Z2635,Z5818,Z2635,Z2635⟩,⟨Z3470,Z6904,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3758,(R Z7264 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1010 68),Z4647,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1974 u104 104),Z5501,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u53 Z2810 53),Z6200,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z329,(R Z4067 u15 15),Z7466,Z329⟩,⟨(R u90 Z1316 90),(R Z4962 u15 15),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2219,Z5657,Z2219,Z2219⟩,⟨(R u57 Z3015 57),(R Z6470 u104 104),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4339,(R Z7650 u94 94),(R u4 Z563 4)⟩,⟨(R u32 Z1504 32),(R Z5053 u15 15),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u111 Z2441 111),Z5745,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3298,Z6682,Z3298,Z3298⟩⟩,⟨⟨(R u111 Z749 111),Z4511,(R Z7792 u46 46),(R u111 Z749 111)⟩,⟨Z1788,(R Z5299 u87 87),Z1788,Z1788⟩,⟨Z2679,Z5843,Z2679,Z2679⟩,⟨Z3539,(R Z6981 u64 64),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3799,(R (R Z7358 u46 46) u94 94),(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),Z4677,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2032,Z5533,Z2032,Z2032⟩,⟨(R Z2880 u64 64),Z6266,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4096 u15 15),(R Z7511 u64 64),(R u68 Z365 68)⟩,⟨Z1364,(R Z4993 u15 15),Z1364,Z1364⟩,⟨Z2247,Z5675,Z2247,Z2247⟩,⟨(R u124 Z3088 124),(R Z6532 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4380,(R (R Z7684 u46 46) u64 64),(R (R Z620 u14 14) u15 15)⟩,⟨(R (R Z1600 u87 87) u96 96),(R Z5226 u87 87),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z5769 u106 106),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3353,Z6781,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z823 1),Z4546,(R (R Z7836 u64 64) u104 104),(R u1 Z823 1)⟩,⟨Z1818,Z5427,Z1818,Z1818⟩,⟨Z2715,(R Z5950 u64 64),Z2715,Z2715⟩,⟨Z3613,(R Z7036 u64 64),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R (R Z7136 u64 64) u94 94),(R u65 Z21 65)⟩,⟨Z928,(R Z4582 u106 106),Z928,Z928⟩,⟨(R u53 Z1879 53),Z5463,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2745 117),Z6044,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3868,(R Z7422 u64 64),(R u65 Z212 65)⟩,⟨Z1143,Z4718,Z1143,Z1143⟩,⟨(R u57 Z2095 57),Z5555,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2918 57),Z6342,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z440,(R (R Z4214 u87 87) u106 106),(R Z7588 u94 94),Z440⟩,⟨Z1393,(R (R Z5015 u15 15) u106 106),Z1393,Z1393⟩,⟨(R u111 Z2325 111),Z5703,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6588 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z685 78),Z4418,(R Z7736 u94 94),(R u78 Z685 78)⟩,⟨(R u1 Z1663 1),(R Z5261 u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2581,Z5798,Z2581,Z2581⟩,⟨Z3420,Z6848,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3726,(R Z7223 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z980 4),Z4616,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1945 u46 46),Z5484,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2782 117),(R Z6146 u104 104),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3926,(R Z7446 u94 94),(R u78 Z269 78)⟩,⟨(R u57 Z1248 57),(R (R Z4933 u15 15) u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2160,Z5575,Z2160,Z2160⟩,⟨(R u121 Z2943 121),Z6416,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z540,(R Z4247 u87 87),(R Z7632 u64 64),Z540⟩,⟨Z1455,(R Z5035 u15 15),Z1455,Z1455⟩,⟨(R u111 Z2429 111),Z5725,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨(R Z3237 u47 47),(R Z6650 u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z737,Z4492,(R Z7770 u104 104),Z737⟩,⟨Z1744,(R Z5283 u87 87),Z1744,Z1744⟩,⟨Z2649,Z5823,Z2649,Z2649⟩,⟨Z3488,(R Z6922 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3763,(R (R Z7282 u64 64) u104 104),(R u4 Z146 4)⟩,⟨(R u68 Z1016 68),Z4653,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1981,Z5508,Z1981,Z1981⟩,⟨(R u53 Z2820 53),Z6214,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z334,(R Z4076 u15 15),Z7472,Z334⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z4968 u15 15),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2223,Z5662,Z2223,Z2223⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z6489 u64 64),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u68 Z577 68),Z4350,(R Z7656 u46 46),(R u68 Z577 68)⟩,⟨(R u32 Z1557 32),(R Z5211 u87 87),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u111 Z2445 111),(R Z5754 u106 106),(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨(R Z3314 u96 96),(R (R Z6697 u46 46) u64 64),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨Z758,Z4521,Z7801,Z758⟩,⟨Z1796,(R Z5305 u87 87),Z1796,Z1796⟩,⟨(R u124 Z2694 124),Z5849,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3574,(R (R Z6997 u46 46) u94 94),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3808,(R Z7369 u64 64),(R u68 Z168 68)⟩,⟨(R u86 Z1114 86),Z4688,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2038,Z5537,Z2038,Z2038⟩,⟨(R Z2885 u64 64),Z6286,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4113 u15 15),(R (R Z7530 u64 64) u94 94),(R u68 Z377 68)⟩,⟨Z1372,(R Z4997 u15 15),Z1372,Z1372⟩,⟨(R Z2266 u60 60),Z5680,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3098 124),(R Z6542 u94 94),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z627 78),Z4385,(R Z7692 u94 94),(R u78 Z627 78)⟩,⟨(R (R Z1604 u87 87) u96 96),(R Z5230 u87 87),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u111 Z2483 111),(R Z5775 u106 106),(R u111 Z2483 111),(R u111 Z2483 111)⟩,⟨Z3372,(R Z6792 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z851 65),(R Z4557 u106 106),(R (R Z7851 u46 46) u64 64),(R u65 Z851 65)⟩,⟨(R u4 Z1828 4),(R Z5444 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2725 53),Z5974,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3619,Z7070,Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40319 ok40319)
