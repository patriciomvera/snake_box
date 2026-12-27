import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s35420 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375437) (lf 140752387686414) (lf 90117)) (node (lf 8191210140077751713934) (lf 1144016568994218042) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 55530505150531) (lf 810743596478529582) (lf 55530505150531) (lf 55530505150531)) (node (lf 1958091) (lf 131949449314394) (lf 1958091) (lf 1958091))) (node (node (lf 1138699) (lf 3408249) (lf 1153025968278323222) (lf 1138699)) (node (lf 12416589993) (lf 126452897874022) (lf 12416589993) (lf 12416589993)) (node (lf 43435743043599) (lf 1144013269854765108) (lf 43435743043599) (lf 43435743043599)) (node (lf 9445818464106941382832) (lf 1022401787874983958) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14027202705) (lf 1144001175831429150) (lf 1153030366995988512) (lf 14027202705)) (node (lf 3288719377) (lf 837756398149779486) (lf 3288719377) (lf 3288719377)) (node (lf 47834326425623) (lf 1026938369496236086) (lf 47834326425623) (lf 47834326425623)) (node (lf 1711436586065756268) (lf 124808529903696) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12550660251) (lf 1026919680013271092) (lf 127555966795880) (lf 12550660251)) (node (lf 94905178124557991190806554) (lf 98964368425004) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 128108474179749) (lf 1144016568390221882) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326231) (lf 7674566187574735667212) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204359) (lf 3490135) (lf 828759098391920660) (lf 1204359)) (node (lf 8338730055520019054755) (lf 963883579015348302) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821732469624815622) (lf 837765194242801710) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389501005) (lf 1144046255204139120) (lf 8389501005) (lf 8389501005))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 1153009475872096282) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 810734797835304990) (lf 11745452171) (lf 11745452171)) (node (lf 8191291231262545068174) (lf 8855364995867386429492) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007251) (lf 124809469181978) (lf 2007251) (lf 2007251))) (node (node (lf 12013756563) (lf 126452763508780) (lf 7674701308757696561188) (lf 12013756563)) (node (lf 1466419) (lf 927828390697353246) (lf 1466419) (lf 1466419)) (node (lf 135804653068439) (lf 1144039658134208566) (lf 135804653068439) (lf 135804653068439)) (node (lf 141304358756543) (lf 1022431477373730878) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10805747853) (lf 8926101558) (lf 127558248497256) (lf 10805747853)) (node (lf 1564735) (lf 1026922976333217836) (lf 1564735) (lf 1564735)) (node (lf 135805189808295) (lf 139646433181772) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375405) (lf 1153029266142167052) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1220741) (lf 3490145) (lf 999913476418306068) (lf 1220741)) (node (lf 1026919682362613892) (lf 1035945571099918422) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 7047028807) (lf 8855364992568851546158) (lf 7047028807) (lf 7047028807)) (node (lf 16175194343) (lf 1022425976460066828) (lf 16175194343) (lf 16175194343))) (node (node (lf 96217938927759) (lf 810734803271188510) (lf 140752387784730) (lf 96217938927759)) (node (lf 61026184060967) (lf 783713201681711134) (lf 61026184060967) (lf 61026184060967)) (node (lf 7583965201) (lf 1080962874937835572) (lf 7583965201) (lf 7583965201)) (node (lf 8389566565) (lf 1022408385884373028) (lf 8389566565) (lf 8389566565))) (node (node (lf 84023517546404981246148614) (lf 95666571755566) (lf 999903582021468198) (lf 84023517546404981246148614)) (node (lf 1387172460461703188) (lf 1144001175227154462) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 119311374549144) (lf 1080966172667117626) (lf 119311374549144) (lf 119311374549144)) (node (lf 3293443) (lf 1022435876628267088) (lf 3293443) (lf 3293443))) (node (node (lf 34636831121431) (lf 9060712502) (lf 999907981678657598) (lf 34636831121431)) (node (lf 69823216705567) (lf 113257751363628) (lf 69823216705567) (lf 69823216705567)) (node (lf 66527500738601) (lf 113258019897422) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522869) (lf 828747003361181710) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1106053) (lf 3506539) (lf 8560009908611962896406) (lf 1106053)) (node (lf 1035923583082487942) (lf 8926494810) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638143177) (lf 1080959576134516782) (lf 15638143177) (lf 15638143177)) (node (lf 132507192074417) (lf 140752723230734) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5435957263) (lf 1026907583170199557) (lf 1044936279357980704) (lf 5435957263)) (node (lf 105015240155279) (lf 810734802667208734) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728659) (lf 117653516156982) (lf 1728659) (lf 1728659)) (node (lf 7986667575) (lf 124809469280294) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416393367) (lf 1035923580867362862) (lf 999903582692556848) (lf 12416393367)) (node (lf 11437512784544503578662) (lf 95662612267052) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 23622975520) (lf 1035930175722438714) (lf 23622975520) (lf 23622975520)) (node (lf 3260685) (lf 6493893502061884063756) (lf 3260685) (lf 3260685))) (node (node (lf 122606352326799) (lf 1035930177802911802) (lf 1153040265150922822) (lf 122606352326799)) (node (lf 175926021586976) (lf 1080989262411497516) (lf 175926021586976) (lf 175926021586976)) (node (lf 893003) (lf 1026938371106963542) (lf 893003) (lf 893003)) (node (lf 3375425) (lf 7674638246268285353998) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155655) (lf 3359055) (lf 7969669061156398088212) (lf 155655)) (node (lf 270353) (lf 125353251864652) (lf 270353) (lf 270353)) (node (lf 11953940559313576148996) (lf 927837185984872494) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2056395) (lf 139646433427546) (lf 2056395) (lf 2056395))) (node (node (lf 5033271307) (lf 3506553) (lf 999913476552523798) (lf 5033271307)) (node (lf 1400875) (lf 131950321827952) (lf 1400875) (lf 1400875)) (node (lf 12322920481182758551566) (lf 8486340042399976734772) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 958547) (lf 1022425977131155478) (lf 958547) (lf 958547))) (node (node (lf 1812111379) (lf 8925921324) (lf 1153035864554209312) (lf 1812111379)) (node (lf 7583703085) (lf 837756400163045406) (lf 7583703085) (lf 7583703085)) (node (lf 12618104419007622332438) (lf 117656066375734) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1711436586065756268) (lf 17181728952) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 102815008776331) (lf 1080962875676033076) (lf 972881985465417790) (lf 102815008776331)) (node (lf 103916399648939) (lf 117653515976748) (lf 103916399648939) (lf 103916399648939)) (node (lf 8707908163813707907236) (lf 113258019799116) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3277083) (lf 828753600296828940) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335435) (lf 3277145) (lf 855785094202769428) (lf 1335435)) (node (lf 29140078370853) (lf 1035941173053407310) (lf 29140078370853) (lf 29140078370853)) (node (lf 127007486173379) (lf 837765196256067630) (lf 127007486173379) (lf 127007486173379)) (node (lf 16108069092) (lf 1022395190134030348) (lf 16108069092) (lf 16108069092))) (node (node (lf 9887797105876965343236) (lf 3506559) (lf 103366442303514) (lf 9887797105876965343236)) (node (lf 26941055131661) (lf 927828389891768350) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092016033906830) (lf 963869284357554228) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023603) (lf 1022408385615937568) (lf 2023603) (lf 2023603))) (node (node (lf 1243006692703223812) (lf 8926461996) (lf 1153049058962374692) (lf 1243006692703223812)) (node (lf 3959873587) (lf 927828392979054622) (lf 3959873587) (lf 3959873587)) (node (lf 9076770979996205891734) (lf 1144040757645852726) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445881521099734106302) (lf 1022425980218163268) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1319053) (lf 117656670355510) (lf 140750240579646) (lf 1319053)) (node (lf 8523341883) (lf 1144016568389681196) (lf 8523341883) (lf 8523341883)) (node (lf 9076843046387410583718) (lf 131949717749836) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359023) (lf 140752387670028) (lf 3359023) (lf 3359023)))) (node (node (node (lf 122887) (lf 3424613) (lf 1153049057888632852) (lf 122887)) (node (lf 56628540153895) (lf 117656670634070) (lf 56628540153895) (lf 56628540153895)) (node (lf 5973352521) (lf 8412679163596036030510) (lf 5973352521) (lf 5973352521)) (node (lf 17114718439) (lf 1044959917515800588) (lf 17114718439) (lf 17114718439))) (node (node (lf 113810124955787) (lf 86865042718727) (lf 999890387479085088) (lf 113810124955787)) (node (lf 34637770711055) (lf 8855220868584682405918) (lf 34637770711055) (lf 34637770711055)) (node (lf 131955422773448) (lf 1144013269855338548) (lf 131955422773448) (lf 131955422773448)) (node (lf 16443547829) (lf 936838889090973732) (lf 16443547829) (lf 16443547829))) (node (node (lf 7895918115861830975622) (lf 837765197262700590) (lf 1153035864956862502) (lf 7895918115861830975622)) (node (lf 103915996995749) (lf 9371972897029367824414) (lf 103915996995749) (lf 103915996995749)) (node (lf 12765696388194831515674) (lf 7896134307331279798330) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3514795) (lf 140751447810128) (lf 3514795) (lf 3514795))) (node (node (lf 34636696870927) (lf 102263507484730) (lf 1153035866567475262) (lf 34636696870927)) (node (lf 69823216607263) (lf 1026938369496236076) (lf 69823216607263) (lf 69823216607263)) (node (lf 132506789404901) (lf 8855473096552094679118) (lf 132506789404901) (lf 132506789404901)) (node (lf 3473719) (lf 828750301896114190) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1646727) (lf 3408241) (lf 999890386807996438) (lf 1646727)) (node (lf 3288670247) (lf 1035953267547095140) (lf 3288670247) (lf 3288670247)) (node (lf 6107553867) (lf 1144009971320422446) (lf 6107553867) (lf 6107553867)) (node (lf 132507057856689) (lf 1022407285298987028) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3288604689) (lf 1035914784774340638) (lf 7305766425083811184672) (lf 3288604689)) (node (lf 131403384938639) (lf 927828389891850270) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728709) (lf 8053686326) (lf 1728709) (lf 1728709)) (node (lf 139654554501334) (lf 124807187660848) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 12416458905) (lf 95666572296238) (lf 1153029268558086192) (lf 12416458905)) (node (lf 93696104730988573316399126) (lf 1026916379263352876) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 843875) (lf 1144016568389943354) (lf 843875) (lf 843875)) (node (lf 3260687) (lf 6051198665889813790732) (lf 3260687) (lf 3260687))) (node (node (lf 105014032031887) (lf 1080966174076698682) (lf 1153040265822011472) (lf 105014032031887)) (node (lf 175926021586976) (lf 1080990361923141676) (lf 175926021586976) (lf 175926021586976)) (node (lf 909355) (lf 1080981566367072342) (lf 909355) (lf 909355)) (node (lf 3522881) (lf 882806691564388366) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548883) (lf 3490127) (lf 828750302298767380) (lf 548883)) (node (lf 1335331) (lf 8926462028) (lf 1335331) (lf 1335331)) (node (lf 1026930679425286276) (lf 1035923578652377134) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941613) (lf 125352648048740) (lf 1941613) (lf 1941613))) (node (node (lf 10403029131) (lf 3375485) (lf 140752387751958) (lf 10403029131)) (node (lf 3020251147) (lf 8926494840) (lf 3020251147) (lf 3020251147)) (node (lf 114912858300559) (lf 98962086920244) (lf 114912858300559) (lf 114912858300559)) (node (lf 974899) (lf 140752723296278) (lf 974899) (lf 974899))) (node (node (lf 3422740499) (lf 8926101548) (lf 828759099465662500) (lf 3422740499)) (node (lf 132503030849705) (lf 963857187447865374) (lf 132503030849705) (lf 132503030849705)) (node (lf 135804653084887) (lf 131948912263222) (lf 135804653084887) (lf 135804653084887)) (node (lf 1720444884832141374) (lf 124807724630084) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 12684894363) (lf 98965107212340) (lf 972886383511928902) (lf 12684894363)) (node (lf 105015911211163) (lf 131948911968300) (lf 105015911211163) (lf 105015911211163)) (node (lf 61029942616103) (lf 1080981565829988428) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178789) (lf 1153018271025725452) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597603) (lf 3473755) (lf 140749837598740) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 113258758340686) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486430125394151096454) (lf 963865983540887598) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584211023) (lf 1022405085738827788) (lf 7584211023) (lf 7584211023))) (node (node (lf 79174300680324) (lf 117656670355463) (lf 1044936278955327514) (lf 79174300680324)) (node (lf 11068532859376786292772) (lf 1035914782559272990) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5436465225) (lf 98964100300852) (lf 5436465225) (lf 5436465225)) (node (lf 1859795) (lf 1022421579755667488) (lf 1859795) (lf 1859795))) (node (node (lf 12147957909) (lf 139646432804869) (lf 855785095410728998) (lf 12147957909)) (node (lf 12148170915) (lf 8855401012569777553438) (lf 12148170915) (lf 12148170915)) (node (lf 5973401673) (lf 8322482230) (lf 5973401673) (lf 5973401673)) (node (lf 17249059056) (lf 1044959921273897028) (lf 17249059056) (lf 17249059056))) (node (node (lf 1548437) (lf 125353251864630) (lf 140750777450566) (lf 1548437)) (node (lf 4228243487) (lf 125351037075500) (lf 4228243487) (lf 4228243487)) (node (lf 66527500755045) (lf 139646433460300) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522863) (lf 5682272792713718054926) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1171591) (lf 3424615) (lf 1153006177068728342) (lf 1171591)) (node (lf 88858040197222780681601030) (lf 117656066375687) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399367) (lf 963865986091106350) (lf 14027399367) (lf 14027399367)) (node (lf 17114718383) (lf 1022401787338113038) (lf 17114718383) (lf 17114718383))) (node (node (lf 7600770206283894702214) (lf 86870344695838) (lf 999895885037305888) (lf 7600770206283894702214)) (node (lf 91277957943850287122169870) (lf 6862999530218191224862) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1080978823360086160) (lf 102260621656118) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8121147495) (lf 1022413883576811558) (lf 8121147495) (lf 8121147495))) (node (node (lf 1253401) (lf 927837185984806919) (lf 103366442483760) (lf 1253401)) (node (lf 103915996881045) (lf 1080950780041494558) (lf 103915996881045) (lf 103915996881045)) (node (lf 140202699514015) (lf 927843786141843514) (lf 140202699514015) (lf 140202699514015)) (node (lf 3211529) (lf 1044959922616074328) (lf 3211529) (lf 3211529))) (node (node (lf 10551816850933027094542) (lf 963872580610506757) (lf 1153049060707205182) (lf 10551816850933027094542)) (node (lf 140200551866527) (lf 117656066375724) (lf 140200551866527) (lf 140200551866527)) (node (lf 1080992019110461608) (lf 9372026966613175435342) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3391803) (lf 7969714093854136991758) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646725) (lf 3359091) (lf 103366442270742) (lf 1646725)) (node (lf 7046832169) (lf 125353386246244) (lf 7046832169) (lf 7046832169)) (node (lf 113263322349706) (lf 927840484519755828) (lf 113263322349706) (lf 113263322349706)) (node (lf 141303419314385) (lf 1022424877485293588) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10805715087) (lf 86870345056286) (lf 1153025968949411872) (lf 10805715087)) (node (lf 8781442908838841073806) (lf 1035914782559354910) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1777813) (lf 113255738097718) (lf 1777813) (lf 1777813)) (node (lf 1693419988264484952) (lf 936845487771353136) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1269787) (lf 1144009971924451374) (lf 1153040263674527792) (lf 1269787)) (node (lf 101716906541208) (lf 1144009971319816236) (lf 101716906541208) (lf 101716906541208)) (node (lf 1859747) (lf 1035930176930496570) (lf 1859747) (lf 1859747)) (node (lf 3227925) (lf 828744804203675660) (lf 3227925) (lf 3227925))) (node (node (lf 122606218043535) (lf 102263507845178) (lf 1153049062452035672) (lf 122606218043535)) (node (lf 5570601027) (lf 1144046255204073516) (lf 5570601027) (lf 5570601027)) (node (lf 109412288176133264657432618) (lf 1144031961552978006) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3227973) (lf 7674701296663068655630) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3260753) (lf 1153009475469443092) (lf 1204357)) (node (lf 11476967587) (lf 9060712524) (lf 11476967587) (lf 11476967587)) (node (lf 56630151012419) (lf 1144009971319881774) (lf 56630151012419) (lf 56630151012419)) (node (lf 7584194605) (lf 9372026979807314968678) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476787339) (lf 3473789) (lf 7231844337501482516506) (lf 11476787339)) (node (lf 3959775267) (lf 139646903238780) (lf 3959775267) (lf 3959775267)) (node (lf 122609573945487) (lf 98964368621620) (lf 122609573945487) (lf 122609573945487)) (node (lf 679987) (lf 124807187480602) (lf 679987) (lf 679987))) (node (node (lf 10403094675) (lf 8926216236) (lf 936849888569327652) (lf 10403094675)) (node (lf 1080961229026295952) (lf 86869472280606) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 122609976631495) (lf 1035953265466703926) (lf 122609976631495) (lf 122609976631495)) (node (lf 141304358953183) (lf 17181409403) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1269909) (lf 102258474139653) (lf 140751448506448) (lf 1269909)) (node (lf 9224218816401005428890) (lf 102259682132012) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 108203214782563297027211302) (lf 125351037190220) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162407) (lf 1044936278015803404) (lf 3162407) (lf 3162407)))) (node (node (node (lf 172037) (lf 3375457) (lf 999903580813508628) (lf 172037)) (node (lf 810740302977712260) (lf 117656670388310) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1646665) (lf 95665833738286) (lf 1646665) (lf 1646665)) (node (lf 7449927727) (lf 124806918930444) (lf 7449927727) (lf 7449927727))) (node (node (lf 81604190059559036492267526) (lf 86864371630087) (lf 1153029267081691162) (lf 81604190059559036492267526)) (node (lf 34637904994347) (lf 1144001175226777630) (lf 34637904994347) (lf 34637904994347)) (node (lf 7583965261) (lf 9371972909123995729972) (lf 7583965261) (lf 7583965261)) (node (lf 2007157) (lf 1022435873407041568) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 810743599364210734) (lf 122058140074022) (lf 1237015)) (node (lf 837768498751226002) (lf 1026907583170691102) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8120901657) (lf 963872580610654266) (lf 8120901657) (lf 8120901657)) (node (lf 2105584) (lf 124809469542470) (lf 2105584) (lf 2105584))) (node (node (lf 18144022454295) (lf 131950455947318) (lf 140751985410136) (lf 18144022454295)) (node (lf 34638576148511) (lf 139646433067052) (lf 34638576148511) (lf 34638576148511)) (node (lf 66527500755017) (lf 963883578277150798) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375413) (lf 7674521152677973508110) (lf 3375413) (lf 3375413)))) (node (node (node (lf 335877) (lf 3359083) (lf 7305631311597431685142) (lf 335877)) (node (lf 127005338427555) (lf 126452897726554) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270277) (lf 1144009971320176686) (lf 14564270277) (lf 14564270277)) (node (lf 13577312605488510992464) (lf 1022424877082640398) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1187857) (lf 963857190602063902) (lf 882806692772347936) (lf 1187857)) (node (lf 105015240155307) (lf 8412526032412612132894) (lf 105015240155307) (lf 105015240155307)) (node (lf 6107586627) (lf 102262634922038) (lf 6107586627) (lf 6107586627)) (node (lf 8523800663) (lf 1022425978204897318) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214797333) (lf 95666437832750) (lf 140749837828144) (lf 2214797333)) (node (lf 9002839869819446395028) (lf 1144001175227400222) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 139652943691934) (lf 8855401027962940342330) (lf 139652943691934) (lf 139652943691934)) (node (lf 3326217) (lf 17181925598) (lf 3326217) (lf 3326217))) (node (node (lf 88521357582479) (lf 102263507599418) (lf 999913479773749318) (lf 88521357582479)) (node (lf 139650796044446) (lf 8053801004) (lf 139650796044446) (lf 139650796044446)) (node (lf 1080992018976014504) (lf 117655797973078) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3522875) (lf 7674593210272011567118) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1384601) (lf 3506547) (lf 140749837615126) (lf 1384601)) (node (lf 15637749927) (lf 1144039658134208519) (lf 15637749927) (lf 15637749927)) (node (lf 12249124497688531386380) (lf 1035926877187260468) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9445818464107210014928) (lf 124809469132820) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 11879456909) (lf 86870345089054) (lf 1153029267484344352) (lf 11879456909)) (node (lf 1450033) (lf 1144001175226859550) (lf 1450033) (lf 1450033)) (node (lf 1098997070428668052) (lf 113257751363638) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1007707) (lf 140754334122032) (lf 1007707) (lf 1007707))) (node (node (lf 10404224882845061103626) (lf 927840488210939956) (lf 104466222612542) (lf 10404224882845061103626)) (node (lf 11585104751532957909034) (lf 963869282075574316) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 107598678076773038304280612) (lf 1080966173472718906) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211543) (lf 1153006176397639692) (lf 3211543) (lf 3211543))) (node (node (lf 8191075032088930599054) (lf 102263507877946) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13624729795) (lf 810743594062610478) (lf 13624729795) (lf 13624729795)) (node (lf 1941707) (lf 1144039658134208602) (lf 1941707) (lf 1941707)) (node (lf 3211591) (lf 1153030365788028942) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155653) (lf 3440973) (lf 1153049057485979662) (lf 155653)) (node (lf 1318945) (lf 113258623778892) (lf 1318945) (lf 1318945)) (node (lf 55530505183301) (lf 810743598491795502) (lf 55530505183301) (lf 55530505183301)) (node (lf 1958059) (lf 131949717749850) (lf 1958059) (lf 1958059))) (node (node (lf 1006739467) (lf 3424633) (lf 999906879482658838) (lf 1006739467)) (node (lf 15637815465) (lf 126452763689062) (lf 15637815465) (lf 15637815465)) (node (lf 12322920481182758551622) (lf 837768491838160948) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 9445818463007429755056) (lf 1022405086409916438) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 7674638256168252850316) (lf 95666437472300) (lf 7969930276531855818784) (lf 7674638256168252850316)) (node (lf 7583703087) (lf 8412553054010376405022) (lf 7583703087) (lf 7583703087)) (node (lf 12618104419557713788998) (lf 1035945568885194806) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1711436586065756268) (lf 124809066774616) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12550627475) (lf 1035926879268028468) (lf 17181409464) (lf 12550627475)) (node (lf 105016045559987) (lf 1144013269854748716) (lf 105016045559987) (lf 105016045559987)) (node (lf 130307497435301) (lf 963883575726948428) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162395) (lf 999887087601975308) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335431) (lf 3539287) (lf 7674638249566820237332) (lf 1335431)) (node (lf 1351717) (lf 113258623877198) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 8412553062806469427246) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8389500973) (lf 1144046255204171888) (lf 8389500973) (lf 8389500973))) (node (node (lf 1155085) (lf 3408255) (lf 828753601236353050) (lf 1155085)) (node (lf 12550758563) (lf 86865042833438) (lf 12550758563) (lf 12550758563)) (node (lf 8781587041621250719886) (lf 927840487338524724) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007219) (lf 140752723329050) (lf 2007219) (lf 2007219))) (node (node (lf 14161240211) (lf 131950321729580) (lf 1153025969217847332) (lf 14161240211)) (node (lf 3691421747) (lf 8412643126002923978782) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571270) (lf 1080990361923141686) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310257855) (lf 1022435875420307518) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12684894357) (lf 9060319286) (lf 17181687992) (lf 12684894357)) (node (lf 4228341815) (lf 1035930175722176556) (lf 4228341815) (lf 4228341815)) (node (lf 9076870068535266394310) (lf 125352647884876) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391789) (lf 1153030365653811212) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1351813) (lf 3514795) (lf 1153035863748902932) (lf 1351813)) (node (lf 1368103) (lf 1080981565829988357) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 927837188803641390) (lf 5436416069) (lf 5436416069)) (node (lf 17114734831) (lf 1022431474018287628) (lf 17114734831) (lf 17114734831))) (node (node (lf 113810124972175) (lf 810734803405406238) (lf 1153049058291286042) (lf 113810124972175)) (node (lf 34637904994319) (lf 7895990176750040891422) (lf 34637904994319) (lf 34637904994319)) (node (lf 101553901283135817486237712) (lf 9372026952319524274228) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389566517) (lf 124806919127076) (lf 8389566517) (lf 8389566517))) (node (node (lf 118208171548823) (lf 837765192095219717) (lf 1153025969352065062) (lf 118208171548823)) (node (lf 11363716796102272647188) (lf 8486529181489698734110) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1558312547387064394) (lf 102262635069498) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3416479) (lf 122059750137936) (lf 3416479) (lf 3416479))) (node (node (lf 34636831121423) (lf 139646903238710) (lf 1153030369009254462) (lf 34636831121423)) (node (lf 34638307647519) (lf 113258019799084) (lf 34638307647519) (lf 34638307647519)) (node (lf 66528037642313) (lf 8486529207877977800782) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359031) (lf 7010456380421731205134) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1187975) (lf 3539307) (lf 1153009475603660822) (lf 1187975)) (node (lf 1035923583015338118) (lf 9060712538) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 1080959576402952238) (lf 1663051) (lf 1663051)) (node (lf 141303419363537) (lf 140754333843470) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 2214731789) (lf 1026907585385365534) (lf 140749837697056) (lf 2214731789)) (node (lf 131404458762415) (lf 9371756724247253647390) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134467) (lf 6040420406) (lf 14430134467) (lf 14430134467)) (node (lf 17114783975) (lf 1044959919260631078) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563877015) (lf 1080959577006932014) (lf 1153025970023153712) (lf 14563877015)) (node (lf 11437512784544503578646) (lf 927837185984806956) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 193519952724000) (lf 1080966172667232314) (lf 193519952724000) (lf 193519952724000)) (node (lf 3162383) (lf 7674485122781442850828) (lf 3162383) (lf 3162383))) (node (node (lf 122608365609119) (lf 1035930175722176519) (lf 140752388145222) (lf 122608365609119)) (node (lf 21475344432) (lf 125352379449388) (lf 21475344432) (lf 21475344432)) (node (lf 892971) (lf 9371972927815693402198) (lf 892971) (lf 892971)) (node (lf 3408193) (lf 1153018271159943182) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548871) (lf 3408207) (lf 1153003977911222292) (lf 548871)) (node (lf 10805829785) (lf 126452897726540) (lf 10805829785) (lf 10805829785)) (node (lf 11953940561512800755716) (lf 963865983540707374) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 2056363) (lf 139646433460314) (lf 2056363) (lf 2056363))) (node (node (lf 1812062219) (lf 3539321) (lf 1153035863883120662) (lf 1812062219)) (node (lf 3154485291) (lf 131950456045680) (lf 3154485291) (lf 3154485291)) (node (lf 12322920480632667160590) (lf 837768494790950964) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 958515) (lf 1022431474689376278) (lf 958515) (lf 958515))) (node (node (lf 3422724115) (lf 9060139052) (lf 999917875270189088) (lf 3422724115)) (node (lf 7583703081) (lf 837756400431480862) (lf 7583703081) (lf 7583703081)) (node (lf 122610110882003) (lf 1144031961552699446) (lf 122610110882003) (lf 122610110882003)) (node (lf 2089087) (lf 17181376635) (lf 2089087) (lf 2089087))) (node (node (lf 837756402512576650) (lf 98964972961844) (lf 122058542874686) (lf 837756402512576650)) (node (lf 103916399583387) (lf 6040240172) (lf 103916399583387) (lf 103916399583387)) (node (lf 9003056068993060733092) (lf 1144027563506122828) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3408159) (lf 7674593209172499939340) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597579) (lf 3359067) (lf 936849887495585812) (lf 1597579)) (node (lf 55528894308389) (lf 1080977169192976462) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023044291) (lf 837765196524503086) (lf 127008023044291) (lf 127008023044291)) (node (lf 1957999) (lf 1022398488668962828) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017446539126980612) (lf 3539327) (lf 855785094605422618) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 963857187447603230) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 963869284625989684) (lf 1712209) (lf 1712209)) (node (lf 2056419) (lf 1022413883174158368) (lf 2056419) (lf 2056419))) (node (node (lf 10182836929063844724740) (lf 9060679724) (lf 828759099599880230) (lf 10182836929063844724740)) (node (lf 3959840803) (lf 963857187716382750) (lf 3959840803) (lf 3959840803)) (node (lf 9076798002144061472918) (lf 131949449314358) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445881521099733975230) (lf 1022431477776384068) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1548449) (lf 117656804573238) (lf 972885284268736580) (lf 1548449)) (node (lf 4228309039) (lf 113254932774956) (lf 4228309039) (lf 4228309039)) (node (lf 9076870067985174806694) (lf 1144046255204073548) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408175) (lf 1153049057351761932) (lf 3408175) (lf 3408175)))) (node (node (node (lf 188423) (lf 3457381) (lf 5903651740395191353366) (lf 188423)) (node (lf 30239724199971) (lf 117656804851798) (lf 30239724199971) (lf 30239724199971)) (node (lf 7047094345) (lf 8486466139891008454702) (lf 7047094345) (lf 7047094345)) (node (lf 16040911055) (lf 140752723214348) (lf 16040911055) (lf 16040911055))) (node (node (lf 113811198697611) (lf 86870478733342) (lf 1153012774809681952) (lf 113811198697611)) (node (lf 61026049777679) (lf 783713204634501150) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912791167120) (lf 102259682132022) (lf 114912791167120) (lf 114912791167120)) (node (lf 2007221) (lf 1022435873675477028) (lf 2007221) (lf 2007221))) (node (node (lf 963853893275631750) (lf 95666437718062) (lf 1153040263003439142) (lf 963853893275631750)) (node (lf 103916265447589) (lf 8855473070163815612446) (lf 103916265447589) (lf 103916265447589)) (node (lf 140202699579599) (lf 8486430117691059191866) (lf 140202699579599) (lf 140202699579599)) (node (lf 3547567) (lf 140752723771472) (lf 3547567) (lf 3547567))) (node (node (lf 34636696838159) (lf 102263641702458) (lf 999917877283455038) (lf 34636696838159)) (node (lf 96114251522628260181950494) (lf 1035945568885194796) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 132506789404873) (lf 1035941172315209806) (lf 132506789404873) (lf 132506789404873)) (node (lf 3506487) (lf 7010483402019495477262) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1187973) (lf 3441009) (lf 1153012774138593302) (lf 1187973)) (node (lf 7046766631) (lf 1035953267681312868) (lf 7046766631) (lf 7046766631)) (node (lf 6107521035) (lf 1144009971320455214) (lf 6107521035) (lf 6107521035)) (node (lf 141303419347153) (lf 1022408384810631188) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5436088337) (lf 1080950780913909790) (lf 7674701306558673305632) (lf 5436088337)) (node (lf 131404458745999) (lf 963857187447685150) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728661) (lf 8322121782) (lf 1728661) (lf 1728661)) (node (lf 13872496543863466164312) (lf 1022424879364341808) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14563942553) (lf 95666438111278) (lf 8560181059691454447664) (lf 14563942553)) (node (lf 101716906541208) (lf 1080959575597105196) (lf 101716906541208) (lf 101716906541208)) (node (lf 1876195) (lf 8855464078357723643962) (lf 1876195) (lf 1876195)) (node (lf 3326223) (lf 828743704692031500) (lf 3326223) (lf 3326223))) (node (node (lf 122606218076303) (lf 1080966172666970119) (lf 140752388227152) (lf 122606218076303)) (node (lf 21475229728) (lf 126452159529004) (lf 21475229728) (lf 21475229728)) (node (lf 811083) (lf 1080981566635507798) (lf 811083) (lf 811083)) (node (lf 3547567) (lf 122058139877390) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548899) (lf 3178833) (lf 7010483405318030360596) (lf 548899)) (node (lf 2617548835) (lf 9060679756) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 1080959575597170734) (lf 1630279) (lf 1630279)) (node (lf 7584194661) (lf 1144039658134405220) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476770955) (lf 3391869) (lf 1153049058022850582) (lf 11476770955)) (node (lf 3154468899) (lf 9060712568) (lf 3154468899) (lf 3154468899)) (node (lf 122609573945543) (lf 1026919677798481972) (lf 122609573945543) (lf 122609573945543)) (node (lf 1007667) (lf 140754333909014) (lf 1007667) (lf 1007667))) (node (node (lf 5570224147) (lf 113258623778860) (lf 7674638258362913259556) (lf 5570224147)) (node (lf 132503030849681) (lf 1026907583170576414) (lf 132503030849681) (lf 132503030849681)) (node (lf 122610110881943) (lf 8053801014) (lf 122610110881943) (lf 122610110881943)) (node (lf 1720444884832075838) (lf 124809066807384) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1319067) (lf 1144013270325116980) (lf 122059079745606) (lf 1319067)) (node (lf 9224227824150620029098) (lf 8053506092) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 57731273252903) (lf 117655797940300) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195173) (lf 855785093665898508) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 122058408362004) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 113258624155726) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466154191170060422) (lf 95663552036910) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584210991) (lf 1022407284762116108) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 9060679685) (lf 140749837647898) (lf 1171471)) (node (lf 11068532859376786292748) (lf 1080950779504066590) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7583965263) (lf 98964368736308) (lf 7583965263) (lf 7583965263)) (node (lf 1859763) (lf 1022424878290599968) (lf 1859763) (lf 1859763))) (node (node (lf 1253525) (lf 139646903238700) (lf 891813892429758502) (lf 1253525)) (node (lf 12148170899) (lf 963857189729648670) (lf 12148170899) (lf 12148170899)) (node (lf 8120901719) (lf 139646433427510) (lf 8120901719) (lf 8120901719)) (node (lf 2105598) (lf 140752723673156) (lf 2105598) (lf 2105598))) (node (node (lf 1548429) (lf 126452763508790) (lf 122059750867024) (lf 1548429)) (node (lf 8523341871) (lf 131948912148524) (lf 8523341871) (lf 8523341871)) (node (lf 57731273498665) (lf 8412679181188222074958) (lf 57731273498665) (lf 57731273498665)) (node (lf 3244337) (lf 5903633721598635327502) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1237127) (lf 3457383) (lf 828750302432985110) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 117656804884566) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270279) (lf 1080959575597465646) (lf 14564270279) (lf 14564270279)) (node (lf 16040714415) (lf 1022405085873045518) (lf 16040714415) (lf 16040714415))) (node (node (lf 7600842263877932630150) (lf 86870478913566) (lf 1153018272367902752) (lf 7600842263877932630150)) (node (lf 91277957943850287122137102) (lf 7600869293167915466782) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131955422724240) (lf 1026922976333217846) (lf 131955422724240) (lf 131955422724240)) (node (lf 8121147479) (lf 101166210834470) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910037) (lf 927837189810274350) (lf 855785096081817648) (lf 1677910037)) (node (lf 6936804533563976614036) (lf 1080950780309930014) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 139652943757518) (lf 963872580879171642) (lf 139652943757518) (lf 139652943757518)) (node (lf 3227913) (lf 140752723837016) (lf 3227913) (lf 3227913))) (node (node (lf 88521357615247) (lf 963872583764852794) (lf 1153035866970128452) (lf 88521357615247)) (node (lf 140200551768223) (lf 1144031961552699436) (lf 140200551768223) (lf 140200551768223)) (node (lf 8855486620552901755048) (lf 113258020143182) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3440955) (lf 999887087736193038) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1253521) (lf 3391859) (lf 855785094336987158) (lf 1253521)) (node (lf 11342766245) (lf 125353252061284) (lf 11342766245) (lf 11342766245)) (node (lf 42336231399437) (lf 963869282075590708) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419314353) (lf 1022425976996937748) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 11879456911) (lf 86869471903751) (lf 7674728328156437577760) (lf 11879456911)) (node (lf 8781505959783715651726) (lf 1080950779504148510) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14564237461) (lf 1026933971449659446) (lf 14564237461) (lf 14564237461)) (node (lf 1693419988130267224) (lf 124809469362224) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 50031738740763) (lf 98964972421172) (lf 1044957171152650288) (lf 50031738740763)) (node (lf 12416516248) (lf 98959670804524) (lf 12416516248) (lf 12416516248)) (node (lf 1876069) (lf 1035930177198932026) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 999881590043754508) (lf 3277077) (lf 3277077))) (node (node (lf 122608365592727) (lf 102262634921991) (lf 140753059430504) (lf 122608365592727)) (node (lf 5033746499) (lf 8322482220) (lf 5033746499) (lf 5033746499)) (node (lf 1958125) (lf 1144031961553010774) (lf 1958125) (lf 1958125)) (node (lf 3260741) (lf 1153025967741452302) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 828752501322055700) (lf 1335429)) (node (lf 12013838499) (lf 139646903238732) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 837765193303277614) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389501029) (lf 126452159676518) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624270987) (lf 3506557) (lf 7305631313796454940698) (lf 13624270987)) (node (lf 3959775243) (lf 139646433460231) (lf 3959775243) (lf 3959775243)) (node (lf 122609439694991) (lf 1144013269854945332) (lf 122609439694991) (lf 122609439694991)) (node (lf 111830139851395718072385586) (lf 1022424877887946778) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403111059) (lf 9060433964) (lf 972878685588357156) (lf 10403111059)) (node (lf 131953275027600) (lf 86869740716062) (lf 131953275027600) (lf 131953275027600)) (node (lf 122609976631447) (lf 1080989262411497526) (lf 122609976631447) (lf 122609976631447)) (node (lf 141304358953151) (lf 17181925564) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12684845197) (lf 102263507337270) (lf 122060287705176) (lf 12684845197)) (node (lf 9224227823600260169882) (lf 927843783054671916) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 135805324288199) (lf 131948912263244) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211559) (lf 140749837533196) (lf 3211559) (lf 3211559)))) (node (node (node (lf 303109) (lf 3408225) (lf 1153025968144105492) (lf 303109)) (node (lf 1026913085091496068) (lf 117656804606038) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 4899528773) (lf 1144009971320061998) (lf 4899528773) (lf 4899528773)) (node (lf 8523735119) (lf 124807187365900) (lf 8523735119) (lf 8523735119))) (node (node (lf 81605370651179753903570950) (lf 86870478651422) (lf 1153035864151556122) (lf 81605370651179753903570950)) (node (lf 26941189349391) (lf 6641611579735509680158) (lf 26941189349391) (lf 26941189349391)) (node (lf 5436448785) (lf 1035926878395613236) (lf 5436448785) (lf 5436448785)) (node (lf 8389599349) (lf 124809469231136) (lf 8389599349) (lf 8389599349))) (node (node (lf 47832447049751) (lf 810743599498428462) (lf 140749837746214) (lf 47832447049751)) (node (lf 1482805) (lf 1080950779504443422) (lf 1482805) (lf 1482805)) (node (lf 12691900403601495359512) (lf 102260621803578) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3195139) (lf 1044959921408114758) (lf 3195139) (lf 3195139))) (node (node (lf 18144022454287) (lf 8926462006) (lf 17181687996) (lf 18144022454287)) (node (lf 69823216705591) (lf 113255738097708) (lf 69823216705591) (lf 69823216705591)) (node (lf 66527500754985) (lf 1026933971449757774) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391797) (lf 999881590177972238) (lf 3391797) (lf 3391797)))) (node (node (node (lf 335889) (lf 3391851) (lf 7674566193072293806102) (lf 335889)) (node (lf 783718705347707014) (lf 131950455947354) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638012101) (lf 1026916380605972526) (lf 15638012101) (lf 15638012101)) (node (lf 13577312605488510992432) (lf 936826794463068174) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1140973581) (lf 963857190736281630) (lf 936849888300892192) (lf 1140973581)) (node (lf 97318524510351) (lf 8486313008707584557086) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107586579) (lf 102262903357494) (lf 6107586579) (lf 6107586579)) (node (lf 8523800631) (lf 936839988602601510) (lf 8523800631) (lf 8523800631))) (node (node (lf 5972893717) (lf 95666572050478) (lf 855787295105073200) (lf 5972893717)) (node (lf 9002857884217955877012) (lf 1144001175227432990) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973352481) (lf 963872582892437562) (lf 5973352481) (lf 5973352481)) (node (lf 3178765) (lf 140753059471464) (lf 3178765) (lf 3178765))) (node (node (lf 105014166282391) (lf 102263641817146) (lf 1153035867104346182) (lf 105014166282391)) (node (lf 1144019321196232862) (lf 8322236460) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 909421) (lf 117656066408534) (lf 909421) (lf 909421)) (node (lf 3211583) (lf 999890386271125518) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1646745) (lf 3539315) (lf 140750106050582) (lf 1646745)) (node (lf 11879653541) (lf 1144039658738401380) (lf 11879653541) (lf 11879653541)) (node (lf 12249124496039062568972) (lf 1080962874132054068) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9445818464107210014896) (lf 1044959918052671508) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14026940557) (lf 86869740339207) (lf 7674737335355692335136) (lf 14026940557)) (node (lf 3288719405) (lf 837756397210255390) (lf 3288719405) (lf 3288719405)) (node (lf 1761367) (lf 113258019799094) (lf 1761367) (lf 1761367)) (node (lf 1007675) (lf 15235252408) (lf 1007675) (lf 1007675))) (node (node (lf 10404368998033136959498) (lf 963869285229969460) (lf 114361827262544) (lf 10404368998033136959498)) (node (lf 11585104751532957909018) (lf 98962086723628) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 107598678076771388835266596) (lf 9372026955618059157562) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227927) (lf 6493974566855176880140) (lf 3227927) (lf 3227927))) (node (node (lf 8191210140627843104918) (lf 102262903357447) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161600707) (lf 810743595539005486) (lf 14161600707) (lf 14161600707)) (node (lf 1941675) (lf 1080990361923141722) (lf 1941675) (lf 1941675)) (node (lf 3227975) (lf 1153035863346249742) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 548869) (lf 3457357) (lf 5903633724897170210836) (lf 548869)) (node (lf 270367) (lf 113258757996620) (lf 270367) (lf 270367)) (node (lf 11953832472922519257092) (lf 837765192095285294) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1859787) (lf 1144046255204073562) (lf 1859787) (lf 1859787))) (node (node (lf 1812045835) (lf 3449251) (lf 999907978994302998) (lf 1812045835)) (node (lf 15637881001) (lf 126452897906790) (lf 15637881001) (lf 15637881001)) (node (lf 12322785372643846045710) (lf 7896044232040197341236) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 974965) (lf 124807187447830) (lf 974965) (lf 974965))) (node (node (lf 1204243) (lf 95666571690028) (lf 999913477223612448) (lf 1204243)) (node (lf 3288703017) (lf 8486340030305348829214) (lf 3288703017) (lf 3288703017)) (node (lf 12618104419557713788950) (lf 1080981565829988406) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 208915598884980) (lf 14899675235) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 12550627467) (lf 1035926879402246196) (lf 891817192172601406) (lf 12550627467)) (node (lf 105016045559979) (lf 5100716076) (lf 105016045559979) (lf 105016045559979)) (node (lf 9003074085041039229124) (lf 113255738097740) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195163) (lf 1153009474932572172) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597575) (lf 3178841) (lf 999895884231999508) (lf 1597575)) (node (lf 29140078338083) (lf 113258758094926) (lf 29140078338083) (lf 29140078338083)) (node (lf 127008023060679) (lf 8486340039101441851438) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315497005) (lf 139646433460344) (lf 7315497005) (lf 7315497005))) (node (node (lf 42334217707533) (lf 3441023) (lf 828759098794573850) (lf 42334217707533)) (node (lf 12550758539) (lf 837756396002181150) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125297806) (lf 927840487606960180) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2023651) (lf 140754333941786) (lf 2023651) (lf 2023651))) (node (node (lf 7748434236364146507923) (lf 131948911886343) (lf 1153035864822644772) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 8486430102297896402974) (lf 3959857203) (lf 3959857203)) (node (lf 8191327264458147414166) (lf 126451891093558) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140203773386943) (lf 124809469476926) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1319061) (lf 113258623778870) (lf 140753059119208) (lf 1319061)) (node (lf 4228341807) (lf 102262634922028) (lf 4228341807) (lf 4228341807)) (node (lf 9076870068535266394278) (lf 1144039658134208588) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457325) (lf 1153035863212032012) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1613957) (lf 3539297) (lf 1153040261795479572) (lf 1613957)) (node (lf 30239724216359) (lf 1080981565829988359) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973286981) (lf 927837189072076846) (lf 5973286981) (lf 5973286981)) (node (lf 16175194319) (lf 1022435872064864268) (lf 16175194319) (lf 16175194319))) (node (node (lf 113811198713999) (lf 86865042718725) (lf 828752502127362080) (lf 113811198713999)) (node (lf 25841409253391) (lf 783713202621235230) (lf 25841409253391) (lf 25841409253391)) (node (lf 132505178595529) (lf 98964368982068) (lf 132505178595529) (lf 132505178595529)) (node (lf 7852564533) (lf 124807187562532) (lf 7852564533) (lf 7852564533))) (node (node (lf 118208171532435) (lf 837765197128482862) (lf 1153030367398641702) (lf 118208171532435)) (node (lf 103916265447603) (lf 1026907584512950302) (lf 103916265447603) (lf 103916265447603)) (node (lf 1558312547387064346) (lf 102262903504954) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3449251) (lf 124809469624400) (lf 3449251) (lf 3449251))) (node (node (lf 17044242358287) (lf 139646432886791) (lf 7969930293024530235454) (lf 17044242358287)) (node (lf 69823216672815) (lf 1144027563506122796) (lf 69823216672815) (lf 69823216672815)) (node (lf 108807456308923179341512744) (lf 1026933972792016974) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408183) (lf 1153006176531857422) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1253511) (lf 3285391) (lf 828752501456273430) (lf 1253511)) (node (lf 1384489) (lf 139646433181703) (lf 1384489) (lf 1384489)) (node (lf 5302231115) (lf 9372026949020989390894) (lf 5302231115) (lf 5302231115)) (node (lf 132507191877809) (lf 1022401787740766228) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288473613) (lf 1026907583170199559) (lf 122058408460320) (lf 3288473613)) (node (lf 131403519221903) (lf 837756396002263070) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134419) (lf 125351037075510) (lf 14430134419) (lf 14430134419)) (node (lf 17114783959) (lf 140752723427366) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805780629) (lf 1080959577141149742) (lf 7305793455477668479024) (lf 10805780629)) (node (lf 11437512780695877238806) (lf 963865983540641836) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 193519952724000) (lf 102262635184186) (lf 193519952724000) (lf 193519952724000)) (node (lf 3211535) (lf 999877191997177868) (lf 3211535) (lf 3211535))) (node (node (lf 105014032031895) (lf 1035930177937129530) (lf 1153049061244076102) (lf 105014032031895)) (node (lf 21475344416) (lf 125352647884844) (lf 21475344416) (lf 21475344416)) (node (lf 1007727) (lf 8855473100950141190230) (lf 1007727) (lf 1007727)) (node (lf 3440961) (lf 103366442205198) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 155659) (lf 3440975) (lf 828747003763834900) (lf 155659)) (node (lf 10805829777) (lf 131950321729612) (lf 10805829777) (lf 10805829777)) (node (lf 15369543875) (lf 95663551856686) (lf 15369543875) (lf 15369543875)) (node (lf 1663147) (lf 1035953266943115364) (lf 1663147) (lf 1663147))) (node (node (lf 2885902347) (lf 3187075) (lf 999917874599100438) (lf 2885902347)) (node (lf 3020251171) (lf 1144046255673950320) (lf 3020251171) (lf 3020251171)) (node (lf 114912858300615) (lf 837768495059386420) (lf 114912858300615) (lf 114912858300615)) (node (lf 974947) (lf 1022435872735952918) (lf 974947) (lf 974947))) (node (node (lf 5570207763) (lf 102263507337260) (lf 1153040262600785952) (lf 5570207763)) (node (lf 7583703057) (lf 9371783745845017919518) (lf 7583703057) (lf 7583703057)) (node (lf 119311441748119) (lf 125351037190198) (lf 119311441748119) (lf 119311441748119)) (node (lf 1720444884832141422) (lf 17181925560) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10805797013) (lf 98965107179572) (lf 1044939579503476798) (lf 10805797013)) (node (lf 105015911276715) (lf 125351036895276) (lf 105015911276715) (lf 105015911276715)) (node (lf 9003074083391570215076) (lf 117653784674380) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490079) (lf 828759097855049740) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335443) (lf 3391835) (lf 122058139926548) (lf 1335443)) (node (lf 55528894341157) (lf 1080977169327194190) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023109831) (lf 9371783754641110941742) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211047) (lf 1022399588180606988) (lf 7584211047) (lf 7584211047))) (node (node (lf 9887797121270329483268) (lf 86870478536709) (lf 936849887898239002) (lf 9887797121270329483268)) (node (lf 26941055082509) (lf 86867458752542) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465229) (lf 9371909858729212428340) (lf 5436465229) (lf 5436465229)) (node (lf 2056403) (lf 124806919094304) (lf 2056403) (lf 2056403))) (node (node (lf 1243022085866012676) (lf 8926494764) (lf 999895885439959078) (lf 1243022085866012676)) (node (lf 3959840787) (lf 8412679154799943008286) (lf 3959840787) (lf 3959840787)) (node (lf 9076798001593970114710) (lf 131949717749814) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099197104318) (lf 1022435875822960708) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12684796045) (lf 8926216246) (lf 1044942878306795588) (lf 12684796045)) (node (lf 4228309023) (lf 117653516156972) (lf 4228309023) (lf 4228309023)) (node (lf 1908841) (lf 8322482252) (lf 1908841) (lf 1908841)) (node (lf 3440943) (lf 999880490666328078) (lf 3440943) (lf 3440943)))) (node (node (node (lf 319495) (lf 3359079) (lf 828747003898052630) (lf 319495)) (node (lf 56628540137507) (lf 117656066375685) (lf 56628540137507) (lf 56628540137507)) (node (lf 7047159881) (lf 8855401021365870575662) (lf 7047159881) (lf 7047159881)) (node (lf 16040911023) (lf 140754333827084) (lf 16040911023) (lf 16040911023))) (node (node (lf 113811198828687) (lf 837756401035460638) (lf 7010555469509138186272) (lf 113811198828687)) (node (lf 91276186993368266130636814) (lf 783713204902936606) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1080978823360086160) (lf 927843783054671926) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2023543) (lf 1044959919126413348) (lf 2023543) (lf 2023543))) (node (node (lf 963857191877664902) (lf 95666571935790) (lf 140752387883046) (lf 963857191877664902)) (node (lf 103916265447573) (lf 1035914783767707678) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609976598687) (lf 8855364999165921312826) (lf 122609976598687) (lf 122609976598687)) (node (lf 3383707) (lf 122060287008856) (lf 3383707) (lf 3383707))) (node (node (lf 10551816850933027127318) (lf 927843786745823290) (lf 1153040264614051902) (lf 10551816850933027127318)) (node (lf 105015911243935) (lf 1080981565829988396) (lf 105015911243935) (lf 105015911243935)) (node (lf 132506789404841) (lf 1080977168320561230) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522871) (lf 7231844330904412749838) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1253509) (lf 3457393) (lf 7969786155846221561878) (lf 1253509)) (node (lf 3288670245) (lf 1080989263955099748) (lf 3288670245) (lf 3288670245)) (node (lf 13893198019) (lf 837768490630168628) (lf 13893198019) (lf 13893198019)) (node (lf 141303419347121) (lf 124806918995988) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5436219409) (lf 1080950781048127518) (lf 7969849211738563002400) (lf 5436219409)) (node (lf 7010555477762724118670) (lf 86867458834462) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1777861) (lf 139646433067062) (lf 1777861) (lf 1777861)) (node (lf 1693419988264583272) (lf 936845486160740400) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14564139161) (lf 95666572329006) (lf 1153030368069730352) (lf 14564139161)) (node (lf 12416614568) (lf 95665565057068) (lf 12416614568) (lf 12416614568)) (node (lf 1892579) (lf 1026922977944174650) (lf 1892579) (lf 1892579)) (node (lf 3178773) (lf 1153002877862707212) (lf 3178773) (lf 3178773))) (node (node (lf 122608365592731) (lf 1080966174210916410) (lf 1153049061915164752) (lf 122608365592731)) (node (lf 1597507) (lf 131949449314348) (lf 1597507) (lf 1597507)) (node (lf 811051) (lf 9372026971011221946454) (lf 811051) (lf 811051)) (node (lf 3178821) (lf 140749837549582) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 7969714097152671875092) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 8322121733) (lf 2886000675) (lf 2886000675)) (node (lf 47834058006599) (lf 95665565122606) (lf 47834058006599) (lf 47834058006599)) (node (lf 8389533805) (lf 1080990362460094566) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624254603) (lf 3416479) (lf 828750302701420570) (lf 13624254603)) (node (lf 3959808043) (lf 139646903238776) (lf 3959808043) (lf 3959808043)) (node (lf 114912858267791) (lf 1080962874132234292) (lf 114912858267791) (lf 114912858267791)) (node (lf 811091) (lf 1022405086678351898) (lf 811091) (lf 811091))) (node (node (lf 5570256915) (lf 113258757996588) (lf 1153018272636338212) (lf 5570256915)) (node (lf 97318457376912) (lf 1035914782559535134) (lf 97318457376912) (lf 97318457376912)) (node (lf 119311441649815) (lf 8322236470) (lf 119311441649815) (lf 119311441649815)) (node (lf 14093884496544902529086) (lf 127558584074344) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10403094669) (lf 1144013269854748679) (lf 140750777417798) (lf 10403094669)) (node (lf 9224227824150620029082) (lf 8321941548) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 108203214782563847118798918) (lf 117656066375756) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227941) (lf 936849886958714892) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3539291) (lf 140750106034196) (lf 1089541)) (node (lf 125906229436579) (lf 113258758373454) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489772093574) (lf 1080959575597350958) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8523735143) (lf 1022408384273760268) (lf 8523735143) (lf 8523735143))) (node (node (lf 25840603766799) (lf 86864371630085) (lf 140750106083354) (lf 25840603766799)) (node (lf 1433647) (lf 86869472018462) (lf 1433647) (lf 1433647)) (node (lf 5436465169) (lf 1144013269855060020) (lf 5436465169) (lf 5436465169)) (node (lf 1728691) (lf 1022425977802244128) (lf 1728691) (lf 1728691))) (node (node (lf 12147957909) (lf 139646432804871) (lf 936849888703545382) (lf 12147957909)) (node (lf 12550824099) (lf 963857189998084126) (lf 12550824099) (lf 12550824099)) (node (lf 5973401625) (lf 139646433460278) (lf 5973401625) (lf 5973401625)) (node (lf 17249059056) (lf 1022431477910601798) (lf 17249059056) (lf 17249059056))) (node (node (lf 846764701211852940) (lf 126452897726518) (lf 140751448539216) (lf 846764701211852940)) (node (lf 8523341855) (lf 8053686316) (lf 8523341855) (lf 8523341855)) (node (lf 66528037642343) (lf 8855401038958056620110) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260721) (lf 7010438366023221690382) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1368199) (lf 3539303) (lf 7010483406417541988374) (lf 1368199)) (node (lf 88859811120685952419553286) (lf 1144031962157006934) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15638012103) (lf 95665565417518) (lf 15638012103) (lf 15638012103)) (node (lf 1974385) (lf 1022413881966198798) (lf 1974385) (lf 1974385))) (node (node (lf 7600842271574581174406) (lf 927828393583034398) (lf 103366442352672) (lf 7600842271574581174406)) (node (lf 91277957943849737030778894) (lf 7896017198347805163550) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1728595) (lf 1035930175722176566) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 124807187578918) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214797335) (lf 963865986695086126) (lf 972878686393663536) (lf 2214797335)) (node (lf 9002857885867424759972) (lf 9372026940224896368670) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609909481630) (lf 8412679170193105797178) (lf 122609909481630) (lf 122609909481630)) (node (lf 3260681) (lf 127558584352872) (lf 3260681) (lf 3260681))) (node (node (lf 105014166282395) (lf 963872580610506759) (lf 1153040265016705092) (lf 105014166282395)) (node (lf 105015844126878) (lf 125351037190188) (lf 105015844126878) (lf 105015844126878)) (node (lf 1049465172316979368) (lf 1144027563506466894) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3473723) (lf 1153009475066789902) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1384593) (lf 3424627) (lf 936849887629803542) (lf 1384593)) (node (lf 11879653543) (lf 1144039658134208517) (lf 11879653543) (lf 11879653543)) (node (lf 44535388872717) (lf 98962086740020) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789224625) (lf 1022431474555158548) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14026940559) (lf 86870479274014) (lf 999906880153747488) (lf 14026940559)) (node (lf 8781505959783715618958) (lf 86869472100382) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1613973) (lf 1035941170838618166) (lf 1613973) (lf 1613973)) (node (lf 1024123) (lf 1044959919931719728) (lf 1024123) (lf 1024123))) (node (node (lf 50031738707987) (lf 98965106638900) (lf 140752387964976) (lf 50031738707987)) (node (lf 101716906541208) (lf 98961147199532) (lf 101716906541208) (lf 101716906541208)) (node (lf 57731139018789) (lf 9371981919621785370682) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326229) (lf 1153003977374351372) (lf 3326229) (lf 3326229))) (node (node (lf 122608365592719) (lf 102263642062906) (lf 122608365592719) (lf 122608365592719)) (node (lf 13356277955) (lf 139646433427500) (lf 13356277955) (lf 13356277955)) (node (lf 1941731) (lf 125352379449434) (lf 1941731) (lf 1941731)) (node (lf 3342661) (lf 999906878945787918) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 1153011674492731412) (lf 1597573)) (node (lf 11476983971) (lf 139647037456460) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 7600896323561772761134) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693645) (lf 1144040757646032998) (lf 7315693645) (lf 7315693645))) (node (node (lf 11476885643) (lf 3539325) (lf 7674566195271317061658) (lf 11476885643)) (node (lf 11745452195) (lf 139647037456508) (lf 11745452195) (lf 11745452195)) (node (lf 122609439662223) (lf 7896134304032744914996) (lf 122609439662223) (lf 122609439662223)) (node (lf 2023669) (lf 1022431474957811738) (lf 2023669) (lf 2023669))) (node (node (lf 12013723795) (lf 125353251864620) (lf 140749837729828) (lf 12013723795)) (node (lf 1080961229026295952) (lf 1144001175227039774) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 135804653068487) (lf 125352379449398) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304358887647) (lf 1022424880303865918) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1269901) (lf 102258474139655) (lf 1044953873154637912) (lf 1269901)) (node (lf 12685107381) (lf 963872580610506796) (lf 12685107381) (lf 12685107381)) (node (lf 135805324288167) (lf 8053801036) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227943) (lf 140750105968652) (lf 3227943) (lf 3227943)))) (node (node (node (lf 565253) (lf 3440993) (lf 1153029266679037972) (lf 565253)) (node (lf 8412526037914533249156) (lf 1026938371710943318) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416071) (lf 8412643134799017001006) (lf 5436416071) (lf 5436416071)) (node (lf 8523735087) (lf 1022421578413490188) (lf 8523735087) (lf 8523735087))) (node (node (lf 81605370723237347941498886) (lf 783713205506916382) (lf 999917874867535898) (lf 81605370723237347941498886)) (node (lf 34637904994343) (lf 783713200205316126) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843418129) (lf 9371981916323250487348) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121131109) (lf 1044959918857977888) (lf 8121131109) (lf 8121131109))) (node (node (lf 84022336846697872777953286) (lf 95666437537838) (lf 122058408509478) (lf 84022336846697872777953286)) (node (lf 64324987297813) (lf 86869472395294) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384969) (lf 1026922976333365306) (lf 14564384969) (lf 14564384969)) (node (lf 3227907) (lf 140752723689542) (lf 3227907) (lf 3227907))) (node (node (lf 34636831121435) (lf 9060679734) (lf 140753059151976) (lf 34636831121435)) (node (lf 34638576082975) (lf 1026933971449659436) (lf 34638576082975) (lf 34638576082975)) (node (lf 66528037642341) (lf 1080977167783510094) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424565) (lf 1153003977508569102) (lf 3424565) (lf 3424565)))) (node (node (node (lf 598033) (lf 3441003) (lf 7969714098252183502870) (lf 598033)) (node (lf 8486285992611741450374) (lf 8926462042) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564335817) (lf 8855473078959908634670) (lf 14564335817) (lf 14564335817)) (node (lf 13577312605488510795824) (lf 1022431474152505358) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214731791) (lf 86870344810526) (lf 972878685319921696) (lf 2214731791)) (node (lf 105015240155303) (lf 8855247890182446678046) (lf 105015240155303) (lf 105015240155303)) (node (lf 1761491) (lf 1144016568389681206) (lf 1761491) (lf 1761491)) (node (lf 7986798679) (lf 1022431475763118118) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972959257) (lf 1026916381478387758) (lf 122058408591408) (lf 5972959257)) (node (lf 9002857885867424645268) (lf 95661135872044) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 23623041104) (lf 963872583160873018) (lf 23623041104) (lf 23623041104)) (node (lf 3195149) (lf 140754334580840) (lf 3195149) (lf 3195149))) (node (node (lf 122606352326807) (lf 1026922978548154426) (lf 999917877820325958) (lf 122606352326807)) (node (lf 139650795946142) (lf 139646433181740) (lf 139650795946142) (lf 139650795946142)) (node (lf 893027) (lf 1144031961552732246) (lf 893027) (lf 893027)) (node (lf 3244351) (lf 1153012773601722382) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1646761) (lf 3252619) (lf 7674701301061115166742) (lf 1646761)) (node (lf 12416524453) (lf 1080990363466727526) (lf 12416524453) (lf 12416524453)) (node (lf 1695823) (lf 98964100005940) (lf 1695823) (lf 1695823)) (node (lf 8892402629997261095088) (lf 140752723279892) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11879587985) (lf 86870479306782) (lf 7969885240535582031904) (lf 11879587985)) (node (lf 62125695688749) (lf 7600896314765679738910) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106587159) (lf 1144027563506122806) (lf 48934106587159) (lf 48934106587159)) (node (lf 2089211) (lf 104465953480766) (lf 2089211) (lf 2089211))) (node (node (lf 10671579283) (lf 98964972716084) (lf 118759873773656) (lf 10671579283)) (node (lf 11585104751532957843482) (lf 1026919677798285356) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 130307766132933) (lf 102262903865402) (lf 130307766132933) (lf 130307766132933)) (node (lf 3277079) (lf 828750301761896460) (lf 3277079) (lf 3277079))) (node (node (lf 8191210140627843104910) (lf 102263642095674) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8338874188302428700867) (lf 7600869301964008489006) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958115) (lf 126451891093594) (lf 1958115) (lf 1958115)) (node (lf 3260743) (lf 999917874062229518) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 90119) (lf 3490125) (lf 828744804740546580) (lf 90119)) (node (lf 270361) (lf 9060433996) (lf 270361) (lf 270361)) (node (lf 97926681079912863791333380) (lf 95662612332590) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859755) (lf 8322482266) (lf 1859755) (lf 1859755))) (node (node (lf 2885787659) (lf 3473785) (lf 1153030366324899862) (lf 2885787659)) (node (lf 8560118009301034123428) (lf 1144040758250029158) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100949364581849158054887438) (lf 837768492777685044) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 958563) (lf 1022424877619511318) (lf 958563) (lf 958563))) (node (node (lf 1543675923) (lf 98964972404780) (lf 8560226086891635212320) (lf 1543675923)) (node (lf 3288702993) (lf 8855274911780210950174) (lf 3288702993) (lf 3288702993)) (node (lf 103367511405016791359471638) (lf 117655797940278) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 208915598884972) (lf 17181376611) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 102815008776339) (lf 1080962875541815348) (lf 936853188446388286) (lf 102815008776339)) (node (lf 105016045559963) (lf 113254932594732) (lf 105016045559963) (lf 105016045559963)) (node (lf 9003074085041039229092) (lf 113257751363660) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244315) (lf 828752500785184780) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1204363) (lf 3211609) (lf 1153018271562596372) (lf 1204363)) (node (lf 55528894275619) (lf 1026933973664432206) (lf 55528894275619) (lf 55528894275619)) (node (lf 118211393151171) (lf 8855274920576303972398) (lf 118211393151171) (lf 118211393151171)) (node (lf 16175177957) (lf 124805308178464) (lf 16175177957) (lf 16175177957))) (node (node (lf 9887652990688889487364) (lf 3473791) (lf 1153018271965249562) (lf 9887652990688889487364)) (node (lf 837765199679471754) (lf 86866519228446) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8781650092566125265038) (lf 8855401024664405458996) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2023635) (lf 1022407286104293408) (lf 2023635) (lf 2023635))) (node (node (lf 1220629) (lf 131950455947308) (lf 140752387866660) (lf 1220629)) (node (lf 3557187603) (lf 927828392710619166) (lf 3557187603) (lf 3557187603)) (node (lf 9076798002144061571222) (lf 126452159529014) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445881521099734106334) (lf 140750239850558) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12684894349) (lf 113258757996598) (lf 122058542907454) (lf 12684894349)) (node (lf 4228341791) (lf 102262903357484) (lf 4228341791) (lf 4228341791)) (node (lf 8781695141208057757862) (lf 126452159529036) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3522861) (lf 1153040261258608652) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1105927) (lf 3391845) (lf 140752387735572) (lf 1105927)) (node (lf 56628003282983) (lf 1080981567373705302) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047028805) (lf 963865983809404974) (lf 7047028805) (lf 7047028805)) (node (lf 16175194287) (lf 124809469067276) (lf 16175194287) (lf 16175194287))) (node (node (lf 96217938911371) (lf 86870344515614) (lf 7010510433512864399392) (lf 96217938911371)) (node (lf 34637770743823) (lf 8412499010814847860766) (lf 34637770743823) (lf 34637770743823)) (node (lf 132505178595473) (lf 1144013269855305780) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007269) (lf 1022424878559035428) (lf 2007269) (lf 2007269))) (node (node (lf 711652314142883974) (lf 837765192095219719) (lf 999913477626265638) (lf 711652314142883974)) (node (lf 101716973740181) (lf 1026907584781385758) (lf 101716973740181) (lf 101716973740181)) (node (lf 1558312547386998810) (lf 1144016568389828666) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3482023) (lf 1044959922079203408) (lf 3482023) (lf 3482023))) (node (node (lf 34636696870935) (lf 139647037456438) (lf 999913479236878398) (lf 34636696870935)) (node (lf 69823216672799) (lf 117653784674348) (lf 69823216672799) (lf 69823216672799)) (node (lf 108807751488355205353373736) (lf 1026933973060452430) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3424567) (lf 6493974567954688507918) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1384583) (lf 3375473) (lf 828753600967917590) (lf 1384583)) (node (lf 2751782949) (lf 139647037456474) (lf 2751782949) (lf 2751782949)) (node (lf 6107537483) (lf 95665834098734) (lf 6107537483) (lf 6107537483)) (node (lf 132507057856721) (lf 1022405086275698708) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5435957261) (lf 1035914784640122910) (lf 140750106132512) (lf 5435957261)) (node (lf 105015105872015) (lf 86866519310366) (lf 105015105872015) (lf 105015105872015)) (node (lf 1777875) (lf 131948912148534) (lf 1777875) (lf 1777875)) (node (lf 16577781975) (lf 124806919225392) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416393365) (lf 95666438078510) (lf 8560172052492199690288) (lf 12416393365)) (node (lf 11437512784544503480342) (lf 95663551791148) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 827491) (lf 102262903619642) (lf 827491) (lf 827491)) (node (lf 3244303) (lf 1152999579327774732) (lf 3244303) (lf 3244303))) (node (node (lf 122606218076311) (lf 1080966172666970117) (lf 999917878491414608) (lf 122606218076311)) (node (lf 175926021586976) (lf 1144039658134208556) (lf 175926021586976) (lf 175926021586976)) (node (lf 909387) (lf 1035945570361720918) (lf 909387) (lf 909387)) (node (lf 3473729) (lf 855785093800116238) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548875) (lf 3457359) (lf 1153006176934510612) (lf 548875)) (node (lf 88521290481808) (lf 131950455947340) (lf 88521290481808) (lf 88521290481808)) (node (lf 15369576645) (lf 1026916379263418414) (lf 15369576645) (lf 15369576645)) (node (lf 9224444023323630321834) (lf 9372026978707803340900) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9597722763) (lf 3219847) (lf 1153040261929697302) (lf 9597722763)) (node (lf 3959791659) (lf 1144046255808168048) (lf 3959791659) (lf 3959791659)) (node (lf 122609573945547) (lf 963869282075770932) (lf 122609573945547) (lf 122609573945547)) (node (lf 974931) (lf 124809469149206) (lf 974931) (lf 974931))) (node (node (lf 1812127763) (lf 102263641554988) (lf 140752387833888) (lf 1812127763)) (node (lf 91882494582086001678942224) (lf 927828389892030494) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610110881991) (lf 126450683035702) (lf 122610110881991) (lf 122610110881991)) (node (lf 14093884496544902529086) (lf 124807321976894) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805797005) (lf 98964972994612) (lf 140750240546878) (lf 10805797005)) (node (lf 105015911276699) (lf 126450682740780) (lf 105015911276699) (lf 105015911276699)) (node (lf 1892455) (lf 1026938369496236108) (lf 1892455) (lf 1892455)) (node (lf 3522847) (lf 7674638245168773726220) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597587) (lf 3440987) (lf 1044936278552674324) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 113258624122958) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7896134315035445444742) (lf 927837185985052718) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8523751535) (lf 1022401787203895308) (lf 8523751535) (lf 8523751535))) (node (node (lf 9731940491) (lf 8925839367) (lf 122058139975706) (lf 9731940491)) (node (lf 59926403915789) (lf 1026907583170314270) (lf 59926403915789) (lf 59926403915789)) (node (lf 62127843434573) (lf 1080962874132348980) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056371) (lf 124807187529760) (lf 2056371) (lf 2056371))) (node (node (lf 1243022086067363844) (lf 9060712492) (lf 1153018272770555942) (lf 1243022086067363844)) (node (lf 12550840499) (lf 8486466131094915432478) (lf 12550840499) (lf 12550840499)) (node (lf 1777753) (lf 1144046255204073526) (lf 1777753) (lf 1777753)) (node (lf 9408965512754617893054) (lf 124809469526084) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1220749) (lf 9060433974) (lf 140750643232836) (lf 1220749)) (node (lf 8523341879) (lf 6040420396) (lf 8523341879) (lf 8523341879)) (node (lf 62129454243941) (lf 139646433427532) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457327) (lf 1153002877996924942) (lf 3457327) (lf 3457327)))) (node (node (node (lf 581639) (lf 3408231) (lf 7010456384819777716246) (lf 581639)) (node (lf 56628540203047) (lf 117656670666838) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512069) (lf 963865985822670894) (lf 13490512069) (lf 13490512069)) (node (lf 17114718415) (lf 1022399588314824718) (lf 17114718415) (lf 17114718415))) (node (node (lf 6420178585566483398790) (lf 837756401169678366) (lf 7674638256163890004000) (lf 6420178585566483398790)) (node (lf 91277957943850287122169894) (lf 810734797969588254) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131955422773392) (lf 963872580610506806) (lf 131955422773392) (lf 131955422773392)) (node (lf 8523817079) (lf 140752723410980) (lf 8523817079) (lf 8523817079))) (node (node (lf 963857191810515078) (lf 927837189676056622) (lf 1153049059096592422) (lf 963857191810515078)) (node (lf 101716973625493) (lf 1035914784036143134) (lf 101716973625493) (lf 101716973625493)) (node (lf 140202699579551) (lf 927843785873408058) (lf 140202699579551) (lf 140202699579551)) (node (lf 3178761) (lf 124809469689944) (lf 3178761) (lf 3178761))) (node (node (lf 10551816850933027127310) (lf 927843786880041018) (lf 140752388079678) (lf 10551816850933027127310)) (node (lf 140200551866543) (lf 117655797940268) (lf 140200551866543) (lf 140200551866543)) (node (lf 1080992019110461640) (lf 1080977168588996686) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3359035) (lf 7674566188674247294990) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1384581) (lf 3482023) (lf 1153018271696814102) (lf 1384581)) (node (lf 7046766629) (lf 125353252028516) (lf 7046766629) (lf 7046766629)) (node (lf 13893197963) (lf 98961147215924) (lf 13893197963) (lf 13893197963)) (node (lf 132507057660081) (lf 124807187431444) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 9731956877) (lf 86869471903749) (lf 999903581618815008) (lf 9731956877)) (node (lf 8781505959783715651750) (lf 1026907583170396190) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 2007257) (lf 963883575726948406) (lf 2007257) (lf 2007257)) (node (lf 1693419988264583256) (lf 1022431476434206768) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7969822190145161576596) (lf 1144009971790233646) (lf 1153035865627951152) (lf 7969822190145161576596)) (node (lf 12416614552) (lf 95665833492524) (lf 12416614552) (lf 12416614552)) (node (lf 1859779) (lf 8855473085556978401338) (lf 1859779) (lf 1859779)) (node (lf 3195157) (lf 5903633720499123699724) (lf 3195157) (lf 3195157))) (node (node (lf 105014031999119) (lf 102262634921989) (lf 140752388292696) (lf 105014031999119)) (node (lf 4765294659) (lf 131949717749804) (lf 4765294659) (lf 4765294659)) (node (lf 614443) (lf 117656066654294) (lf 614443) (lf 614443)) (node (lf 3195205) (lf 140750105985038) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 8560009907512451268628) (lf 1138821)) (node (lf 11208532131) (lf 8926494796) (lf 11208532131) (lf 11208532131)) (node (lf 56630687899719) (lf 95665833558062) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584194637) (lf 1080990362728530022) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403045515) (lf 3441021) (lf 7010483408616565243930) (lf 10403045515)) (node (lf 3154468875) (lf 139647037456504) (lf 3154468875) (lf 3154468875)) (node (lf 131406606508239) (lf 98964100186164) (lf 131406606508239) (lf 131406606508239)) (node (lf 811059) (lf 124806919045146) (lf 811059) (lf 811059))) (node (node (lf 10134659219) (lf 117656670355500) (lf 103366442385444) (lf 10134659219)) (node (lf 131953275027624) (lf 1080950779504328734) (lf 131953275027624) (lf 131953275027624)) (node (lf 135804250415255) (lf 139646433181750) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304358953199) (lf 17181728956) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12684845205) (lf 1144013270459334708) (lf 122059750834256) (lf 12684845205)) (node (lf 9224227824150619963546) (lf 139646432886828) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 108203214782563847118798886) (lf 1144031961552699468) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309861) (lf 972878683977744396) (lf 3309861) (lf 3309861)))) (node (node (node (lf 106501) (lf 3318163) (lf 7674701299961603538964) (lf 106501)) (node (lf 125906229469349) (lf 1144027564110495822) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489704943750) (lf 95665565302830) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449927759) (lf 1022413881831981068) (lf 7449927759) (lf 7449927759))) (node (node (lf 43433863667727) (lf 86870344433694) (lf 1153025968546758682) (lf 43433863667727)) (node (lf 26941189349415) (lf 86869740453918) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436448841) (lf 1026919679140855860) (lf 5436448841) (lf 5436448841)) (node (lf 9224480056518695862450) (lf 1022431475360464928) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1482901) (lf 139647037456428) (lf 972878685722574886) (lf 1482901)) (node (lf 12550824083) (lf 9371909846634584522782) (lf 12550824083) (lf 12550824083)) (node (lf 8120901705) (lf 927843783054819386) (lf 8120901705) (lf 8120901705)) (node (lf 17249059056) (lf 1022435875957178438) (lf 17249059056) (lf 17249059056))) (node (node (lf 1302559) (lf 131950321729590) (lf 122060287737944) (lf 1302559)) (node (lf 34638576148527) (lf 8322121772) (lf 34638576148527) (lf 34638576148527)) (node (lf 62129454243913) (lf 963883578008715342) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309873) (lf 7305586271203111387150) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1630343) (lf 3309929) (lf 7231844335302459260950) (lf 1630343)) (node (lf 96218610196643) (lf 125353251864666) (lf 96218610196643) (lf 96218610196643)) (node (lf 14027399365) (lf 95665833852974) (lf 14027399365) (lf 14027399365)) (node (lf 62129454063665) (lf 124806918946830) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7600842271574514024582) (lf 927828393717252126) (lf 855785095008075808) (lf 7600842271574514024582)) (node (lf 97318524510375) (lf 810734800385507358) (lf 97318524510375) (lf 97318524510375)) (node (lf 6107619411) (lf 1080966172666970166) (lf 6107619411) (lf 6107619411)) (node (lf 8523800679) (lf 1022424878693253158) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972893719) (lf 963865986829303854) (lf 122058140155952) (lf 5972893719)) (node (lf 9002857885867424759956) (lf 86869741076510) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 139652943757470) (lf 8486466146488078221370) (lf 139652943757470) (lf 139652943757470)) (node (lf 3293449) (lf 17181728990) (lf 3293449) (lf 3293449))) (node (node (lf 122606352326811) (lf 963872583899070522) (lf 140752388128836) (lf 122606352326811)) (node (lf 139650796044462) (lf 131948912263212) (lf 139650796044462) (lf 139650796044462)) (node (lf 1080992019110232232) (lf 1080981565830021206) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3506491) (lf 7674584203072756809742) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1646737) (lf 3473779) (lf 122058139942934) (lf 1646737)) (node (lf 12416524455) (lf 1144039658604183652) (lf 12416524455) (lf 12416524455)) (node (lf 12249124497688531386436) (lf 1026919677798301748) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 141303419117745) (lf 1022435872601735188) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10805715085) (lf 86869740339205) (lf 8560172043696106668064) (lf 10805715085)) (node (lf 8781505959233624260750) (lf 86869740535838) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2007189) (lf 1080977167783411766) (lf 2007189) (lf 2007189)) (node (lf 1040507) (lf 140752723509296) (lf 1040507) (lf 1040507))) (node (node (lf 50031738707979) (lf 98964972601396) (lf 1153049059767681072) (lf 50031738707979)) (node (lf 1531963) (lf 927840484519739436) (lf 1531963) (lf 1531963)) (node (lf 107598678076773038304280644) (lf 1080966173204283450) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162391) (lf 5903651734897633214476) (lf 3162391) (lf 3162391))) (node (node (lf 7010483411371519295630) (lf 102262903357445) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 13624713411) (lf 139646433460268) (lf 13624713411) (lf 13624713411)) (node (lf 2056429) (lf 125352647884890) (lf 2056429) (lf 2056429)) (node (lf 3162439) (lf 1153029266276384782) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 828753600833699860) (lf 1138823)) (node (lf 12013854883) (lf 963883578881130574) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 7896044228741662457902) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693613) (lf 131949717815408) (lf 7315693613) (lf 7315693613))) (node (node (lf 13624369291) (lf 3359103) (lf 999887088541499418) (lf 13624369291)) (node (lf 12550791339) (lf 783713199668428830) (lf 12550791339) (lf 12550791339)) (node (lf 8781650092566125297862) (lf 927840485325258804) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007267) (lf 1022435873004388378) (lf 2007267) (lf 2007267))) (node (node (lf 14161207443) (lf 125353386082348) (lf 140750106165284) (lf 14161207443)) (node (lf 131953274978448) (lf 7896134291938117009438) (lf 131953274978448) (lf 131953274978448)) (node (lf 122609976533143) (lf 125352647884854) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304358887615) (lf 936853182742134846) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1548443) (lf 102263641554998) (lf 140751985377368) (lf 1548443)) (node (lf 12685099188) (lf 102260621656108) (lf 12685099188) (lf 12685099188)) (node (lf 128108608413863) (lf 8322236492) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309863) (lf 1153025967607234572) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1155205) (lf 3473761) (lf 999907978860085268) (lf 1155205)) (node (lf 1026919682161262724) (lf 1026938371845161046) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5973286983) (lf 8486430111093989425198) (lf 5973286983) (lf 5973286983)) (node (lf 7449731119) (lf 1022424876948422668) (lf 7449731119) (lf 7449731119))) (node (node (lf 96216999387275) (lf 783713205641134110) (lf 1153040262198132762) (lf 96216999387275)) (node (lf 26941189316623) (lf 6862972508620426952734) (lf 26941189316623) (lf 26941189316623)) (node (lf 7583965257) (lf 1080962874669400116) (lf 7583965257) (lf 7583965257)) (node (lf 8121131061) (lf 140752723378208) (lf 8121131061) (lf 8121131061))) (node (node (lf 84023517438318590189256710) (lf 95661135872007) (lf 140750106181670) (lf 84023517438318590189256710)) (node (lf 1387172460461703204) (lf 86869740830750) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14564384921) (lf 1035930175722324026) (lf 14564384921) (lf 14564384921)) (node (lf 3260675) (lf 972891875365814352) (lf 3260675) (lf 3260675))) (node (node (lf 18144022421519) (lf 8926494774) (lf 1153029269497610302) (lf 18144022421519)) (node (lf 69823216705583) (lf 1080977167783411756) (lf 69823216705583) (lf 69823216705583)) (node (lf 66527500738633) (lf 113257751461966) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473717) (lf 5903651735997144842254) (lf 3473717) (lf 3473717)))) (node (node (node (lf 79791760605869320014184452) (lf 3457387) (lf 999887088273063958) (lf 79791760605869320014184452)) (node (lf 1035920284480454790) (lf 9060679770) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638077641) (lf 1035923580129165358) (lf 15638077641) (lf 15638077641)) (node (lf 132507192074449) (lf 124809469083662) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3288473615) (lf 86870479028254) (lf 122058140024864) (lf 3288473615)) (node (lf 97318524477583) (lf 810734802398773278) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728707) (lf 113254932774966) (lf 1728707) (lf 1728707)) (node (lf 7986798647) (lf 1022435873809694758) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805780631) (lf 1035923580733145134) (lf 140750106263600) (lf 10805780631)) (node (lf 34638307581975) (lf 837765192095219756) (lf 34638307581975) (lf 34638307581975)) (node (lf 23623041056) (lf 9371909862027747311674) (lf 23623041056) (lf 23623041056)) (node (lf 3244301) (lf 5903597691702104670220) (lf 3244301) (lf 3244301))) (node (node (lf 105014166282383) (lf 1035930175722176517) (lf 8560262136579375169606) (lf 105014166282383)) (node (lf 4228259873) (lf 1035953265466703916) (lf 4228259873) (lf 4228259873)) (node (lf 1007725) (lf 8486529212276024311894) (lf 1007725) (lf 1007725)) (node (lf 3350935) (lf 7010555459613533536270) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7379454317793767374980) (lf 3375481) (lf 999903580947726358) (lf 7379454317793767374980)) (node (lf 15637749925) (lf 126452763656294) (lf 15637749925) (lf 15637749925)) (node (lf 44535523106831) (lf 98964368441396) (lf 44535523106831) (lf 44535523106831)) (node (lf 9445818464107209818288) (lf 140754333892628) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14027071633) (lf 1144001175697211422) (lf 999907979665391648) (lf 14027071633)) (node (lf 3288719401) (lf 7896044219945569435678) (lf 3288719401) (lf 3288719401)) (node (lf 48934106488855) (lf 117653784674358) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056379) (lf 124807724597316) (lf 2056379) (lf 2056379))) (node (node (lf 10671579275) (lf 98965106933812) (lf 14899708088) (lf 10671579275)) (node (lf 11585104749883086422042) (lf 98964099989548) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 130307766132901) (lf 1144016568390189114) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293463) (lf 7231844329804901122060) (lf 3293463) (lf 3293463))) (node (node (lf 8191210140627843072142) (lf 1144016568860000314) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1613893) (lf 7896017207143898185774) (lf 1613893) (lf 1613893)) (node (lf 2056431) (lf 126452159529050) (lf 2056431) (lf 2056431)) (node (lf 3342663) (lf 1153040261392826382) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p35420 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12ac05980b7094a328a4c6c171198a1bd42408adf08c626341d092b1198e1c6c63e82051962151c415882d0e9a1d0c41c878b0abe07342978139027632a4959c4dd0a4d4ac63858732931b1ccc300848115be1bfc4c6872f0dca31f4654813b253a0eb483f529d8236053a907c62f0f5f1b6c38644818f5e060490784810e65483e2408cc719624a741d083cd18fa300c36d8c97241e2dfa94ec481198e31f41d791cea4170c5c8ba4cbb849e4502240c6ff07a20e6c35492ab18fa1204328864918064acc65d47af853e300c5bf86070c060a2465892b5198e18f49588ca918fa1b6c3d7929d194611a49058cc4a56332c495a92b1198d4ad614f8c030546180c4c683d125561b8c63e8cbb04c64ace12783ab22814ac626b86d9053e300c31e86f918fa0f1438a88a30e8620b42a192af88ce325a94dc62325361c32956c4df09c200ca955c6ff07a21cba954c0c306290c6e1418314862f0c6c03a83168a5720ac3a688670cb9149629586a70a494a9e31e86f70db60f1438752a588de11b401952a38dee1c043a292a18dee1b5c31a870e8b3315a42cc529d8486093c94e8cbaa53f15b4325929d885a1b9c2d5529b8e8a1c1a94cc3cf0e514a5e13c82730b0d4a562b6857104b9482e37b862310b21d3444887010d0a1a1c905870c90b320ac42c85430d2a17c2949c74d10b217c2948c5f1059e216c44a87aaa51f17c444888a110b120ce3a48832a51b1884945c6f725121c04916c8910e9a20ac44f922ca51311a431d86f70d0a1a2438684cf0a854a1e44a882c899f133c41652858612196a941c5af0b2d4a06347870ca4ff15bc2b88032a4fb12cc8e45271a4e21c3293dc6d90e1949e644c880590de201293bc65b24eb224c44a8868a4d71374294526991461d0c416889f0e9a224438086890a8532de31787d18dee1c3a3d8c21f04c51d1e066829f079a0bca38ec29f05e512062408cc724ca331438e862316fd1d16930889e8e3b17cc2fe874504f209cc662871d0902331c93886f50c561c3c384889e8e3b1ae43608587196d1206662874504ea01d43158243131a193c32186510c92328c65f8c031976185463e82630052034c1d5848119161c7438f83d115be0c0c05b8fe28e3b190c65f865118060c0c8b1871d22c1120636f86f5052a0ca41bc85690fa21f543a187470f56213c42f82d50b3212042f8474b8e961ec2932c3af18f91ebe37b87ae8e8b090c934821724ca300c12c86470ca2331c65f8cbb0dae15a4315870d114a1d1442885970b5e32dc363926a86df0dbc2f8527388361662932c2b524ca331c4c6864904c149c636d8c7ca4cb0ad44c69265197e190413047af85160ecc38a88a70e8e1ebc17d82cea4cb32c437c862b048631f41e286db0e2a229c3a387af24ca0a2c5bf526f86520de2936c5e30bde197415d8488a4d717f42f9926a8e1b1bdc386526b8b0e48442c65269931a4972400c54308f220ac4508800a4cf05b41ba526586060b3a931c82b24c32284448525f90de1eba92ec25b0c9a097a92dc8650ea90d761fa843086a70d4c351835ca4b3015413a82dd04b5016602d8059010a029a881c32f072543f635486b50a45142e28585110d6d43ee87d90fd087a440a87dc43f089243ea92bc04102ce01fa2cfc59f08aa493a92ac2170475441e3658356a1ef123c26550f3a1e643dc2219106a1e7112c22390f28003003c0008404a49f0154927525380aa09dc03f525187aa19441ec524f84be00c421945198a3a146435b524d80ae115403f50d1a1a21c84869524b8ada1bf437186b6a4930dcc03d85d6a48f117c33885d68f27223c3c9524384e6490a922c169041d490e02a821704bd1fde44687f68e131d344488708a4831bd43e787d70e9a1d244488833247f15142a386890bc21c2291ec6990a9148ee22f807ea4731774384923791221d343e7887106f217b434d45dd8bba178c34d837910ea22143e952358ca612a2919c8a10f9d48c6914855ca45f228441c44cf8e86228a264c4c900ee133a911c4ad08ca11e290bc4ad0ac12fa62b386c50c3e485a2f2cbe90bca385a70cc56b0b0935be3bd887d0ecd317611182f9056117963118e190bca1d3444886f70e0d17963e7882b113e38649118dfb0dee1c342f387110742150c62e85e51add48b637b863b08d21c3434785428fd31d2c3f4522b82e60e02914d1fb1071489e09d81cca44b1b0c3118702a4471b6c69152218dee488290dc6f724361d3444892130fa21d0c45192218e221c4c34285db0e05484e1bd868b2425487e451921d912a1f4290dc6f70f9e227c1bd86910e2148661928378a42f08b42bd5215895a1572909c37d0bc61c0a908c45b0bad372637b882b105a1d343a1889111461c042ed870c98bb1bfc37b870d1b92179c31e854718ba05c414f839aa41f1bdc38888a30e8620b42338625241a1a542a1520d8dee18f4145870f241717c4451836f912a216a1b6c36f00f20db2904c6bb0c421c0a903c33504bd179634c85e90bca0de41dd8d22a40b14cc36992038d7e1bba900c6f902e60df28ffc2fb0c7a0ecc1f1870f23fb1f848fdc8a1113d47e631187069b93348c36d833514fa1c4438683a1078e0f14315863b169631746e4829f019a0bdc179827504bd47de232841b090547d60398079063d174614a828f16d9173e2e7807d0ba1) (ReplayFast.packedGroup 6 0xf24950889f114222442c2823704c24e5a11bcd2b1a4616c468d85ad27261bd4143823710991c966098d051a46193c21a8cf7272a106c03a916d23c609843929145057a470a426cb91244a31ea38ad34d1a46341436e8c130c7215a469686f5029a34ac6f286bb00ea3d742e7856b10a61c542cb884d114221fc9c8c5330dd5214e6958d050a8214cc8b847159a56348c68286dd182618e42b4814d057a0afc9c893991a5e1c5444f88a7114221bc43f88530dd613fc2ca53999a56341437e938f0a8214cc7ff4f5d8dba18e42b48f5d1eb645dc849938f20060afc8a7859704c6213401888a1086621fc8f284ff0dd54e5e1ee9142a72b304c6828d2315e610d467b80d5016e106c7fc534da69a34ac6f28d230b62346c2b5913b27271b1c94b534d9826161612185ad1a564d342c253919f7a3a44749938ea71703a407690da9bcb175c9c58de522b1161669185b11a3615ac89785930b0a45b26f2cde518264d3617d8b909bcb0534130913b269a093c6f28b4aa69b4e4483c4de5849e379409d90788b0b1b1c21983f50b090b569a682d4a723313409d8ac8a71f033c04c938d8136183a9c5d1a522b2195c8cc5389a7120c0c1848b6ea713318c17d8bee87f710cc2b783fb0d6d4e1e35b812526fd4e1630382a505461adc9c1c4e309ca00ca9c0d0e7236a156c8dc537f8c0e1814050927ea6fb03d42489378a6f712341fcc3f908614de604d80d0a6ef014402a82f0a6eb1be437d8d66a6e7187c11682b0a6e31be437b8e0a8e2b18e436b87149c1b159c2b48e0ca6df11942568488a6db3fcc15f9142a64318f431a8c5ea1d300ac2379320a083137427c503f80ce008c11e4fada0823eb423f903ea13343a47e5847f21d53f367e69057038a4262384c6f50e114dae2b486390dbe4db2449c3bf26d520b64168892a6db093c2cb536b8c7a1c3e37a870ea6d31b0430d87038dea1c0a972c5ad05f219ea930c7bf0f4b21bc3d248598f8e225a3d4d26110b10f861f092e50f5147f68fe83e4a6cf1e0c0bc5365875e4a8a9b1c24f22614d8614a923c8e0b1bd43825219852a4862407c6410cf51c3e38192610e1d1f3e437880e8e131c243e7535f913a4d763f483e2a6b70c9419f5359865e0e741ad5357867e212e425886f0f7d4d56147923ca6730bec99c535386460d829a8c6030cfd4d3e35a84f8a69b497c3ea534b84ce3b8a993d32700bd4d2616d82e107354d1e02f932701594d16035806f06294d0e3218728a68319042d2533f8a9e4b4a99ed2330fc14cee020804509f214bc2ae533985160b3a415c82b114220e42ae485190a222144065337840a443a99ac86f10951d4e43e875300bd4c4e989805e909321244428896a667058403f533185ba09723bbc88d0eed4cbe97a8830a62f05a498b4873912a21cc34d532d89fe28823aac75500bd4cae15f84ff12ad1dbe447876ea653017c05393278eba1d42992c107027d4c8e0b18146a64310cc254531f864a0ca463f47c7910a1f1a98ec5290aa521d644288750d351eee44a87ba8ec722343b1531b87520ebc66d5319902a1d76447875ca62f03f403f531580be08c43c987508eab1d5409488650ee54c4e3a9887d102d1e5643e8794a62329dc53d807ea61f03d403f530da3fa0f8a985c16d00fd4c2632382f2a60f09b4117530581fe083c03d84d0a5331bf432892988fb31f643f58834a6071bf437186490e514c0637d83bb247d4bfe2b0922fa45e20aa97ec0fd041d4b5e96b8728903f221440f485b8c6212bc2f8885b090520464218810a5f71fac3ec52f988ba149297bc7c925eb21bc429526f8df60eec93752f385f60b42978c6fb06520ee41bc470f913e1f3c37b870f0d220de296fd233112148f637d83a324dd480637d83a702e648041bd85ef24794ae626b8542a4e71bec0b98546a4e30404269926580fa0c7a900c3a7240120b644a883a9013224445088088e8715a49394481890220b43a188a30dee499495c44818dee120496f92710bce18ec6518cb10a861a3c26b871119520ed42a68adea5df1b5c31a870ca5db03cc06852eb88361652940c74d25014b7e65892df19894ba68fa92e785020dd2972c8a10fc14b8e17d83e6a5c3116c03f4713998a0ecc31e86f70e2632c496fd269192d1e0e4468782a4b7496c02f52dd816e400242dc85b112a202a96dc4d70a094b6637f83cf0e594b5e3548392a5ab18bc386485f90be17c2969c6430e4d4b4632382eea59f04ec84852cd8dca1c9a965c743112549a637c84670c4249a2964c29f0c1d4b1e37f829f079e194439786a907354b1606684a4a5871bfc14f83cf0ca20e4c354872ea583228441552818df2151c2a285e725014afe37b8712a57b20ec2b052bb840a158295cd23f18f91c7e31d871289031c7c240910f035646ea420c6430e591206240820515bd1c7e2408adf108233142408adf0e3e1ccc10283cf18062dfc95bc6f50c460bec38392b587ce4abe44988950fc5263691788088e3f1c7c2408adf0dfe1ccc39c82050c8643bc39786a903560e5238fc48115be1c7c4c68205032643ba91fc6db0e211d3637a889f11461d343a18891105a48fa4c6c48115be21061d68c7c8e931d24420471f8e660e844c68171198a120456f83cf0e3e300c10292b519621bd49578546a56b20ac416874d0e8620e43c58561039e)) (q (ReplayFast.packedGroup 6 0x478604b80d0846f08dc69191e126e24eac9d04ce7a4d2339a9d5c65122054ea6328872ca3c347849d3cd051a5634b468893a5a6fa339a9d1d22f0abd47868f08d230a964e86697939fa5de34ac9cecd2d2737228c96586bb27331c0c3118b90a3c347842ac53978c421c0a8f0ccf7046e348c9cb8d05086a106c69585410a6647829cbcaf30dca4a646888cd708d234ac9cacd2d27271aec939938fa4c61c12442c4ad11094df635d937b8c424c1c9a4d2630e054b5e07a80d4a4571f3c4184237846e304c6918af326924b5c9b8922b26f3193c88153719a5634142a0853323dd4b5e2558c13093234b457993711a5e0f2496b8d2aa6eb06ec2b053719a562bcc2a5814d1a0a1504688853309ae3ffc847855d038a20ec9a6d2870a894d2660984d119ee03d49a3c0b71fd94d0e3a4855ca68308147ea530789ae4b662338542846f08dc696459798262bcc393864f19ee02dc80080d501ae03c40138097221e051c86081b9212108de69586bb0dea348c36892d9046e304c31c856915e64c1c68d85cf0c3616c48f9854b19ee344405b846920061c0c06a889901e64bd42cb885ea60f4b6411b93070dca1c9c8f5864f268233da983c6c71a46304c31c8d2b0d7608dc96c854b19ee2bcc05b93470ad61b9437e84dd0d6e4d0c70c835d09da4c1c29453478c221c0c67388990f9e4dba9a1caf3182633dc05b85d700ea03547fd9341895a339a99fcfd503823ef2998d2c110724c96102855ea6470a0c2e9531788d2150a983c11d028d4bb608d8146a5b34b6469652eb88ce151a96ccd2b18262bcc96c8d2ea5af1aec96b45978b2e0adc8bb52d98d760f2469192d799ce4b4e31092a2846f0c5c11b52cd84f608e295cc64f0e4d2036406881f0a054a6e07980d4a45734bc1e4922aa4db0a2c42f44a18c02128211bc9b9046d452e8a5859323c144de89b8593232148fe1fa8432858b0b1442f522b87ba473a90cc037268d216e232885aa42718fc93648018df220028ffc6f5253547e637a9238a1d301449c745df803e43a22eec5df0bb947de37a921291431bdc8ff48958dba4baa447c6fd25ad223637d922a910b18dc8fb48838dfe4d2243ec6fb243121ee025932490f31bf499f487780aa4cc2438c281262d21be37c92b890db00ec98348658dea47e242ec6f7247d211e07c831e86fb1bec1be45778ace15da2cac5690b2908c601d8230846700ec119422f807608ba203c03d080d101601e8404881300f420440ab806e02aa053c037014d02a601b80a8815b00dc05641418096050209fc04b027d04f6025813c825700e409540b9809202e205ec049017902ee02480ba84a701341294251809a0942097c039025d102e01e840a84ab013412a412d807204b2094c0390251107e027841e8843013c210441d809e1072211c04f08451c4637b87108b2f15a42cb47a3912a1e8a421c895108d206e450885c9033228440d47c391421f0a00ac86500291fce43287f28ec321943b047b590ca1ed23b4c8650ed11ff643288188ff721943fe473d90fa1cf23f8c87d0fe11e7643e879c8ef721f43bd477190fa1dc23f5c87d0ff51f363f587cc8f831fac3e047a78fd61e9a3c7c7eb0f1d20864218820900f210c403478d90861e3242fc86f10bd215e437886c8feb221444147bd910a1ef23efc7df0fe91ffe3ef87fe906f20dc42b47b7906e1eda3cfc8370f3d1e5e41b87968e77223c39d47ef911e1fba3c2c88f0f091e6644687988d3721ec34d486390f21a6a430c8770d352176438869a8be3218c2f8475990c217c23abc85d0be1017e3ac805e8ea31d5c02f474f8ea2017a39fc74f00bd005639f80148e831d0400a473d8e7a005239dc73b00294a0e316856925051c7e37b871e86f31bec1bc43818df60e021bdc6fb06f50dfe37d837e8e0f1bd438352098dea48222a3c6f90a8d150e37c85428a8b1be42a245498df215222bcc5670af115ee2b3857a87f3015c1fc529d80ae4dea94bc05126f14a560299322a4bb1bf49a1525580a24bb2923c56d2681210637e8840a44b1bf496952078ca24b62881c6fd25991ec602a87b0a07f015492e4f5d8ad64a5a1aec05706b91d1e32987469bcb014c94e4c7b8dfe440a44fc27324a9167e13c859e90a70a14923425b80aa096a12ec05504b9097e02a825e84c70154131443380ae10ca21bc057086d10c602b8430885f015c217443580ae10d2395c6fd0e551ca637e87288e5b1bf439647278dfa1c9a397c6fd0e5d098602a82608477010c11d484d80aa481a1cdc6ff073508862b8822087fb15bc1fe40d380a2034a06bc05101ad16ae2b685aa8293014c0a4414b80a6052a0a7c053029d0536029814c81ab014406a40cf80a2033a068c05101a102c601f80b0828f014c0a345878ad6161a2c5c56b0b1516a62b685a88b4f15b42d345a58ada16922d1c56d0b4508e602182388483010c120423d808608f211fc043047d1046022841087271bfc1c943958dfe0e521cbc6ff072d0e6637f83988f531bd491245898ad616222c6c56b0b191c96028937c8e2b1bd49ba47018dea4dc22c2c043207d0a1e02a9294846f34b460982370c22339c5c8828b1a561aec6098d230c721bd468884670f521c0211bcd2d0e2a17f46918d050dba304c5798d2b0d761c9469783c92542227c450887f2722348c6098af31a5e) (q (ReplayFast.packedGroup 6 0x4dc1ab835b29e709f411d54f186460cfaa77c0fd24894b8602292e0a9db496c02f877d0ffe0504008841ca9d7023c05854e987ae03341ec54e78fea1bb2a72c8211111538e36985330a0553862ed87d0a9bf1b543698d08a9bb206c43f51f9865247e23d1c7a307c5536e4248576a9b31a441bc54d7850252e2a6ac10f0279433e06f80dd219d0d360b3834d06e9534e04580baa9a303ac0708fc6a99f18f414a870ea99b11247a354cb82ce0d6aa64c7970ea1531e03a807306e9531636886bb0dda221c44092f5259616542ed8702a98705841b954c1a7961c12a5fc07b06e548fe227923ea97b1b5c95093c729771fd445254b985c203cc18a54b7840a4afc9148560a96b057c0a654b381e20352a58c12b295f1dbc3bc54ad8c96183aa55c63d0fa152a60e28fcaa94f1ef41a047a38f461f8aa2fc3cf28bd529614f9468a94709bc92d54a1879e0a7c94c86a90735527e35d8704a93b0e541cb86a90c061ca2a4dc7610ee55266192837aa92f0a7c1cd5493a4b6524aa4ac6cf0e21223e1e7888ea92720a429d549186da435aa18c32328d94c660b9943081574c64055548f8c421c1a0a4c11b0291523634785e70a854ade1d892b6a9170c8c1b142d187620a2c168545d853e51749d954899152226c910548782e60e9c8fb548582760d8aa18c3a728615206a408d4ca9070ffc2979440a90312b46a0547f8c060e6aa3ec6cf28b151ee36586b6a8f3192c373842d0b4551de23085d8a8eb08b43628578878f0f1c42e5473864621d2a38c5ef07010f261e494709ad7186c6b554718c7a4afaa21c6d110e90dfea21837ea8df178c381546d845a0cfaa24c621289151ae32883cf0e5d50361ce832f281a519aa34c39d18f5404e0cc81932025519e1ce9446a8cb0cbc9c28c7aa8c704dc88354618d124e5aa2fc29f2532223c354945d833e0e6a939c46724e5516e952860ea8b31c0c3a28710a8af4e141cc542b8e561cb4354942aa8ab1b2470c54538bd6150aa28c24f06c1513e1cd819f0725513636d86d51c41512e12782cea893188c5d952f7a5ee0d82a23c32f072951163a68710a88717bc2a3526d8c7e49b2a20c6cb026e13e2a1fc2a5072d4bc614792f0a87b1fd437742d1816e18fc168543b8ea61d9aa1cc24f228550de05b863f26dd50d609d86e125b550ce194837aa86349041bd542f82c6053234dc7c10d3550b613b8260a857180c1c9488f8ca20a7c447542982ca13e2a13c077041d509617d83e2a847498c2a3542182d20dcaa0fc07309a550761978356a837057c0a354138c761c7c256941326dd50662f08702a82f1fd43e95415870e0f62a09c1c30ac1504619786b6a81f20b42af540d8732502e14f83dca6274c4c2615409906622a438854078d9e1aec6e453cd82664f32a02d2cb0e054e8e3608702a73714cc9d19306846f1ce411b4d2385462bce15292ac846f2bcc11b8d232736500e37186490e4d500631187029b9337242a185e10bce4ffe38193fd8e8a1c329fdd21f0e214fd614483809a47348c5798d1127ea4e6e6978d2b1a5a1b3c9cd93f9876a1c429fad3f51a594fde299855ea7eb152c9d2cd05274a34aa9f9c7030bb61c329f8d1fb0a86179c38653ef8826140a9f6c5ad0826168a9f2c8330a8916a62d185a90be619347ae93e504b5171641b85c4a7d71d1438153e98c9a168a9f3c21b04714f9610b8586a7c70fd421753e1a72e12b49a1d34311354f7e96f837aa7bb226c3a49324a7b7208443153d984f2176296ec1b92101348e67b82370ab2155437e86e30c92348c03b807b00fa10942d185ab08be11849ec825b25ba00b435081470a514f6611b86e30c9216ac9818af305ce083c10293a7a212440423f8fd4a5bb08dc2b693a69a4734b45798cf71a2215642aa82371a56192437186fd08d21aec6918c130c7e02dc96e93db1016122c20993d90b454f6e96587030c361b1c68d53d9846e16ac13c86c70bb14b765798cf7182602dc31f8d2b0d7608dc96e85a327b216aa96ec4690826122c96e880aa7b308dc2b68279274f096c10f84dd0d6d4e4e13c825a9a474a649c98cd699cf059c1b54597a50e150a11bc2371a46344467392ef1a5e165c9d35399880a1f7c02f4237846e34b296ed2cb273108de9d38d2b1a4608dc2a58d2f27364bba11bc5591a5608dc03e807b00ee0dcc96e53d7840a4f56886910109fe418a9e9c29f05ed4f464198862a79f025c06753cd822e051a9e5d2cb11014ef613e8372a73f046c9b8c161028d08de9de82371a564e7c69785971a0a4dc4299816d23dd165e57993790dca165a9e4c16d0a81165e9d58cf71826165c05b807301aa40029ded3bd1a5e4e7e9cf8d2299cf339c69653c78d7a4f162d886eca77b4ef49d353c3850a175a9dec23715e64ef469653c18fea20ba9dec54b19ee344423486e50dfa26e44db8d2b06da4e4c36593bd19ae151c1978171270a4efe1ce8398a77b20cc44d886517214eee3a8879f04a14ee617982f5053a097a9dbc503103e20ba9dac26b0ea54ece14f8392a7634d242a353af812e035a11bc237274d04d609a8356a75b041c9d0c141273b1ddc39f42379a4608dc0398d2b25ba34bc9ce92eea72b1b1c70c52dd95e64e549d593791826035496e8cf6a72b1b94579854b19ee344423493a125324e5466b53a199ee2bcc60980d5268d) (ReplayFast.packedGroup 6 0x4f8a91dc101247557d616f825d0052034aaf9c03d088a496aaf8c08b017157be1ef8ee89e473c8c2ad8f20abdb025c93f4e9f9d3e156c74e551d80a2018ca8e55ebabd6081458655eb8746081457c55e987520ebc1028ae4abcf037472e55e58cae3adaaf1c1532bab041c09e534b824a49fa766d5d51e62110c7a34ec19d824d2c76655e18ce6173a73bc15d02b239daaefc7730251577607195db810a029aaecc0ed01be3972a65c36d29960dca760c26f04d63b02aebc03d00763b1aaeac44b088e3caa77acef50e9d574e07180eb1c853bd63b7812e847b0d3c11e4ee39e8e156c7a84ed19da23bd41348ee29da309c41358ed0ab77114cadd55d19d76573e7a2855b1e9d573673b855b1ce9572e03d807d06e9572621e874eab8f15ac2b682850baa01ec1ba423d8ad615c411e55c58aea3acaae1c155027d3a26027804b1d11570635286b10ada15bc2948527092610c2adfc49929f156f626b8544ab7715b42b7850f086556e67a98f4b0ab63afaadbc457082156d622b95b381f6134aad8c0fb099508f613e823cab5f1b142ba833eab5b3ce47a784ff1d1d56ae41a92fb06f556a631786cf0fa1168602585a11f7954362f985fb05e5542610f83388b4301347ee85a1229a3fb2731c1632a1916860278ff90b42147c80045a1aa1256a4365804d1fba013c7fc8e631cc21682a84c15f02c63f54a848ffeab5304dc0278ff908a6113c03d86cb09f21374270814a90531fcc41445a1829600bc08f85a10865569e13b825eaa13013c7fc855b1ff6400422884932a12147c01794fd0295569610b8238a9c7135ca7155a3866a0a8c1c955a18b564e4c2d1559f8b1a09fc70c559d897212cc617559b8cde1994307559980a60144100543d875e2174a1e88a4ab2f0a140b48374ab2b1b6c3e85543aa8621faac9c1ed0ab156462b686e728f71374a3d558f90fe1bbaac6c6d909ae372234dc22d0d351a0e26b958a8d031a0c2f98680912b15a444a558b8e06498c98b55898c9e15449555587a80249d494255858da614ccac1c7032b034f2c375481b86461b8440d5375896611a431886150e062264448889b0f9e4b043a4848926ea151aabfc5950dd6104c2978522aafb10b4a3c956d0a5a16ac94a8279005a096aabdc451086955e610295778276417aabac161029955ce9e586eeaae3226442b8658aadf14bc293556d885a1b9c291556b88ca120aab4c27b0629559e376886b8fea21aaab2c6e70b454a1630c9284aac717243208678aac3190c88154bba9761f4234dd4f106461a6a120c27f0481557e191881aaabb116c208555ba62e5566419889b0e0d555e1d193552aab4cf41f1555386120f8aaa8c28f06f1553e1d1918eaa9b085c12d554b850a0dca579c6b527862bcc1cc5549a9ce2292aa3c5bd0af21bb4421c8431101551607f820eaa8747ec38654658dfe5192aa0c4c909a603d4254553f85920942a8dc14b023f047c08e86b68ed71ffc3b55127a24e1cfaa64c10702554f0e19a82a307314c562c98252a49f038c01b8159025e1dcc3b0925b000e02a28a6c16104ee0dc2893c7770f3204f412881b7056a033a333c0e3006e012c08387548cbf199c32f860e8f03189c2ea46c98d921632253c7ff0f01128625084a692a31924397486d8ea21ede3db830e8f230ecc1d283ab19b902b6056807b00fa0dcc8d145b78ab647ba056c0ad221e2544a0186550b6e47ac2ad91ef2a72150498a807900e60c7c8ba45b78caa16dca9e91748b6f02b48878209040e2544a01865506060c2c18491a3278646ec8f9836d06760d2c893803b0b6e453413b924f04be478c108804f0882532443645b7809a084c43685b72a361e42a9cd5390bad52fe03e94beaa7b040426951f180e615028a5d14b23e154ee03e953980f215029e4c281275747d41b9530588ba4f22905d23f09f102b690589510caa02b40b592f900ee01f4230820f262a54b498240ada416254432a95390ca202b43968309275554e68f591ef09721954a9c9175060630dc2998c30815b47ac25c82b52a5a06a4056553981fa0c7414091a2815b47ac7d484b3098202b43ad876329f640040789245234554b632883d30e594eae8ba831701fa47d41e9820ea417254432a80ff2a62193c396920b07a6083c03d84d2a4171954905830306124eaca9692f923dd54b622e91eea7572d942998b6ca60b0c748ba47758fbe1dd297cc16b0a8148660ad950a92a319549bc86e50e56254490c930501fe076c268845125f148668f5952d06120c0c9d59379243154de91995338fc20f9298ad1eb0cae47ca2dbc03b0b6e16bc98a521989662d8a4a8d10f2a6654b4184830d06160c0c9d59379040e47ac8dd84b3097212fc4a8921903663ea2a9ac16d06e554ce9bc95318caa1322a96d3ab2a5954be08d9294aa5b45d4a95c655062d54a62208752aa4f0f9495795258c2a548e3618702aa4304eca5a908eaa3f056c08384ff0281547617b8318aa371e6412954eb81de53aaa8cc1292a2f1dc43b3551582421adaa89c10702511ece3b887b28437086c11e55118a2a1502a87c5810bb1543628a814aaa17042409455098926147c217550790f654163bc95038ede04a2a80c75d0ec953fe09594af027d53f603984caa9f7020c05e54f9811e03bc06854f78fa2487e90f8378a95b4a94a5654f58d96)))) (q (q (ReplayFast.packedGroup 6 0x555ab86d5372865088614e825904415c2e12185a4ae1300bc0c55707879a5292a39c6d528e55c163739246ae0702dc7f5570180f201cc18a56ff81f202c2b7ec62510bd5bee140831487ef0fdc23856ada1be5ab483b56f980ea01cc1b956f7879e0a7c1cb569b969e2bdc1278acca92f0f3ca4b55478ad21b7c127969a8c27184caa34135a6e204d40a356f585020dcab79c7e911155bc6319865aaddb0f34b6e51558b5a088c2c34c6598ca5bb45f8442b80ae10ac0194c6586120bec63250dda2aa0f7c86e56ef80a601440ff56ed86062dc292ac2ef24aa0bdab75cf5d04bd5ba687e92950a59567eacf85d71c315b9eb7383ab075a2b32b73caf70762305a435d28510d65aaab72c37306b1218e079831e8b331b842b4841b0b32218c1af88210a115b8e06681fcadc31634acf8238a58b194c962527b853e0f341cd4597a4f6135c2cb88a290cf4a4c43347c9852a0ca412782cf86c20b3c92f87c8adbf16b432d56dd853e31ea061c0c309415b6e36d91fb24661f442f4923cadb316b417c8680adaf186c3608578acbf18ccb2f542388ce508c9b456d5a9960d52b69c03300ae5abab68c2850bb15b3e317830905c95b3617d828b26e55b2e1d19178ad930a549b492df24794dae12792f70b624daab63c703112248cc1d486db247a17a49f556a1912217a4b5056c58f521d141e456c38d8a5b062de96aaa763119c9d85567aace196ab5fc7a711394fae9f587d0ad7b548c96f887cad770c94aa856ab8daa1bb22ccc5690b31044626d8110aa4306dca9054ad8ada52b2a2bc6ff28ad57ae30a96aa800710fc001482782b6209aa8ec0672a3950f6367943cabd357a4af553858dfe4e121fdc05707f5216e30b885a9003119c4004829887e20a2b31c6152cc5597e30a965eac9b0384b2651dd8d9e4772b27c10f2c9d199e0aa8666aa731184a9c56b988ae132ab58c3292d615abe32496aeab2b18bcaca568788c25a1ab08c0e12c2157ee0ab95faabeb03ccafa56b782b204a298ac26b26294f1e36893c6800b09fc002569989325a62a87c27f2a1d585622d9614a6f31b949bc53d183d64f4244ac6371129558e3139562a9f7036ca7d56b584f608ea867c0e1219d534607694d0a8931854a24487b82a621ea43cc6e510f121de13a8876aa9b0a04423427384e655322d0c0490b4125463718950a7c7113c9f1529d88a24a721aec44f06b9227e021889ead67194c06682f6ad630a3c1dd8378ad5f1b8cad056ad837e3faab3fc3332cfd5aae9f59594ad531afc9ad56a7874a5554b0056a5a5f6227438256a3841a082c03f56a1a4660de2b4fc547099e1f42b4ec5db0bc653da985c281261520a60ab83ef09fe1024414853aad3721cc3e28360ac871b1c2c554ed88a2124c21a400588b6590a001c04f09fe53b400280030efa0502b4cc1f125ad5a5e02581570ea5515611c945504751fae1358575042608c23adc645063902f623f80e10ebe1d6c3f58763083a003c05e42e985420ba49c6569581ea1264b49c1eb23c15a462fc84a4ad1f194c251568d807a1fc43a9800b08095a2e301860d09515a260dd95f0ad0f19c42ec568581ea034a91dc2832475027604f809d0c1d5a0e3639656ad0303fc269567f866200cab3ec50f0aa959ee08084caacf31264b3bc0f5099559d6310846708ed59ce372925ca8231bfca0856718ca20f4c394566fa6d24f2c9e3566d86620ccc952566b830a060c93f566985b6599e07990e8accb119423b566386125004b30d2750cb9597e181865aa3e3114421842f580ee47c2176c2f50c060bb2b2ec899266a15eab2dc0f123c1477635d93fe9ffb3ff48f3847f23b9596632085a2aa0b041ca82551382a6544ab2bc6270b0d595603c8075041d540ea8187f8aa2b1d9caf8412382465452b29c08301b602a2b28c3ef08761012b08c08b2c21593e042803701d605540dc804b0e7e1d3c3bb87830eba04f409f817b02f2577405484d726aa1f6496c564d83925842b25c1dd041d56fe0f895beac9312740f094f8ac8f126407a80d0aa23058ca885645894e1082413c53b2a06209ab21c5810ba959062288493085d58fe0b5963eaa0f041c0a984fb2a0d58fe07881e1041d58f60738475015158ee04280a8ac731b942a59602ac6f10f420e5635850a01fab19c16b01e2083aaeac16b041d54160a995052ba958c60eb820eac5f020c06d80baac5b05ac07f81b7041d58ae39087329203058c2a048ff920223fc03f56298c9e1cb2b13c28506e958963b8812eac4711742a05529809e54a2b10c019004201fab0fc017003e01fa0a4c1e70291587622e961b81fe132ab0cc3f708211666439884f0b31585e14285d4812b0564a8540938126025430741498a260522b0ac5810821584e16480b8ab4b09ccad2561188fe02eab07c1c529a51d5601c8754ac1b00e40ad84490ea9582e0f493ce8293058c0a4560989ba14b2055c44301c211d404180ab0985581e22e84d2ac0b10ec1f7841d080a1fbc3fc56038c9e1cbab00c3a510f957fe35d8702a6f3152ca35530d8a964de2172c6db075e4c343e842db85b60b9430755fd83ce0522afdc4ff027d543e22d950eabf300ec0ab804b089a528a94bc49b252d509e0b5942725f108ce133821304654f4624e91e0800b1fec92d800508390446087811127a21522afbc44f093a) (ReplayFast.packedGroup 6 0xe04711970f17ed60de03a85d8af9f5f3cb8258358c3e16c4a3a8843278d60ce0ac8754b063314462f841b188950de3e79436afa30ca4be8936087ef026c1fb53ef8b5a4fbabb3c45d0995494637197668e4f1c9c928872a897b03a425e53ef8dc64fbcbb3582fa50e21ba283c04f0096141ac16c06f00860104036837306a560ae2e48588a46b033491a5829895a5992c13c83b0ab9609696f9360b04718c42598658a1fb1bf437286b70a5a43f40b1811f028d6086209852f2ead607e38193970c2a36aac0ec205221953fe08394feb0374874c0bc29506f14f7e9ef8704afdf1b9cbf757f1aa2640d21c0d3012fe2228c90e93550702605c943981b260e2edac0dc8a3303348749aa8bd0afff0fd42085471a43a4a1ca38438189f622943e383bb0e161b5419487332ffe04dc1b18381231e40ecb7c95130eda1ddc43d81b7040a49148784381914a1f1c1dd83290daa0d8c451921d26aa5ffc09b870b0e66605c27d837707b20f5c0db82b5303214e41c0817702ea04fc3bc877d0ede1da4a89904703c607d480c8faf041202e2c0cc8a3250e22943fa974b0d124b645db57ff8e161ccc45287c707761b54194837706da5ff41ec83d7056a0d8c8d1854d03da078c85990e304125ffac0bc8a3243a60569aa8bdab0271914251581188ba0bd4265580f8d2a4b62b71c54d2dc5603634492d8b01712cc32e58098972185c32e58078c2e2edabbec63b2df955ae256956aae3f1904bbe424d849a5c7aa70c88110fe4b2c8fd94e0a8b71914a2d571380765c4c1194369809a012c1b45471a8e21522b9ac6212e6960162a6956cb0071afcb55520d88ce4832b4fc5330ddd0e061c085e90bde5a7ac00cb3f0276376abffc10f036e463c8d1855303ea13ec7f695c31ade57c2bfec36d231d08c61098230aff714cc2ae57f9889a1d4abfbc64705e15fd61ae84f8afe7183417857f18daa1aecbc747b581d21ed2b58d6b125f622ac98042318f3e1e5c12993c704615fbe216852cafdb18ec650578f86520eecbc757eb8dce19342d257e98c82169abe7c2432f9d172e9f185a6884b172c3738641084a168abf3c41309055f9657e947916095f8e0bf80c703f94faeb4e93eaaacb1934ab257e186520e02befc11d029d1c263848378af771904bdd57dd84860d82b85c6490dc65c2abedc7bd067d5f6621585aaafaf185438157d58502495abe9c42707f9529ea538896afa3093c3e997cf8f8e0d82be6c46527db19649f68482af9701d406093b8a8a7225c44888752582514a2ccc6370b315f2608f814eaf8f4874965946f06f15eee31397baaf8b117c26555eb8c5e57aabe1c2952f715bf623296fc855f0aac157885eaf831b3c96a4343864a0d0aa7bc3bf0c7a0a54a7b57bf819a194c96297bd8c1a0bcabddc5c90cf55ee631f846525255cce2349732af6f18f48ee57b58c4e3862a70d4e10e055ece31d870cae3715a4b8d57b18b6251d2449c28f0c46224abd7d443112d57d613a95f4af5b02740da57ab81e2034290dc3a924355ea637286b6af4f18ecbc457a58d9e228286ed0dd23115e8e1a486b6af371cacbcd872ea8970a2c17d944aaf43010c020835aad8f188cb63579fa55e5d0abcec2fb2aad55be1b1974b027255babcdc6430e715e6609c8526af2f10b4373864b2b4152ae1d994aaaf2b0e6c354872e85a30bec16852918ad218e41279290af271724a3c5791819a0bb2bc7d69d2d8d5e36317861527d51e8eb6682fb0f455e2e06380a0ad4b07fc0fd809701a521f6b52887ca593191c96457898c464faabc3c27506295e162b484692e355e0e37e865125913ffe7ff81bf211d5e062a7872aaeff4abc1f2577d8b9219f2bbdc6e50a9e4aaabbcc32f073a4ecabbbd3cb2e955dd60fb872103f152c6083815329615daebb58b88aee70f4cbb8c5512c055dbea0b974aaedb0becb53576b95465d345ae5769ae96557c43f53b3879e4ecaaafc6d52abd537637d83290daa5374ba557678c92168abb2c4ab09415d3637286512e995d8e2a7872eaec315444a8575d86065d72bafc7f52e955d362a7974caebb18cc32e575b808a010c2c6575987a25cfababc6e50a455d561029753875a0f92ba8c0f121d15d3e328974d87a61cbaba5c6d50ddd14ae18186330a555d2604180bd888602f4b1e5073ad5a0eb439090d71fce06fc83946138c46500417d828b0c262262ba3c5690c6e11a442f54438ad2510aba2c6270cfa317662e8586a3f30e8c8fc574387565092ba0c16125cd5cfe0c09466a4731bd41d183290dc248e234bd2330bdb17b434b8378ae7b1fbc40a44078aea101a9dfc32f277d52163709484ae770f341cb5739865e49eab9bd2df28015cd6232885e8f6b0c3c3da877cae6718fc42f573180aa015c2d551f98daa47e2b97cbd705f6314ab96c46708f1554ea0092af2aa55cae09c8366897b12f4071865d0bce11e2a58d4b102795ca6084812aae4f16d436886ec97372e745d1947917355c9660e8c1f28f23092942c5b525095c562b4971486fb0e9414a837cae474d54a0b96aaae431b442ca5433874650cab8fc0150ef95c762b4863710bd5c6e31b9292a6af15242f7837c8c271e9415945798c3208b42de86130af21a449ab57198b5a5aaab8bc3a522b521ae31685b510d55c5636e8874ae271e5c3a057118c921b8c2d2570f8612)) (q (ReplayFast.packedGroup 6 0xa3c1d4870f8e1e1f44345921e8fa31f44342870e87770eecaca53a38c3a4e8a3acc5670c3a11943ac58ab906622a441a98a9a5f661d2c53c27f0475629619a82a30735628e361979eb1434abc3d443578d960d6c1ab827d2841627e83d81bf1fdd627694c8316a5230a2c17d92908e8718dc3a1589b88d2151a165c27313c50b1616582c4a81350242a358998caa1cdab50c6990d1e1a241d493ebad3a4facb508702b12f06049df56e58d9601bc021804100da5b92c4ac235113e16acc2d85a4953f0c2454f5893a5be605a7e8d0ed1fa2072c82e58918a9e1ce4a01588f8caa1ce2c35c17330d52c1630d8b04b11b4abcbaa588b8e724c3299ed355267a5d52971d401255e4b8a9c8c6d32721568632095a0b0fb159cc3e57c38df65f0aabfc6d12afd59ee33c967b0cf5621ec438560af0f03cc16f9786acb7074cb2d588981aa3f4ac43c82d26d162166b383811a29539e36794e7112d5e9e1d797a6b107191424f53f1a5824fc2c40cd2d070235e2c3fd2151b3d61f630f926cb0f7109c24f53f98d9e4fe2c3cc6cf07521c42c3bc3af10b961d61d494d8b0e718f41d992beb0e31d1495f586f875e4a844ef54d9a57e1c442f494d8b0db0a54b99586b8a8a1a6498c586980f6083ac33c5d50d0161962d78b4cb0c718bc95f58618aa24ae2c2fc4b32eb9617610292b6af1f1b6cbc7579faf3e5002a67c3bf299d0df61be92df2bfd616e22a827f0bb1521e44d9486aafb192cabe58598cd2183a9b3d3670ed950deb8092fca46350dc41f4d75875e463a6b9c0f1019d35c6be08d61897248c269fc45308653356102921693bf277c6b04b05895a61624efc9df160a34fc66a8d751ae21b3c6b9926927f152260d284f8a6931884347868526924b626abd26929121c44419868f25b1352e41d8839250e47ec96c868f0e2133566b88d3f30ba277c58282051a7e616c9838d570dca4b6434c868f09aa4c942b0852f095a352c2a596390a4e0e846b981392412225c3e3836319a9616e419889b30b5617641d92cb30b748246b958598d821c0cc2bc82d0ac1615607e831eb0a7526ca895851812e062ac27c6c722a9613623f908aac6b117cb1a584ba00206fc84857e78d7e1bb2bb2c55d08265d924f2c5332405277e6b98cd51ae21aec4ef8d570a665d2c44092cb0e06188469f49e18d9e1c324efcd731a7e27844ef8465095a27946ba854f1ae21aec9048cd51132225c36a87cf0fea1bbc2978c8989ba2e8ebf3975693cb27849468d6093c71b1c2c349e19ae6137466a8d4b0a9a27844f28ba31aea1bf43729639074235c436a86bb13c63584c268899112e20143e387f50dde14bc293984b027205140f784ab06c634fc19083230c425cb464480a326fe51eac26d2091a7d612e66a8d4b174635d4372854d1ae21b54b1c83a10dfa35cc26e85270272076cae88d3f2412225c3e3836306420c8ca3d8c889747335436d8d7313be0ebc3e888a325962e8a959d2cb0e0d30963448702974721945d149df8bb6277c612863d0c7e35d46a5854f0dca58e46b88cd5074235cc36a86bb1ac21c0c44b88910f8e1fd4960974b0a5e1374293813906c61a6496c8d3e93c71aec0f28d3f2412225c3fa974b0a5e4aca4efcd6113be05c4ba68d750bce3354267c3af0a8e133c42e49dfae9a35d431d8d4b1a7e0334ba68d7519aa1b6c1d78d6109f61c44451928725b21a2434c84db1ae2525445587e911521d2445287f50f8e1b3c6ab89e313be06dc2a68cd5287a5aac1b083630a7214dc1358139027e07e43be820324b6158407683e885af09d410e82d704b5599e04180b88eb703ccb33875b01a9612622c804500a203cc98551558d7e1ef43fa94f122aa600ac23c3df231d5e2e14f978ab08b060493d584384ea0bdac1ec0150f1205e2b9dc29f03025ceabedc6cb06b55f1e3d4822d2fb6225ab64c39d026e5076365941c9c3b135c98b4c5d888a1124b3a473ba64e57722e2c6272f76172462e43699c3a1aec39d838106521b541d1973728de60e43e287e311020da41b1836107ca0f8cb55815501d209a42268c650caa24c45b887512d925f442e2579d8e66463a9efc1070ea9387639d838118d65e745fb47b58b5a600a39dce1d0e761aecb9b8655056a0e04c1e86bb2e6e0e8c19486d509f647e49ef97c7022a1f143f1836306c20f941f181b92b8609a43da5737ae6e4d52c20c46710bd5d7e299974aa5cb14ccbaf4e1d8e76191c1c086d51c3a4b9435e8df31c26189c5fb955726aa0be43e987f50e6619ec299981f8b5a1bc2972ce1d0e76191c1c08df325ca0e04c0f85670a66537270ec3811c3a1a245fb93550fae382c41992d91b6160fe1ff852f09aa5102c1ecbd317ba60ee26b9238b03f135c705570f86da0e7c8c1473bae1e1aec1c0981f112e224444e87c70fea48cc3f486bb07020ca436a83a32e965aac8fc943326aa48f41f183e506d20d840ae844d022a2fc44988bdd011a0854134830d0e9e136439d58398d765d2c440946fa43a4b2ca37923caf9f4f2c9b457b18c3e5ec2bc2c6f92f094b2637f92c8ac9b022cb26571f8c4e5c7abc0c6e52f0151d630f9474ae47493403f80510941449e02691269c3b0e04b8786471c3a4b9670986270e662fdcaab92e52e453876b87838117ee0e8c1c086d506525c8c9aa85ad0b621f4cbe78e1cae1f) (q (ReplayFast.packedGroup 6 0x21ec0a081b706be3c74c8a99251dd510c62b6856f0872105cc718f3108823ca421884931e5d094676b95c91d0e054caf0804d00721a9435986ab0ada1a7c766825100f605b40b48f2d1d66038c3a78417087e570493f4ecd8eca01dc06c874f082e03d407f8e591d6606fcb3344178ad615b476642519dae572474381532bc2041c0268779007217f430382511dd6644472c84171e3a0bbc1af95e3036e071c9e78e9a882f644472c80e50e9e10e43bc86a50d661aac2b6869f29ae04fc27d83fb1e5e3ca40fa843d082e105479584991649644607287652cce535ec888f2e84a35724743876504a2396406d99132ccd094612894d71e39094676b95c91d0e57843cd835f04a2084caeb8ec6ab935724c8b8eeaab93647478e81611dae013401c85fd0c0e15b42b782f904d2648417881ef324e648c03b80c501e203d42188eb31e563ca40ac95c8b2470584c8e8f1d0c0e17f417c992105e207bcc938ed704d2013401c856b0ada64a47598159324564a60b0991d1e3a181c2fe82f932420bc40f7820eb24f0364c92c0e9041e3acac90d91d1e3a648406c80e501d2037c71f8eb31cb2023c0ed80ceb2433b5c134991d1e3a3b5c02680390ad615b4c9099238e9e10e4c7796171e616486303815902b63acc79681db2a5e0f549df836cb23f01d41b94ecdac2e3b32c8ec127322e3bac79783df1d660584358869f03ba053428984f8b23715ac2b686550cae173c798591983b2083ac8bc1612de95786134826b1dd657847985911836e64441078e59037e3acac88c1b7041e3acc07481b90e9e3a6cb4a8f2b27a26442c8ac1b73226396407982e12c163a6c0dc92451d65644e0db81bf29de3acaaebc5710ad653ca9ddc04d1d8e575c10993bab22310f479458ef887263bc22098d91e5157862b5856d2bc23ccac87c1a71e21643679580e71c7e53ac0708e58b2170564095527f87f63ca20bfc17f24fd64261d78c04b20f1b143618be4b1fb03740748e54b17309e4c5c4e4fb1fa06e40dd8e4eb20b17f4303990380a2015417b465b8cb649d4beb5901875a0e8c5864f239e463ac2c7fc56d0ae209d412f58fd9d0607147294709851e1c22c7dc1ef02491f2636f8639076e1f22c7ad8f51e6963cec798eb4b1f315ac2b78410a99b5334226844b1e815336a668f50b1ef15ac2b795b6b1eb3d1c2c98edcb1e73aa42c98ebcb1d763ac7ad58f184fa54d2b2ec61b0d8259749b458ef888e113479658ed8ada15c4ad358eb9dca164c79e4ecf9eb63ccc2ba8eceb1d3571475e58d18c0e1accc6858e783da0e62c72c46131c1638e14298b8b1c30a0caca58df8d621a7c27c58dd9c623aac1568ea6acdf1b44b374e819d0239440df8e94b1b70e6c1cf58d98ada15bc28a8432b1af0e841f258d5a6be4da2c69d45d073d6346b358398ab8b57147534ef780e201a435286b10d661aac34f81a503264e1a725cecf1dee0ab472558cf8d4a1ac435986ab0d3e076c0ea9386b19b064c1cc58cb8cae3bdac64c56b0ae25ad2af2cebd2bca3aaa39dceb31c7e3a6c07181590e75631e0ac80e30ea6496c3af8773014e631600696b6b18711f406a55ed823657b22e9c4610ba562fe22e84d0b173117caca58b7998e32e42d88cbcaf4317ec301867aa8cb1b2cbd09464a61f1174987586b8c4657fabecd16f224a0ab47d256918be65a42b74c2fb0612258aa73d4a70e05531626b9406a75316b4bda49cba3d6478c23f900080c327f44ed806113953586032806914021502030c06100ae01442978d610942273c97bc4ad0a21358629784ab0a21280637284dd1bd11446997982680c314bc97b89cf13fa276c4e5934900c2193c6b08a0080c34bdc4e789fd13b6272c02a8021003e0184011926927522244960930713ae152c28897d91402518697789dea75348244fa532fa50e4b2ca3092d89ac318ac322870d1ac227b297bc9f525ee1aec4fe52f78a5e27f49f089caa5e718ec4f052c580ca01a42a052a98c921b8cb98448f8c8a17e424786789f174b14954449f88a6117424f4e218c2a1aeca7395fe9c3f3e2c7ca827704b5385614592f29c031b6c1d793529bd3014c02b852c9b9b28b451580329aef16c4a624d2b8d525ba265fc3df23512fb619483a30dc2093c3a1d2f70e852d461698e0090ab11a4437932f0e850b4e5f682d3197e387c3d48891113a4b043f487391b9a35dc42a8b51040a5d4c69548559bd20f4442a872a9aef387c39c8d77073e61ac8dd8de916a1318637c955b0d2a5cca169ce1f17da0b4c6bb8dcd2ef25d64630985d16a1373671098b727510b4e5f68e1f317e0b4c70f8bed317e37345a883b91a55373670f8bed317e0e841478623317222449608de912a23854bc28dcd3183193c39c872cb17f0a3cc5c889124660de41948d2aa75338849d48745317137a62a785511bd238746e642d387523882166c2d30bd20b32c5ed2c10d2a4c5a245c469091562e6c5c8706b177135c2cc58b98c462fb2c5bc3af1a554ea642e8d2a90ab34ac3728de912a2385439693a90c56193c6308dcd0756093c3a188550e964ce45f658b588a210cac59c68b0e051d0e36e8742b1631b7cbe855098ada1b9c216864b2fde1adc2d5811f2a1162be23780c9095162b61d291628d2f1bec381889911221a5cc36528f8ace186c9479368ab2b15b42b585d48fa3) (ReplayFast.packedGroup 6 0xa1e07595e682fb19f439c41518cee1ce2085c151016a63dc276810b1c4e06a40d298f900f601f422794cd01e2014402285710ade05f4107803303be07640f080c71d1256b41438ee11c8e3d147a78e8f1eaa3c9473c826b06be00dc073815b2759042e0a8810b016a06a4c7c807700f63bdc10781dd1cbd389e79480b48f3715ac2b6879a82a302d40858e530ad615bcaae98f709ea0542492c3a913bd054675e8eb70896399ca758e3101ce0544492815b1d5a612475c49259c4e3a9c1288ea90426013475e826f007601143a7876f124a542c74a492584a23aa407980510ae215bc04b95ed00663a0c082912706be3a6c75841519d6e53ac71880e71cce3af42258e271d4e09bc01d8051008a17f42fa95e50cfa637449281512bda3c747414151924a38c47338e952bb61d7c3a9815102a6056c7418eb908b215042898eba9c4f575c7564c41850a495a0bec0510d621acc107817d03b2049243bc6a50d62083c0f081d90a5905fe2fe856b0bea15b42e798e10cfd042e05a810b02fe02d443b856d08fa0d7477580b30ad615bc0d484111dee01dc03d964a987b054ca7f417d82fa083a43bd8f7016905fe2b6847d06ba3ad423f8e26821702d4085817f0b5e3ad20bfc0b50ad615bcadb887682fb05f40bf4877816a15ac2b7955d034a06a4059887701c20124022856b0ade1044034807d08b2064c0d58ecb26fd16be2b5856f0b5d21de2b5856f1e6a16be2278410821702d40858e27034a3ca4c7b8f470882181420985fd0166128c303856d10ee3c842d798ff31ea3b7417b82c9187d16be7908f47016617f4303856b0bea15b433e8eef05e60b0c61e8c3f0b5e310243bce750c0a17f405984a30ada15c4795887731ea3c042b68a2901fa01140d498cf24893cae7a3804901663bbcaec82711e0213b47a0815b1e3a1d54745810503b64dc278ec15327bd370e2b5856d1b85389ec7b8eb69b8719d4991410b9e3a02d42558605082617f405984a31e5215ac2b685710ade104403e810b1e56370a085c56b0ade02d42558605082617f405984a31e3a104403e84f51cce13b47948ebd1d72389c07080490ada15c40858dcb1e57097cc79410b82b600e421e86c126d2597444b826f2c1a017c008810d02161ffc20f97152c6d3ca62b5856f2ab93c7605a86050166038402480450c0e15ac2b8856f035213b40c981ab034a0284208806900fa116c0198ecb820a15ac2b68571047639bc78e8ecb2c1a097c7604f1d9e263c54137960c9e231c842ac4eff9eb6632c7a54eeb9e8a11fc79c4ed7aa02029a766c45331b13ace35286b11d0f014c02b85289ce3019c03495949cb3152c399485386be250205ac0b51ce206c4788479b8ce2173a39dc56d0ade62d2211c75d2bb5094613a82df050d02d605a8efe8283021407280a6816b3ccc09386b10d3e13e41288eb302b200e439d8eeb01d215b40a088531e6209c43cd8e591d0e63bc02f87ff02c202d43ae84230ede1174c6c85411e5213ec09484cb002211f420e4e59816a1dbca894e3f84e254a2211c0fb01ea38fc72c84231d8f020c05342518326094274dc2e12c151cee763814084a3094405a8e9b02121dbc0964251816a1d7474d873b1c7e3b341288eea9d9b039421195da84a30944759833b02d24b9a763c28102020c7c33b8f328e77643c39d479b809a63b476b473b9d66094674d80b503371dbc04a4141824e00e435886b30ae215bcc768ed7009a64341288eeb04d21e6c759815907be3c740cd82b5057e39640288ec7028200fc077808f006663ec06741419d8e1e6cc768ed704a23bac134804d028200e471f84230e753b1e1288eeb31da3b5c01c804d016a6434134879b1d6605641ef8f1d03360afc72c8051056a1dbc2b8856f2c16025c0358033020a5ada0cdcf2b323605043a9876710da108c7888e3f033653ac74d96891cb11e6e1288eeb016a64343ae879b035238fa3cdc4232bb6064c74d44238ad615c415694f31d8d094621182511d65108e2118e590f3638fc04180b531da3b5cc86804d02823cac3ae803902b26324763965304ce1d4c3b38f2d03863b3478e4f2d895a02ea766c1b7322a06ec743939f1d351e6e2118e59050263b476b990d009a050401c856b0ae25ad407c8ec704ce3c440cd83151d360ad404581a71d6605640dd87530ece02e2218c1093215108ec768ed7321a108c0a082511d660564763826701e60a0418a94b9056a3c749dd835f322e3a1a211c281082f15ac2b8823a84a306ac78841418872105a05ad8ed00723b5c02695c91d0e054caf084310e9e02d47668f2a816b094476b95c91d0e054caf08039009a10c43a780d9020e02d40a08e3f01ca038c3cd40b5856a03643bc87f908ba114422f8f2d1e523cc4afd84ff0b2606dc05a842331863962128ced72b923a1c0a995e100720134218874f01b23b341288f2a9d9b03b4075879b9dd63acc1fdc281284109461288e3f2b9210c47438ed70f361fe40a0845d08a2117c7968f291e6213fc009d3150b26004c2104141807e3b5cae48e8702a6578401c804d0ef210c43a78107024e1a9435886b30d5615b434f81411e5a57041fd8f292a3e57ec1af8f1d322a3bac07480df1d663964028808f031e4d2a0a0ced72b923a1c0a995e1007201343bc84310e9e05b40a084fb0a8105060b6810702a6))))) (q (q (q (ReplayFast.packedGroup 6 0x289c05e89b107020f1c4ee874711c502f605e8a1b017a22dc5468a9515321aec4609397119b225c3fa86ed0daa270a460c06d00d6010c022806f00e216b42de9643262122de05e8a99017a22dc4ff8992916f02f454a884d14ee1af449989c306465f1a426c043008a1b1c313858c85a7188495940bd817a0b4c426977311e202f4169884d2ee622dc26e88dd11b2391447c48b78082011445b80bd05a62134bb984f90d721b2c36388c111c623e430d8703112e1fd4466920511b12336bb9806d0032152c0a38526916f0b4c4269773017a01b4038852f0a824de446688c7307223e2426c06d00820114038884c85a7010c0228a4f116e234426e897b149228bc52e8e1d106220cc42b889b26d229bcb21858d0b5a1844313982305a525ee52788d109ba25ec50f8a2326fa280a4bdca4f11a2135426e86bb0e0a225c44887f525824c5c5418a3891a322dc52780bd00da0104022807109f214bc2a0974d11e2235435d93e111a122de52780bd0d721b2c36388b72e9a25ec5248a2f14de297430d868292f722dcba6897b14ae289c51e8e330d0525ee9b488970fea25ec50f8a838a661b4c377497b8c3601b4038854100de0dd44bd89190d06245a4bdc04312f625f451c822d0a66446a4bdc61b2b1625ec34c97c6916f237446a88c111c6186cac586992f8e22da527c0bd003a01c447c8a3315225d342178a4f0a661b4c5308e1d105e207c3fa94e308362a0cc0f92509caf4bfc9834e5589aa4cea4bdc97912f6392626b955a9c8b02f47228865116d391605e889125824c1c4684e418c2a1c1a05ec1b700da01ac10780bc8ce718849d840bd8ce660b43658041008a5b9435a84f9033e081403680710a8201bc1b981b70032051c15a80bd21bd38f60e2905e817b13ec0db806b007e005c02280710a96143c06884cb1f9a38f47e481c501163dbc82d80bd20b138f684d8fbf213a5d247bb4e3988ea594a339c1b70ce60064020803f002e062c1cf81b49c6f0814871467380da010402280710ce651ac426c69d0d4e1b942a084f88ce70f3c020804528ba1a8c9a786a925320f3c14f865100da01ac00b806f00e215042a5850f01a24954179884d24a219cc39c4e35a12e52a482a4545ab561512118c267046138ce30d8623123938b635d95848e13188c3844e298106036c76b966693ff2a544e196e506d20cbc4ff47a18ace4a4c3d093729b874f2c379487780aa0144306860105ed129e22797fe87f7061c19b927a850f152cab640b5a8f2277a047c08f00ba02d40d98eae816b06a4047c05d001a0ffc358869f011e039405a828729123aaa143c877016a0a1c39d805d001a0ffc2b5856d1b8638a4c7f83fb1d063ae475e98f31d6a13fc2534e2990ee054478442878d4a1ac4143852890ef02d404780db01ce017406c800d07fe1ac434f8eb71cba50a410781e11e8902d604780e501ce017405a8eb71dde05acb7a808f01ce3c0405ace292c3a02d404780e501b6395424c8ef2816b023c06d80d91c5221dc2b780b490ef0fec72b816b08ba21dc97c4e2988ba023c07280db00ba03647298eab1c52126426886771d7d38a602e8eba894f377cc6495c4850f1144ae04251801a0ffcc6f408f80ba38c40d58e3a80bb017400680e301ba38dc04795d31c52370c1288e491c6a15bc72083ef0b260a1c7168e8b1c5e043c0dc8e331c72108425395c29c7315bc72084ff09e23912719c08f01c60a1c716805d2ba603747148e3704a238d46e18e490ade39042c98e8b1c5e06e4719800d07de014406c8e2b1c7a13fc722845d261638e2745d6951c8d38f6b22887a850f038c0478e372ba6370c72480dd1c52094471a856f1c82164c71980512bda0a1a719c00d0ad615b40218a690aea38ca143c0e3011e38bc71b98c9011e038c71b80dd1c52094471a8e33001a574c6e18e490aea15bc72085930ad615b41438e3d037a2d0c0f88e46850f0b84b4c8e46811f3a2c04782869d1703740478e371cae398433b954c8adf12542b6856f23e1023e04780d90161370e22f8dc29cef0fbc20e4e37b1fa53ac71b4e758ff61dca72fc75d0ede3b2a05ad5bb1cbd003605a84ed0019390e07180951adf526cb1d45af887a496a085c44124b5003605a8f291d6200340858f5104d663b476f410b801a16bc13580b531ee042c6b7855b1db935bec768eb08fff35bcaf145af816a63dc771810a802303cc74d400d8b5e02d4c7b94cd021615b4ae78e431c8a003491f851f09ea3a3433395cc801b3ac47218e8f0b5e391405a98f7299a3a7479b810b016a63dcae78f4101d615ac2b7841109ea01ec73b95cd0e9e017c3338ea90eba1ffc3aa8e8d1d3e003400895fd015213ec25696369c87042c05a98f70b5e3d040758eb1299a15ac2b784f51cee5734208844f1d3a3aa40ce8e9e8b5f042c104810b0ab63ac405a98f7299a16bc74e815d1db200e43a7805f0ede1ffc73a8ea91d3e3a2c0ce8e429d173cd4b5b8667025e0044745833b08424534c7a4ed9821602d4c7b84f52b993b2ec6280a89d1f00e401d80371d1e38aa74ed8ed1c4d39d627d810b02ba02d4c7b8f35009e13fc7a28e8b02c257f474e8ea909ea39d22d7c5af01693ac605a810b31ee3c0c2ad8f009d5304243aa4ea7850a4b82747ce33047a38e2744c1bb2c2138de07480e31c6d389e027804d1db1) (ReplayFast.packedGroup 6 0x1644b5892d0f43016402182fb045a4d1488847318a66467a387c2b900b225bc2d685b12e22257a30fc0592dd20c0c48146138d8a51b22c4c61f0f410f1602180452eb6162c30896de877f58943af42b9877e0f14bd282b915210f1615c892c877f01644b582b980b20ae41df889123f6252c95389a0877f0ae41df97d70d76284215cc3bf0c2a0ae444c8706857301ac03883bf0caa134c01f84b90e161cc47d2804523a611cc02191251e9218bc1e286150dee016442b885f0cb219742d685752c8629bc4ae82b92b510f1625c861500b2010c02288a71146215c96586590cba4e8c2d6964312ba0bf448e43bf877e2d4435d86cf00b2258c31e870f27fa4e5a1dfc84d077e210c3878059078a24e4481895d0f52226499a94750b5a2564946937b129e2554a3c89672f62257a1e2c3c5123a4da444891fb254e24221e2c3bf10860f142c487a9112247ec95389b0878b0a2c31e870f0dee4da4947889911224cd48fd92a70c2611cc5f48972877f0164426873d077e240c4ae89450d825b1c49e43bf8e1e213439e86210c7a0f1448e89dd05160efa1e2c70f0e7a188436083c5299e24321e2c6c10ace1884449899b0db60f1490689d8916f1b3c37748438d821b0c2c4470f908624421dfc3bf0e1d210e311805914225edc4a547658d761b0c4c54589909a2602201c62700860114c1543c1a5aa1d14beb4371a46647ec1e094d8864f052c0ff42abb1564b6205ec04b1e390296313858880b3016420182ab017a26841c089c90e7a25dc50b83230d7a5f1c48840598556100c3b285b10b5a210c02c80a5017a1cf44d9838113bd0296365806d0082011403894790a8213e435a96e480b3016442188b712fa100c1558765017a1b3c90488970f7a16c42d686bd014a51e4490943113650296037806d06e2482444b87f50b8216fc35e801902960294b4f8916814b08b490488970fea1af4020803f006a010cbe38f8720361bbc8328323064e02940a9853300964e8245bc05914c1210e15584030eca01ac03884cb1086100c02c80bd14c2482444891fb25e6269439e83811399210e05e806d008601bc42188b7125a28cc11684ad06e2446245bc0bd2412226444b8891266a1ef48fd92f312262fa44d283232b5d210e4bc898f25e61d14904476580b2100c15580bd123226b41c089d90e7a25f4a3a884330051cf619796e480b3119c155861d0806159c05e86f7056a00d445b88c1118e14dc29c8a330c7612b497988a7114622a440287cf10be4a1c3a492232cca120c244808725b2151c90b80e30802013cb4484db0ece1d9439e87530eba0a3402c48c7918202f420188b71466485491492f2918322dc05e82ab08061af4367806d0082011403888c1118e0e843888d4b11a2229c45288a3079a4cd43de87f5250e4b6426a88dd0b5a16c446a84f90a5e15042af9479040a239a46ac8d9286226fa463c8c1116e119c15584030d7a02f436788c711a223542d686ed017a100c36782ab0e1601b4020804500e2221c440887f11124cd494393f10e9251d42a384d502e2236427c852f0a82157c10196e32bd1235646888c1017a0aac20188b70d7a1b3c47892d927e220cc43f88a925de23e4b4f88d491e302f420186cf0556135426b88d511e225ec97788f892f7229c45293350fea237247cc925017923c620182ab017a16c449248d1918202f41558403116e1b3c38888a7114a228c99a87f5250e487496c930709aa1a6446e85ad0b62235446848dd8d7a010402294750dd614bc27c88d98d96263a46ac0bd28f2274c1c089a891a355444ef48c7817a100c36788d1118e1c42468c29f017a119c15584030d7a1b3c0208045114a228c3fa928725b2151c26a817107361a8c27c852f0ddd231e45b80bd075e26fa460c92d116f02f415584030d7a4a349bd9269265e4bbc44088b712260aac20186bd1242245ca3c9719121122de15580bd284605c420194070d3249a494688b71182235446389cd07022692463c4032412225c3de8899266a0aac05e927b0d460cbc46c89792b5e2fa2460c0bd078e269245bc2ab017a187420186cf0d7a51641d09407116e02f41da83af118d22de155942302e2135405e926925de100c35e937b116e5a8405e89df13a66014297943d133522de066806d00820114038829f24f60e5c35184f9035615042a681fc88070aac05e8a1115221b049b4889911224cd496091fb1252100c2568a2f14ba4dec94092ef149205c453f9479137616b498083c728ea27c447897391315100e05e870b0e6602f41558a9114224da444892c111324cd4360861d0082010c45b857b203a100c52e937b250214440848826916f0aac4948a9114224da444d874911224b04116898b0d96297472a92d88557230405e870b0dee01ac01f8043008a01c445b8a6f14221b1c2c6884d0e6218445a884d3055624a245bc0bd11821c2c0358043008a01c445b86c70b1a2134398861109a6234450b8911141a1aeca00889123f65f02468c6f7007e010c02288d111b22a24155c62f09723e9489291d31e92196423982ab10cd23663678041008a1aec904889711221fd496086eb272214bc27c84d509ba4b6451c48d1925a248c904862f097255c2460c5ad008a010cb218a6f116f282453980bd2412224444e91fb0fd222dc17c89b1075e0f8a45bc0bd25e6)) (q (ReplayFast.packedGroup 6 0x19660dc813e883b1da43fd80bb001e107230fc1072bf516561f7843b081115de0ee81468a2b00dc06d873e81a31254068450da53a566a266c6ff065e5642201c41b29c50f163698631083616d42ca885109050df60668653079a4f4a1adc0090ca61b9c21685ab246a62bc12c92a527060514296433d81c658ea196c1630a1a1502195c63110ae1f3c25797cc86331fd43e386d530060d842d6970a857312e498392c110725fea15bc22d0d8a225c3de935a845f0c8c309422bb08e438a0f2c445080902960f2939e80df00eca5140598d960ccc1ad404582ae04fa021c2a101960282020c7d725f620cc44e8549007f17843834035a58248cc900401d8012014c999401b8a2a398c0178432803300f423a84432731005e9b092df2411002602c8035002e25740048966802f00d402c8967002e1b0402c8035127a01bc00d825b003a2514387946f11025aaa004c017007e002402180450d921844313801926be57fa01fc01d00b200d44a283a3127900d601a801d014a243201ac0a5125200fc05288af006900fe00b80090086011430886c91c6500d600b86bb074a0a5405280090676010401f8035008657fc1be8897112222749af87f524661fa418082ff06f21a44195832d07ca1bb4377844d02ba496c3a8874f0ee61e5c3ae812b045e57747b440a5803a02941d283ab1335029605282fb002e188c9af95ff26d229ba055c32106f1029605583a5014902ae021804500121b2c364862705f6005c311801d13d218cc1e292b310d10296021804500121b243138017014a02acb9b89b68157010c02280090d92189c00b86bb16a10296021804500121b2c2c585ad05f6005c31983c52b0e21a4345981a803b1cf4004401980b25ba430f8922802f0024365804100864d644fc89bf002e01644b58295247a48cc3f083b707c5005e02c896b05f624b2004c017142e005c00e8a030012283402c894b0c2a0064a92889910ae617a038c47f23c901ae80191d10592453a00bc01d00b2005c4a78009145618cc519862100325494181889910ae12e432e4017802e016400489630c6200644b586c3095e598c4814017815612b4035800900b201bc18c8071003a133400b80d3007e0adc17e80a5055a08ac7b142b78c4a0a2c035800900b201bc18c863f08ca01c400e84cd003201040218ef12046444c776833d06de5bf443488990cba1c0c54440ab8012248c055892c8457016401f801b1f1e0afc70f40a580122a2431080190d861bd431f806b00e2007426680a5002e016406980431d923f5c05b88eb272e226444897352f860b1c4f483d1224102ae30b80190dea1b0c38184af0c2e18fc232806b00e2002400e84cd014a005c02c80d3003601bc44c88910f9e215c32e86590b5a02ac2438e5b08265ee492882b704ba3f62055c4af0c2e016400d806f05760afcbdc825b1db5007600e80a5857200245468a9900b225bc00c95251132215cb2f85ad00860114052964314ed029615c805912de2a64a9288990f4a5b34499401d80b2007400c896b015622f405282052a4a22743f497531279007600e8303014902ae052801d00b202ac181896a8157154405580a50c9e006430a840300b2259c4dd822b13e1100e00c86c30dea002402c8043008a01bc03892ab2ef61a7436686e3149229742eb8a7f12ce26ec26b858b0ad20c8c127887314de213c941422b876e5af2055c0190d7e029400e8059003601bc181896b2a4a225c3fa972712be096c49e87b52e21029600e800900b25ba4491406d9fce0afc898401d80de01b41ba805900d6002418e873922b100660048059131e24e44c3897307561d94aa98906801300244c58009131e1aec00c80a5112e1fd400e40a58012263ca008906803b5aac4b940198012262c00485ad0032260415c899300b2006c03785b11306096cb88400985720164036806b00de01c41ba800912de00742d6801926221e84499401d85722a5400e884d14ed007615c8a990d8623349b4401980860114052400980de01b41ba88430012213453780590012259c3d0892880131b0c32a806f00e200642b9861b26d2226444b889d266a1ef43fa87e9003a16b42ea86ed28ea5b5c2bb86f30d1e1a44369822b088a0d040ad80ab0ce200241f283eb0742254420197610a9e287caad8a3888070164036806b006a005c067820f1f924e2c02482c310d9002601a8009007e156c7ca400981c6631c0038009014e526cb5b40aba6d222743f4803f006a3e6ca01930307420f9433398c720f2013c458851f2329007600c9369112e1fd49e380591126257c3d089208033010c02280ab014a02ac321805900da006c00e806f00e2100c00c889304ba29a436887310866150451e8533226e4672398c05912ba5dec4ee89b1074a5f4200cc05912ba01b40358019002e033c10788e30762081486b8721028e5ab2201c05912ba01ac00b8731261a21e4201473180da01c42a087311479100e0698a27268e238a055c059015621344ae40ab8d8616b4055884d147a53049c840ab8d8616b432180ab2ef621344ee89b12c02505cc0140ab8caa0164036806b007e005c02280cf041e230420188e30762081486c90e31efa4b8c7e48671016e02ac86d48c180de01c442685d49087210c4268a72908701bc03683751085224e3718059003601bc12d92469087) (q (ReplayFast.packedGroup 6 0x4d343c54a17a406505ca4c4187866e061c1ca40a9875e1b6c19480a92d3a28564488706899f119c2674a1180f6507a506c1ab06ad24960d981ab1f0a43e423a91088ff309fc14283588a0b131c18980c507e7224c33f413587e624946d885050ff24c1c41a92fb026a360469a935517ed24961f98505026a1fe449288651122229c9198d4726aa33b2492c8a717711fe609a83f30b47382c6d08d690c421c1c44892331a2e4d545ee44eb91c61c1209ac50509d60fcc26e84e10d6a1fe454e8db11306179c7059307105e34d42d18cc9073a625c09a8b5b0aae55e22d1c7f50b451fe61f986b50ff236845338d170c42260c383889d0fd22f745068cb5312e2492506c6c32f3e5d5462c984516812496baa8b408ff314141f987f9114e28723fcc50507e61ad44c187f9308a625c45388a999da30ec64d98a31771229e3109559260d1fe63fc850507e62c7498388331136219455c47f98a0a0fcc26e81b7040a155c4a287f90bce1ccc88747f9836e018c03289c7041e55da2f3c1ab032626022d1c9e51c4914161f984dd1a160fcc26e8ddd1b2e119c52a8df309d613542d18cad0bce224496092330a9205c42828d5f26aa2f4a2f3c4dd10ca2f4a2d1c4d506461b0c4719396841707f4100820b029513ae1f984dd0b4613ac6ee86e11a2d168e6f986e11a6913ae26e83f32692365c3708cec87e713ac1f985e71a26168c5ec45e789aa179c350c6212ab24b622f3cce9176a168ec3b874510c9141eb988a808a0b0e744c044eb87e636b426a83f309d620cc96c8e0689d7137445484eb115261dc68444eb8db21c4438692ef074218ac35a84eb2642517449244eb87421a9c35a97312636260ca27441f8b925ed21f9ca0d09aa1ad426e8a110d9e139c27484eb0d4e179c45388a5114622a442b881f0fea4a1c3a485330abe157428185050a0e107c25580eb082610f40aa83f30c6a168c96c8a15176e4a1498985bb0de1168e29986a11b3e37046b88e030b464e442d685b12f6a37da2d1c64514c6138435886ad0d421af435f8df71966189c2c6823512d6266c4b380990945107e70e987e87e71b3c299855d0a061414209843d07e6367c6e08dff1ae2192c2d18e030b5a172437586bd1bed0fce43783f3083e1fe4399876f2a2641122f3c6cf0e1a1c4431e83a10bce315ca2e98848bcf1b3c38685e70e2214cc9f88543107221fc417855f103e14140e0920330ee1ccca5890449423376c6ca92d9106622a44e489e1074218f4628945d1aba0e046844a0d8d9e137435a8a0d142e3634904889123f628446a9838119fd285e27486a1142e1aec45288a30fea4b2c9b493972fae36646cd93a92721285e35d86cf0a661c342ed95730e0528465088b2b078e33fa508c18124f652ac6234a0d8d761b3c26a8dc8941303c49e84a0381ce58ea4ffc3af23fa61da42dc5690836216a4fcc30905f630d24f8d3e5139127a64e48711257e20cca4649dd83c64bf24ecc1fb29d207e24e9c27b06a9273622884952ced0dee34c837a939322a4a4a889b0e224afc42e86850bb61c0c6984697874a1a5a4e1c093016126fe22f84d293771854181935f0e0d26de17e96f093671be4c2043438d860d0a23dc62108f525561ce895490935fccb4740b981723fe223dc037007a119c23d4343807600e41a1457b8c364da4424803b007a1b042bd49b1a5f6227438349ad821e071c0bc414181ca09a49938140901b1b7420d863708d2135c40684828013002498749a9801259aa4d2c0092d452686004972293370024a2d442b801210aa4c9c0092da5263e004966c93170024b3f4987801248ea4c1c0091a4526060048af292fb0024a56497b8012515a4bcc009270525de004938492e700249c3496f80124dfa438c00910e125ae00492a492cf002495649638012494a4afc009249900ce004803280ff002403f495d98620bec5d649599f3a0ab488f409f813e11c24aac00931a223c2463c8c710fd220e37e97a88eb70a7c37f925505ee0bbc04b809b062219b444186b30eb5253e17a960692970e741aa49458d621a9c35686a12f9124f6c3897d692734cfc0e581c320c512f630b84bc8b5f013c2d7473d82d21cf2499c0e31cbd24b6197946492531ad469549238daa0d8a490c6f930d9247636197c691cf0134473435b8a9a0d6a48cc6c326b5245e1d7990092270624bc54911876e62c2486c1532991034607a80d0921310ec73b404388de010a00dc4530035241e06e968889c7138cbe9490381b6599a47cc627176123c6365941086ab1b2c1aa48eb8d7e5da209ac6cb0269239e109971291c71be4a2945798d7e15e246ec6df26d5044637c811091b313eca9048d58dce55f2468c6f52e691bde37b977c90fb1b0c43e48cd8df25cca463c6bf2abd230635d91f8917b1afca3948b18d7a5b02054c3af2db5000e0ab800280330154a8e400f88ea5a343af80a9000e003c00c45af81d616ba19ec4750679178e965921d064a548c2f18378915f1b9cb9848938be617e4251486d93fa214654983811381213e0e181cb20b5213634e86a10a51210e0ae86ee901f421423f90888f6b0194031820e8f4308143cbc05700a244147e9847f21fd1d96983922b11091d6e16d875a86b31b2c1ac473da98e083a398c0f124891c3e0b08147029a148408f46c98b9a203a333c0092c69) (ReplayFast.packedGroup 6 0x67c32a873923793af674f988f0366396c8de4eb983d66142746c0551d193ade097890d02b6423a75ac1bb2c5d3a7e74f807300ea0dcc17e4e9f9d3e52fc17e4eb180923eda74fc65509a53a6e06f80e51ebd3a3e35392b902692f960418be49d1b262c01982172fb53a2e0df8f729d07056c0a9905c9cbb05540ae90089b934ef4bed490586120c0c48242fd826e1b2c32a8dc90cae0bf40d594630d6a387c8bd42fd9b92195c32a82fd0e72466217ecdc904e204dc19d86551caa132472e847d1cbe067cc4790e320623e6c8598159007210c43b687730ec61d8408595dd232a0bf44e694fb1fd939de2ba82ad01ad397ec4791828217013c0854e5d81d203947be4e5b8cae46d272ac1370d9606cc71e86b528c539167b78f7f088e02f2719c0f51741046e08d814a9c3f03fc70f42e785ce09ca70fc4d3174238ca6e4c6551b9243848d283df231a387c39a4e3dab6656d4719c45d09f1387e39091a09b9304dc817833b1b9137760af80f132313726184830d2302069c0c88f992162576c084875f0ee204b26e1d017017a41826b8d5070a8135a643d94af2a2534ae22995109a4713fc5204cbb9ad20e8c68b476b88fe58443b589088eeb1dd42ca49458a36251262cd43f0065311e299943492530cdc4944c3f8d76370caff4c3ba09e425c0df8fc297d32fa40e481bd038e3eca5f4ce35037606e47da4a8997ce2a240dc8fba97cf427c5448fd297cb614c0534be380ea0daa5f0cfa708ea47525efcfe308fe45b24accf6708fe3e8a319c95922bd0dbe30b82950c660c0c1b74bd58c9e152cc3d4bc9895a157441e883b0fea4a1cc0686ee905714cc4158e1c90cf1bec14a863310ce5d725dec62305161bd4234863f177a217c4188899262e1a24a004bbd8d2a1a1cac54809896618c4234848310125f5a5d8c40d0b152e8622b84d28def18ec310828f23fe1c1c34686f711312e361fe803296fb135c9db8e1c96d30a3c31198b306f12d062da957e963b14cc4754af3a73a04f2557c0cd0ca60f4c9dc4a998d864b4a434c6cb2f45197626e853d09f10dbe37c84b908ce19744349287301e0dba004c05100112a5610c82388f3318142fe84a280271e643fb8012952303ecb5c4a8d8a3e07da544c1bb1c79293e3298a4e867300a419c4a7f843e097a53bd7cb00fa134a539c55b2175268606189a094df156c8214a69a1c6467c2ad919894c3410c80c855b2089297631797ec8673009c19c4a5780aa09e403f4a4f819a4ee2524d47918e128ce14797e0945f18cc318862d187d16de2db91ea9097184c4258be8944f5204511c4b9096634da50fd0a72176195c86149559ff6240c7d248738bf617ccc81482189ae21ca16ac5e10d12150a06bcbd517ca035c5f382d507422724419895517424a040b88a1f16fa0cbc41093be943f0b541d080d717ce27a445186c3149d255606b8a3317cd247e361978e85ab035c5f38b8d05aa0ebc1e1c36d2f390b5648f80d717ce28bc5d040d785aa2e8406b83c316fa247e197946910430e7415194f487870f0c5b48821155e0ec41028be5320e293c446c7e307c9208606b8bd517ca0b545d081812eb22df4c83870511224b04410854f0aa22f2470e8bbc90430b545d098a507862da44a88bdf06da2e3413183ab26c5035e5ea82d51742035c48f871b07a22e345578be3111a287c5be8bc909ba2552275c83b19a90f0e5ea82d51742208414f83cf171a13ac5e4854f155e0f0c446cbe5040a641cba98a4f0fc513ae5c686e109ae0b545d08be52ef22df4191990709d5208637c82d517420a7c1e78be328d625445c686e517be2f242b4853309ae23ac1e1d46916f90b565ea8be3144e2f2426b8be511822e320e6d5372931035e52481cd0dca4c345de8bd50a9e2abc06b8b690ca21ca41d09299174205cc16a883b19aa2ec216ad21d259647dc5f241cd97922f5452482d517be07345578551177a1d945d841cd81ae2da45c683ad040a07340b8817329422e8216ac0d716d22e3437193032ce24a641d08aaf174208140b981cc81af292416a8551177a153c5e48b8d17c6035c5d08a5717da20845ef42d5971a2abc1e18bbd016e22345ef8bd505aa288c5d0488d856a4c0c51183d487872abc5c6930d17aa2f2450f8be285ab093c31c83c3052a0ca416a888c94af29242a88bbd0a9e2f245c68a5717da2f7a52bcb8d1492153c5e486e117aa1b8c32497110b5616b42098be30a66538ca7286f090434c0c5c683ab056a29241218be30daa035c5d083d50652153c1b08bc917aa1f2c3e6853309ae208444593ef0de1288e5f180d7971a0eac15a8a2301ae0f44981918f17be50b4a1c40d7977a0ad455780b714ae3fb49d780d701aa42cc013807301e2051c87181b920f1295e55796f901aa49149a04a23971a4c345ea8a231791293e9658704949329245d08b8d17c6500c5ef8a4f2ac221045e48a57155e0f4c4888b6894af0e8c194813b12461f145f286bb28dd293e0568be094932e340568be12ac221045e483d1155e04ec8488a3daaea468a51cd4710f8928ce5c68a2f87022f8a515c32506f120b62b0882d0e0d289e5f28be30d761c144489233006a2abcba68b6926c22e32511c2b50756287c55783d10aa25d848c58bdf285a32ea50fc5330dc250d45f288190d76563a50dc3ff0019073609d84d7039a)))) (q (q (ReplayFast.packedGroup 6 0x4b1e457fa04e0674a758a1f021204b43b6876322de166c50f90d31fc612cc0dd94d2897f1ce425f433da14e3e4419e9168897f02848ac43f980aa01fa1dfc01301420d4ec479158850719549e440138caa0a0c00993aa850719540098847026e0a0c0da8863062e0ad4276833b28c60d4c198823b0ae61ce481890e302b204bc3b687631f360efc4aa8b6312f90efe0ac812f05b6056409787730fe612fc25c840b1fd10b6e3b687730ec61d8476c94fa850719540098863108e0c5c32a8739033e0ad427681370afe195439c819f09da0cec16d8109025a1db43b987630ec20fe414142dba1420b6c0ac83be8aff403c80c90431eda3ebc81e89072a020cf21fcc2db120e3fec7fb833d1ecd0b6e85d8f791f8a38e485c42839f0a2494501910881732fa461d81c303823ec2009c655062e0ad48fa84ed026e0cec03e806704ca0a0c76e828104f609d42bf81b3033e590c35786b3066618a4c47854109f65fac05c82db131e0fe48188ee11f36438c0ac924f025e12e43b691ed2292004c8ed40b9a06201f42a084fb04ca2a2494a8e63036e02e47cd808521652a2603e85411cb63b5c2878a8921813b8e1af950497cf08145f34ee19dc247b422091da9dc3112c21e91e49dbf544c097815b20d93b7613d828106a53b6e3b687730ec61d84b178ed9895e594a76bd03100f201f46b8907885fb0bf47e380db1ef53b2e7658ed91dad28365068fce9db3039c0708f5e9daf3e0406d8fce9d97038c07580dd1ec502e601c90e302b204bc3b687730ec602e48ed91ed2292110400940b981d616bc05c4ebda1423f540e290629cb7150427d8e5b02b204bc3b687630eee3af40838d71037e19647e24ebda0a2422c7de8e89210d396e8508fd51db2418a5b1c1b72a5d286e0a49174941b213c875497d9ff606fc84546ad82aa401a32dc0dd1ff5166e86794d11fc115fe13d828106b1116e09b8ecb28c50bf607180dd1ec10bae93c96748443185435d865a817f0c241818b668143028435a8137141a0bf405f82850caa4924050813509ba02fcc4782fd0caa0bac1a581b3033e3b5ca0192a909ba1a9c35a82212ce2259c021855485d704d432484dd09c21a9c35a86ad026e5f6cc4a82eb08b6166c2bf985b2d5d166e35886ad01265eb222dd40325520a14b3882a106e615544be807b0afe5b42050c0bf01420bf40b7c2852841028617e816f014251041ff8ebc8143028417e816f817e040e0b6954a81430bf405f8285026e1954a208f2908b64844b68864d0afa0284357834502de3b7cbd640a1a8820bf432a80bf08b65b44206857d050a4844a87988f05f204dcbed859b04420e740d9819f2df20a142ce944108b63ca409b801d024a0284081459d80ca0dca081c64d00660a8402183d90ab20bcc1778f5905d1028609b81250c9a0a141b9806500660a8406380a105e218242ce8a1a817f02fc273810294474da436094da817f397c0d580be8e4f0c241818b6c817f1954c4780bf2712185417e810308c25b2409b86cb09da1c1c44c88570e4e3b6c2cd83d50d524c0c39485cf0be6567a393c655271218542d698231db6166c35498610bb30c241818b628b371b2c3fc924b0bad16361818b6087eb0c2455a40bf87ea397c17e810308c214bcb64988f0caa166c354834909da06cc0cf8ee30e4e02fc03a8079137e1504c45830923323b8425c8a23176e60e45c240bf8d52118436585d90bae163476e85f90bf63bac02180a10aaa02fc29f8e5a9dd70cc4199898b07fa10a421585549dc70f64115459b87ea0bf40818461311e04dc36586550ff2175c9258f0d2b22155c8d143f59cbe0bf408196c9311e04dc276819f0a5e16b41fa86a92ce2166c1848ee31c422e5cc1c8ba88b370c241158bd917e62fd45da83a11aad0fd623082f90d9619541ac87f92b2a17642eb857f046a492c3268f0d2b221adc2a0859d0b3601940b18e9f024a00cc1fe846d1d9105be0b785cf07ea48420b7c64d02dd3b8e5d3836917293b865da84af17813b7e35486af0bb2175c206864d1dba024c4c54edd8c9a5cc276dc3d704553b660e28d709d93154c8d141038caa0bf4c4796c905f204dc08186b509ba0d64a3187f9026a06cc0cf8ec91daf3b5c9c44ec989ba138426f86b10d4e1ab4b3886510e4e155402182eb0bae173c92180691d910bae35392a9312a259a081d44107fe3af409b82fd311e5b2432a94411e52543c1a981b30356067c08183590d520c8422d96710ca23b6c021865509920c248cc8a2309722ebc5539319176d040e32a8ed92a1e0d6422d83ff1d7a040c30186010c9a175c2e78067081a262c05082eb0455040ea8783590d5e116c0818edb82de175c2e783f580ce10344c5416f8d52116cb98898b07ea10349ec85aa82070be415080431d3e132417482f302060f6452b816f03e6468a4c9c6fd0c9202744c94ed98afa18a276bc30906062d845b388a716c93b262bf82351d3e00ca741c1591d053af632a93890c2a1c1c44c880506120c0c5b08b67097259d274fc2a1271a0bc272dc5d7255201fa17ec2f9026e0cec17e8e9f1d92623c50f8ebd1dae195c8218fa50212039409687730ec2396caed834b2fb13b5e19d8fab20920394084812d0ee61d84aed82ad22520d2c8de4a1b8d96510450d86b69d9709f4bed4ec99d3e195439c819f1cb6) (q (ReplayFast.packedGroup 6 0x14163238504936f18644db465982aa1962770c61530452f562368bd497631b1c5d84e5d82b23972271c46d09c53a6e2a695089d1f1b0ca734e5b87564a4271cd0c5055a3df26e4d0cb20d606fc7ee416f82de458a6b7c3ab074a2b92304c5ff0c1212a269fc6e52ec530ee2a686e52ee207bcb044be981fe13425d4c1f70a2607f2115c22b22b12e362a684a0953f039c6b74a038ca65ef4b4749a997520da45cb494fa2ae462c1ef90de92730c0c1848b64912709cc131833106a9223e07a93ce8e5754942e9d3cb240516f607f98be8aef53ac2ef80b081db03840768fe283d307a4395438f9b92441a000c00105fb623c05641e98e5a1aa4a3f41498c2a5984beb41219d360bf2000c0010332280a016d89f21cd003e25396190945000650182f501220004391953b071e19544a78a03311e1bf4007801103d2174c2778122801f003c0008723111e0e3c32a894f14061bf42bb84e709de048435b400f911e1552000c9a90caa623c9819539111e0004962953b071e253c501814914fe139c276819f09de155461d91a51a7e16f45c6802d0472162c71c800f21b516f649c8893272a16f24d4c2f51d1e280a447ca030caa253c0f5988f03da1544000953b071e29fc5f4839f143e396a1c7ca030caa3b8477192c52a760bd40a4988f0dfa139c27789a9033e223c9e7831d153e1c8c1c74a9f911e4c0cad1893904be2a7c19c4ee385ea3a3a19cd16320de44bc77190268243048400083389dc306045014345868a0e7a4bec97d221101c603891ec943f4c0c50f4edf843a096a76ec15320f13b6e76d91769d031a7c35986b112e5393e7278e809d3703a474d4edba25e164c8b64e5f86be463a501c00114fe280c72f4ed985c24a6a76bced72142418c0e390f09daf3b5c85b81c120a13b5e0de92dc9407280c32a8be89407000450146578cae409a501d88f2a76499c1cf94a11406456232bd0490cae410a75ecebd1dae3f140df90508ba719542b6856b0ba63bfa76bc1bb03723ef2765c6c127c10d261a493e69d8f18b44ef4091812202c210fc5ab2d5e087c9254c59ab46061c62c4eb98da61b543688d029d1f05acb184e1f8096387a53fc16d1d1d15deadd879884eb09d453f40138aee004a379c45308691bc637886850de53ade48b8ae507522be2758d6212c3e062a754c65105e13a3eae585409cc700cc4b383fc9cb745ec1cf8655144e5674181971685530aa415d8e289cab1ab48104e458c2a1864c0344bf82b23aa210dc239043612fa71ec0a106d938e610285bc9c6b07040df8ff0971b025c75c849b2b462e3270fc04f1d61004e009901097d347d45f44dc38a9e062a61dc02b2e112fa617a92650a812d8e181959c871f0e3c35b4b25b1d2637406b4a03817e0c0c1848b6116ca0ae45b645bd8b7a2d142da8b4291cf461c83a835f226915d62ba83ef11cd02e605c8a028b7b16f4c324a9f86062a7a427cfb9109e41f2591c4a5094211b42194a8996522c94593966f164529be4a88a1f8ca24ee2501ce3517d23efc0e5904a8d5b0f7c814457782b21ab228ac51522ce10ec8b54515888e11048b244bf8ae21ada19cc33903150f6e28a876329f5003e00790e104de4312007c4c1095643cc6e190110026391405e800f20ad0b6e02a827500fd028632a86cb026e028400084bf05b60f6cc4785771bba280a2d0c55b21a50f6e19d80a1097e000432a86cb026e0b6cc478577143e064c0d4902722de3e448538edf01ce1dcc3b083da8aef132407a8ba109323a3c27c43db897258ea16dc1370d9619541ed988f14de057c16d8e1f09921a9c27081350aee4ae216dca6f311e0f6c0c981a9097e00040508137067645c48b790270b423f8c8538f910892056c073812f05b618a476d82b504ca06dc0e4916329865b241ea4a6fb11e0f6c09b86cb0caa29bc5088e1f099203fc353813530c2083a537d88f07b6064c25f80a114de3f8c85381c520dd29bec4783db035212fc00080a1026e0cec8b790271fc63e4476d8ede87b729bcc478655143e132423e8a11097e000405081370d960cec5448135288238f48b890d3204e3f8c5d08f9102b604bc03a876d0ec658bca7d81b703860ad48b183db29865b22544c47d06764c348b890d3204e3f8c0ad812f0eda1d8c5b181bb151245d25b1c0dd015a534c544d5fd214d29bec478655143e132423e84bf0002028409b833b14de2a2432a8a1f297e56ca544d88f0caa287c264847d097e0004050813706763954537d0d3204e3f8c8378f911d6e06fc3b687632c5d287e05084bf0002623c501d17121a625562ad916e927324e47f990f1037e4202492ca6f2089218e2ad91cc897f0a0c25f48478056557232dc655108d166e2fd829d28a912fe32a8137097e06ac2cd462980723bd225fc65524e20004c478a6886a7545c48341e9812e07a40c5416f859238a2096c0eb0cb5004e0ac815320a5000632a800108ba2844269807506e6000432a845d2a7a12fa000c01306a605bc31486550e72004c0c981a909da028409b833b204e3e4450f8109025a1dcc3b087f3000245ba1a9c0a106a618a600981ab026e19542cdc0fd1dba0c7a2bfcfa51d8e3fea1dfc0d91d96014403f4013877e05b4aa586550e72004c27680a1026e0cec2bf916f204e434c0ac812f0ee61fcc3b08f91000345dc8b4844b08ea) (ReplayFast.packedGroup 6 0x57bc7874eab80ba3aac0728e30a29f147c0a65125801a0ffc2fa857104fa5152773c1f32ae93b0e757815d1e252126773826d1d85126e32988488193126c06491249c973b3c72580d6a1ff17f42fa90fe935326a45fa514d8c861e0289bd5630f01419623f9064a26b3decc09486390c64722898cd33074635fa849c6bb212544a63309858a24f126426450dba1b641e27bccf7916b51b262fd821d0d9143fe28990fea24b127473151218a662ed288ccaf50a662baa889cc150a66302a888c6272dc1425688881c703824252888d053037a4132884d1090daa1b6c5ac510995ea1b3c57c50ff9ea2240285fc6ff0e7619b43074a7394e642fa87dc4512b6143868a18e5f21012fa69ea90e08f031a043c0867e892f125c5f44fb59f6a36c2879c8e10af623da80ec6430c8a156262cc69d2039062662c81890065439636794bb0ddd438687d90191faa418c9d38eef2201042e135810aa07f1b5481f503d807200f481e50db86be44ea86cc29f2611433ec7383928ed71dac8b74f679ece3e9a3b5d16d1fc645a43b590a68d931b2412d50cb8bf64d42844c6452d2219fa364c6c904c51b5e36786db0dad407e803901f06be40a281fc6d11a514016226844523593a0e84491b69cbb397474147278e4e2d4236bc6d71a49022651383a901113f7615a83d69d073a0c7ee8157200909861318261005201d406950178752405a13bc277207d431626e97f52ead430e67484ad19f142e639c952ca1631544c60505785161b7c82b50a58fea481282bc63920ad427e1eb91ce9caf12e472b509d87465c3284dc28f0df65c6a84bc4c92365424e2da97d724ea3b82844d1b30ab64392716d3911c5a22042f0982ea10b16b4209925113bd41d6111968291c7135c471506d8d7e5d2a835c6cf0d760f02832c43d2625418635d95809f8f3f1c84a505f93f22eca82ec2fb179926ce2b486391365416e1d583e2a0b31f1c7005057849e0eac19182cea09f1aec3618ca8a0970eac8b047439bde33146e98c671c361d0c69850498756463a822c6bb2f3d410e1d58639289540be17d828b0561408e311926ca0432194a4f948f17693ede35d8cc70d86389214ecbb507022e120ffc29d1f6d046e0ff811b03f9407635384f889fb0e8c27e501b82c2546a80bc3b3321113f635d84fc80835a841d4804123ee498c1bd50158faa3caa27ec32909fa60e2804cd93070233822f6d233074a17b4be144fda47251bc27e87c512451d0e1918742a0071b1cbda431986460c621bdc37b26ad1d0e370824f07561d0a4ddc3a513750cae30b832a9ff716b47fcc2232cad08862da82209fef0d8412197110b5a1bc27f4c1f7093207ea7ebc6bb2b02527a39dc29f06291ad635a8fd687b701241ed44a98bfa1cec2544fe18bf2180433c448f891e604a7eece5d1d0640527ecc03724b61dccb94833b073d35be6b78abf07462af27ebc98307353f4e1d883a7075a30127e7ca112a893f3655283a315452f8eae58a1117c6134a7e4cba50a662e725d0c6771741394e74a81c91ca529ce53990a09ecf3e142ad8fa48b6f16dc8874f659eca3f2277fceff221d0e36042808b1ecd04969e1838d054a04940194fc7a1560f7c852466f8e4a19bc33296689f8b442c0de91ca9f87472c84681c7217910ee223843b23bd26fe0808675137d3e0eb7f802925993d9684a81c921ad32fe65f915e9d173e0c7458f649e77586479d4a95ab4a2a54b594f3b894e3cea7b7c8573011362e03b98368113362c7b740878112021c42f4fbf81f602427dcc45708a20ff2790c6231e413ede12c82f09f6b35146d6838119d53ece35d947c9f631b3caa186ec9f5f1af43764f799ef22d5a66ec4d713e12da61d38cdc8fa318d431187d0854f48749658b688433490c10c82ed054d3e6603d94fc9f1f198c33589c381f6270a7c3d307106627227c0c3af19a13dfe6a884ad1a893d863318f60890f12b42434f7b8bf2180433f4f7996160e0457b4f7796a235ec1b48d2e9ee71b9cad04f6f9b5612b46e84e799cf2619a0bfc5fd0bea05fc33c4f698e7262727b1c16d25cd3d86335860e9ebf421c849859320d53d46230845d0cf93d16a758f3b8c8a12a275dce07310a382a12bc2ed0c8e096412b93b89d431174b3c4e7988c211743404e47801a111c21d8f3a9c8700347238ebb1cf23a847a284751c853d3e1d385e31e971f8cba94f4793be31b436892029e8338946c08f3986d234d22e6c5cd28f13cde028805709410e2619b838913353cd6321977a92d725ac2524313840a27fa188c311062601fa799c3d12f013cc66b18c5326c23442797c621095a20b2796c70705aa1c1201fd6a1075227a4c5588a30a864b2c01f4f2b874a605a794d289245a1c12792c8a313d13c8630d80d694d763ac535434984f60d2278ec16b25f93c36328829f04ea0bda6c5c4b90966362a781c6a30d96634a780c62f05c93bfe0de91ce85c7185493b8e4085b30b64171860e9def1854b308e4092df4d0c383414580a605140f7896e858715bc74042bda6da0af41618fdc9deb503c3834ef39de63bd40e381c91f793bd67e281cb20a13bce7f99081038a42da778c3ef08761082777c87b083a1df232cc10f0cb130f619d8c3c9ddb0c0c3e44eebb096443a49ec62f1279224ea1688928b3b019c2ce4ee38df25d1a511c61b1445))) (q (ReplayFast.packedGroup 6 0x3443446ab801a3a7a352c00d0e1d1436006850c8d3f0034441467b801a43f2307c00d1335181e00692c8813b003404e4605801a5e0a174c00d05d117f600688f0812700340494123801a048a2fac00d2b351756006947a823f003408f45cf801a43a228cc00d0a31142e006850a8aef00343074575801a1ada2b8cbb3241e2e1221dc43b16a10eee1dd8cf885c718bc171442187de10822b7c62722a915b62fd86030cf115ae327896a84a3523c128452d881a08ea254c0a930dd0626ad18188891f1b442dd86ec890f1b0c3608c928877381468883811ac5105e6bd928b1a990d661d68922869700d450a42d79682277a161c3ad244d09fe75e8ed91dad0946a4f8b18847f1b3c376423d891e128210dc465090d07fe16b86c883df04045d0417f8d9e40fa0bec64d03fd0516222843a828349a49a492d4811f00dc0a0405d8c8e1d6a00cd73d08090036006805d0d621a94047806925f237a400c81058f6a153c3994019801a01740348e7100ae01542fe85f500325a0433d98c914d50066303800d00ca017435886a5011e01a497c8de9035606942fe817f1e2e277400c408f9d9e0176006805d00ca018c034810509e2150404781451cb2132a0a2c00d00ba01a408284f100ca15040478e7100ae01442fe85f50f32051433e96f51c5e3bea0a2c52f0ad6623c5368a8b145a3b2c507408f89f639c402b8e4700a6023c031805100d20514265847d1d7e3a447308f3d1cfa06fc77741459ce2015c02a856b028a02842c28a6a828b01a40bf8e7100ae01542b68ec2820b04140a28151001a0d2c0a28e4b00b905160068eb31ce2015c02a80530ada3d4c74898eb1a463cf2082c00d0c0e1acc082825103320e64adc805100ae1e6402e806300a61cccb159775320a35ba082c00d2b720174738806502fa5bd4717405d9ce2015c02986a50d6215ac2b68de9258a56b45258a3f148216c47aa400d847a017400681511ead003600681a50289017600681a5020a003402e81b11e2a39da082c1450f3604120a2c23d001a13c4ae8410580ba17d400681b10ae215acc53856d0b9e06642fe867f317213c471d405d835e003602e800d03563beca5f887080bb01740828e5300ba0034359856b0ae2629cbed95971df504160d4800c80bb06ac006c00d1df63944082400d833e08f4082800d028a3c240a88e42801b0414c64823d028a38ac0cf8f1331da3b0435285fd0e5e00343998ebf1eb63b9402e8447009a3a620a2c1b31df604140d9856b0ae25ad4718410584fe041472981051df6041413f8ee90bea04142fe827f028a19f4a7580fb0d665f6c0ce823d0c0a15b4ae595b11e8a15dc128853f1d9a393c7378d711d09051639c8972820b086c08281b31d56067c2fa85fd04fe25cc39c867d0ad615c444f8417047e3b4403e807506760944a9d84cb09f611f40f78e471c4e0b0c751814483df1a9435581ee8587003401e8e471c4e1cfc31487f7121239ca10dc9730e6604140d98eab033e08f42fa85fd04fe1ce433e800d07fe1a9435986ab0ad615b42b88b2506b22124751839f28d6098c1288e6d03de003401e8e471c4e1d3c3b7950b1d2d07be76682c2828b3a547568e66820b06cc0cf85f50bfa09fc11e89730e7219f4352860504361cccbcd836d06760e7429694c300fa01d408281ef028a12a42654105b1da3b44303800d07fe15ac5928eab26e20f540828ea90ade391c74e869f306639947358e7b1cd239cc04285748a5b067c0d985f50bfa09fc11e89730e7219f435286b10d563a042b7852d260a094213fc56b0ada3abc13f85d508c20942757ceaf1df61accbed95c69d5f25cc3cd823d0366067c72149739eae08f611e89731df508f611e91251ca30a04a9a82509c631accbed8f6304a125ce11e89731c5f06c4c64819f0d660d648b08f089adf35bc7914e2bb1ca09424b9c23d050254d41a5469f9c6238bc715805d097d08f634f81a50d3e13c44b98efb0d3e25cc0d78e51047a39da728c1af033215ac2b898a71ca262e471d4e518bea15ac2b685cf0bfa19fc725d62b1e1e3aba4b9c1b10d3f094435286b10d661aac34f8e4b1ca2064c0d48ec51e2e43fcb1989729e2f06a42b5856d0b9e394e7748e769ca306ac725ce4b1ca2394c774c6b30ad615c4774823e9ca7094478b85f50bfa394433e8f511ca6392c73b95b11df605b472c85409e2f1ce4729ce4b1e2d394672582510ad615b423096171df5392e72882511c96067c0d982510d4a17f435886b30d5617d434f87390cfa43fc75089729c9706cc755819f2b76391c2b58e4b113e3b447138e989ca3094435285fd0d621acc355856b0bea15b434f84610b9e5654b0b90ff04fe06cc0cf89731d42459433f4d6f81aa35bc72981bd038639428b2c6b322c905f62fe85f502f945961ac91618c0e1accb1598daa24b059cb7a4f15847a3bea789c2810d4a1ac435986ab0d3e530ca5c89729dd344948834ed585020d32767c6b10d3e00341ff94889d8b1a9435581e103ba3a02535c00d07fe15ac2b68ecf14d53b0ec758a7c9d5b12fc7564ea382b239b2725c00d07fe15ac7254e999d7e39f425f8ea29cef39dc7744e3b801a00f47898e991d8638ec7628ee91daa1114156804d02810d2e0d8825084371a9435886ab0ad61a7c13e834b043539de006856b1c763b1473b8f149e1f) (q (ReplayFast.packedGroup 6 0x586a0d3ce6120de45d40eb81e322c607847f1801b036e05ac22381a701fe0fe20d3c1b722ea075c0f084470036069c02b89a4834f45d40f0916f01da398483781d71fc606dc8b6876b034e10f477781d4888f117422c84530ed50fe61fc807f225e0bb41648852867344bc17682c912ad065e3ae876f03423e44b2981968343068490c9026842702548134197832e3f8a0d3cbdf032f07848ba401b803606cc8af416f832a429a00dd15902de434c13e9115007601d403e807912c644bc026828522ee3e4400d819722ea07cc0f681f520de429c7f181a708961134223844122de45c48b4916d0a1e393a0d3c0e304ca01d403e873f2c9e1d8c8b78eb508fa132a0cbd0d302aa41bc0f99174803705bc8698f9104fa445401d807500fa01e44b1912f04260a1413281b722c6006c7f18197034e41ba0cbc1b704ca01d403e807912c60a1413e9115225e084c01d816f21a63e448b1801b1fc6038c8bb8155032e45c4afc877d19c2094e85381eb22e9065e0aa813922c63e44071828522ee01d403e807912c644bc13e82650672445401d804d09e645a4223925b0e9e1df43c98ce10fd6429c0cb863283ab13cc81341d39fc6069e0f891748037038c897804d22ee020c16496130ece1e74a9f825306be163c76d906f003645c40ae97f882df01d403e807912c644bc13e81b7034e074c0c781d503223f8c7c8863302dd069e03a807d00f2258c89790a722be068c0d390271f2202148ba8e6120de07840f18fe322c6036c3ff4e65904e16c42104e619cc2057c77c81472caa52d48ba8521023e1b2c1b591589cc307748ba4e5981c603747c894eb1fc539460ce90a69c9f124c9f142e784de09ac88a82e7225d391e224843d088645c48b69169093a143c9f14e4582aa056483793cd204d257e142895e9b2f389c8cd480f901e3eea6cac55b2335364e101897d0ab63ffa6c8c0a116a1363e36d94589b07093c17d828b059d03e607c95689493292463c4ce1821e0d7c09e435d8ca619341ae47ff83960d7c3ff9612991f06fc8644c318a662d425d6c13b13252eae0b88ebc96c3047c94a4aaf90860f9254ac6f520450ac631194012d7e0ac253bd06130d528e6b6692610c251ece2269832861f09b4074830f0f6602523e5c2fb31a91a5e14a86970d0e1a2c46690148ae311a4311909b112250021b3c5c9248e5694b2b42218c5a0882177cbb7176a2e1427e8b9883a30d9c0b8830906062d842b88bb903a20f4c17c865505de154406697bf2ec22abc0fe807d2d010bbe18482f906062d842b88bb903a21f2c5cc82ef07462e123e5d74d11f21d1c5d78bab09ae2edc3c6ce452ab50d9e184830316c215c45dc81d12e9a23e41e9865105f20d9c5cc871d0e8e2ebc0598bab09ae18c4234854910621f3c259848886cf0c241818b610ae22ee40e883d30ca20be432a8b8507460bbc2a897bf2ec229dc55742ef861215c45dc830316c20744ba6800111f20f4c32a8bab099212cc89091c483a30c245d7830903a22a9c5cc8173040a42745c241d1861215c45dc81d1154e2e141d6830316c2194417c8655079e1c749bc8bab099212cc10290eb0e62461a0e8c8f906122a9c5d784d7170a04ec1d68bb503a22e64194817314720d620e8c3090ae22ee45c288f9154e1b8409d83ad06062d8432882f9053e0f3c38e82ef0166090c1b387cb0f1a08140e84571861219545db80a116ea549444891fb0ae109ee54a95a504f65e42592c6bb0d9e5e32172c6c305ca0f8c2ed94050fc525760a7811d164923e64ae8d9711f22c446c993f911464b2c6ca986b175923e64ae8d9711f2323c6188ce1175a1b6c4504c8fa0125c1c69c495d9cca23e4bac8e4f2ef22c447238c311b2a39646c948f9991e36547308d971cca23e45888181175a1ea444e87e91b0630c44ae8e509b0752846c18d9291f3323c1028ce1075a5d54a9387e50fc6364496593690f52363c47c86c722aa364a733c3b125c539966ca8d391c9733847258d929cc336546478bad0f5222448fd987719c1396635d92e31759394e18c87e49ca3416c6704e4f840a5d645884d8d852a48f497d889d293d360e7278d391b1a365435d97590302323c5d6986b0c46225c44e87bd0fea1fa439c8e510aa2360c5de955b18621a3c34c94970dda184c19f86a30b5a3fe46c74e51a58e3384ba18c309c9f36546708e4b8d765cdc5d64e47875a3382721d38f0a8538eebcc89228d0718543414a3f8f2228fa15ec2bd22c538c636194a70f5138be1da83af154538ae1948bf888675d84b1c8432947f405c51f441d81c211fc20e4e2789fe464a6bdc6bb2b0517b631085ec9adf432c178449f88c23f8424f4d239dfe4302649c64509493066137911e964719145914ba188362df25a0c6cb2da90b6616c867e964b4f34aba910694db2b04535d79f154d25ae313896a947f30641d18c2c941f188430d8d9893f30ea47c049c38c4618845d745ed8bda22424cdc39d2839264e36a948a817f02fcb9740b58b5a16d405a458d93f2163482f429d853a2e624b9c0972d0925ae144857691e31aec951488381ea478232fc13912450036006865e90d300348944849801a5d423cdc00d217d1e66006901a8cdf0034337475b801a270a387c00d1ec11b260068f8e871300341c442d9801a0b6235bc00d2a351ace00689928d63) (ReplayFast.packedGroup 6 0x54d2167c72123d109de35d824484bf48c466a425d8c4218ec37a93971132224444d88050f9e47ec3a4922326de1c7ca09870d1c520b1c34697b8848b3314109ccb1192e084c4538ca88427325c3108213191609141a58ade848b091412e8cc7261a328c64b86210426322cba6869718050976109803f1915084e122825d1806120466392990dca32c41098cc484bb09743898cc684bb0914662825d15be0f440c08cb116fe07a45de8551194509766628205256e2dfa12dc30304ab0c5c00d424596fe09146458cb1311e2d4464b92b1198e3314432889b114e1d246548f3515be617466a8c0326f2328a122c2451989094e0b8874c848b32c41228adf042305cc9208210848b09146018cb118fa4d84128c7d725f620cc125c89d1e5909163998cb12e9a084e65488a7192d08469008833290d075687a8ff5037e420a0e9ca0d1c6a213a0d3c17324e61f645194093840a4352021c0930085068e94f94791b16295a0d0ce9b253e51e419893928337506ca5a86e5023d065e5b08517285d05bec49870282db1ce4903416b8d8e00cc2069110827b06dc3da40ef8b3a3fb2076d389003502ee32a985481131dd4094406f83c61ed2024c31d003500f602693b48037006c86981ab22bd006e01e9171000e429c0cc9027011245bc0378f9101c6006c2769169088611d4499881522ea01242aa855708fa00042614089807a45c4044906f000e286c8534089807a45c40449183040a117400390a70332409c0b68d708113001c0cf90a680df3944003ce59007a45c42789175204e042404a876d0ec61e0c3b98039007a45c4037916f00920224003808501163e447f180ef00a2391c0d984bf197e460c132816d05ce01fc2309176811300f48b8801b1c8a02247f18555093a45b42d782652a6a4562024c03d22e2081427d85130091022601e9171040a006c74480bb22da11f4b3e406f807a45c410284ab08ba1574b3c883b1fc64a1c90e808b0176241c0bc817b262e0e9434c9816809335a4837403da2be06c48138205003600f40cf90a716ae2cf458c810904a2229c44c8827100a317201ec205007a41bc2998d68807b06cc7c880e322ea156c29b916f033e429c04a803d0092147c027916c809306cc7c880e3006e45d400d8e451df21dcc92d826522b21a940b086cb06e900f68ba8205003602543b687630aaa11f424c94d31fc5006e0248fe304a601247f180ed22de03d401e90d303423e44071803700361e1409e9171011241bc0aa804b036e043c0428179139a45b421f95fb0efa496c8ba81f5093232fc8b197c5074645dca82806f04d6409c88a8197225d03b609e9171007a168200dc08920de00f486981b70ef2006c076887b0cb205bc81340ed811241bc09e9171007a434c0248fe309fe45b44e689548037006c01e816a803700f48698f910ef2022483780491fc6006c0db917503d607d48539163197e016c04283a3069a03b209ec03d21a60224837815500923f8c0db917503d607d48539163021e066c3bc813d03423e440428cbf074606c4076c9ad01da1e1a0cdc1a3035e068c3ae80491fc600f4869819b22de45d40f584f30679068e3b780491fc600f4869917503d6084c85341a1807a434c0248fe322ea07d40d98cbe833700f40248fe3003600240b6816b845601247f181f522e902260e980498092429c04481ed22e9022602490a7007a434c0cf8cbe8093022409b80488113012400d8ce70362460a024c16b011606dc8138109009241bc044876d0f0645d40bc81f3315901268138109007a434c04580dd036e03b43b38787017605e4024819b0ef101260b582950c7e05c4059803d027207dc1d0810921a6056401c808b01ba01240db865900b61b8419496a708621dcc16784fb08fa0914125925b002a10e420a83ed085e45b20cbc3512b4905f63b38771012905ae8ac803d21a6241c0b5813702ce006c1b5416b8ece03b63b88089807a084c869405b82aa535201ec1b71cc241bc8ba81e322c600f4897835f00b61d9c3bd95e3204e068c8af405b836e3984837917503c2075c85381e322c6065c01e912f00b645c40b58fe3059213ecaf880ed2c4645ba02dc35f1fc60b2427d815709fe33848b6877f0efa1e7c3b495f100b603b412a916f0b1e53b201ec19709f63984837917503ae078c8b181e10036068450f803d006262940be821d2612293c21b916d09fe45c42de808922dd00f602a801b134a068415a81971cc241bc8ba81d7214e07847f181e3003606dc21c81a722e213fc8b6845108aa113c8b7917722d203b401e95f10ece5a5c8ac826f04ee44542cd82f2834f45d40f181e10036068450f819709f611742298a030aa506868ba81d703c6458c00d915904b650b4c529303147d065e8ba81d7214e06dc730906f021e069c8b880450ef206848b781e11fc61df43b4808b01da02ec2568196834345d40f1916303c23f8c0d081d500aa0ce20eac1d5003626920eac1b71cc241bc8ba81d7214e043c0d39171008a1df43fd81e11fc6022c025801b0872117c22b845122d245b401e83ef084200542c78edb0422097a0d0c1b71cc241bc8ba81d7214e043c0d39171008a1df43fd87690ef21dbc0f08fe30116012c00d81d50872117c22b845122d245b401e83ef084200542c78edb0422097415a890303423e420ead1750a9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e94226c6bb08524822223c30704f60f4c1d0802f0aa2048c23e8447174a2e745af8b990daa1aec90486e5112e1f1c3fa974b2d5614bc2d684dd1736149c127972a888f0c1c13d83d30246111c47c8bcf002e2d92223c30704f60f4c1d0855102461b9421b82b126c110de1948b6d0d7660e4a37852f0f8a137471d430784f60f4c1d0802f02460bec1828307086e1094091847d183630a44a389430daa1aecc358899112e224444e88050fea4b043f4974b2d562abc1f2844d0b5a156c02f972518421f7c9e3967525b21364204443785f609ec1e9802f0246109461484318d7661ac214d2e5112d10969aa82b1a5f62274810427b87a60e84017812304f60bec6158c3918ce0ca49aa828f0c4a1b543e987d725f61f1c3fa883306c2248c09c82b118a20b2e9838c568563090c0178c2b0df6154437284dd253e315c2938c5f08ce14bc2b485f10b221bc213dc3d3074200bc0918ba716de2fcc5db832926c21b543e987d712221f1c4198beb06c2090c5ed929f260e2f42136c6bb05de3f24bbb939683431b2c2ea84dd0341087e371821e843b4174626416f8caa0d32091c55102de0334ba681231a6234246758d1503df14cc983882f2582207c41c976529c505be1a68123182e05bc37286cd043a15440918d091a6206dc0f78533103e34548f792db09e25414823421d82461b94684871b03de207c09186e5005e336c3668551036e34c46848533074a34548e592db09e2541481c41ef99d620bc9838d1482df05bc2a881230c9e1bf495596030742349c60b8ceb19b607bc60b8cdb052a2e5431298170faa26cc68a41ef852a0c8498f85d51a123454233886f106226cc3128b9482df193c371816f0c4e172416585a482df1544a01812319d634c43718d1f0d7a34540b784250b9a10b4a3c84dd2c12148cb438163134105be0918d09260e10544174123824605bc0748c0b180e229c606416f81d20d4435d834d07a603342a8952d2ee61b8c366816f0d9603a4017864f04da333c7258b89043a18941478899112e1e943fa86ed1712340c2d685b103de3402136c26d0d760334365821d112e224444d881f0fea4b043a49391084216b410e88990f4a2e2c68789c3051e16c468681efacae5ed4ba2924303de0bb2136c2b119a105be074834d005e05bcbb983d30d3a1b3413d8351043a09b444b8ccf214a31b21a8cd07067333a44538d1284db087444b87f504da225c3fa87bd067231cc63788a718e90ce6b5497e7045a48142d696571a0109b65b989e51711087635d940124122e120b7c0e9005e048c37a8c05182a302c5fc83510da61aec0b783a12ec230442b49205067230320b7c5e311024812074c02f02465d3460285512e9a305435d963907421b9437e84dd181a527c44c88971122227497a87bd0fea4b0491987e906f603a42ea83210e122d72074d639074224fc372835117f20de4b5485e907c60f94219834101d209b460884bf0b7255fa091c34d005e048c10e8cd102de31d4bb68b8a82df1b94b1c83a10dfa17541908d130d7605bc3118b8a843b087466c949f0aa2336435d96390742137437282b50dea193c37e8897113a1fd43f4842907c60f9407482ff0866277c218966f0d3e1b1c6694433a8f20a1c2d6852f0de110c663687f50f7a2674351832103420d044ef8f47288614dc26d98328853225c3fa889925ea1aec26e8de9056a1b2c2ea81a1131e277c31c957f0b62334c313857719960a2431089b2843b58e41d0887d052a137437284fb08fa1bf4214949f112248cc1bc83210d22175434f86c718ee087463c8a49050e16b42978fd6885321f412285d50642605c97d889d10ca2e4a091c551005e0d3409182b10852341c4538ce888530e9443e8295293e225c448889b103e4b04919874906f21a442108c730d96225c3fa8899056a23e431089b31a061b8c214924704e6595c68087cb171110a62d685c91f5e3402210c53329c621bc2ae841308c612acc4142b1999e229c6654123869a00bc0918d1319a233fc68786bb1d720a5429984210b62343436382b11715108653b8b8a82470d3467f8d130d76048c2d685c927225f3c68641238aa20d34689802f19a225441d086e3248e090c09184210c225a44aff8b8b0166226417d925f059910861a68551005e0ad466881230dc6491c13989510742193c4f1867d1a1a0be4c6a44158fea2a0a091c2b50dc6491c13985511a2633fc29989510742500c33589e3141e5af4aff8c7511361b2c3a48122843b4da444c92f50c3618e42d889b314465814b9041238dc6154437e84ab0ce219ac2b2924724a2080c214848d092a1c3c10e8edf00f21adc0fc81230d650ac617d8a771ff60ac21fcd8250e090d362a890b9069a00bc1fc8d791a5a318c2a887392806385c9c487c887f31054017834d1ac635041fc88a71ab10fe62a8864f07f110561a6841508424d8497d889d291e21945d94421869a34441a68739261a4e9220ac34d18a6193c61a8551114e31341fcc73922050d461928e2a869b1ce42a880ac86971b2c4c58574867b1c9c12a433990422202017d5890d520f448588339067a61142a883d12c5219dc327977b03025c04bca81fb03fa18340a58f8b310600bc03e8432867b0f44ac486a9030206ac1ca433987a25d641b695890d5206041ca81ab0aa20f444a742e7aa76) (ReplayFast.packedGroup 6 0x1b7420d88e710aa38745be84b50962092441888330a6a1d4497a889b106e22549b485c68173082c21281110126153c390859d2552015402986bb048e239c05c973f030211540e989532f3e24520e9c2b10756074c4ad838b12ad1156954805500a2525c78682ec87171bd49bd84d70b32282a0e9c321064649ec49d40b9848e3ae405c832913be276c4eb81d3139d091e75c89ab134e26d44d781d3883614cc5be40b98d761bd402a805311ce02e44e78a253076288205cc2b10746277c4ed98bb13ad024e390859d0e72024c46b805500a6232c47382b107460eac467805d117d024e0328063041e008400f805100a6019c05c818b03a60e2c1b9809283a7007c010806500c6083c02880530172062ca34806706ea067c0494111884a1ce4105872125520194031805700aa011c028805300d2152c2a898130a82083c231887708aa292c51d88f912ae290446d86bb040a4d241d8856903a602e482a90c7202643b425d8111048e583222ac06500c6083c22a846191ea234c9be88de88ab0194028805300ce02e40cf837308aa14cc8be445580ce01941b9805100a641cc4de444789ba3a1a21bc021003e062a218ca3727c22872212c20b15261ccc39c842500ca018c028805300d21c84218820f11fa081421b854b0a82294c2998fd0886f23f402b805500a228d402e9099076225b2218d2a9150a019402b806700d2153c2a8973f0a82294c51a83750a66106c8c844258e664aa43908a8514c610942a7855114a628d4299880d095a2862212c06500c60144029806700d2083c47e8eb101710b3602a80510c8e0bda0e9c06500c6014402981b7041e074a158c05700a2461423f8fe684171ccc954805100ae128402a8053056228a410588d70f6a2f9c16689cf033e269c9618953049e3f6c6479068859b014c02880570942235c5f38021003e0ddc0c5420b80a2015c25082b1146a1ccc5008a2104160b2e4e78a2509ae269c4608a308417008402883d10302082a158c05100ae1ccc15882cb036e01940338d611ffa0dcc8cb805100ae014c407855b0f2e06947d68e271ad10b2e46f806500c6083c3d042b18e66015c02882b11ac23ff2158c7330596015c02992a90a5e14945298a4114961aec36888f9265e12b444091d905621bb2165d2a900ae01446b08ffd0a662a043b28a128563015402885931fb611fc8a34279870209120cbc559253e155a08fc05100a602e475e962b17cd012632a806300ce0ad41818048818b18c4c0540c388d21a2c34c8e42801351e4230929f04f21b9c325973109ba5fbc0b1807f0012128406180c511a9002626e97ef02c651e4373864b2e62118494f827900fe131c00494772a821824363846d08de065c2ba811f069600cc19a8e9a84db0c5c632801a84af307c610937d1835086617391a283df350c6ad82ef1af9046e2e49710819b14cc26b906d1e0a231a00bc0cd0dca5d3409181a10746154400b811b2aaa0e8c9aa9361086d046e066930d069a5d340d080170246046c21694790ce230ec5c6411baaae2dbc3e48bea819b033409181a107460ca401780170236555c158825707c62dbc3f1921d1e55046e06681230342174491e87d725f620cc44e811b10ca0c1a08dc1a1024600bc06685d1247a4bec44e82b1291e2fca066c123034215441a680170c9e5dcc1e9952d019a1b34371811b04060e8c19483e90fca1f8c3e3921d06c60d8409c824304020bdc0b893f4834300bc09181a104320b2c0f7826d173907be2a88123069a00bc0d0821905960b3435d80170c9e61acbcf8257113a0e843f496292ec20fac101811b03de307a08dc0cd023601ec03c8b230cee4ee2166c1ef1a710b2e0d082190d76048c01780172c725d341d08257183609eebcf8b9884af0f8c95792088433068437a834d005e005c0918ba51a863594311846704324c34b1c974d074230a48108e5b1132277c92f929f085a51e41218671059a02cc5c64219805e229c6ad41ef8d7614ccba58881259661ac90482b08343154401781231a8a35f45d381a12c725d846ae89df0c4a1c546b3846703de396c0668c2a834300bc1e98c2b1a8a2e9c10c871b074218940918d7d002e1bf438a8d6708ce396c4ef8257034235741d08d45260e4d7441a4257991a394c82d42198c4a048c2a8802f1afa1b5432794030e5a54b44ef83a1185618e46c186931cb6119c6b3401784f60d34bb09639005e0be4091801704322e9c5f98bd117d60e8c299825712222dba12bc5512ec258e4066979114de095cad3953b2311086600b834d0aa209ecb1497612c7200bc17c864f0dfa0bec1658d5d185635f429980cd05e65e4453797bf04ae0a8410c95a72a761b2488d82ad1f2d0b2e2a896030d9a58e4091832926aa0e8c3e987d70f8e20cc1b082432f2231441658c38860f37bc6d693071c0d005e0918017084a005c17d827b005e0be4091844708620c1c6a14447aec2277c2a896030d3a58e43278c1f1ab60334179950d05da29bcb458f5d082635dc6aa4307824610c4177c8a71ac9005e13d9639005e048c1588017174a11345ce42b185de23e200bc12307460ca42a8827b2c061b34b1c82f90562005c35d84fd28de2d943e280cd2fba0bb2158c27b2c722f3c4538bd884f700bc09183a107a609ec183844705de115419484fd0ba20ac41bc44558246)) (q (ReplayFast.packedGroup 6 0x476c00388ad11d2233c20d841911b6370c46f90bb119605dc0ba824d0cb1001e02b91db00a203bc031806703da153c1e990bb00020c74003932b23d104ae024895280e325945f689b8807b01c40358019039604ac01e819524fa254a095c06500ce5cfc095836b120a454a01ec1cb00e200649548051007a23a40e98a29016e12cc7f841d3a5523cdc2a58a591482282c15c8a80807b01c401e801900aa50e20e5c07100d600f400c92a900aa29f4a1c896480e300f495483d1079e01c453e8965049e23b4032806300aa014402981d280e3018c03383cf063a241400d403d937200f41e78049128100f64dc92a900ce01a403589410bae00f200cc01900e20eac4dc407180320e84954806700d2175c1d5803da552015402889bd00e226d200cc3a1003201ac4b483a1003201ac4b2819512a64aa401e8960832b3cdc2a5895b12ae253415c896880d721dc439860480334aa402b805500a2014c0338069003206542eb806b12ca25842da80ef1ebe47948f681cb08fe22fc1a6895280d7019c9548069032a175c00c8051048e01ac07782c90259091e1d289ec832b00644b483a513e901ae1d092a9032a0ef403585b51452082c474406b87420154028806a8417154479b4195a5520154028894913be01c62da806a807b019c03485d700ae01442da807101dd00661d0806300aa0144033831f05d9000e049805700a2000c1058455003200f4b398841032a091c43b981305962882123c2470aa2008400f818b0492118446d424980a2014c7794247934e254c1db89ce832b019c95480690c8609fc3c0403d80ae014401e864530260fcc43b812b80c6019c18a403d946e0ecc4a9887710e6181c1d489ce8033024c001820b08aa0064123865500ca015c02a805100a603bc84091c92286470c070843d032a130c81d88170072041c0a98771007a04ac8e8833b2c4e463a123d67300ca01a41238a3b14be150429991cc848f4aa402a8249059a091c35d8a8112d250e44de4249ace6015c028860d302609245104247ace64aa4166805522864dec4d58957049e290200cc4550dea082c001809300ae01540288019146e604c50e846310ee18844b88a970d764e5c0778f2722860b1444c40198006024c00c8247026e40ea123c0190676000c04991c900ae470c21e805101de038402a914300a6420422a820b0caa011c01c8153121a1dcc3fe810b24b6130c8e882690c42006c7d98661048d006600180932392015c8e1805101de038402a914300a6420422a820b0caa011c01180670032558c237903b0072054c238906504ce08e489144719aae296454c897e88df000c04991c900ae470c21e805101de014c840820b0caa065423884f5237d065607084c3102620543b1875d2c1e594c85b81951f3d006601280690b0a448c00c8411237d006602a914304ce015c8e1843d00a203bc070805321020fbc237903b08e20064261447188ea06bc7cf446f887a038405e44558416000c049805100ae28d4c09887708aa270402a914300a64204032806706e6397a22ac96d07562702218c05101de015c029984d210d0e2e8e4847f238509fe03180670e760b3418a4111851626ca001c0030222082c51a41e3950a25b412789c083a7083c6e4412d80a203bc02b8055228a11fc8a441118222000c0e98a37152e024c02880ef07420194031805500ce01a409688ff016e10944b882030c8e35bc49b82f9256a61aa096c05701260144088800303a628dc4e580ef00a606dc0f181ed274e04b413f84fb14ce0e2c23f908b217619643bc877d0eba1da4af88bbd236a06cc2bf438b952e1aec02b91db0ab610c213fc051012628dc02b85531395074e033809300d24aa48a68003071621e40e9827e884b014402b93a701de014c4be81bf08fe421a13fc06525fa024c028805311ae09fc0cf802c8717024c001806700d24aa48a686fd0dea0144077806300ae015400f802500a611c41c58a4b144223e451d8a410d761194310939711322244b8e92c10512151c4348f5f038a0c541e988da87174aa4028805700a609245098a05140e282c36989cb0836421c8ed82b111a6078c9d3855b16f90ac609d89a28493007c01284712552015c1248a2514b2106c25691da8493190c95486fd26fa4dec9838a3115021a1c36088310c6e23444b58a7080070444049806500ae01440298069047a3cdc32298130b5a0fcc231824905624aa42a5855113ba150400184611b264f52001c06500d2150423e805101de015c02988f9149628ec52088db0d764cbc102981d12fa2204831910101c25aac247800285630194031805100a6019c0348a97143a299c35d937d13ba4e5c52a88910a9a4b0447f8bab0a8d092602880570c8a0fcc79b806500ae014c0348a9d0a9615444ee854114a64f5c47e4111812601441d0805702223cdc322981307e6118c1248a93292a1b3c451928714c60e84032805100a62774437940914a605c42a68ebd11f909261d0805100ae08f42d68645048e525436786bb2a91091e52f8a1324d24bbc38886cd0a0d044604981d30221082e04981d380a203bc02b859d233211fc8ca4111874228c451a949511464b2cc3589148127024c39940b9aa4a1b0c19188e28127082c39092a9084a015402380530e721954088859d0126153c05c88b31502297c52589bd1462) (q (ReplayFast.packedGroup 6 0x36548cb4021a11e418c2ad908a803f1b8405c40198a6a081c2af4007874a0e8c6044003803e00844c8800700321c2c001806500ae0144029806706d627041d78733152601040778025216641e48ca86bf070223f4087808b13fa05e41e6878712da1dec31e95fb21c900860018019000e1c2c399802500ce019400f8375007a008c46188cf11961b0c1d78d75230657ac17283dd070a23b417c8020807b0ea401e891f04f100f64ba89bd0d860c9436793ea80470064003800300a2014c01e83a1075e0ecc0fb9599133e250414f8022807b019c032801f06ea001c385873300ae015401e824512ea1b3c35d95eb29c244ec8ca86ed131216b42c997e9130900f6003870b0d861c1444891fb292a27d44de8041254e0f344b4402580ca014402981b72a8a3af2011c05500a201a417b82cd092d007e00f80250046001c001806300aa014403483a1202e0bdc166865309a1008e012801f0006018c033803d0046199418f40238c0217fc003870b0006015c02a80510046003432086470cc60f5c8e1914323a20af42c989608047001c385800300c601a426887350ca6008c00d403d804a001c001806300ae0154033804926ee0c7c33a97e9007a018402389c080c30184497803f1235018636d93fb26a900f600f899f003e27f4003800300c6015c02a8067121e0c7c01e867511465fa42544049803e001c38583d7009201044cf404980921b6c19494f712da00fc4ad4049938200fc4d7404180ca015402980670e660dcc8704025803e001c436801f000e0094020899f008f242c3e889b480830a2400f800730ee228c90e803d24de243a012c01f0c06001c02b8055115e16ac2d386cd0b5a0094020890f070224aa020c007075e00f44518710807b4b2c4324025921626ac4de853314ed007e003839d0e1601940338733003d008e482892705f62592010c64726ed007e1b99182803300840c0801f02e2001c00c89db2436298a00cc01913fa1d34c3b899e80330ea402089c919ba20cc529854d00310086010801f02e2001c385805511be065c47492ef0e9a23f2010c01f004206dc003870b000601540cb84ab296e081431a856114b2352c5054021876a001a00fc01f0042014c0288eeb2562001a010c13d003f064c003801f00420ebc4654021803e237c00f8171000e27c4347944511f9007e0b8800700ae014cb7781810742007c03089db0a4a33744eb401f82e2001c00f8a63015226ba00cd89b0031007e02088508033010451a4007800e00f400c80230006011c00184ab00c601a4012801f002e132a00fc06500c6008400f820f0316047c47e88f51176236c311853312dd011e33b92a900ca0154010801f00a2588c6b080611b860414390854f023e232c17688e9122222fa01ec01900ca019c023803d2552000c032805700aa01440298067004619dc1b58049150a27044c881e312da2a4c191912b20ce44cc1d586bf1da6551c03684d50a021c8438d8de914a50126033806506d600f41bb800300c601a426581a1041e0124035894130ba242a035c05100a641ca024c8cb117e230cc5188ba808f0dccb64403d879e01aa012c6e5088d0066001806300d2001c2658003261a0194b1180032552005c98684ab007a16b4012801914a628ec47c8a4b265e4d2435d88810dd9006636e801914c6297c50386210a6635ea00cc05101de014c0238a19142614cc00c908e808f4c1c96088390aba229c024403d802e4c34954805101de12ac02b805500a600947af914b009200f4023404994a614cc549404791f20ac4469403d807a236c51d81bf265e4af201ec461027626bc9be89bc804b29645058a8514824df454040198aba20ec94385112b7a07144694007953a000c50e801914f61b0400340198032265c0118a9d14ce009435d8a96804b28743108135000612ac9cb8025008e226454385ad100a2a5cb3a86d1290635ea00cc00300c601a42698a9d0d860064533803d008f000c2559003143a0ffc1759396807b2a7436185ad152e28749cb88970fea600c4e3402580ae015401185c92fd1008e001806300d2134a00cc003143a001e54e8a6714f64da444892c1112e1fd4031805500d24c1c2658a55253e2a5c54386d12789000e0498003000e0064024805101de018c02b8055003e019c18f80b100362414184849b05da24544e5802300de1094714402380ae01444ac8fa480332a2c5478021003e008c01280191b9a3ca452d4019951e0194031805500a2014c79b8019253e153453e88ed041e296c97782531d7900665478a470db2296c26b93f11122219449340078006024c003803d0032011c0388a2d041623b2038c0ad025a04ac038412d8a96153c46b412b80ca018c107854f00020194031820f00ae014c03785512102470c99691cc80e30004954805700aa01442db80710256235c47488db0c9e128c316804911be118c45f88d310de126c41882f91edd04ae02880530aa207dc1e9812a80e316dc032805700a2014c0338069086e06740cc81ed077e218c5f4404780ca018c0db820f007a008400f805100a6062c75e40078126000c00c800700ae01440778425139601bc1c540078126000c01e801900ae0144077838b00ae01444e592a9000e29f44f688ed0a9e0f4c0388a46800f014402b89cb00de4e9c218812d2552011c010801f0966) (ReplayFast.packedGroup 6 0x81437e856109562f5426e800306210dd6177820519b235949978f4a825b032c096434b85de07bc2a5834b03de152c177831fa41222743f483752eaa3332177c1ef2e9a188458486bb2412226444b8891100a1f1c3fa92c105de152c57e8b0109ba119425692f724465994ac585470a5e14e404283ff0d32136c0bc94410f0e2b443b8950b1d1d0bbeba68b090d761b9437e979b15ca0e84ba5803d0a5e2b4426e85d50a4e0c8432f41ef83de356c904889d0fd20e04667831f05de07bc6ad9209112e1fd435d8ccf2d5616b444c88050c420f4c00b89511a92277c2569665278e0ffc8018d54870307bc6a984671ab6482444d874911224b0444b87f5113220144ea89d10c424d2496c854709aa136426d83810aaa35240db84ad25ee488cb3285610a5e14dc29c808507fe08240bc94410f0e32143f887532fce1704204438183de356c904889d0fd2005c57f82052ea6333a177c73905dd07be0f788a71aca2c0429993dd241107be00b838109f607ba1c0c6bb0a66482418e88970fea5d2c6664375840a3cba1adc4ad110a26342ae434d89f614cc102910d285e418a18ec6bb0a664f82177c34d1afa0bbc18e434d85da0d349be831c869b0c746b3844d19a10c76176831d1ab65d349868b09069735946a7932f09d50c76328831d2e9a1b94986872907421aec31092091132225c44888050fea4b041a58ae5007a2c0457e974b15a24b64c1f98288697482444e87e911361d2444b87f50d7633541028ccd0ac25aac2558a272db20fa218ec6bb199e482444b889d0fea1fa4b5585ad063a0c7ebaa8afe863b482444b87f511322014310952d07a659c42a893030d3a35244ef909330524f1c6ac83ff2f6a3552109c6c30d76364410942ed9ace35f4176801716160c746ae853326624c1a18ec01716161bf426e86e5261a152cc45820506221b2c2ea806d066619ec19884270066032c150870f19250c461b690df035645fa176cd671afa0bb46ae974d16161b9426e8d511efe119c66a883f107a20ec3e787c70fea4a1c2a185470d121a6466d974b06b214bc09c81c50a52104c24242ed9efe20ac6a842d78d7655cca0042cda1be435c39090e284af03a4614825718550b2e3a293f881d330ac0748c270c2a30a435d84dd18421c0c44c889711224bd442b87f523f65f0461682cd183a0d342a582cb11aa3b1a166c6bb1012424c8428ee085971b941a6854b11aa0b5a074c4dd184203a49b4889b0e92224496088970fea22643e782cd185a30a435d82cb278e277c2198c1d0ac212b460d42cb9852251c4a193c713be10cc60e8469262e1a3c2a386ef0dda210c29b855b0b5a17049288413090a241c06e943a81d330a41668c2d18460bb444b87f511361d2460d80e90a5e188444892c10f8e226440286bb09ba1b1c1888c1d30524c5c1ff868f0596400a188c69f06421b9461496390a960e84293813912463012074c2cd185a30a435d92f7183a5d2c99280e9157d0bb661486bb28022d7a166cc2918421aec1668c2316be188ca00928b112230748fd979328c10b3661486cf0d7613ec30d93692516225c44887f523f64bbcb9282cb8b5a1bb212ac65506120952162d2d91a190af61d383e4856309bc25f428989724aec917927284ff11f484b427982be4bf2133cf992a89008e01190de84a745ec86e855b21a909366b48922849312b44154247811a0a54149983c846348bc66a421582be5512105c6bb037d078e10283a707ca178c3f141d38e321e620e5d7cf240906fea3787e32ea9002621680088343180c2fd80f50b9d06561948378831760f42a3418986120312024c6bb1c59011e98393c1240901060ae9492807b00f435f8a6b0c42482444b87c70fea41b42998046807b01245608323293e225c3de87f5300648142d68b11007a2c5402085b5162d00f6bf582430079000e001834a82d7000c0b5413d80060622096c0030ad5032600180c8824b000c092412b80061ad208fc0032fa90416001838881df000c18840b98006398a058c0030bcd024e0018ea6810f000c1ad407f8006199a038c003188101be001860e80db000c4c7406b8006262a034c003130d019e001898280cb000c4c04063800625ea030c00312f1015e001897680ab000c43840538006259a019c00300650146001807e8093482444b87f5300616b483685330f7a0c8c35f8051067e088c0298b2d009213a4b214053a412225c3fa906d0a660c8c48e8aaa80a3482444b87f5300616b419184dd00a2014ca3c8055123a4f1c5584055a412225c3fa98030b5a51e431086bf1686015437293651691015690488970fea600c2d69479168641b4297889123f61f1c01e85910f5e2d242a596390a4e0e8409c899280a70c8c31080511d1e482444b87bd0d7e0cfc87987f53006226440286f500a62a242329223305256bc4728b430ad2510c31b971d007a04341f882af010e0854118874080a7482444b87f5300616b401e82432e0a5fac56496c3158d014626e80498d8e482444b87f5300641b429c85370a5e1ef444c88050c420cec1b683230d7e3a3c19f9155024e09bc31384f90e720ffc8c19829035606cc5348f9b1c660f6c7f6404786460eac7478d691325010635f8b15278e0cfc83a8b12807b1afc19184fb0daa1c1444b87bd0f8e0d046b48364804b000c1ce892c8047)))) (q (q (ReplayFast.packedGroup 6 0x63c7ce405f805a06dc8dd81a90073002c78d8f9d01ce03948da838122bd00b6034836b20f5002e034907b03f640d408381530252460c034907b009607ec81a803902a601fc8dc802d236a11243b9925b00be13fc8d884fb2702002c00d827104d20d3a02fc07f237200b49c0805f1fde01a483d81fb206a041c075876d0eee01140e281e4805b02f48d884510216017c7f7807f237201a483d81fb206a041c78c817d21ce00b409f96b72a0a13ec298876d0ee64f8c21790fb0ec61d843f991af07da3e74b1784050812020c2398903014e61f43f3974282fb042c05e91b108a2586a05ec10b00be01fc8dc806920f607ec81a810702a6012c21f84ff0eaa04fc07f80bd235e01fc8dc806920f613fc21f81fb206a041c0a9882701121704be291bc827f07ec81a806920f600b46b4410b80be01a403f91b920f6042c8d884ff08fa3fbc0fd9035027e3bbc01680ff020e054c0258755017a46bca818908827f01fc8dc843f2362042e24991ba80bf017c8dd40bd88ae05f202fc07f2372017c21c84492cf246d202fc07f021646c402f938103c203c409f81fb206a01a483d80bd02fb09948c1816900a104fe078986880bf01fc8dc806920f613fcb4a8499216a04fc0f094f92cf23e7422b845f00bd04fe0fd903500d241ec0be90e6821701fc0fd903500d241ec085813f21ce4e04b4a90b502fb06e46b4413f893a03c4b2481e114125eac94b8f9d296642d404c813f08a259e209fc06920f607ec81a810702a6012c78d91b5027e0d742bb84a70afa160c1a38754827f01a483d81fb206a054c8d7847507ad042e24e807f00d241ec0fd9035020e054c27d95f7235e04a43b98761021646d49c0964903c25eac7ce80812c79042e07a82b081d701a483d81fb2fe101fe03f91ba81270d4c04a407f827e03ac04991b502fa58fc7f78305036e042c03f430583f640d4034907b1e3a575400d80f7060a2f947ce417da1ce07ec81a806920f608146b484fb00fd04fe0758093236a01a483d81fb206a041c0a9804b0eaa110c27691ae81d7024c8da80eb21ce024c8da80d901c257540f08fee801706a4005410b80d241ec0fd9035020e054c27d850f027e46c43be843d0839024e0fd903508ba0e2485a80930216080c0da95b108fa53ac7f780dd02fa534a085c45d071242d404990e700d241ec0fd9035020e054c094876d0ec606a47ce961d08fa042c1f4409380d241ec0e2809323750e261c4807f09f601a483d81fb206a58b46b4438980fe13ec0fd903500d241ec6b48069005a5a548dd436b83f635a481a434fa37a167c89f4347983246f20fdc1a503f5063e0c790b483f706bc8dd806920f6439c0aa804b1f3a038c27884f5237246bc9c08199216a043c0dc808503f6006c8c18167068e46c4afd87790efa1d74af98305014d0d1e2498451323e132a158c451099507ee892918283bb038c06e834f1f39047e185830903f501fe173918280d346ec8c1806903ba5954a614069a1ce01a48c18ee7235205841ef96f522bd01a68c18f1b068e1a94365806902c2047c81a85132372147c8d8843f009e439c1b5938101f601fc0ce91bd216a0424158801b04e260ca158c16101f601fc8de90351f060ac488f434780d2144c2a69381297e56c2034c161023e40d428991b90a3e46c421f804f21ce057427d836b068e079c0f990b5235204241ef938122be0e2403491af237a022425f85c1104d0d1e1de811f9e36460c08f84f70d49047e28d85211e36439c289918303e646a49c083df09ee457c2ba8101023e0d1cae5436b81d6038c06e91b51f3a56fc7f74157821e012c0dc80eb15e5017e0ab84ff235e46f4220803700960f6c8af836b0b2a20a43f687df0fee3bc4484858f0b2616ec23e913f07de017a1b5c04b237a46bc27f815707b6457c220803707e21fdc412853b0b821cfc07190e7034a0daa1f8c3db22be110401b8ef11212163c2c985b10b6611f489f949307df57d406d8fee87b7110401b80e504e21d3c39f94930fde1fdc2ca85b11de10dae1ed84ff206a460ca77828106d606dc61e43db82d2460a1a7d4eb1fdd042e24c91ba812759e47f7400ba36a3e740b480fd0fe6002c8de895f01260fbc8d8400b8fe646d47ce80e700aa0a04005911f07b646e4afc94c320f5002e7ce91b500aa0a04085834f0015042e3f991b51f3a01548d8810b08b20fbe8d784752ca1042e8d88281021640d41a7c34f19cd042e8dc91b51f3a039c01b815b021644fc10b9259235207943b4964d2f0e3fba1f4d62f1fdd07960c990b480171fcc07390350872114c22791b9235e056c23a840b03ca15cc00595f3113e09ac89f43db8872114c22c91b1235e0fbc23a840687af2a7ca8543bf8caa2842018c0310a590e261408388877b058497681b48713115c080801c870319bc89341c39eca06f40e18fc085970b2cc35437588d2135c721434b8bde48f466f42a988ca18c430b88050f9e215c42f847926de0aa4062431f8c5a559a188d41910dd04f60c3813c85df5f9c9e5920884db1cd41364201821a04242a44015802a577a0fdc4230e9d034e10081fb01e2034a176c4e1066e15d20f7d15b0e424572096c5330dc204ec1028563107a1f1c3fa83590d161bba014c2ed06ea482444d874903de0d2c177831f040a158418884ab0052009c09643118dca) (q (ReplayFast.packedGroup 6 0x4d5457a4187912247ec9078af482d32c9c9868b3282cf0284122416586520eb426b817328e21e2c1614161b102388a0a9c13528810516092801a82631aec37d85dd246e57fa096d17f0e4245e208cc02904ad03e61ce818d013d03d6328871c81b73d940e190ab03763f9a068cd9720ed02f626b88ea814b43548bc83df22a1027e1978356813b2d4411b8ac916a64114559408f818a38fcc1140718f8e0d92030c6470335010e329804280b3347c0308097011e34040388d1b0c861b942a7974d0e5e0164607409795de01840478d01040a3474a4f889d0fd20f941d0963919e63cbc672406180c23482047cd0d1a3e229c67240719a3a01c468086d31a3e14cc395809c80e3347c04f8aef1a3a1aec04b80711a42152c047409f812e01c4690854f1a02048c6798d0d09ae1e3204ec0a118ed025e03882fd1a41023e67993751a1901c60308d1e80d31cdc00540619a1a01c403083a113d2228c965886501ad01860308cd3030201a4b9f98a501ae31dc3d4889102aa47ec68092ef1a32021cbcb407180c2334c3858aef00e20ed44f4407191461d349658171281a31dc3d480d680d333cc6868f21251501866728069272e2244030837115dd01869cb889123f64b040308cf31a1a0b14ac684d51a024bbc2a680091a3101a635d8d1c80c31bdc12e4059824633cc1e88cd31e421a5c686405786aa0a145a0401180a64e0409b832f220e014c00886810ff254d2008c137065e00449d9832f220e075c02b4011865e5f6c0088399053e03e40da4011865e441c0eb80112dba015eb80837280230cbcbed910700a61b2c37f83910022029402b805900c214648679593203a128c11e806908da58540f040698dfe1b2c197851924d5018602985b700b30cbc02c4057865e015c02cc1d7065e54d4883405787220cbc02985b7219e155a029c02f001500c637f872501ea181c0a9402f800a1cca006c137208d0016006832f000a1c6ca23802f031a0d5a017c00d000a1c6c63d82a50c1a568ca2387190cd619c419793b30dc61a9c02b81b9005e036c018968b247e5102018cf99006200cc08c805906e6441a018cfb9099601d40308b40805f00bc0c389731f320c9a002d759026e003419791072df25f6c9d980530dc61a9c02b96fb00621c8ca768c7b2b46183415297a1000a0ff40c18032806300341979107297e5be49d98053111e015c37186430372132c2ef832f220e5f6c13e818318b23cec01882350065014e029832f0c861bfc1cc85fb011e5e843ad845f23065be403881b480a70cbc034835702625512006c32f0d961bfc2ba806503261bfc365832f0aea019c0dc80bd00ca31ec1e8805712ba190c9d9888f012e02748c196f9297e137c91296410956061422d813700a643dc7468b41046a00342d591bd013e04b459980d11bde04f6c2e8bce825b037c17d8c4b0b62312206fc0d70b622f2a04fc09f05f603449eb8acd15824df456240d19596319c0688c5a813f035c04f8ab517e603461029886813f16c45c7812d1561027619793b30dfe1b2c2ba806500ce31ec1e8888f00ae25740dc80bd012e04dcbed80df0035025e7df86cb0aea137c321833b0cee19c433587210e1e027404f848d08b604dca318e1f28423974746812109d2025c28a80d122e609ac89640d19cba18a481240978242034404b8145200a46aa068c2692279025e314903280af0cbc36581a700ae04dc0ee40598232016413e9106811f0cbc08081d70e750186018945480af0cbc365807900e61ccc04b860d054a0a8c14f805700c21b9c0688143027a0e445a0873b2f4200140f2816702d2023c27183fd2d0a14740fc413d82860cbc36580570dce0a941518061053e1834039813d03f650741aa816501be05820fdc1430dce183403980790d9605a4a6596fb02c35e8400284e307fa1474b5240d1865e1b2c04b80570dce0a941518061053e1834399807300f20344a2381e529965becbd08005030600cc1fe851d23750346a058097b12e025c1ee8c7a812f0cbc1cc873300f206e437f96ed168207ec09882170c8e01cc03d910702c2025c17885f50a1a43dc2924097ad2a025c0688524842f191c94f97eb110619d417841fb98f60b7410b92432f7608ea0f2c1312839078609b8c5883bb0cbc1c740b98c1a0a9415180b883730cbc09b81b883af0a044e941b9a20e63c4bed40df820255a2020c61508d218c477084b3018a387424484830aba158413880df088201020d3c4dd0d3d068644b88a527e5066e15086ab05d20bca0c7c38b1fe505f651f909e82ab1b6426b93f111221c1c2ed85e10b2d03b618b80ec82a7035432285ce828f4b0496c413f8db65e9a092c93904390476324821e82170ee40d3408f870a023a082c6af020901a61e8806880bf01f402f41078d7e53c2021c09d008503ae1d782e481cf071c67040e18dfa066a06dc60b034102f637f82ec80b706e402d4009801255b2053c6d12d3d023e1c88124809b013404740838dfe1ada03fd0db21c101a6a1581d72939017e20782392c850156351934e8073051c0a684e5023a1a7a016c15502ad002e005802d03ba439a016c07f237201a483d802d237613fc8d880551fde0784b24803880ab01fc8dc806920f600b427f91b10016038406f91b522be114402a9182805b002c034907b005a017c7f780db038a) (ReplayFast.packedGroup 6 0xc9c18281d92d0a008a182c181035607f20b6c739067902f638c8723017a044436686a928ba0c7c1a783530336270c1a387030a660c140b64353817a1c8c38c834f0d52517418f811126f60d4c10f8a6c86a702f43918719069e1aa4a2e831f176a30dc12c8b18869f1aec3618213048a0c161ce830528cd0d1e0cd89c3068e1aec59e8c5530ba2f621a3c70311361d242af8203068e00461ce8010868f225c3fa86ef02d90c7e08886cd2eb2408444b87f502da1aecbaf416d86da091419186c311c6412462a40bd817a060405e801702da1c6439181110dc61b943549497072a0d1c299975906da0c7c379919e868f0e743a1431fa31e46541d59830817b05b438c87230dca1aa434e8347017a038401c8de500f201cc1cd873b045502f61a3816d0e321c8c08886e30dca1aa403f924312963c2c8c78f0720f20c7c09d98010a6602f4570434782da1c64354836d2df249141ce93b3002203b218fc3ad16ad05b608886e50d3a05b438d83d1063e14cc5ab82050276443c0709090863f08648f7416d82da190c08886e30dca1aa418f801703025d64a4b839b06da1d0c2fd82a50a66034c8cd8327aa760bd448083151ea10c7e088832716ae08141d6813b063d0c9e08886e30a660c9c5a78b3f0ad21be426b8b1d15c25de41ce88932d365b9c8a0432782221b9434e813b068e03846f2942f064d0d1e84682e720ed05b639c816d01d90c9e7e290bc863f1a7483f80e121dd0c46827979e860b03e4008414586461ea471888971ad201c2088c6e502220514bac83051669051637281111a121b8c6f386cd0d5232ac1918145002e36e431b818117a2525c62883ab1b050516372811119562cd437281111bde1afc68486e31bce1a74baa87e517a21ef4435822f1bd615bc6f04111863e1b94088904f062205145bc979f17fd051637281110622051418f904f0dc61a74191832728025e7c44c88971896313c99a97b10ade3122193c6e502220c4418f904f0dc61b345e58b650756093c1b088590e090c7e37186e51a0615a468386f50622050418f8c0b0c4661ac57586390516226400b885f19de11a467f431f8dca044482783110282096460541118d520e749d986e30dca23e4310831f10ca2264bac830516562b0c0888b2e863f1b94bac830515550c4635483cf28b90c16bbc83051a0e342460586bb04b22e220a2c73902890c161d6839d00161c6438d91a685fb37843b28df684d7500417d935e816b332c05a8d3d04d6351c6a283af0c361b046c740b59a8635145cc8623016a1b2c1358d470d761b6c1d794012d9e4a8cbc488991a82277c2f487a50e66171205acc831a8a0bc45cc87a9112e1ef43fa8107300641b411185ad0a665a0c47c80b51a810bc61358d471a6e18ec6a287af11464b2c5cc986b1a850ba632086270d8e5ed44f182732e0a172a13dd32510764a1c965831084d735141358afb1732219444e87e92eaa332a135cd3b1a8a09ec47c826b1a6e350c024c4d7262e20bc40f804929c6100c842426b84f61544135427b9a8a5d3412b8d430d7609ec665426b84d6332c6a18d450d7623e426b975f110221fc444928710321d2421093171a6d09ae6a28d430d76350400b8d3704d61a0c47c426b9a8a1aecba6826b04ad04362d1810d196a07361ce82d8821b2f7470582e9112e1ef43618d17064653c430982231bf20bc47058e052a4a22743f488970fea226442b880517ba0c24361833b14ca1c04704873900360734974911d1e0e08a468b96ab05ca22f42e1810d1b4212f4c1942f197ba382c3138e0930d6225c704984f1a2d0bb6116891885d31ea470542e586460d0216ed0c12122071480042d98e66002a05cc0b9072d0b1660383b319d90b0e7018da91bd6373c3b28e16856309c47ec40e581ca4ca2155c33700650a8e1d58b5705f64d7c43242a188d21ea444c8891317a2a52142d4b31fcd05060a0828509f62e5426e8b8b170a119c1508b87095a4bdc997852f101620ec66a8aa32ed6153c31f8ba285432e540a08285002e58e455183a1040a4cbc446414197162e545cb82a3056222449b480d705422e241558b87170a05049348b9125de5e4c5c742b1a3f638bc4f442ab85562e52151cb97172a0a845c482a3170e0aae9468b84854713745ca854d00122e3c977926917090a865cb8b95171653145c9428597162e245c28b9526fa2e4a13ec0a12e1d09aebeb889910ae1f3c30a84b32b16484c34a88cc84bb4c6c7a04259840a399a120c73501d908f614783a9055627a434c921e804342442858020847756941209246828b0c5c0a24239875e341a11acced042f159c10b421f8a665d2ca728c46811f12cc2448483011e545210ec10926ce04a210bc6e10d8a1a6a027d47500b1012e027804b0a11032606481f683f7245c75b83b516d1058e0b186b6800f001c12b83ab199907e639986e52f3507964fc8cba82cb08140b241e1ad9e01620e8c20503a1077626b86d30ad24f6c20141d78742509412b41d1a5fe4b620e6c30907d5061e3688186838705cc1d381cc8377074400d41b98c8e0b62030c66f25ae0184b23419b862e02fc00d41878b6a0c7a0b4d7eb2aca096421541678dba2e820a4cb5702922d6430a86550426061c381414987ea2c640b384b90caa1ce45ab86c32a4a05244488631258205a49838b3c831b))) (q (ReplayFast.packedGroup 6 0x40a40d581b3033e19dc33890d71f2642ac8a9918d04120ac20c2c6f909ae011c58e80b507463bf2090c02f0e32048437c80cd1ab905ae394802f2a9e357402382f082630cec0988729005e359c1d197fc82630cec1b680611a7e04c405e8dc11bb6367c6b38533095a0e8c8c39811231104c601787191ace04861d1918a817b34fc05e8dc11bb6367c902888711022f6c3e787bb110a08bc6ff81251bed02f61b68d3f024202f40c098a48243048419186d5024a08ec0988de11b7223e41168a3910962f240c0911718a20ffc29781b100aa525a098c6f909ae085c0238da2824b1b1c1b3412197a2011c5db40bd8df20c8c35f80bd17a22f0c0ee8bea817b1be405e8db911f2379c23486251cb660d417e8c510c4e1b1cb7583fb053e181c17b809b02d502f637c84d7024202f40238d888243383458e40bd8c4e1b1c8aa882f1c3901c60308d3f1bde374c70386f909ae02f46be802f2eb209145f982171c221b1c1b38070817b018469f8def1ba6381c70e8097906a4bec9aa8bf280e3386c3b28dac80c301c437e80bd01a6049438c82531652025c1b68af716ae1b5459f88fb163612b45e485370a7204c40c282290cee19c4335806104ce06cc0cf81211f8e09a481490d722a6463413884be84d32bdc1d196e721b22c2a114d187205606cc0cf83a31f2a42b4113c085043906165948b1b095a45ec33b8267014904c60d881a522f619dc052411383625b2a04bcaf716ae1b5459f802516160206040852f17922c6a040c4dd167e11a4a2083ff163612b404087d70331020640384770c4a2ada038c0d304a601c4040809715ea2ba45678aed0d7611a4721870509aa226440281130a5e51041ff8ae7095a59d2089d2f715cd025e32a84fb012e044c56880450489044e29784fb030a011457e8b0109ba51041ff82f1241212b417540458daa1aec1d1832928de5cdc09887c50fc6248c1b083e507c6044c022820904d21dfc1fc87b6830b2c9c59e84dd28822c641ff84ad05d6523a04bc097164e2cf497b8b18812f1b54c1c8184810313ec19d836d010200f404b4201a50e4b2c79640978d862c245938b3d2d9651bc1d184691c861f143f1868f29160f8c1f281b11ad21ab2040c6c31192231457a8ae915ca2bb423483251c861c1434784db09b2225c44887bd0fea4b0419f83410dde5f9c2a3822302b616b40bb9683002a089c04b407184a602f4092871901a60094038808104020a8457a420184022cf455686d505ad08063618705112e224444d87bd0fea4b043a494f105ca5d2c2ae855f11e62c9c55a84b50962081c234822904021d52040cacf048a1b5416b8aa080e3034c09280bd0e32094c012807115ae2b3c5698469048a1aec36a837709f62a8431194012f3e556c44b889115761a6426d87c70fea4b0402e96ab0a8e090cad285ad02e20d841b29683292e011456c83370ef24f1c3c28adb135a02040b4407189f61b0c1518af5164e2cf455a80390646188ca008e3100ba556c44b8d6904861a3c03842a38e32009401e82a18d862ba457681410c460a84a00955b157a225c347869900ba1fd4bf3891d2b4a16b4b41805884a7155409241e99102076690e8199a6aa2ada0c2c2d71549060e2e482e8824b02f439781f9005e04940a8cb3515d62ccc57f86bb2e6e2aaa092c12515ee2d5c58583a30a66472c173918a824b04444a88125161201245804125824a2bd45a683a30836470421a94bf2315049627e831d15cd04465938b2915d22c7c27e8afc81a71ce405ec72d0e521b942aa409d824a4e2405f88a70b19015e865831b0ad900e602b8af4805f00bc01c809d022214cc19c8d30815b34c467c8e491a2502760a081110dc61b3404e80172eb202b46988d271a2a33ec63f840329ca480a056c0bd1a2631d42e9986a813b027410280ad01a606ac88640d38dca1c6438d910b296a06447e140ad80161c648db409d8d9a2bdc16b8af48073027405686e505ea54ec35482e7284e468c3918039045502b601781410a5e04443718017015a02f468980d199e20c7467140bd8c4602f467c937d19bd02f626b81672b161aec69240ad9a4e345467d876519d5027637282e70e361c6417a953b0d52027439c871b0e2e1c6437286a9002e0604a4b839b0bf60a9419380d2813b509c04e402f8dca1aa405e81d9005e0b9ca9d82f5284e468c38d809d929e00e6a2e8314805f076405e8111005e1c6c04e8039259d027601783cf0e36076405e811100ae02b4299809d233e5be4922801106d9015e55a82a3159500e638d86e5147900be354802f0356064c1ca402f807202f4b1487390dc61b9435386a90d3a015c1c983950c1a00bcc418199241500be39c802f02a20db40524057873a0db40118151129d00e6354945d017a076401c8305030606140f480570326034202bc6e30dca1a9c354836d297e0e74a3484352b4650ac2fd86030c1a00cc39c83fd005e19f4b0b858100ad034618286e301a2098c0cf95a281a302f408886e30dca01fc0688739073a00bc12941e983b202f418b970110825bd497e81e8860b02f408886e30dca1aa4a338395035603420f4c151004503461b680232af6034201cc6e50d521a7407080392aea379403c8073292e0c544a741d9817a1b9435483d1002e0604bac81e9292e0e541cd836d0e721c5c2fd82a501a6) (q (ReplayFast.packedGroup 6 0x1b54066807d000a2cfc37e86e509ba175433d979b07aa2c6c5e481110086109c0354131800a2c2c55b828f16ae2bdc36a800516160ca41d181310f8a207444083610a061bc4121859302362d3a098d21d06f103365ab8ae10d7e00145858325167e2bdc836888110fe1eec3e180cd09f61b94bcd83a1026103365708b5715ee41b443f86bf0df22cd426b80cd103629fc7a6407d96ae00145858b3f0df223dc47d869d0d721b2c363979b15c22d1c1d0856715ee1b54475906d063e285c08a84d91102222c14d921d0f761fa400a4005967e01f459a800515c22c6c0238b56800b00140178137073a17f403394690e42027c008407d800a00bc321854b09ba04442fe8b1b095a01841b68721079e4664566807d00360bec1574005967e1be45ab8af7000a2b841b680cd166a063cb738acd005e4894bcd82e70d460e0c15787a305f65d0c8a88b470fca19b48aa42e7967e1be45ab8af7000a2b841b680cd166a063cb738acd034e1b1c5a387a3156d00163658137065e0e74b64809f034e00141738e82863f5dbc91e42af855e2ada088cae9063e13745938111064e2b4c365832f073a1a7c16c4327807a2ca218fcb1f16522c9c590937d161d04460888afd063e0e8c574431f95fa0c9c18f8ad2864f13ec59486c3064a178c3e28b271642092c3e0813115d1005600a82e4863f2ca457480a1008a2c9a18dc201007e228ca30431584023c92188c64900c10c16121905885fb0eac1d78b7085e3188477a42eb913a22ac910424b906a092a174c02f05ab1ce494c42d385460814810889d0fd20f9415183ad02810296b7b818f079e03d4b2d9693298e0292151c2a3154d0ac610484c10ac10a8e1578aab05462ae445382a0855f0abc3108aa6855f0ac455982af05462ae415088b9116a1c1c44c88971122226c44e87cf10ae1fd496087490fd20b4c55484692ab618c425980c50082151c344868f2eba0c34557808e85a70a8cc458ab885630a8c55c82b101ae2ad435d82a10e0e22743f488970fea0abc37288b90dea0b4c36381251542069c55883210da2123ca2183e51d1e1bb437784db04121eca158c2a315720ac4554854b156a1374004966f15610b4e1518ab90caa1b9426e85fd0282011455242b185462ae41508707112e1f1c3de8655055e1b9427d955b09aa1a3c0a082b1154217f4552804515690ac6360948b1ad20b92157cfcd05462ae41d09639055e1854559864300c105763838899100a4f84582922302ba021410e8e8e855f0e841518ab9054258e455484690e0e224496085470dca556c26a85fd1542225c3de826910161a240a08061154e0b941d5862b26de024c79742a3954e18841578aad251a2aa438382a311222ac48fd8e2f25410a8e15194792f2616b45598e2115690abe06b9369112247ecc3b814085472ab40aa8aaa854305045ec82a1155a5d543f192cb138657fa150c2a117b2050400b8bbb0546190c1588b671b1a2e7c1e882af01bd0ac600b8bbb17b25d345e382af863a2eba151c73903365c3c0179670854305041508b9f07462f6435d8d8d09fa51bc5b38bc70fc65d341f2820515590a86bac8aad2eaa1f8c1698bae8533152c252427190163222134d2872596309498b407d899200bc33b8101099601f494c831484a74d8434b83f90fae20cc16a424d8bda482211dc4b31ded011627e804484731ea444b87bd123108a696f8864842f00a405a41dd8d861c120e9c7a90489062636586a482db19540b6416b912247ec42b816b28f2005c04385ad136e30549078c6882d719540b5862f0c6262446ea416b912247ec32a885731221cd40b591fb0c3206241dd8dd482d718640b580c530460be42d6818503a635fc9078cd883a719341fd83cd0e3a031c0b441858caa0cf20b5cdd50f5e33e209ecdef02d637c409e8d5b0152341a0b5cdd91bde04f46ad81851666005c6db8bcf0c46556c34497371a0d04f66f781d3189e05ac09e8b3282d737646f781dd039a05aa0eec1d3189e37bc6ec8017179e2ef46db41d39bb237bc0c28b3303025c1c1e6816b1a0e1944a5080df0e7106160c287e32eaa341a0c7c02f28d5061696592871bde3cb46ec416b848a05ac44887a9179d05ae6f891fb047227a200aca2b07ca0a641038014808b0114c1c40df824234fc0db9759209e037c1d58311179e2de43828323112e1ef43e38131849a0b9206fd04f002e037c6db8dd9179e0914382862306462264747958b11f2201426d92f718ba209a06fc181209e005c0db87051132225c40287f52e9614bc47c862101be32745ff9829292e5cec0d883ff00a9037e36a87f50dda16b43e387bd005e0c8c17281071ad2088c1b28243248e5a0c31088050dea037c48e8ddf1b6615a431b8465055e488a090cd3f036e37bc090975902d5048600b8d3f1aba0e8c098836d2df252fc0db8db9026e06140909303207610d46b49081099607c40c741859a7e0db4090872c826334fc6f781b7026205ae6558017017904c66f781b72eb2357409b8329205235a449198190f890486b7c94bf1b7206dc47c84cb095a1b2c37e8137206e35a48e381d320f9044e37c920509ae220458e92870bd621ba05ec0611a7e02f46848ceb008e345205ec33b06da018469f94df026205ac09080bd030a36e45288d5d11f20e8cb6584ad1792044c8c385370a72) (ReplayFast.packedGroup 6 0x34b47998e23075e473c1e68240817334b406680bd01722d4c0648e23005e1ce4b3840c98e16090405e829f01722d4c1e68deb0e161b8439a83af0e22473c45285530f8e0df41219353312e330205ec0bd02c22d4205ec0b916a61ce405e930307a603b205ec0b916a6005c16140b9836e37ac6188b5116a608dc09d8739069a509c46c40898d9e1b6409e407f82b604a43b687f7011211147324079800a3de203ac02f2c05009e01380ce80e300bc1e8979a802701d402680130e66005cbac8f3507a2190c0db80790df201fc1ab84d700e22194448889d25821fa42a193172e8617ac5fe8b1d188501c63218071017a32941248c9880ff190c0db807f017231fc05e8d308173188c43280ad112e1aec20a407f99de0d3c684407980ea01340098733002e5d6479a83d10c8606dc03c80df19fd01e603c8d151a2614cc36982d680f31ccc03c8865112e22743fa87e92e86300462a86c32ebd01e63218cb3017a381a03ac0130e66005cbac864302820d5c03a82a117b501d637c84d700ea150c98b85eb16ee2c745e040759066226c03a8245293e2e0203ac8331136044c0ee8bf2802706041bb81b7002601d40d581df0352076c0d2809f06da42cc818838d1dba087203ac07900220db48718075030242cc0098377036e468c0fa81f31fda41e4045810f02f21e1c3c4877b0ed21964b07847d09f63b2203ac0e301ba3e6ca758fec802701e402681812e7e629400986a907360e5430182a503fe06ac03f86e90192015c05c807503f903261b680e703fa07dc06b80c881cf0db44e680c98b4e26fc115407f80fe02e4b42849900a102e602b80f3219501fe0fe852103ed004e03c82af009a01e4b9f836d030204ac009807f019207dc06b90e301723fb206bc4930a3e154a05cd0b3231e6294ad0826322760b2404990310362045c27a80b881931264b4c89cd1d424c7203fd73f00a30db48d14013ae7e0db48d1973f06da0604c528079009a1bfc0db807500ae513c1cb86a3066e06c4064854d01ae13b429f850f0a262ea429e903d1ee6004c8cc805104c2099403f90e3064e0b148599079096e055a064c55301ae058c27680c880eb01d417a80d680eb01d406b84ed09de143c5d491111ee603cc73c40d786da29a203cc02f07a2497202dce1317ee08b4664404d83025c1cb9d8377009a1cccb83836d2e76060493d83cd314a04141bb81b7035606c40d980790026016c8558f93044e40a202dc1f7036e016c806904d2a0a0d7c85182df1f8d016e00981f7036e016c084821d025202143b68f711efa1ddc0738f8907be0b7c7c6405b9ed6021402d40798d525d3c2a786a3079a191c37f81f10d6e058c07a807b00f201cc02a96190f35016e80881f7200e26b43c3877b00b6407c16f8e54809b0db40db90b3035606c40d990e3009a40c2037d73b2e0e060493d83cd314a04147908a152e765c1c0c0927b079a629408286a906420a7c1fd86ff2582035cbb8806f0e8e0df40ae866904ea51e41ae40d7a5825cecb83818124f60f34c5281051e420c8406b8169046a0bdc6fa831d1b750bde9b488970fea1b045418245123a2f6211acc911b32072c6ce4169a60e121c38188e30da61b84674415d8dea043426b93071772326c11a8da481af5cecb83818124f60f34c528105053e0fec1bb82f701ae050464083671a41035e190810d06ba4b0479081b702d22e0c5dc80d7320e2f140ae92ea82d304343e192c1064206dc0b48cb914f229d46d286c325d61c0c96c8e8f1132225c34784db09b235a43d287bd06ca0cfc121822525a260f417c808d810a023415941698d521b041b38c9b2746225c3fa82452d5616b4c5b816927d206ac0638a8d2fc50d9e190891c86bb32b45e9891d1bc50bdeb9d9707030249ec1e698a5020a3c8435483210c8e5d3c2a7904f0e06225c3de8357028231cc3098058820b1aa435183cd0c8e0a7c88883670c4e5bac303810507ee0bda1aacd091be60ebc0c0835518a25ce41e683c286ab0d545e8435787a2037a1aac13d29be22846f94353897212cc6c4434f8c4639245de8c0a868f33d46818e491a1d0cf633c84572cf502b6056813c864f4204a82903a85fb1914262849f0b6d0b9e86081c72121066617e814081ff03fc0cc42af83560b6214dcbc305f61f22139c739003507a60028b5a83b35be4265419981fa03c48444131873a09145fa8e250f52046c5ac889d0fd25d54699411b9c4a1ccc0058bf510ca225c3de839d048a3edc0c081b706ee34cc1b682e5216606ac0d990e3009b3e6c1038226800b013400280cd8e7203b2035c4dd001101360028b53163601340358b35167e0ae45ab404d809a2c6c0028b53022212bc2648739010338f48cc404d800a622c57b8b3516162c6c00283a3167e2d4c25c86e116160ca430b84d708ce4c1c72b8801106220bc41a92c1040e028440287c725f61fa441c8ae10a8a11dc9a996bb0aba111402683e280d7194400283cf26f2034a002c00516162bdc0358b35167e2c6c983883525f6066203ec5c9023609ccb41406b96ae01ac2a58111000a190c57b80610e425c3c36a8b0b01022cfa035caf716ae01ac2998b350dca5e6c1d0852f09ba149c09c800516160ca449181d90f8901ae5ab806b168e1af457b8005161607a4ba5406b967e01ac59a84d7026101ae3138b5715ee))))) (q (q (q (ReplayFast.packedGroup 6 0x645a38af703d20ebc19d8b5706da52f45a7800503d20ebc36d87330e22468c4528305032d006657b81e9156e5b3c57b807900322b840028733281a00c607c801080332adc0f483af0db62284566801904864d4c3e388a510b9006614f814f03d20ebc5ab82610fca22941f192a105f22d3c00c8031032109860a7984e80335fdc00c405780ae0062024c655009103a632a80e884831954120425b85fa0062026c04d0031094e19e801881ff03fc00c407d80fa0062037c06f0031004e0098018824b049400c418383060062128d6830031004600880188243048400c40ed8caa03b2073c65501cd066e32a819a80a7014c00c40698caa01a2018c031003108ee32a827e8427195410942378caa09b211ad135003106e60dc8018845b400c00c422ba26e0062113d01d0031083686580188417596400c41ff8caa2f8a0fec6551f9d077e7bd801883bb1c3c00c40ef81de00620edcf730031074e2828018834b107c00c405d80ba00620d1c6553115068632a989083235c7c00c416990f200620b1c5c900310586335801882bb191400c41578c8600620a7c6270031051632a91f4827f131c00c413b898a0062095c67f0031045e33c801882271a0400c41058d8609da075d86b03a5015ec4b8011041a015a04ec013009209040248019013a2dc40cc8b2502d9027600c80490e6a0952024c0490139034e19a82aa813b0ba407582e901a6027413940f58c2a12cc41640eb84e603a600c938906120b4a039c1e904760442013c14d029e01cc013404584160112073c2b504b503769bc8216819b193c14c40bf85462ada05cc1b71ad1018e36f8d82809300bc7b44019803206dc02483ad046d012600c80bf00c60804102888c807f1bd43d4881b1121006600c8049007e037400b80bf00c6033406980b919ae1a5c67b40b98032012401f801701a6033406e8063017235344d8936081730064024803f01a6033406e80bf00c61a5c4f589e70171034e2a78070819b153cba680bf00c62dac609824b25f64d5403880e88187030c064c2511e5502e603180bf08d2556c38384db09b222644488c6125820a4c14b818a807f00640248b51007e034c0648f770032012401f8b5101a603246618063017234bc836852f06461aec27d80dd17e21c0c48e81451c6222646d58e0f0486049c40286c7208209b41ff837d30523742064c06309ba0334a4f889711221fd48fd97b300c61aec4f092ef0bb6179406f8cf720da14bc06440cd819a22448fd89e125de29742f280df8a9a0022066c0632412325201fc1cd007e3ddc031831b017d02e603186bb11021fd49659209034236aa01fc019019a073429f853d01be068c05c80bf00c600fc7bb40df80321b9c06680d316a214bc365806309ba03742768d7b0b5a3864b2185f70d6201a2069cb510d9e513469740cd839a006402480cd1eed02e60318d6b0171033626e80bf00c60c6c01f8f29300a3532064c0bf00c64a2c381889123f64bbc2f2980530ee33da05cc0bf082e018a024c063017e006402483a1062a2d5411b80b93116044205cc06301722c1c0228b508173006403180bf00920e8418a8b55079e2b245de82d28093018c05f82011146092c3e684dd009204447948b550dca08dc06983110ca22d2c564824f0dbe094c1d58b0726a617f456e4049ac7203345aa401980322cc403180bf114e2c5a00cc0630092037c1e8802f06ee02fc00b824b0f82037438388991122201496080c902e204ac2fe8019148a290c6da8d05179a02e465383230d12136c26c833f044a60f447c80852445006603180bf0e0e22449608201107600644378e4908d633dc5df8ca1043a0c8c718404981be2d4400b804901ce14cc05f80630da61aec10088810ddd039e03180451a09012605f80631ab201246a640df817e018c06f8ded062a0ebc68240df817e018c45380bf00c605546d540dda892018a05fc0bf1bae2d4403186bb1a2210a406e40bf96a2344405f8b3b00c61aecc4680de817f344405f8e05075e018c0738bd70c4603d40758caf099a37ec4788b5081d702fc70280e71a22018c36180eb027e0be43a38dbc81eb1cd40cd40bf81ce137468886e52e9a5dec2fe8c530c9232bc6fd8bd7017e415a073c43b1ac6344403180dd112248cc798974d1676082c5a840df80c61c0c3108d9a81bb018ca478d9a81a758e406940cf835643c2066d877046d03262a395bd08d236d205cc0631b6a556c6eb40639a5a02e45a980631af24cf45f740b98192018c6bc8d2d01725d3463189113122385a064ce2300c635e469696b117dd018e0318739001502f61b690e280d7152c0354063819234b405e8b53075a018c1028191070e5242064c06302e202f45a98e030192388c1da89c910664bac6d440c9865e1b2c0d380b880c702e406686e501923304365839d065e018a064c0c9019a0f3c05e8b53040a0cec0678721062e4e24868873d22ad033e06680c9079e318c1d080bd16a6081405c930d1b9e2fbc9c483e105a1033605e8b53040a0332064c0bd16a6081406480cd9c4627fc69640c981721b9416a80bd16a634b41d680b92c72373c1028c63062e4e2405b9153219a1cc47ef40bd817234b405e854f1c461cd41d780c92e0e0f34bfe40c9817202f42a78240817b02e469680bd0e6a0f44ba68c63062e4e2482540bd8172) (ReplayFast.packedGroup 6 0x77204dc3471a4d0236399800505ce473a041c72503bd01e604d84912d0901ce026809c80c30e74029405f8cae044a027d1cf0392400201ed071215207147f2403b809e0e84184801b028a4b9cb87804904aa18641bb8f0b1e0e01840db818124f642ccc5283210d520d2488e803b007a0ebc09886d500be332454d82250d7e0434039807910c223ac3d2815b011a087203cc109036e135c26c8d69307a468c83c808b03e23fb2039c1b12061017e36a803b028a0c2430c80eb020a088444c8897113a1e943de87f510ea1fa445886ed022a0fac2d6826f0b86210c0468179043a1e141728995197a32e402f874f0c9a169406c82da807b0c2400d814525ce5c3c12a804f00c2060493d8349223a0c8485983fb036e3c1c02480e706ee00f41e58c811a6a01cc3ee8e3102961decaf19078807b018403c8d3118fe15e401e81e080f318bc01d970f04aa060493d86a90d460c2400d814525ce42cc07581052b0e598c44e844b04de1fa41f5802d20f2020c44c861900f205ac36b83c080f318bc8ee4073830249ec19081b700920c241bb83cb190204c469a87db01d608847188785113234a4084808702f233f41488ced0c622342030c30900360514973970f009200141da83ad1a6a03ac44e87e907d607040de907925da42ca027c30900360514973970f009209540278005231e0f8c17094150fca1f8c3f08fed21661f1c96591fb038a03acc318cc91a6a264c712404f828a4b9cb8783cd231d00f600596cf0612006c0a2970f04aa186431783b5000a060493d86a30d520d2469886bf0d9e559c0c385ad1a4e16a42c3858b0c9a17e4206844f0b4a034c16d80af122500e605a89bb185d008e024803e8033013c0a0400580e600140828147017e03ac44b87bd003209140118af5064653c43098223168a058c1284019828e018400c8039000a01cc05f80eb112247ec01e811125e602fc01c8061028e006403c800500e603ac44b87bd15f22cdc11786e7024a2d2201ec00500e603ac44b87f522125f9c2d69479007a01e6002807301d6429444b40618072001403980bf01d622448fd8ae330ee2b3a01cc039017e01e40398005020a052403083a1079e09ac55d4061828e055c0304149807202fc0a38157003205c40304039800a02fc03980eb112e051c0a48039003205c4b1c803d800a00f45754171800a01cc075889700f204141d083cf04d60c6455e403980e60014082803915aa0374b1c8abb074209aa0a4c7f500e600140828a8280f300e40a48b0d042e01e42d6803902922c340398ad11612001405a862105de30fc34786d30da214bc57f89df09ba0a1c088955b160101e601c825702922c340398ad116120014082814702e2226444b889d0f9e1ef43fa87e9240a2bfc03c8b030ace59bc4ef97e524a218fc20980b511a2086c15d82c707c505c601c8b09293e00120a4c0730e160e7c16c4147800a01cc0a3804902922b8c57c803d16b1052600286150c5e47740a44147b11e5c3c039c0b100e503e619786cb034d01ce0a3803902e201cc4ef864901f2085c1ea4073807205c410b870b0072095c1ea863901f258e40ab830300e505c601c8005161a2c040fd8314828f00e400280b115fe2c0445380b481630e74005839d0142014c16c802f0bfa019c05884e718f61c84741408f840e023a01cc0bf000a0a3c01c814703162be20a3c00507520a9c45181470d0a1c420a3c00507520a9c4519401112248ccc3a40f9ac72018201cc00501f200e408280eb2e6e225c3de8acf00320bb4371812500b100e6002803930d6224491992c101f20114365828f06ee051c0b883a10156069a0c5c229247905c60028865112248cc9aa8aed15d6229c57341518d762a0a0a3c15700c22bb45739639260e054207cc377007f623c13e4023817e00641228023161200e60028865112248cc0c64023839a00140178b190bfa523c26a8891028e2cf200cc019169a062c0b88b09004600e400280bf0f52224496088992c5603e40889639007d03e647988ef000a2cf4311955b01f23b8a0b8c18b0072001405f87a91122188c147803f0a960444bc28b3c8073001405f86c302e2063c01c418b800a02fc3d4889123f6062a01fc13d0ad200fa0c5d2ef16b105c6584973715e900fe00286c3017e2bd401f84d71679008ea2f80388033006400280bf0f52225c3de8023168608bc5784023829e1b1c8aa8af0803302fc19d80232e1e00143d488970fea1b44bf385ad05ae59bc44892330f7a1b0c3998533003201e400286c316065aec1d09639022215c459c407984a21b1c11181a706420cfa00cc00515fe2cb400c82388047001405f86d105ae008c01e9118804701e400280bf0f52225c3fa86d12fce16b4b378891004604441bb8559044e05c40a7822d00c21c841294171a582001431188e511c22ce4bc2955b01f311a4148828d09b613640c54023800a02fc3d488970da20b5c297966f113a1fa4361833b00a21ccc0fc818f07420db41358023158e2af40b0984e80f3001405f87a9112247ec03c854b25de00f457c4079800a02fc3d488970fea1b44bf385ad05ae14bcb37889d0fd22264402833b00f212ac01e805915ce2bb4b3a83ff045901e61b68023a346008c0fc820331ad00661118250800b2c6c03c8af7000a07a400c8ae1281a2cfc0b884ce8033)) (q (ReplayFast.packedGroup 6 0xc402a8c9b007202d40478ced00f601bc002975531422ee203dc02d00aa626403d408f805a00c402a88a880f700b4018800b00762ee202ac02d0072073405a4039805a00c46d7836919d900b601c802d00aa02d402283a306522ed4030d02125be554202ac03900aa015e009800480ab00b40db975505a61f8c965820130d63672016c025024600e40ab802d0d8e338c02a88f92ef65d340d380b5180e33a4190949f25be3caa02ac05501ce188c5da4055840222040a8402d99c6016401281230072055c01688f92ef65d3402a80b4805b4da444d874911224b0444b881f0c3615ec07395bd0da614cc01680ba80ab0094091805519bd00b69fb85bf0b8225bc01692da80ab186c34b8c068073012405a8039000a084402a86c301b5015602480b5007200940df80048073012405a861502de015401c974d11f23614383824b11224bec960834b10dd015602a80612fae226c3a4889124664b0444b87bd1132215c3e781b7009202d405086310c2a015c1a19601064a30cc07a846906fe0ac40474061809202d436180a100af26ec5fd40558c2a015434486c30142556c6484055afae225c3fa974d11f20dd40508c91240a02fa018c05700aa0b4c0028031076a02940308c32806301ec14f870b0e66015c063807b00aa00c406e889123f6015c0028055078e33a4165814081bb0414a0082d2806300c49df406185d61d2c3d386230c7a0f2417d828b2d8a40bc99c8e1511460accb2992cb0ebe4da43ca823280af044445192cb018e01ec026870b0e660374030805681bb015408280dc822301ec063804d30e6027206ec70500a9031e02a80c701ba185431791dd27fe1b6c67440dd8142121a063c0dd018e03ae1da800481a70ecc04e40c780aa03741d0807b022203ac17c80c70b5a0b8a063c181314a5cfc966927b053e278c5d885f30bf2034c48980c73086196a088c0dd0e160b14b67819881d71c2cc4c81ba81bb028402a80dd0d862dd4b678c6e81bb24f402a40db8142324203dc29d016a01541d482a705d6228cc5440558e163ed402a8ceb0db62edc4508c39009a0c4c002405599d65b3c5db402b81e221246b99633041e17ec0a7802b00f604cc1cc841100a903567b680b91ee903360249899048208dc8358184817714cc7eb40b7acaa02ea052c3b5062901760438274804f0584b484025814a009402e96390dca00140138047042203741ea84dd0bf902966898005040a009402e96390742011cbbf949e80bb00141028027008e0d44a4f889b0e9201749fb8cfe80bb527c44d8749000a081410893f70162333a013c005040a011c0128027014a58e2013c36d00ba001401390d5296a064c83890a9038e04b2013c36d00ba011c37e80050356067c04f889d0fd20fac1f282f9074242544a780db128a5f7c38c80271e0615d2036c1cb00b1017602e836d00da002c03ac1ab21c501b6102800480bb0014102804700da017419c406d808e002c012930d000a33fc108839d199d017635d80050a6609ec1788ce2808f00940028d31040a3454023930d016d011e0128d151a6201b463f805d0a9634240238cea80bb001468a805d19b605041b6820521be063ca1b8c1705f6455a036c005004a34541028d3101aa01d438d806d0bfa137405b406d874200141028d310dfa336c0b98ceb24e64e6c41a92c11a121e3c41c85d5039e158403680b30956033203ac005004a081469880752c72336c68483a70a6643bca1391ca81ab001468a82051a62152c05bcd09273633aa012c0b7000a009468a817319f6045467540b7800a00941088cf1040a3cbc671405d840a070c63f4025800a02dc102802500ba02961d082d32efe03aa02ec025016e017401785fd079e0b4c26e8623000a02b435d8259222630249f08c0680bb02dc0528004804b001405b805d004a02961028ccd1e5e02d2012c02f2f3600942aa405d816e0014102810500ba0b4c12c8623105a301c2568c0880bb017405b82d30c46001410290c31059017605b8005040a008c10b836d02ae517c14f805d05a65694c35889d0fd20fac17c82f3014a53e40d58e38816f008c66d8cfb005e0014102815701aa1ca4a2f8141182e0bec05b801b1db250dc7ea40d5800a00bc10281111a2a050406a82d118fe1eac2fe928719d6135496c4111982e0f3c6988111294a31fa08ac23125d5044668a8005028233ac35f8205095a189466a81d1107e20f44228699100a1ef43f4833f2e5a0ab41f540d5800a02dc1d882b50676044408a873d298e03547e54115850a435a088c005016e0ad478881112e0652cc86f41118e7a531cc4440e9800a03a47e9915a81b312cc31887cf10ae4fb205fc0490e2a05bc05f80d91aca37f46df8111027a367442d828f17b1044605f80d91bfa01246b2974d18aa3bb468940d9817e05bc057804901b25d3408881150a5e051630a82690966609a08ac46902de5d34517854f0c2a09a4259827081b302bc024813d02de185406c8d4f015a084cc1d40d98c2a0362088cd4f1376310a073ce49114e361a06cce49027902fe371816d311e59c2057ce071b5a02bc002816f1ba612bc05f8e1b2a621d9409e854f311e47aa05fc0af000a05bc6e98dad1c0e1b8c32481a1027a135c195883125b102be0248d7d1c0e0a246d6409f820a1c1204cc39d013d01e603c96850132) (q (ReplayFast.packedGroup 6 0x40ab933d2aae001417d812107a63142034c6d5260e14cc41a8bc925f64d545e140638076025c183405da67a015602e816517a1012e1cf812d2e1d00ee000815700aa001469f83a12e9a153c004804b182e00ec14a863f00c601a45158c7e80d31b9437e80ab0ba9018e25684dd0faa1f5c3e787492ad660842ae404b8012015400280012e9a055c69f83a102d2153c37e804b06da018c62284ad025a465c0d881ab033e01e481690af21be024c7f540638002055c02a800500960db4194974d1a7e0e8403180090a9e1374372829500d2374cc0b89110faa386c782892103061874708406986520e8436a80690a5e149c09c83630f8a487491e40698daa2f2465286bf063d012e02a800500025d340ab8d3f0742018c00484dd0dca1bec37e85d5066201a40c181db0826129ca20852f00960a540378dd31c2218fc3ac88112ad501be36a8bc91b8e1af418f4069826e1b2c02a800500025d340ab8d3f0742018c004854f218a14bc034804b98ce012c622406980aa00142a781370d96431429e852f0dca1bf42ea800102ae5d343d88d3f0742018c00480691ba6386c256824f227207648a340698daa2f2414d8dca80c71bec7038d1518ae370419482950c7e01a4659806f1bfe018c5ed406f8dca1bf42ea83310002345436a8dc118ae002426e818303b637dc25385670d7a1874a2097b90a5e563a034d60112221f4c18c8dfe80bb4cf45ed4055836e0094004933d17b62f0c0b98114809f615c904404b8daa2f22024ce071afa042c5f940478c4235ea020c163034a4f8c105403f8a661b4c40e888129c61bac20985ad041500ee0918cfa807317dc2ff8116805b07cc0af8ddd04f200e40ae802d229e128a01cc03903e6156201cc1f304f21c84070820d0d46008a016d62b03bd008e0d598cc803f03fcaea4007a3ae3ea423a91ea80030004002801f000e00b40a0803917e6008c90788a50fea1f1c1da8bad1c021afcc018bd104865c9c2d697eb17d500e600f80070e160902016c309311e006cc4782830002001405b8e36800f000400f82d30e160284c4c8006804702845c0401f814200fc0008049003e626400382d2803f0124c4c8bf7000f00ec0054001800205bc003989901da05bcc4c816f0142001c13e973b0e8e00ec17c8bf71e020502000c0010142001cc4c83532a6200b2000c00700920002003c0a104265f5c44d8749112247ec96088970f7a226442b87cf000e008c30a80c5061a0c2c1848141241e043449a8b83126211a40a280f500820b942a38537097d001e0118007313201a400f86c3014200ec5bd401f80466264003819b0046001c08697d7112247ec9078039003e008c0349899000e04344fc97070076050200fd7d7112247ec9078cb70db2007c0438cfe8073008c003810d00725f5c44891fb241e33c201cc6c30142327a01bc0d3202d007e30a95eb2546343a003c0070c2a1c1c44891fb004601a4c4c803f073a611401d8141241e2e0c5e2801f0e8e0df402e8bd2806b027412b40319bba013a003c0cd0142390444c8857073e01a413e8615006200d40b780071c9224e40624007aa56001c2ec81ee806b0334a95839f006900c605080cd073e54ac018803587aa03a2018c0692a5605bc2a7915d0bb22d8c11d4015aeaa0012000c031002a359c68a8035300200041df814d014200140fe81ff040a414a000cd15000a0ee400484b9000200dc8f382cf238900de6ed8533015d00d600a80311bb6002425c8d151ace000430b816f2a6200d46e0803718ae194468a80af0a660f1405091e923ce37fc659871901b2221c8364037876e219c7a48f1f0e423d0a00ac031001200dc6ae836f006200dc6ae8d090e2a314400484b914a2293414483a3000a05bc1e995311b723c7c05082a919561efc3ea87e71062526496c817702ea1a2426c8014806f002401b82b91a6100de00480390232135c23386170dc212e49838e57106220bc41a92c11002201440f92fb0fd220e40718477009615742228535074600dca19811f07c500e60048617097214ac983403588ca119c6e04031834654c41a9988f010100b61b69198801300e405a802d006236c40048047000a0eb41028d9f006a54ca01cc02d176e00c46d88009008e00e464c8049000a0eb41028dad07ca1f943de87f5020e08bcc0182231b4616b41284039806200b46d8805501f223e2004c0390d96015447c802d006236c42a78ceb00e202d46d684dd06521b546cf974d18720e9479589110faa1f4c9198da70f9e1f1c3f08009023a0d8482d8d8908260afc160848a807300b40188db100aa23e42a78ceb1b5a5d3461c8071016a0e9464c9601122200e202ac02d006236c40378049016a1bec047816f06a654c46cf80a1193233ac02a8dac811f00c40168db100de012405a8005008e05946cf406f805a00c46d88d9f00de00140238dad00f70eb4623821f10461a2c3e6948480df00b40188db11b3e1be403780b5005e005cbac80731b5a362464c8bb7051618fc29986d308d2480c17d887f0b1220646d18403024a369a037c02d006236c400b802d1b3e36246d6853300de059c6d3406f805a00c46d884fb00de368c0a7816324a24f8c9ca406f805a36b42998d9f09ae159c35e94dd19d5015635f84fb0a66135c54180011e7e206c43f40398fa60c646d3402d805a) (ReplayFast.packedGroup 6 0x154c399802300623ef40fa9081024e00ac831803b036a0f7c00d9079002e00c43998fbd01e600ac01181f51d260004b7d804d1e060d1401094bf2cf100ee0f381eb1f7900c600b8031033e0b62018c01705b200c40d98017016600ac011803b1752154a01dc01700561ccc01181b7000200ec85090f11f0a4434084815b002628fc15a9519120500ee00b802b004602cc0fb8733007642dc1ef801b0aa6050cb7a90b28077005c399802b00460004084803b1f3e3e9c7b383df003626fc7d5855301ae13ec0a18fa3002628fc03f80ef08ae3e8201dc01700461ccc000855309f6147c00980170212022c0ac81b70012024c10e81290f221db43b991cd23861d8c3c18761087e3ad40bd95dd104e2ef411e8f388063005c01580230e6607cc831803120a100de00b85528063005c000809300263f72015c017055d008e01880170ab2008c0c9802a8067005c1ee4023802e1ccc2ac8f590002099c011803329663b6404181b88067005cb2a80050e66064c16e94c32345008e00b82670ab21ccc00085fb029e00cc0d480170e6600240028007094e064c16e83d9296a24a40114033801253e476c97ab000e211c0894031802e1ccc2ac9337000900be2db84ed000d00b600b83d88057005c0028733011a348c01890c08053005c3998ff2804f00dc0754025826e1b2c22b865c802f009400b80010025005e0128009006600040ab8119002e34fc1d080270c42523c44c889d100a1fa41f1803b07ca0bfc103802919b2048c6688ccd133a266435d92f7244619cc62e808501c900a60198017004e002437286fd00521a6419083230baa1a846434029806600940008157002e34fc1d080270012523c44e87e907ca081c08c83e305fe0c0444b87f50f8e2264402854f09ba1b9427d80291aca27bc4f9802b25ee353c06f89df0dbe5142015cc5d292500a635d86d52add009e00080170066002408c802919b600ac01387ad005a35b403e89df20862e9a016c033002e0094000815719b600ac013882f100600246b3846713ee27ec6be8d3f0742046438a81b70ace187446e89df00d6354431f9829262e4bac3ab840109b6091a015c6e50dfa0c8419185d51919009e3e380331afa00940008157002e336c36a8d3f0742153c26e86e50012046449183610272093c29389df0a5e01ba00bc033004a00240138d7d1ace357412480171aa1009e0198009023200940db8621291e226444b88050fea00ac453847b13aa04f435d802d1a92009caad402d802e0092015cd6502a2354a013c67309b6136401f4025805604dc3658041000a081400480010dfa0094017899b01f217f41ce80990f325be4033806509d2014c008809128d2582c39081d51d1611d488240258056009400280090066046412f8027311a523a013c025000a00cc6be8d671aa201ec0138d5c805700ac012836d000a08141d682cc805700941b68041000a0eb400081570dfa06ac8bc83d5032600ac01e8215005a45fa020c005004a0eb41028009006600a41e7977906da45e40d590d6807f091c630403b806600040ab974d03ae34fa019c009006600ec0128005291e224491992f105a500ee0198001007601141d18009291e22449198195007e229c09e974d0ba100fe01d80330012523c448923326aa0a8201dc0330076188c0a0403b8066010c02081230e0e02b444c88970d761fd401d809b02820a3c77180a719dd00ee01980430e0e226440281230002010405686bb259600ec371803f19de556c26a800925ee520cc1440438082048c019804319fe03440564041824600ccba68041181a33c4689824d0011010600081571a7e0e8437286fd00761754190974d006601040648c14808300cc37286fd0076175419086bb0e12050201dc033000200ec0208245008a0094091974d18e22fe40618c74808300ec019800100960154ba68049008a010460640558066001401282051e9d012e01986c3064a00ec000815704221c1400288971122227469f87bd258248cc3f483a112320d041bd960107ca0f8cb5d830e8093010462a40438c460a82020d76d054100ee0198001020a00ec1228045004a048c6388c7506ea31ca01dc0430066041401d8041064a1bec024983b06ea135c04f8cf52f5e33e2024c033020a00ec02080490da614cc16b82a080930db41bb8d130746012a021c033002e078c0024041800200cc09e8045004a048c6778cff1a0615c40a0403b80760094091804100b20124019803b0dc6010c12582010002041401f8c730f820bb40a04049808600ec63a802502460104019806d19fd010e01d802502460104021813c80831b8c00086c70081010e01281231a260914019810506ea027c6e282b7178100ee0198001020a0114b9b813d30760a82019c03b002e00ec0028025040a0ca4024933d0066015437284dd0a96010c1ac81390a4e14bc5c082bd2de641b2021c20500850156002805d0049010e3e387e5057900ce0028025267a00ec1bb8055004f1b2c00086fd09ba58e4986854b034e19ec1ea83330662109c01980430196009a024c005004a0ddc02480088077018c6988063007633ec68a8249001100ee01d8d0900c700ec004806300d2376c6e0853300e20d6c6ff407180c600ec0348ddb0a660e8c194806f0fa66052037c6d50f8e1fd47fb40698012018c034803b17a2)))) (q (q (ReplayFast.packedGroup 5 0x81401690f0804b00541e38015292a34c2011c3ff00dd00860008315014a0c6c013804d00090056000806d0162008400a86c7005e00f40a791550fca5d5402b4015802a02c403640158002008c02a803d0042016c19186c529e228e43dc87bd005248cc3f29355004a013400a4019803231d2031c0010026018a00bc0170235020600b835480b7005c02d407f802e04c203ec017021901ee00b825c80f3005c0f24071802e07ea037c01702a501b600b8f4080d7005c75d4069802e26a2033c0172261019600b817e80c7005c4ec405f802e0da202ec01729d1016600b873280ab005c7094053802e34ca025c0171a51012600b89c4808b005c6af4043802e35fa020c0170aad00fe00b8d0a807b005c69a402f802e3892014c01718d5009600b8d808047005c5fb4021802e3322003c0230002004c00b800700421ccc01d4007802e00843998051002e0024012802901460084399802f05ea13b4bb38006805f005c09a8733004204dc823833b056a002401280290146008c0db91ef2882056c9f1812f23c61db43b187771206187c80090911bba0304b5c802e804b005c01480a30042008c0db8733000213ec028833b026e411c6b490910026002401d82b5007a47bc0ad812f0eda1d8c48190011bba03040178025099500f600b8733004200a400480a30a7a13b400384cb2df2468a01dc01702f900a600b80210e663ea40d48017005200843998fa9007600f42db95b12b96468a01ec017005213ec39980211f5200ec53f91a2807713ec00b8733004204d410c85b715225102014c0170052008439980310352443a018c0170e660abc7c24029802e0084399803100523ea400b819d00421ccc84890472182042401d95b121f62a4407d97c508ba478c8eb91f300fe47ba01dc01700121ccc0ce90c1040616dc8f58d2b095a13b48f191d7121239d404a4031802e04e401080230e660b6401881b301a900c60d68fa8805306bc7d44021802e00a400b8021027200ac01187330062154c27d80b92032249401d8f6d2b6243ec548884d0cb900ee00b80310e6600ac01080230aa613ec05c9019124a3e6401e900f03da40ec1ef803b003500f600b8733004613ec05c81b7021e021432c87790f0a05e41bb970f004a132cb7c90308063005c011855309f60084399853f017240c408196f52df25d9c02f4021802e008439980310052402a018c01700621ccc01181f3006e06c481d83df0036154c0a1803badea40c201bc01705b100c600b873300564064014c1b105b100860188021002e1ccc01181f100563f540f98029006e050c1ef801b2dea3fb2010c017004206cc16c4021802e) (q (ReplayFast.packedGroup 4 0x5edc039800700121aec381889123f652548ee86350022277ca3c8079114e0ebc6674011801a1aec381889123f661e2007c0370356003435d8703112e1fd445b85390a5e003c2d6889123f6525401b80070752000400483a10022006c08984ab07be013a008c00105020044080813b003a0054002819f1fd100560cf8ed68023000476a80390b6e067c0d98a731ece0214530821d036e3b5c0c49740801f1aec11f8fb11102176ca02400d802a0034003802f003e153400889c910660c1c0078007005e007c2a6800d0a6600aa00fc015000a0ed410291fd0049003e0148007000a003400a83b5040a007c019910d2caa00ec000815d00ee04fc07e80f101ee47a4115800f17c2002201dd245233d00ce0208005040a143c01995d5017900ce0008007027e074c01d803321e100ee0008f1d2c6608d200fc00123de007c8874029805200be00680508053003401480070a9a00ae040970e8053002400a80291f0e003465986d90e2222943fa92051c0d00a600a800d00230004013804d2e1d0036000802b002201ec0008015001a022438888a3250e00ac008806b00120c1c7c38d5d00be3422006c001000e00a401580110a9a01ec0008011002a01ac4e491cf221e00ec419805d056a400400492eb01260032014c0010056004400a8005076a) (ReplayFast.packedGroup 3 0x400980370356001c007800d00fa0054008854d006e000c1cf4015914e0022008c04500be00fa001c001000e096c006800f00fa527c44b87f51132201401b815d0d76067c0d881b300c60054297832d1a56240428b974b315e13b427180df00920024008800300ca012c0238843041239347528e7f0b7216ec7ec4015801a16dc2558009004659d2008c00d0d7600249cb889b0e9200c42b2910d08ea13b487c400f801a003c3108008801f003c00680070022000435d8703112e1fd42d69391112247eca4a92332f6e0ed4b559875234600142a68073199d004600686bb0e0622448fd801127f20012008c001001a))) (q (ReplayFast.packedGroup 2 0x3c002800705a608140ae862300260ed405282eb0fd20f9c17c8009291e20b444c889109564cd48fd812b02260f1c0a785ad0031004e005800300fd003e001801700020ddc0268035001a000c1d9863d062a408444891fb0f5e344a001c03700060014102800f073a0046038802d019d003e1b680748007) (q (ReplayFast.packedGroup 1 0x2c6b280a91a25002e18a81550042009c043813c8013003400080030086014c033832900c201a2002c00100160014102801080030004006800b073a) (ReplayFast.packedGroup 0 0x2c8009000a0004001800d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35420 : (runProg 6 (evenMask 217) (s35420,get4 s35420 0) p35420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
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
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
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
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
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
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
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
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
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
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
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
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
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
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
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
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h28 h30 h32 h47 h48 h64 h78 h86 h91 h96 h106 h110 h112 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u78 Z2381 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2392 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2393 78) 106) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35420 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3671,(R (R Z7035 u47 47) u64 64),(R u1 Z4 1)⟩,⟨Z757,Z4420,Z757,Z757⟩,⟨Z1718,(R Z5200 u109 109),Z1718,Z1718⟩,⟨(R u117 Z2744 117),(R (R Z5832 u109 109) u124 124),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z175,Z3859,(R Z7264 u64 64),Z175⟩,⟨(R u68 Z1013 68),(R Z4700 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1990,(R Z5326 u91 91),Z1990,Z1990⟩,⟨Z2910,Z6170,Z2910,Z2910⟩⟩,⟨⟨(R u68 Z379 68),Z4120,(R Z7473 u64 64),(R u68 Z379 68)⟩,⟨(R u32 Z1190 32),(R Z4971 u109 109),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2204,(R Z5475 u91 91),Z2204,Z2204⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6510 u28 28),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z628 78),Z4290,(R (R Z7695 u28 28) u30 30),(R u78 Z628 78)⟩,⟨Z1473,(R (R Z5086 u86 86) u126 126),Z1473,Z1473⟩,⟨Z2602,(R Z5586 u126 126),Z2602,Z2602⟩,⟨Z3430,Z6787,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3722,(R Z7107 u28 28),(R u65 Z25 65)⟩,⟨Z859,Z4520,Z859,Z859⟩,⟨Z1789,(R Z5227 u109 109),Z1789,Z1789⟩,⟨(R u53 Z2761 53),(R Z5870 u124 124),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z225,Z3881,(R Z7306 u64 64),Z225⟩,⟨(R u117 Z1065 117),(R Z4905 u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2025,Z5369,Z2025,Z2025⟩,⟨(R u121 Z2933 121),(R Z6282 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4170 u86 86),Z7533,(R u65 Z430 65)⟩,⟨Z1235,(R Z5004 u109 109),Z1235,Z1235⟩,⟨Z2234,(R Z5498 u91 91),Z2234,Z2234⟩,⟨Z3247,Z6578,Z3247,Z3247⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4322 u91 91) u102 102),(R (R Z7730 u28 28) u47 47),(R u78 Z689 78)⟩,⟨Z1553,(R Z5109 u86 86),Z1553,Z1553⟩,⟨Z2659,(R (R Z5686 u102 102) u109 109),Z2659,Z2659⟩,⟨Z3527,(R Z6862 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3762,(R Z7160 u47 47),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z916 u86 86),Z4604,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u4 Z1828 4),Z5264,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2833 117),Z6002,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z315,Z4058,(R (R Z7396 u47 47) u64 64),Z315⟩,⟨Z1136,(R Z4925 u102 102),Z1136,Z1136⟩,⟨(R u48 Z2050 48),(R Z5413 u126 126),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 Z2951 57),Z6350,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z517,(R Z4196 u91 91),(R Z7602 u47 47),Z517⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5035 u109 109),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z5528 u102 102),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3325,Z6654,Z3325,Z3325⟩⟩,⟨⟨Z711,(R (R Z4364 u91 91) u126 126),(R Z7779 u47 47),Z711⟩,⟨Z1569,(R (R Z5145 u86 86) u124 124),Z1569,Z1569⟩,⟨Z2681,(R (R Z5730 u109 109) u126 126),Z2681,Z2681⟩,⟨Z3570,(R Z6921 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3808,Z7200,(R u68 Z159 68)⟩,⟨(R Z968 u91 91),(R (R Z4642 u109 109) u126 126),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1864 68),(R Z5307 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2892,(R Z6098 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u4 Z341 4),Z4097,(R Z7442 u28 28),(R u4 Z341 4)⟩,⟨Z1163,(R Z4950 u126 126),Z1163,Z1163⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5445 u91 91) u102 102),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3015 57),(R Z6438 u47 47),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4236,(R Z7657 u47 47),(R u68 Z580 68)⟩,⟨(R Z1363 u28 28),(R (R Z5061 u86 86) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R u48 (R (R Z2478 u46 46) u47 47) 48) u64 64),(R Z5561 u109 109),(R (R u48 (R (R Z2478 u46 46) u47 47) 48) u64 64),(R (R u48 (R (R Z2478 u46 46) u47 47) 48) u64 64)⟩,⟨Z3376,Z6719,Z3376,Z3376⟩⟩,⟨⟨Z740,Z4402,(R Z7826 u64 64),Z740⟩,⟨(R u32 (R (R Z1627 u28 28) u30 30) 32),(R Z5179 u86 86),(R u32 (R (R Z1627 u28 28) u30 30) 32),(R u32 (R (R Z1627 u28 28) u30 30) 32)⟩,⟨(R u53 Z2724 53),(R Z5805 u126 126),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3614,Z6976,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3680,Z7048,(R u1 Z9 1)⟩,⟨(R u48 (R u32 Z778 32) 48),(R Z4490 u102 102),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R Z1736 u42 42),(R Z5211 u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2749 117),(R (R Z5836 u109 109) u124 124),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z182 1),Z3863,(R Z7280 u47 47),(R u1 Z182 1)⟩,⟨Z1023,(R Z4714 u126 126),Z1023,Z1023⟩,⟨(R Z2001 u47 47),Z5335,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2917 57),Z6206,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4130 u86 86) u91 91),(R Z7478 u64 64),(R u1 Z392 1)⟩,⟨(R u32 Z1197 32),(R Z4976 u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2215 u47 47),(R (R Z5479 u91 91) u126 126),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z6530 u28 28) u64 64),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z639,Z4300,(R Z7700 u28 28),Z639⟩,⟨Z1478,(R (R Z5093 u86 86) u91 91),Z1478,Z1478⟩,⟨Z2609,(R (R Z5661 u102 102) u126 126),Z2609,Z2609⟩,⟨Z3446,(R Z6807 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3729,(R Z7119 u28 28),(R u65 Z29 65)⟩,⟨Z875,Z4536,Z875,Z875⟩,⟨Z1803,(R Z5232 u124 124),Z1803,Z1803⟩,⟨(R (R (R Z2805 u86 86) u102 102) u126 126),Z5954,(R (R (R Z2805 u86 86) u102 102) u126 126),(R (R (R Z2805 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R Z250 u14 14),Z3885,(R (R Z7343 u28 28) u30 30),(R Z250 u14 14)⟩,⟨Z1079,(R Z4910 u86 86),Z1079,Z1079⟩,⟨Z2029,(R Z5387 u124 124),Z2029,Z2029⟩,⟨(R u121 Z2938 121),Z6298,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4178 u86 86) u124 124),(R Z7566 u64 64),(R (R Z462 u14 14) u42 42)⟩,⟨(R u57 Z1248 57),(R Z5010 u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2239,(R Z5502 u91 91),Z2239,Z2239⟩,⟨Z3259,Z6602,Z3259,Z3259⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R Z4334 u91 91),(R (R Z7740 u30 30) u64 64),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u32 Z1557 32),(R Z5114 u86 86),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2663,(R (R Z5703 u102 102) u126 126),Z2663,Z2663⟩,⟨Z3536,(R (R Z6882 u47 47) u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3778,(R Z7172 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z926,(R Z4610 u124 124),Z926,Z926⟩,⟨(R u4 Z1836 4),Z5279,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2843 117),Z6022,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z322,(R Z4063 u91 91),(R Z7420 u47 47),Z322⟩,⟨Z1146,Z4933,Z1146,Z1146⟩,⟨(R (R Z2077 u102 102) u112 112),(R Z5417 u126 126),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨(R u121 Z2981 121),Z6377,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z541,Z4200,(R Z7622 u64 64),Z541⟩,⟨Z1319,Z5046,Z1319,Z1319⟩,⟨(R Z2320 u46 46),Z5533,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3337,(R Z6669 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z719,(R Z4374 u102 102),(R Z7786 u64 64),Z719⟩,⟨Z1573,(R Z5159 u86 86),Z1573,Z1573⟩,⟨Z2693,Z5743,Z2693,Z2693⟩,⟨Z3577,(R Z6935 u28 28),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3827,(R Z7224 u47 47),(R u68 Z163 68)⟩,⟨(R u4 Z976 4),Z4674,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1885 53),(R Z5311 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2898,Z6114,Z2898,Z2898⟩⟩,⟨⟨(R u4 Z351 4),Z4104,Z7454,(R u4 Z351 4)⟩,⟨Z1174,(R Z4955 u91 91),Z1174,Z1174⟩,⟨(R u110 (R u106 Z2167 106) 110),(R (R (R Z5451 u91 91) u102 102) u124 124),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z6454 u30 30),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4244 u124 124),(R Z7666 u64 64),(R u68 Z589 68)⟩,⟨Z1367,(R Z5067 u86 86),Z1367,Z1367⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5565 u109 109),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3386,Z6734,Z3386,Z3386⟩⟩,⟨⟨Z745,Z4406,(R Z7836 u64 64),Z745⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z5183 u86 86),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R u53 Z2729 53),(R Z5811 u124 124),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3619,(R Z6984 u28 28),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3686,(R Z7071 u28 28),(R u1 Z16 1)⟩,⟨Z811,(R (R Z4502 u102 102) u124 124),Z811,Z811⟩,⟨(R Z1761 u102 102),(R Z5217 u91 91),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2753,(R (R Z5860 u124 124) u126 126),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z206 65),Z3873,(R (R Z7291 u47 47) u64 64),(R u65 Z206 65)⟩,⟨(R u53 Z1033 53),(R (R Z4722 u124 124) u126 126),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z2007,(R (R Z5355 u102 102) u109 109),Z2007,Z2007⟩,⟨(R u57 Z2922 57),(R Z6230 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4142 u86 86) u102 102),(R Z7501 u28 28),(R u1 Z401 1)⟩,⟨Z1215,(R Z4993 u102 102),Z1215,Z1215⟩,⟨Z2221,(R (R Z5484 u91 91) u109 109),Z2221,Z2221⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6538 u30 30),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4308 u126 126),(R Z7713 u28 28),(R u78 Z681 78)⟩,⟨Z1487,(R (R Z5098 u86 86) u91 91),Z1487,Z1487⟩,⟨Z2620,(R Z5676 u102 102),Z2620,Z2620⟩,⟨Z3488,(R Z6828 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3738,(R (R Z7127 u28 28) u64 64),(R u65 Z33 65)⟩,⟨Z887,(R Z4544 u124 124),Z887,Z887⟩,⟨Z1814,(R Z5249 u102 102),Z1814,Z1814⟩,⟨(R u53 Z2809 53),Z5970,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z277 u86 86) u102 102),Z3939,(R Z7351 u28 28),(R (R Z277 u86 86) u102 102)⟩,⟨(R Z1098 u30 30),(R Z4916 u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u48 Z2035 48),(R (R Z5394 u109 109) u124 124),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u121 Z2942 121),Z6314,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4185 u86 86),(R Z7579 u28 28),(R u78 Z478 78)⟩,⟨(R u121 Z1270 121),Z5025,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u48 Z2247 48),(R (R (R Z5506 u91 91) u124 124) u126 126),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R (R Z3311 u112 112) u124 124) u126 126),Z6622,(R (R (R Z3311 u112 112) u124 124) u126 126),(R (R (R Z3311 u112 112) u124 124) u126 126)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R Z4346 u91 91),(R (R Z7753 u30 30) u64 64),(R u110 (R u78 Z697 78) 110)⟩,⟨(R u32 Z1561 32),(R (R Z5132 u86 86) u102 102),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2668,(R (R Z5707 u102 102) u126 126),Z2668,Z2668⟩,⟨Z3543,Z6901,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3787,(R Z7187 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z938,(R Z4615 u126 126),Z938,Z938⟩,⟨(R u68 Z1851 68),(R Z5283 u126 126),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2847 117),Z6038,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z329,(R Z4074 u102 102),(R Z7431 u47 47),Z329⟩,⟨Z1153,Z4938,Z1153,Z1153⟩,⟨(R Z2081 u112 112),(R (R Z5423 u91 91) u109 109),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u57 Z3001 57),Z6402,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z546,Z4211,(R (R Z7633 u28 28) u30 30),Z546⟩,⟨Z1331,(R Z5051 u124 124),Z1331,Z1331⟩,⟨Z2447,(R Z5540 u126 126),Z2447,Z2447⟩,⟨Z3352,Z6682,Z3352,Z3352⟩⟩,⟨⟨(R Z730 u47 47),Z4385,(R Z7796 u64 64),(R Z730 u47 47)⟩,⟨Z1595,(R (R Z5163 u86 86) u126 126),Z1595,Z1595⟩,⟨(R Z2714 u124 124),Z5749,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3591,Z6941,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3833,(R (R Z7238 u28 28) u30 30),(R u68 Z167 68)⟩,⟨(R u4 Z989 4),(R Z4684 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5316 u91 91),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨Z2902,Z6138,Z2902,Z2902⟩⟩,⟨⟨(R u68 Z365 68),(R Z4110 u124 124),(R Z7460 u64 64),(R u68 Z365 68)⟩,⟨Z1178,(R Z4961 u91 91),Z1178,Z1178⟩,⟨(R u110 (R u106 Z2175 106) 110),(R (R Z5456 u91 91) u109 109),(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨(R (R Z3077 u28 28) u64 64),Z6471,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z599,Z4252,(R Z7681 u64 64),Z599⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5072 u86 86),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5578 u124 124),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3415,(R Z6753 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z749,(R Z4410 u124 124),(R Z7848 u64 64),Z749⟩,⟨(R u1 Z1668 1),(R Z5189 u86 86),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u53 Z2736 53),(R Z5815 u124 124),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3635,Z7003,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3692,(R Z7081 u64 64),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R (R Z4508 u102 102) u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1777,(R Z5221 u91 91),Z1777,Z1777⟩,⟨(R u53 Z2757 53),Z5865,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3877,Z7299,(R u65 Z213 65)⟩,⟨(R u53 Z1041 53),(R Z4730 u126 126),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2012,(R (R Z5361 u102 102) u126 126),Z2012,Z2012⟩,⟨(R u57 Z2928 57),(R Z6254 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4158 u86 86) u109 109),(R Z7516 u28 28),(R u65 Z418 65)⟩,⟨(R Z1231 u86 86),(R (R Z4999 u102 102) u124 124),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2226,(R Z5494 u91 91),Z2226,Z2226⟩,⟨Z3243,(R (R Z6567 u30 30) u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z4313 u91 91),(R (R Z7722 u28 28) u64 64),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1498,(R (R Z5103 u86 86) u102 102),Z1498,Z1498⟩,⟨Z2639,(R (R Z5681 u102 102) u109 109),Z2639,Z2639⟩,⟨Z3498,(R Z6837 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3758,(R Z7142 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z911 u86 86),(R Z4590 u109 109),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1818,(R (R Z5256 u102 102) u126 126),Z1818,Z1818⟩,⟨(R u53 Z2819 53),(R Z5986 u28 28),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z302,(R Z4051 u86 86),(R Z7376 u64 64),Z302⟩,⟨Z1131,(R Z4920 u86 86),Z1131,Z1131⟩,⟨(R u48 Z2044 48),Z5407,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2946,Z6330,Z2946,Z2946⟩⟩,⟨⟨Z493,Z4190,(R (R Z7585 u28 28) u47 47),Z493⟩,⟨(R Z1282 u91 91),(R Z5030 u109 109),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u48 Z2261 48),(R Z5523 u102 102),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126),(R Z6642 u47 47),(R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126),(R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126)⟩⟩,⟨⟨Z706,(R Z4356 u91 91),(R (R Z7762 u30 30) u64 64),Z706⟩,⟨Z1565,(R (R Z5137 u86 86) u102 102),Z1565,Z1565⟩,⟨Z2674,(R Z5723 u126 126),Z2674,Z2674⟩,⟨Z3563,Z6911,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3801,Z7195,(R u4 Z150 4)⟩,⟨Z956,(R Z4632 u109 109),Z956,Z956⟩,⟨(R u68 Z1859 68),(R Z5291 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2880 u64 64),Z6070,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z334,Z4086,(R Z7436 u28 28),Z334⟩,⟨Z1157,Z4946,Z1157,Z1157⟩,⟨(R u57 Z2100 57),(R (R Z5428 u91 91) u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3011 57),Z6422,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4222 u109 109),(R (R Z7642 u28 28) u64 64),(R u4 Z557 4)⟩,⟨Z1338,(R Z5055 u124 124),Z1338,Z1338⟩,⟨(R (R Z2451 u109 109) u112 112),Z5555,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3359,(R (R Z6708 u47 47) u64 64),Z3359,Z3359⟩⟩,⟨⟨Z736,(R Z4390 u109 109),(R Z7820 u47 47),Z736⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R (R Z5169 u86 86) u109 109) u124 124),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R Z2718 u124 124),(R (R Z5793 u109 109) u124 124),(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3596,Z6965,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3840,(R (R Z7247 u28 28) u64 64),(R u68 Z171 68)⟩,⟨(R u68 Z1006 68),Z4691,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1948 u46 46),(R Z5322 u91 91),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2906,(R Z6158 u47 47),Z2906,Z2906⟩⟩,⟨⟨(R u68 Z372 68),(R Z4114 u126 126),(R Z7467 u64 64),(R u68 Z372 68)⟩,⟨Z1182,(R Z4965 u91 91),Z1182,Z1182⟩,⟨(R u106 Z2186 106),(R (R Z5461 u91 91) u124 124),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6492 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z620 u14 14),Z4270,(R (R Z7688 u28 28) u30 30),(R Z620 u14 14)⟩,⟨(R Z1469 u30 30),(R Z5079 u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2582,(R Z5582 u126 126),Z2582,Z2582⟩,⟨Z3424,(R Z6778 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z753,(R Z4414 u126 126),Z753,Z753⟩,⟨(R u65 Z1698 65),(R Z5193 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2740 117),(R Z5827 u109 109),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3644,(R Z7021 u64 64),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3674,(R Z7036 u64 64),(R u1 Z5 1)⟩,⟨Z758,(R Z4470 u102 102),Z758,Z758⟩,⟨Z1724,(R Z5205 u124 124),Z1724,Z1724⟩,⟨(R u117 Z2745 117),(R (R Z5833 u109 109) u126 126),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3860,(R Z7269 u47 47),(R u1 Z176 1)⟩,⟨(R u68 Z1015 68),(R Z4702 u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1998 u47 47),(R Z5328 u102 102),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2911,Z6174,Z2911,Z2911⟩⟩,⟨⟨Z384,(R Z4122 u86 86),Z7474,Z384⟩,⟨(R u32 Z1191 32),Z4973,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2210 u47 47),(R Z5476 u91 91),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6514 u28 28),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z631 78),Z4294,(R (R (R Z7696 u28 28) u30 30) u64 64),(R u78 Z631 78)⟩,⟨Z1474,(R Z5087 u86 86),Z1474,Z1474⟩,⟨Z2605,(R Z5654 u102 102),Z2605,Z2605⟩,⟨Z3441,(R Z6790 u47 47),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3724,Z7112,(R u65 Z26 65)⟩,⟨Z864,(R Z4522 u109 109),Z864,Z864⟩,⟨Z1790,Z5229,Z1790,Z1790⟩,⟨(R u53 Z2762 53),(R Z5871 u126 126),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z228,Z3882,(R Z7321 u28 28),Z228⟩,⟨(R u117 Z1067 117),(R (R Z4906 u86 86) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2026,(R Z5370 u124 124),Z2026,Z2026⟩,⟨(R u121 Z2934 121),(R Z6290 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4174 u86 86),(R Z7538 u64 64),(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),Z5006,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2236,(R Z5499 u91 91),Z2236,Z2236⟩,⟨Z3256,Z6582,Z3256,Z3256⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4324 u91 91) u102 102),(R (R (R Z7731 u28 28) u47 47) u64 64),(R u78 Z690 78)⟩,⟨(R u32 Z1554 32),(R Z5110 u86 86),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2660,(R (R Z5696 u102 102) u126 126),Z2660,Z2660⟩,⟨Z3528,(R Z6868 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3763,(R Z7162 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z917,Z4605,Z917,Z917⟩,⟨(R u4 Z1831 4),(R Z5265 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2834 117),Z6006,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z316,Z4060,(R Z7397 u64 64),Z316⟩,⟨Z1137,Z4928,Z1137,Z1137⟩,⟨Z2053,Z5414,Z2053,Z2053⟩,⟨(R u57 Z2953 57),(R Z6358 u28 28),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z526,Z4197,(R Z7604 u64 64),Z526⟩,⟨(R Z1313 u30 30),Z5042,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z5529 u102 102) u124 124),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3331,(R Z6661 u47 47),Z3331,Z3331⟩⟩,⟨⟨Z713,(R Z4366 u91 91),(R Z7781 u64 64),Z713⟩,⟨Z1570,(R (R Z5146 u86 86) u126 126),Z1570,Z1570⟩,⟨Z2683,Z5738,Z2683,Z2683⟩,⟨Z3572,Z6923,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3809,(R Z7201 u64 64),(R u68 Z160 68)⟩,⟨(R Z969 u91 91),(R (R Z4644 u109 109) u126 126),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1871,(R Z5308 u126 126),Z1871,Z1871⟩,⟨Z2893,(R Z6100 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u4 Z345 4),Z4098,(R (R Z7443 u28 28) u64 64),(R u4 Z345 4)⟩,⟨Z1164,Z4951,Z1164,Z1164⟩,⟨(R u121 Z2123 121),(R (R (R Z5446 u91 91) u102 102) u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3036 121),Z6442,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4238,(R Z7659 u64 64),(R u68 Z581 68)⟩,⟨(R Z1364 u28 28),(R Z5062 u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u48 (R Z2479 u47 47) 48) u64 64),(R Z5562 u109 109),(R (R u48 (R Z2479 u47 47) 48) u64 64),(R (R u48 (R Z2479 u47 47) 48) u64 64)⟩,⟨Z3382,Z6725,Z3382,Z3382⟩⟩,⟨⟨Z741,Z4403,(R (R Z7831 u47 47) u64 64),Z741⟩,⟨(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R Z5180 u86 86) u124 124),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64)⟩,⟨(R u53 Z2725 53),Z5806,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3615,(R Z6981 u64 64),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3682,(R Z7052 u64 64),(R u1 Z11 1)⟩,⟨(R u78 Z785 78),(R Z4496 u102 102),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R Z1738 u42 42),(R Z5213 u91 91),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2750 117),(R (R Z5837 u109 109) u126 126),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3864,(R Z7282 u64 64),(R u1 Z186 1)⟩,⟨(R u53 Z1027 53),(R Z4716 u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2003 u47 47),(R Z5337 u124 124),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2918 57),Z6210,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4132 u86 86) u91 91),(R Z7480 u47 47),(R u1 Z395 1)⟩,⟨(R u32 Z1200 32),(R Z4977 u126 126),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2216,(R Z5480 u91 91),Z2216,Z2216⟩,⟨Z3211,(R (R Z6531 u28 28) u64 64),Z3211,Z3211⟩⟩,⟨⟨(R Z651 u109 109),(R Z4302 u124 124),(R (R Z7702 u28 28) u47 47),(R Z651 u109 109)⟩,⟨Z1481,(R (R (R Z5094 u86 86) u91 91) u109 109),Z1481,Z1481⟩,⟨Z2610,(R Z5662 u102 102),Z2610,Z2610⟩,⟨Z3462,Z6812,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,(R Z7122 u28 28),(R u65 Z30 65)⟩,⟨Z879,Z4538,Z879,Z879⟩,⟨Z1805,(R Z5233 u126 126),Z1805,Z1805⟩,⟨Z2806,Z5958,Z2806,Z2806⟩⟩,⟨⟨Z251,Z3886,(R Z7344 u28 28),Z251⟩,⟨Z1082,(R Z4912 u86 86),Z1082,Z1082⟩,⟨Z2030,(R Z5388 u126 126),Z2030,Z2030⟩,⟨(R u121 Z2939 121),Z6302,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4180 u86 86) u124 124),(R Z7567 u28 28),(R Z464 u42 42)⟩,⟨(R u57 Z1253 57),(R Z5021 u109 109),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2240,(R (R Z5503 u91 91) u124 124),Z2240,Z2240⟩,⟨Z3260,Z6606,Z3260,Z3260⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R Z4336 u91 91),(R Z7743 u30 30),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u32 Z1558 32),(R (R Z5127 u86 86) u102 102),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2665,(R Z5704 u102 102),Z2665,Z2665⟩,⟨Z3538,(R Z6883 u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3780,Z7173,(R u4 (R u1 Z90 1) 4)⟩,⟨Z928,(R Z4612 u124 124),Z928,Z928⟩,⟨(R u4 Z1837 4),Z5280,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2844 117),(R Z6026 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z323,(R Z4064 u91 91),(R Z7422 u64 64),Z323⟩,⟨Z1148,(R Z4934 u124 124),Z1148,Z1148⟩,⟨(R (R Z2078 u102 102) u112 112),(R (R Z5419 u91 91) u102 102),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6382,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4206 u102 102),(R Z7626 u64 64),(R Z543 u91 91)⟩,⟨Z1325,Z5047,Z1325,Z1325⟩,⟨Z2444,Z5537,Z2444,Z2444⟩,⟨Z3339,(R Z6670 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z722,(R Z4376 u102 102),(R Z7788 u47 47),Z722⟩,⟨Z1579,(R Z5160 u86 86),Z1579,Z1579⟩,⟨Z2698,(R Z5745 u126 126),Z2698,Z2698⟩,⟨Z3578,Z6937,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3828,(R Z7226 u64 64),(R u68 Z164 68)⟩,⟨(R u4 Z980 4),Z4676,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1891 53),(R Z5312 u126 126),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2899,Z6118,Z2899,Z2899⟩⟩,⟨⟨(R u4 Z352 4),Z4106,Z7455,(R u4 Z352 4)⟩,⟨Z1175,(R Z4957 u91 91),Z1175,Z1175⟩,⟨(R u110 (R u106 Z2169 106) 110),(R (R (R Z5452 u91 91) u102 102) u126 126),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R Z3073 u64 64),Z6462,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4246 u126 126),Z7671,(R u68 Z590 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5069 u86 86),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5573,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3390,(R Z6737 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z746,Z4407,(R (R Z7841 u47 47) u64 64),Z746⟩,⟨(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R Z5185 u86 86) u126 126),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64)⟩,⟨(R u53 Z2731 53),(R Z5812 u126 126),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3620,(R (R Z6989 u28 28) u47 47),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3689,Z7073,(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R (R Z4504 u102 102) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,(R Z5218 u91 91),Z1765,Z1765⟩,⟨(R u53 Z2754 53),(R Z5862 u126 126),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3874,(R Z7292 u64 64),(R u65 Z207 65)⟩,⟨(R u53 Z1036 53),(R (R Z4724 u124 124) u126 126),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2008,(R Z5357 u102 102),Z2008,Z2008⟩,⟨(R u57 Z2925 57),(R Z6232 u64 64),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4146 u86 86),Z7506,(R u1 Z402 1)⟩,⟨Z1218,(R Z4996 u102 102),Z1218,Z1218⟩,⟨Z2222,(R (R (R Z5485 u91 91) u109 109) u124 124),Z2222,Z2222⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6550 u30 30),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),Z4310,(R (R Z7715 u28 28) u47 47),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1495,(R (R (R Z5099 u86 86) u91 91) u124 124),Z1495,Z1495⟩,⟨Z2623,(R (R Z5677 u102 102) u124 124),Z2623,Z2623⟩,⟨Z3489,(R Z6830 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,(R (R Z7134 u30 30) u47 47),(R u65 Z34 65)⟩,⟨Z888,(R Z4546 u126 126),Z888,Z888⟩,⟨Z1815,(R (R Z5250 u102 102) u109 109),Z1815,Z1815⟩,⟨(R u53 Z2810 53),Z5974,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z281,(R Z3962 u124 124),(R (R Z7352 u28 28) u64 64),Z281⟩,⟨(R Z1100 u30 30),(R Z4917 u86 86),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u48 Z2038 48),(R (R Z5395 u109 109) u126 126),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u121 Z2943 121),Z6318,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4186 u86 86),(R Z7581 u28 28),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u121 Z1271 121),(R Z5026 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u48 Z2248 48),(R (R Z5507 u91 91) u124 124),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R (R (R Z3313 u96 96) u112 112) u124 124) u126 126),(R Z6626 u64 64),(R (R (R (R Z3313 u96 96) u112 112) u124 124) u126 126),(R (R (R (R Z3313 u96 96) u112 112) u124 124) u126 126)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R Z4350 u91 91),(R (R Z7756 u30 30) u47 47),(R u110 (R u78 Z698 78) 110)⟩,⟨(R u32 Z1562 32),(R (R Z5134 u86 86) u102 102),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2670,Z5719,Z2670,Z2670⟩,⟨Z3547,Z6902,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3789,(R Z7191 u28 28),(R u68 (R u65 Z116 65) 68)⟩,⟨Z940,(R Z4616 u126 126),Z940,Z940⟩,⟨(R u68 Z1853 68),(R Z5288 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2848 117),Z6042,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z330,(R Z4076 u102 102),(R Z7433 u64 64),Z330⟩,⟨Z1154,Z4941,Z1154,Z1154⟩,⟨(R (R Z2082 u102 102) u112 112),(R Z5425 u91 91),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R u57 Z3002 57),(R Z6407 u28 28),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4212,(R Z7634 u28 28),(R u4 Z548 4)⟩,⟨Z1335,(R Z5052 u126 126),Z1335,Z1335⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z5551 u109 109),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3353,(R Z6686 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z733,Z4386,(R Z7807 u64 64),Z733⟩,⟨Z1599,(R Z5164 u86 86),Z1599,Z1599⟩,⟨Z2715,(R (R Z5750 u124 124) u126 126),Z2715,Z2715⟩,⟨Z3593,(R Z6943 u47 47),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3835,(R Z7239 u28 28),(R u68 Z168 68)⟩,⟨(R u68 Z999 68),(R Z4686 u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1931,(R Z5318 u91 91),Z1931,Z1931⟩,⟨Z2903,Z6142,Z2903,Z2903⟩⟩,⟨⟨(R u68 Z366 68),(R Z4111 u124 124),Z7462,(R u68 Z366 68)⟩,⟨Z1179,(R Z4962 u91 91),Z1179,Z1179⟩,⟨(R u106 Z2177 106),(R Z5458 u91 91),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z6482 u47 47),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z615,(R Z4254 u91 91),(R Z7685 u47 47),Z615⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z5073 u86 86) u91 91),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2560,(R Z5579 u126 126),Z2560,Z2560⟩,⟨Z3417,(R Z6761 u47 47),Z3417,Z3417⟩⟩,⟨⟨Z750,(R Z4411 u124 124),(R (R Z7852 u47 47) u64 64),Z750⟩,⟨(R u1 Z1672 1),(R (R (R Z5190 u86 86) u124 124) u126 126),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u117 Z2737 117),(R Z5816 u126 126),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3637,(R Z7008 u64 64),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R Z7084 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R Z4510 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,(R Z5223 u102 102),Z1782,Z1782⟩,⟨(R u53 Z2758 53),(R (R Z5866 u124 124) u126 126),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3878,Z7300,(R u65 Z214 65)⟩,⟨(R u53 Z1043 53),(R Z4731 u126 126),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2018,(R Z5362 u102 102),Z2018,Z2018⟩,⟨(R u57 Z2929 57),Z6262,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4160 u86 86) u109 109),(R Z7517 u28 28),(R u65 Z424 65)⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R Z5000 u102 102) u126 126),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2228,(R Z5495 u91 91),Z2228,Z2228⟩,⟨Z3244,(R (R Z6568 u30 30) u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u78 Z686 78),(R Z4314 u91 91),(R (R Z7724 u28 28) u47 47),(R u78 Z686 78)⟩,⟨Z1499,(R Z5104 u86 86),Z1499,Z1499⟩,⟨Z2647,(R (R Z5683 u102 102) u109 109),Z2647,Z2647⟩,⟨Z3500,(R (R Z6838 u28 28) u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3759,(R Z7144 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z913 u86 86),(R Z4592 u109 109),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1822 4),(R Z5257 u102 102),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2820 53),(R Z5990 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z303,(R Z4052 u86 86),(R Z7387 u64 64),Z303⟩,⟨Z1132,Z4921,Z1132,Z1132⟩,⟨(R u48 Z2045 48),(R Z5409 u124 124),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 Z2947 57),(R Z6338 u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z512,Z4192,(R (R Z7587 u28 28) u64 64),Z512⟩,⟨Z1288,(R Z5032 u109 109),Z1288,Z1288⟩,⟨(R Z2266 u42 42),(R (R Z5524 u102 102) u109 109),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3319,Z6646,Z3319,Z3319⟩⟩,⟨⟨Z707,(R (R Z4358 u91 91) u124 124),(R (R (R Z7767 u30 30) u47 47) u64 64),Z707⟩,⟨Z1566,(R (R Z5140 u86 86) u109 109),Z1566,Z1566⟩,⟨Z2675,(R Z5726 u109 109),Z2675,Z2675⟩,⟨Z3564,(R Z6914 u47 47),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3803,Z7196,(R u4 Z153 4)⟩,⟨(R Z964 u91 91),(R Z4636 u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1860 68),(R Z5300 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2881 u64 64),Z6077,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),Z4088,(R Z7438 u28 28),(R u4 Z335 4)⟩,⟨Z1158,Z4947,Z1158,Z1158⟩,⟨(R u57 Z2102 57),(R (R Z5429 u91 91) u126 126),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3012 57),Z6425,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4224 u109 109),(R Z7643 u30 30),(R u4 Z561 4)⟩,⟨Z1339,(R Z5056 u126 126),Z1339,Z1339⟩,⟨(R u48 Z2472 48),(R Z5556 u124 124),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3372,(R Z6710 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z737,(R Z4392 u109 109),(R Z7822 u64 64),Z737⟩,⟨(R Z1603 u96 96),(R (R (R Z5170 u86 86) u109 109) u126 126),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2721 53),(R (R Z5794 u109 109) u126 126),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3608,(R Z6968 u47 47),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3841,(R (R Z7256 u30 30) u64 64),(R u68 Z172 68)⟩,⟨(R u68 Z1008 68),Z4692,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1949 u46 46),(R Z5323 u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2907,Z6162,Z2907,Z2907⟩⟩,⟨⟨(R u68 Z373 68),(R Z4115 u126 126),Z7468,(R u68 Z373 68)⟩,⟨(R u32 Z1184 32),(R Z4967 u102 102),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2189,(R (R Z5462 u91 91) u126 126),Z2189,Z2189⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6494 u28 28) u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z621 u14 14),Z4278,(R (R Z7691 u28 28) u30 30),(R Z621 u14 14)⟩,⟨(R Z1470 u30 30),(R (R Z5080 u86 86) u109 109),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2585,Z5583,Z2585,Z2585⟩,⟨Z3425,Z6781,Z3425,Z3425⟩⟩,⟨⟨Z754,(R Z4415 u126 126),Z754,Z754⟩,⟨(R u65 Z1700 65),(R Z5196 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2741 117),(R Z5828 u109 109),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3645,(R Z7026 u64 64),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3675,Z7038,(R u1 Z7 1)⟩,⟨(R u48 (R u32 Z768 32) 48),(R Z4472 u102 102),(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨(R Z1734 u42 42),(R Z5208 u91 91),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2747 117),(R Z5834 u109 109),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3861,(R Z7275 u47 47),(R u1 Z180 1)⟩,⟨(R u68 Z1016 68),(R Z4704 u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1999 u47 47),Z5331,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u57 Z2914 57),(R Z6194 u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z387,(R Z4124 u86 86),(R Z7476 u47 47),Z387⟩,⟨(R u32 Z1193 32),Z4974,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2212 u47 47),(R Z5477 u91 91),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z6521 u28 28) u47 47),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z633 78),Z4296,(R Z7698 u28 28),(R u78 Z633 78)⟩,⟨Z1475,(R (R (R Z5090 u86 86) u91 91) u102 102),Z1475,Z1475⟩,⟨Z2607,(R (R Z5655 u102 102) u109 109),Z2607,Z2607⟩,⟨Z3443,(R Z6792 u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3725,(R Z7115 u47 47),(R u65 Z27 65)⟩,⟨Z869,(R Z4524 u109 109),Z869,Z869⟩,⟨Z1799,Z5230,Z1799,Z1799⟩,⟨(R u53 Z2763 53),(R (R Z5872 u124 124) u126 126),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z244,Z3883,(R Z7332 u28 28),Z244⟩,⟨(R u117 Z1069 117),(R Z4907 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2027,(R Z5371 u126 126),Z2027,Z2027⟩,⟨(R u121 Z2936 121),(R Z6292 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z436,(R Z4175 u86 86),(R Z7556 u64 64),Z436⟩,⟨(R u57 Z1242 57),Z5007,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2237,(R (R Z5500 u91 91) u124 124),Z2237,Z2237⟩,⟨Z3257,(R Z6590 u47 47),Z3257,Z3257⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z4326 u91 91),(R (R Z7732 u28 28) u64 64),(R u110 (R u78 Z691 78) 110)⟩,⟨(R u32 Z1555 32),(R (R Z5112 u86 86) u124 124),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2661,(R Z5697 u102 102),Z2661,Z2661⟩,⟨Z3531,(R Z6873 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3764,(R Z7166 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z922,Z4607,Z922,Z922⟩,⟨(R u4 Z1833 4),(R Z5266 u126 126),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2835 117),Z6010,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z317,(R Z4061 u91 91),(R Z7400 u28 28),Z317⟩,⟨Z1141,(R Z4929 u109 109),Z1141,Z1141⟩,⟨Z2062,(R (R Z5415 u124 124) u126 126),Z2062,Z2062⟩,⟨(R u57 Z2955 57),(R Z6362 u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z532,Z4198,(R Z7617 u64 64),Z532⟩,⟨Z1315,(R Z5044 u124 124),Z1315,Z1315⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z5530 u102 102) u126 126),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3333,(R Z6662 u47 47),Z3333,Z3333⟩⟩,⟨⟨Z716,(R Z4367 u91 91),Z7782,Z716⟩,⟨Z1571,(R Z5147 u86 86),Z1571,Z1571⟩,⟨Z2689,(R Z5740 u124 124),Z2689,Z2689⟩,⟨Z3574,(R Z6931 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3823,(R Z7204 u28 28),(R u68 Z161 68)⟩,⟨Z970,(R Z4647 u109 109),Z970,Z970⟩,⟨(R u53 Z1874 53),Z5309,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2895,Z6106,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z346 4),Z4099,(R (R Z7450 u30 30) u47 47),(R u4 Z346 4)⟩,⟨Z1165,(R Z4952 u91 91),Z1165,Z1165⟩,⟨(R u121 Z2125 121),(R (R Z5448 u91 91) u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3037 121),(R Z6446 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4240,Z7660,(R u68 Z583 68)⟩,⟨(R Z1365 u28 28),(R Z5064 u86 86),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R Z5563 u109 109) u124 124),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3384,(R Z6728 u47 47),Z3384,Z3384⟩⟩,⟨⟨Z743,Z4404,(R Z7832 u64 64),Z743⟩,⟨(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R (R Z5181 u86 86) u126 126),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64)⟩,⟨(R u53 Z2727 53),Z5807,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3616,(R (R Z6982 u28 28) u30 30),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3683,(R Z7057 u28 28),(R u1 Z12 1)⟩,⟨(R u78 Z786 78),(R Z4498 u102 102),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u106 Z1746 106),(R (R Z5214 u91 91) u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2751 117),(R Z5855 u126 126),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z192 1),Z3866,(R Z7284 u47 47),(R u1 Z192 1)⟩,⟨(R u53 Z1030 53),Z4718,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2004,(R Z5338 u126 126),Z2004,Z2004⟩,⟨(R u57 Z2920 57),Z6214,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4134 u86 86),(R Z7482 u64 64),(R u1 Z396 1)⟩,⟨(R u32 Z1202 32),Z4978,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2219,(R (R Z5482 u91 91) u109 109),Z2219,Z2219⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z6532 u28 28) u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4304 u124 124),(R Z7703 u28 28),(R u78 Z679 78)⟩,⟨Z1484,(R (R Z5096 u86 86) u91 91),Z1484,Z1484⟩,⟨Z2611,(R (R Z5672 u102 102) u109 109),Z2611,Z2611⟩,⟨Z3465,(R Z6818 u28 28),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R (R Z7125 u28 28) u47 47),(R u65 Z31 65)⟩,⟨Z882,Z4540,Z882,Z882⟩,⟨Z1808,Z5234,Z1808,Z1808⟩,⟨(R u53 Z2807 53),Z5962,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3898,(R Z7347 u28 28),(R Z254 u14 14)⟩,⟨Z1088,(R (R Z4913 u86 86) u109 109),Z1088,Z1088⟩,⟨(R u48 Z2032 48),Z5389,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u121 Z2940 121),(R Z6306 u28 28),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R (R Z4182 u86 86) u126 126),(R Z7575 u47 47),(R (R Z465 u14 14) u42 42)⟩,⟨(R u57 Z1254 57),Z5023,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2241,(R (R Z5504 u91 91) u126 126),Z2241,Z2241⟩,⟨Z3261,Z6610,Z3261,Z3261⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4338 u91 91) u109 109),(R Z7746 u30 30),(R u78 Z695 78)⟩,⟨(R u32 Z1559 32),(R (R Z5129 u86 86) u102 102),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2666,(R (R (R Z5705 u102 102) u124 124) u126 126),Z2666,Z2666⟩,⟨Z3539,(R Z6898 u47 47),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3784,(R Z7177 u28 28),(R u4 (R u1 Z91 1) 4)⟩,⟨Z932,(R Z4613 u126 126),Z932,Z932⟩,⟨(R u4 Z1838 4),Z5281,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2845 117),(R Z6028 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z327,Z4066,Z7425,Z327⟩,⟨Z1150,(R Z4935 u126 126),Z1150,Z1150⟩,⟨(R Z2079 u102 102),(R Z5420 u91 91),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z2999,Z6394,Z2999,Z2999⟩⟩,⟨⟨(R Z544 u91 91),(R Z4208 u102 102),(R (R Z7631 u47 47) u64 64),(R Z544 u91 91)⟩,⟨Z1326,(R Z5048 u124 124),Z1326,Z1326⟩,⟨Z2445,Z5538,Z2445,Z2445⟩,⟨Z3341,(R Z6677 u47 47),Z3341,Z3341⟩⟩,⟨⟨(R Z728 u47 47),Z4378,(R Z7790 u64 64),(R Z728 u47 47)⟩,⟨Z1593,(R Z5161 u86 86),Z1593,Z1593⟩,⟨Z2699,(R Z5747 u124 124),Z2699,Z2699⟩,⟨Z3579,Z6938,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3829,Z7233,(R u68 Z165 68)⟩,⟨(R u4 Z982 4),Z4680,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1909 117),(R Z5313 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2900,(R Z6126 u28 28),Z2900,Z2900⟩⟩,⟨⟨(R u4 Z353 4),Z4108,Z7456,(R u4 Z353 4)⟩,⟨Z1176,(R (R Z4958 u91 91) u109 109),Z1176,Z1176⟩,⟨(R u110 (R u106 Z2173 106) 110),(R (R Z5453 u91 91) u102 102),(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨(R (R Z3074 u28 28) u64 64),Z6469,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4248 u126 126),(R Z7672 u64 64),(R u68 Z592 68)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z5070 u86 86) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5575 u126 126),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3412,(R Z6747 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z747,Z4408,(R Z7842 u64 64),Z747⟩,⟨Z1659,(R (R Z5187 u86 86) u124 124),Z1659,Z1659⟩,⟨(R u53 Z2732 53),Z5813,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3632,(R (R Z6991 u28 28) u64 64),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,Z7077,(R u1 Z18 1)⟩,⟨(R u1 Z823 1),(R (R Z4505 u102 102) u126 126),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1770,(R (R Z5219 u91 91) u124 124),Z1770,Z1770⟩,⟨(R u53 Z2755 53),(R Z5863 u124 124),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3875,(R Z7296 u28 28),(R u65 Z208 65)⟩,⟨(R u53 Z1038 53),(R Z4726 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2010,(R Z5359 u102 102),Z2010,Z2010⟩,⟨(R u57 Z2926 57),Z6234,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4148 u86 86),(R Z7511 u64 64),(R u1 Z405 1)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z4997 u102 102),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2224,(R (R (R Z5486 u91 91) u109 109) u126 126),Z2224,Z2224⟩,⟨(R Z3237 u47 47),(R Z6562 u30 30),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u78 Z683 78),Z4311,(R (R Z7717 u28 28) u64 64),(R u78 Z683 78)⟩,⟨Z1496,(R (R (R Z5100 u86 86) u91 91) u126 126),Z1496,Z1496⟩,⟨Z2634,(R (R Z5678 u102 102) u126 126),Z2634,Z2634⟩,⟨Z3491,(R Z6833 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3741,(R (R Z7136 u30 30) u64 64),Z35⟩,⟨Z899,(R Z4548 u126 126),Z899,Z899⟩,⟨Z1816,(R Z5254 u102 102),Z1816,Z1816⟩,⟨(R u53 Z2817 53),Z5978,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z289,(R Z4049 u86 86),(R (R Z7361 u30 30) u64 64),Z289⟩,⟨Z1129,(R (R Z4918 u86 86) u124 124),Z1129,Z1129⟩,⟨(R u48 Z2039 48),(R Z5396 u109 109),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u121 Z2944 121),Z6322,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4187 u86 86),(R Z7582 u28 28),(R u106 Z482 106)⟩,⟨(R u121 Z1279 121),(R Z5027 u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 Z2249 48),(R (R Z5508 u91 91) u126 126),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u126 126),Z6630,(R (R (R Z3314 u96 96) u112 112) u126 126),(R (R (R Z3314 u96 96) u112 112) u126 126)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4352 u91 91),(R (R Z7758 u30 30) u64 64),(R u78 Z699 78)⟩,⟨(R u32 Z1563 32),(R (R (R Z5135 u86 86) u102 102) u124 124),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2671,Z5721,Z2671,Z2671⟩,⟨Z3548,Z6908,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3792,Z7193,(R u68 (R u65 Z117 65) 68)⟩,⟨Z942,Z4620,Z942,Z942⟩,⟨(R u68 Z1854 68),(R (R Z5289 u109 109) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2859,Z6054,Z2859,Z2859⟩⟩,⟨⟨Z332,Z4078,(R (R Z7434 u28 28) u30 30),Z332⟩,⟨Z1155,Z4943,Z1155,Z1155⟩,⟨Z2083,(R Z5426 u91 91),Z2083,Z2083⟩,⟨(R u57 Z3003 57),(R Z6410 u30 30),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4218,(R Z7638 u28 28),(R u4 Z551 4)⟩,⟨Z1336,Z5053,Z1336,Z1336⟩,⟨(R (R Z2449 u109 109) u112 112),Z5553,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3355,(R Z6702 u47 47),Z3355,Z3355⟩⟩,⟨⟨Z734,Z4387,(R Z7811 u64 64),Z734⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5166 u86 86) u109 109),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R Z2716 u124 124),(R Z5751 u124 124),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3594,(R Z6945 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3837,(R Z7242 u28 28),(R u68 Z169 68)⟩,⟨(R u68 Z1002 68),Z4689,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1937,(R (R Z5319 u91 91) u109 109),Z1937,Z1937⟩,⟨Z2904,Z6146,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z367 68),(R Z4112 u124 124),(R Z7465 u47 47),(R u68 Z367 68)⟩,⟨Z1180,(R (R Z4963 u91 91) u124 124),Z1180,Z1180⟩,⟨(R u110 (R u106 Z2180 106) 110),(R Z5459 u91 91),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6486,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z618,(R Z4256 u91 91),(R (R Z7686 u47 47) u64 64),Z618⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5076 u86 86) u102 102),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2576,Z5580,Z2576,Z2576⟩,⟨Z3420,(R Z6763 u64 64),Z3420,Z3420⟩⟩,⟨⟨Z751,(R Z4412 u124 124),Z751,Z751⟩,⟨(R u65 Z1689 65),(R (R Z5191 u86 86) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2738 117),(R (R Z5825 u109 109) u124 124),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3641,(R Z7013 u47 47),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R Z7094 u64 64),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R Z4512 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,Z5224,Z1787,Z1787⟩,⟨(R u53 Z2759 53),(R Z5868 u126 126),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3879,Z7301,(R u65 Z218 65)⟩,⟨(R u117 Z1062 117),(R Z4732 u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2021,Z5364,Z2021,Z2021⟩,⟨(R u121 Z2930 121),Z6270,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4166 u86 86),(R (R Z7521 u28 28) u64 64),(R u65 Z427 65)⟩,⟨(R Z1233 u96 96),(R Z5001 u102 102),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2232,(R (R Z5496 u91 91) u124 124),Z2232,Z2232⟩,⟨Z3245,Z6570,Z3245,Z3245⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R Z4315 u91 91),(R Z7725 u28 28),(R u110 (R u78 Z687 78) 110)⟩,⟨(R u78 Z1532 78),(R Z5106 u86 86),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2648,(R (R (R Z5684 u102 102) u109 109) u124 124),Z2648,Z2648⟩,⟨Z3501,(R (R Z6847 u30 30) u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3760,(R Z7151 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z914,Z4598,Z914,Z914⟩,⟨(R u4 Z1825 4),Z5262,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2821 53),Z5994,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z304,Z4054,(R Z7389 u47 47),Z304⟩,⟨Z1134,(R Z4922 u91 91),Z1134,Z1134⟩,⟨Z2046,Z5411,Z2046,Z2046⟩,⟨(R u57 Z2948 57),Z6342,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z514,(R Z4194 u91 91),(R (R Z7594 u30 30) u47 47),Z514⟩,⟨Z1308,(R (R Z5033 u109 109) u124 124),Z1308,Z1308⟩,⟨(R u106 Z2270 106),(R Z5526 u102 102),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3321,(R Z6650 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z708,(R (R Z4360 u91 91) u124 124),(R (R Z7768 u30 30) u64 64),Z708⟩,⟨Z1567,(R Z5142 u86 86),Z1567,Z1567⟩,⟨Z2677,(R Z5728 u109 109),Z2677,Z2677⟩,⟨Z3566,(R Z6916 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3805,Z7197,(R u4 Z154 4)⟩,⟨Z966,(R (R Z4638 u109 109) u124 124),Z966,Z966⟩,⟨(R u68 Z1862 68),Z5303,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2883 u64 64),Z6078,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4090 u109 109),(R Z7439 u28 28),(R u4 Z339 4)⟩,⟨Z1160,Z4948,Z1160,Z1160⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5430 u91 91),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z3013 57),Z6426,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4230,(R (R Z7649 u30 30) u47 47),(R u4 Z564 4)⟩,⟨Z1340,(R (R Z5058 u86 86) u91 91),Z1340,Z1340⟩,⟨(R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64),(R Z5557 u126 126),(R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64),(R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64)⟩,⟨Z3373,(R Z6712 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z738,Z4398,(R Z7824 u47 47),Z738⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5171 u86 86) u109 109),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u53 Z2722 53),(R Z5795 u109 109),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3609,(R Z6970 u64 64),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3854,Z7259,(R u68 Z173 68)⟩,⟨(R u68 Z1010 68),Z4696,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1977,(R (R Z5324 u91 91) u124 124),Z1977,Z1977⟩,⟨Z2908,(R Z6166 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z377 68),(R Z4116 u126 126),Z7469,(R u68 Z377 68)⟩,⟨Z1186,Z4968,Z1186,Z1186⟩,⟨Z2193,(R Z5463 u91 91),Z2193,Z2193⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6497 u28 28),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4282 u109 109),(R (R Z7692 u28 28) u30 30),(R u78 Z626 78)⟩,⟨(R Z1471 u30 30),(R Z5082 u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2598,(R (R Z5584 u124 124) u126 126),Z2598,Z2598⟩,⟨Z3427,(R Z6782 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z755,(R Z4416 u126 126),Z755,Z755⟩,⟨Z1706,Z5197,Z1706,Z1706⟩,⟨(R u117 Z2742 117),(R (R Z5829 u109 109) u124 124),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3647,(R Z7028 u47 47),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3677,(R Z7042 u28 28),(R u1 Z8 1)⟩,⟨(R u48 (R u32 Z777 32) 48),(R (R Z4484 u102 102) u109 109),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1735,(R (R Z5210 u91 91) u102 102),Z1735,Z1735⟩,⟨(R u117 Z2748 117),(R (R (R Z5835 u109 109) u124 124) u126 126),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3862,(R Z7277 u64 64),(R u1 Z181 1)⟩,⟨Z1018,Z4708,Z1018,Z1018⟩,⟨Z2000,(R Z5332 u109 109),Z2000,Z2000⟩,⟨(R u57 Z2916 57),Z6202,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4126 u86 86),Z7477,(R u1 Z389 1)⟩,⟨(R u32 Z1196 32),Z4975,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2213,(R (R Z5478 u91 91) u124 124),Z2213,Z2213⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z6529 u28 28) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z637,Z4298,(R Z7699 u28 28),Z637⟩,⟨Z1476,(R (R Z5091 u86 86) u91 91),Z1476,Z1476⟩,⟨Z2608,(R (R Z5660 u102 102) u124 124),Z2608,Z2608⟩,⟨Z3445,(R Z6795 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3726,(R Z7117 u64 64),(R u65 Z28 65)⟩,⟨Z873,Z4530,Z873,Z873⟩,⟨Z1802,Z5231,Z1802,Z1802⟩,⟨(R u117 Z2780 117),Z5895,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3884,(R Z7342 u64 64),(R Z249 u14 14)⟩,⟨(R Z1070 u86 86),(R (R Z4909 u86 86) u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2028,Z5386,Z2028,Z2028⟩,⟨(R u121 Z2937 121),Z6294,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z440,(R Z4176 u86 86),(R (R Z7565 u47 47) u64 64),Z440⟩,⟨(R u57 Z1245 57),(R Z5009 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2238,(R (R Z5501 u91 91) u126 126),Z2238,Z2238⟩,⟨Z3258,(R Z6597 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u78 Z692 78),(R Z4328 u91 91),(R (R Z7738 u30 30) u47 47),(R u78 Z692 78)⟩,⟨(R u32 Z1556 32),(R (R Z5113 u86 86) u126 126),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2662,(R (R Z5700 u102 102) u126 126),Z2662,Z2662⟩,⟨Z3534,(R Z6877 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z88,Z3776,(R (R Z7171 u47 47) u64 64),Z88⟩,⟨Z924,Z4608,Z924,Z924⟩,⟨(R u4 Z1834 4),(R Z5277 u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2836 117),(R Z6018 u47 47),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z321,(R Z4062 u91 91),Z7414,Z321⟩,⟨Z1143,Z4931,Z1143,Z1143⟩,⟨Z2066,(R Z5416 u124 124),Z2066,Z2066⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6370,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R Z540 u91 91),Z4199,(R Z7620 u47 47),(R Z540 u91 91)⟩,⟨Z1317,(R Z5045 u126 126),Z1317,Z1317⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z5531 u102 102),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3335,Z6666,Z3335,Z3335⟩⟩,⟨⟨Z717,(R Z4368 u91 91),(R Z7784 u47 47),Z717⟩,⟨Z1572,(R (R Z5157 u86 86) u109 109),Z1572,Z1572⟩,⟨Z2692,(R Z5741 u126 126),Z2692,Z2692⟩,⟨Z3575,Z6934,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3826,(R Z7216 u28 28),(R u68 Z162 68)⟩,⟨(R u4 Z973 4),(R Z4648 u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1879 53),(R (R Z5310 u124 124) u126 126),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2897,Z6110,Z2897,Z2897⟩⟩,⟨⟨(R u4 Z347 4),Z4102,(R (R Z7452 u30 30) u64 64),(R u4 Z347 4)⟩,⟨Z1172,(R (R Z4954 u91 91) u102 102),Z1172,Z1172⟩,⟨(R u110 (R u106 Z2163 106) 110),(R (R Z5450 u91 91) u102 102),(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R u121 Z3039 121),(R Z6450 u28 28),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4242 u124 124),Z7665,(R u68 Z586 68)⟩,⟨(R Z1366 u28 28),(R (R Z5065 u86 86) u109 109),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5564 u109 109) u126 126),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3385,(R Z6730 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z744,Z4405,(R Z7834 u47 47),Z744⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5182 u86 86),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u53 Z2728 53),(R Z5809 u126 126),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3617,(R Z6983 u28 28),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3684,(R Z7067 u64 64),(R u1 Z14 1)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z4500 u102 102),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u106 Z1752 106),(R Z5216 u91 91),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u117 Z2752 117),Z5859,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3868,(R Z7286 u64 64),(R u65 Z202 65)⟩,⟨(R u53 Z1032 53),Z4720,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2005,(R Z5354 u102 102),Z2005,Z2005⟩,⟨(R u57 Z2921 57),(R Z6222 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4136 u86 86),(R (R Z7487 u47 47) u64 64),(R u1 Z398 1)⟩,⟨Z1205,(R Z4991 u102 102),Z1205,Z1205⟩,⟨Z2220,(R (R Z5483 u91 91) u109 109),Z2220,Z2220⟩,⟨(R Z3233 u64 64),(R Z6534 u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4306 u126 126),(R (R Z7704 u28 28) u64 64),(R u78 Z680 78)⟩,⟨Z1485,(R (R Z5097 u86 86) u91 91),Z1485,Z1485⟩,⟨Z2613,(R Z5674 u102 102),Z2613,Z2613⟩,⟨Z3467,Z6823,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,(R Z7126 u28 28),(R u65 Z32 65)⟩,⟨Z885,(R Z4542 u124 124),Z885,Z885⟩,⟨Z1813,(R Z5247 u102 102),Z1813,Z1813⟩,⟨(R u53 Z2808 53),Z5966,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z256 78),(R Z3903 u86 86),(R (R Z7350 u28 28) u47 47),(R u78 Z256 78)⟩,⟨Z1095,(R Z4915 u86 86),Z1095,Z1095⟩,⟨Z2033,(R Z5393 u109 109),Z2033,Z2033⟩,⟨(R u121 Z2941 121),(R Z6310 u30 30),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4184 u86 86) u126 126),(R Z7577 u64 64),(R (R Z466 u14 14) u42 42)⟩,⟨(R u121 Z1268 121),Z5024,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2242,(R Z5505 u91 91),Z2242,Z2242⟩,⟨Z3263,(R Z6618 u47 47),Z3263,Z3263⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R Z4340 u91 91) u109 109),(R (R Z7747 u30 30) u64 64),(R u110 (R u78 Z696 78) 110)⟩,⟨(R u32 Z1560 32),(R (R (R Z5130 u86 86) u102 102) u109 109),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2667,(R (R Z5706 u102 102) u124 124),Z2667,Z2667⟩,⟨Z3540,(R Z6900 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3786,Z7179,(R u4 (R u1 Z92 1) 4)⟩,⟨Z935,(R Z4614 u126 126),Z935,Z935⟩,⟨(R u68 Z1848 68),(R Z5282 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2846 117),Z6034,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z328,Z4068,Z7428,Z328⟩,⟨Z1151,(R Z4937 u91 91),Z1151,Z1151⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z5422 u91 91),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u57 Z3000 57),(R Z6398 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z545 u91 91),Z4210,(R Z7632 u64 64),(R Z545 u91 91)⟩,⟨Z1328,(R Z5049 u126 126),Z1328,Z1328⟩,⟨Z2446,(R Z5539 u124 124),Z2446,Z2446⟩,⟨Z3351,(R Z6678 u47 47),Z3351,Z3351⟩⟩,⟨⟨(R Z729 u47 47),Z4380,(R (R Z7795 u47 47) u64 64),(R Z729 u47 47)⟩,⟨Z1594,(R (R Z5162 u86 86) u124 124),Z1594,Z1594⟩,⟨(R Z2713 u124 124),(R Z5748 u126 126),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3589,Z6940,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3830,(R Z7237 u64 64),(R u68 Z166 68)⟩,⟨(R u4 Z986 4),(R Z4682 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1913 117),(R (R Z5315 u91 91) u102 102),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2901,(R Z6130 u30 30),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z361 68),(R Z4109 u124 124),(R Z7458 u47 47),(R u68 Z361 68)⟩,⟨Z1177,(R Z4960 u91 91),Z1177,Z1177⟩,⟨(R u110 (R u106 Z2174 106) 110),(R Z5455 u91 91),(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨(R (R Z3075 u28 28) u64 64),Z6470,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z595,Z4250,(R Z7677 u64 64),Z595⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z5071 u86 86) u126 126),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5577,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3413,Z6749,Z3413,Z3413⟩⟩,⟨⟨Z748,(R Z4409 u124 124),(R (R Z7847 u47 47) u64 64),Z748⟩,⟨(R u1 Z1663 1),(R (R Z5188 u86 86) u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2735 53),(R (R Z5814 u124 124) u126 126),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3633,(R (R Z7000 u30 30) u64 64),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,Z7080,(R u65 Z20 65)⟩,⟨(R u65 Z840 65),(R (R Z4506 u102 102) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1773,(R (R Z5220 u91 91) u126 126),Z1773,Z1773⟩,⟨(R u53 Z2756 53),(R Z5864 u126 126),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3876,Z7298,(R u65 Z212 65)⟩,⟨(R u53 Z1039 53),(R Z4728 u124 124),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2011,(R (R Z5360 u102 102) u124 124),Z2011,Z2011⟩,⟨(R u57 Z2927 57),(R Z6250 u28 28),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4154 u86 86),(R (R Z7512 u28 28) u30 30),(R u65 Z415 65)⟩,⟨(R (R Z1230 u86 86) u96 96),(R Z4998 u102 102),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨Z2225,(R (R Z5487 u91 91) u109 109),Z2225,Z2225⟩,⟨Z3242,(R (R Z6566 u30 30) u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u78 Z684 78),Z4312,(R (R Z7720 u28 28) u47 47),(R u78 Z684 78)⟩,⟨Z1497,(R (R Z5101 u86 86) u91 91),Z1497,Z1497⟩,⟨Z2635,(R Z5679 u102 102),Z2635,Z2635⟩,⟨Z3495,(R Z6834 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3756,Z7139,(R u4 (R u1 Z36 1) 4)⟩,⟨Z905,Z4552,Z905,Z905⟩,⟨Z1817,(R (R Z5255 u102 102) u124 124),Z1817,Z1817⟩,⟨(R u53 Z2818 53),Z5982,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z301,(R Z4050 u86 86),(R Z7369 u64 64),Z301⟩,⟨Z1130,(R (R Z4919 u86 86) u126 126),Z1130,Z1130⟩,⟨(R u48 Z2041 48),(R Z5405 u124 124),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u121 Z2945 121),Z6326,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4188 u86 86),(R Z7583 u28 28),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u121 Z1280 121),Z5028,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u48 Z2259 48),(R Z5521 u102 102),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),Z6634,(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z705,(R Z4354 u91 91),(R (R Z7760 u30 30) u47 47),Z705⟩,⟨Z1564,(R (R (R Z5136 u86 86) u102 102) u126 126),Z1564,Z1564⟩,⟨Z2672,(R Z5722 u124 124),Z2672,Z2672⟩,⟨Z3550,Z6910,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3799,Z7194,(R u68 (R u65 Z118 65) 68)⟩,⟨Z944,(R Z4626 u109 109),Z944,Z944⟩,⟨(R u68 Z1857 68),(R (R Z5290 u109 109) u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2878,(R Z6058 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z333,Z4080,(R Z7435 u28 28),Z333⟩,⟨Z1156,(R Z4944 u109 109),Z1156,Z1156⟩,⟨(R u57 Z2095 57),(R Z5427 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3010 57),Z6418,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4220,(R (R Z7640 u28 28) u47 47),(R u4 Z555 4)⟩,⟨Z1337,(R (R Z5054 u124 124) u126 126),Z1337,Z1337⟩,⟨(R (R Z2450 u109 109) u112 112),Z5554,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3357,(R (R Z6706 u47 47) u64 64),Z3357,Z3357⟩⟩,⟨⟨Z735,Z4388,(R (R Z7816 u47 47) u64 64),Z735⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5168 u86 86) u109 109),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R Z2717 u124 124),(R Z5792 u109 109),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3595,Z6953,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3839,(R (R Z7245 u28 28) u47 47),(R u68 Z170 68)⟩,⟨(R u68 Z1004 68),Z4690,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1945 u46 46),(R Z5321 u91 91),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2905,Z6150,Z2905,Z2905⟩⟩,⟨⟨(R u68 Z371 68),(R Z4113 u126 126),Z7466,(R u68 Z371 68)⟩,⟨Z1181,(R (R Z4964 u91 91) u126 126),Z1181,Z1181⟩,⟨(R u110 (R u106 Z2181 106) 110),(R Z5460 u91 91),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6490 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z619,(R Z4266 u102 102),(R Z7687 u64 64),Z619⟩,⟨Z1447,(R Z5077 u86 86),Z1447,Z1447⟩,⟨Z2581,(R Z5581 u124 124),Z2581,Z2581⟩,⟨Z3422,Z6764,Z3422,Z3422⟩⟩,⟨⟨Z752,(R Z4413 u126 126),Z752,Z752⟩,⟨(R u65 Z1692 65),(R (R Z5192 u86 86) u126 126),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2739 117),(R (R Z5826 u109 109) u126 126),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3642,(R Z7015 u64 64),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R Z7096 u28 28),(R u65 Z24 65)⟩,⟨(R u65 Z851 65),Z4518,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,Z5226,Z1788,Z1788⟩,⟨(R u53 Z2760 53),(R (R Z5869 u124 124) u126 126),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3880,(R Z7304 u47 47),(R u65 Z219 65)⟩,⟨(R u117 Z1064 117),(R Z4904 u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2024,(R Z5365 u109 109),Z2024,Z2024⟩,⟨(R u121 Z2932 121),Z6274,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4168 u86 86),(R (R Z7530 u30 30) u64 64),(R u65 Z428 65)⟩,⟨(R (R Z1234 u86 86) u96 96),Z5003,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2233,(R (R Z5497 u91 91) u126 126),Z2233,Z2233⟩,⟨Z3246,Z6577,Z3246,Z3246⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R Z4316 u91 91),(R (R Z7726 u28 28) u64 64),(R u110 (R u78 Z688 78) 110)⟩,⟨(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R Z5107 u86 86) u109 109),(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126)⟩,⟨Z2649,(R (R (R Z5685 u102 102) u109 109) u126 126),Z2649,Z2649⟩,⟨Z3505,(R Z6855 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3761,(R Z7155 u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z915 u86 86),Z4600,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u4 Z1827 4),Z5263,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2822 53),Z5998,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z310,Z4056,(R Z7391 u64 64),Z310⟩,⟨Z1135,Z4923,Z1135,Z1135⟩,⟨(R u48 Z2047 48),(R Z5412 u124 124),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 Z2950 57),(R Z6346 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z515,(R Z4195 u91 91),(R (R Z7596 u30 30) u64 64),Z515⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5034 u109 109) u126 126),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u106 Z2272 106),(R Z5527 u102 102),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3323,Z6653,Z3323,Z3323⟩⟩,⟨⟨Z710,(R (R Z4362 u91 91) u126 126),(R Z7775 u64 64),Z710⟩,⟨Z1568,(R Z5144 u86 86),Z1568,Z1568⟩,⟨Z2680,(R (R Z5729 u109 109) u124 124),Z2680,Z2680⟩,⟨Z3568,Z6917,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3806,(R Z7199 u47 47),(R u4 Z158 4)⟩,⟨(R Z967 u91 91),(R (R Z4640 u109 109) u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1863 68),(R Z5305 u126 126),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2891,(R Z6090 u47 47),Z2891,Z2891⟩⟩,⟨⟨(R u4 Z340 4),(R Z4092 u109 109),(R (R Z7441 u28 28) u47 47),(R u4 Z340 4)⟩,⟨Z1161,(R Z4949 u124 124),Z1161,Z1161⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5443 u91 91) u102 102),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3014 57),Z6430,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4234,(R (R Z7651 u30 30) u64 64),(R u68 Z577 68)⟩,⟨Z1358,(R Z5059 u86 86),Z1358,Z1358⟩,⟨(R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64),Z5558,(R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64),(R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64)⟩,⟨Z3375,Z6716,Z3375,Z3375⟩⟩,⟨⟨Z739,Z4401,Z7825,Z739⟩,⟨(R u32 Z1614 32),(R Z5178 u86 86),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u53 Z2723 53),Z5802,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3613,Z6973,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3858,(R Z7262 u47 47),(R u68 Z174 68)⟩,⟨(R u68 Z1012 68),(R Z4698 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1984,(R (R Z5325 u91 91) u126 126),Z1984,Z1984⟩,⟨Z2909,(R Z6168 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u68 Z378 68),Z4118,(R Z7471 u47 47),(R u68 Z378 68)⟩,⟨(R u32 Z1187 32),Z4970,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2198,(R (R Z5473 u91 91) u109 109),Z2198,Z2198⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6502 u28 28),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4284 u109 109),(R (R (R Z7694 u28 28) u30 30) u47 47),(R u78 Z627 78)⟩,⟨(R Z1472 u30 30),(R (R Z5085 u86 86) u124 124),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2599,(R Z5585 u124 124),Z2599,Z2599⟩,⟨Z3428,Z6785,Z3428,Z3428⟩⟩,⟨⟨Z756,Z4418,Z756,Z756⟩,⟨Z1712,Z5199,Z1712,Z1712⟩,⟨(R u117 Z2743 117),(R (R Z5830 u109 109) u126 126),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3651,(R Z7030 u64 64),Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35420 ok35420)
