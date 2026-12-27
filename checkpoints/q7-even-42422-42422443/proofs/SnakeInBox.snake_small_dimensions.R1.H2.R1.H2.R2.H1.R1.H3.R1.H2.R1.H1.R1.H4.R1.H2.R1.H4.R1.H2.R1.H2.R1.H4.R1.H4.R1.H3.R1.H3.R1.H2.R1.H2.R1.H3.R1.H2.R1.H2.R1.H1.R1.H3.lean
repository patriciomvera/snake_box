import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s38857 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227927) (lf 999903581618815008) (lf 90117)) (node (lf 270361) (lf 138547391594572) (lf 270361) (lf 270361)) (node (lf 15369543875) (lf 1035930175722324026) (lf 15369543875) (lf 15369543875)) (node (lf 1908841) (lf 124807187726396) (lf 1908841) (lf 1908841))) (node (node (lf 1646725) (lf 3440975) (lf 1153024870511509552) (lf 1646725)) (node (lf 3154468875) (lf 131950456012912) (lf 3154468875) (lf 3154468875)) (node (lf 12322920481182758551566) (lf 1144039658134208588) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1974509) (lf 127558584352872) (lf 1974509) (lf 1974509))) (node (node (lf 1543675923) (lf 3391869) (lf 1153030369009254462) (lf 1543675923)) (node (lf 3288719377) (lf 8855419035764380090414) (lf 3288719377) (lf 3288719377)) (node (lf 16443449493) (lf 9298240002412830916708) (lf 16443449493) (lf 16443449493)) (node (lf 2007219) (lf 122058139877390) (lf 2007219) (lf 2007219))) (node (node (lf 1269907) (lf 1144013270325116980) (lf 1269907) (lf 1269907)) (node (lf 94905178124558541550600218) (lf 1080962874669400116) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956382669815962) (lf 1022431474689376278) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513899808129212) (lf 1153018271696814102) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1597573) (lf 3260711) (lf 999920074293477408) (lf 1597573)) (node (lf 10773132748219717271556) (lf 1135020364855738446) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8486430125394151096454) (lf 963872582892437562) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789404901) (lf 1022431477239513148) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11476770955) (lf 3391835) (lf 1044938479991849020) (lf 11476770955)) (node (lf 12684976293) (lf 6862999539014284247086) (lf 12684976293) (lf 12684976293)) (node (lf 8781650092566125265038) (lf 981897976518230094) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114734831) (lf 828750301761896460) (lf 17114734831) (lf 17114734831))) (node (node (lf 14161240211) (lf 810743599364210734) (lf 8117504250012521594950) (lf 14161240211)) (node (lf 3959873587) (lf 981883680853508148) (lf 3959873587) (lf 3959873587)) (node (lf 122610110882003) (lf 1022398488668962828) (lf 122610110882003) (lf 122610110882003)) (node (lf 8389566517) (lf 7010438369321756573716) (lf 8389566517) (lf 8389566517))) (node (node (lf 12684845205) (lf 131950455947318) (lf 12684845205) (lf 12684845205)) (node (lf 1548475) (lf 113254932774966) (lf 1548475) (lf 1548475)) (node (lf 140202699579599) (lf 1022408385615937568) (lf 140202699579599) (lf 140202699579599)) (node (lf 9445881521099734106302) (lf 1153035863883120662) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 565253) (lf 3424567) (lf 1153042461892509732) (lf 565253)) (node (lf 88858040197222780681601030) (lf 1135024762902249558) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399367) (lf 9298194943326812946490) (lf 14027399367) (lf 14027399367)) (node (lf 892971) (lf 1022425980218163268) (lf 892971) (lf 892971))) (node (node (lf 9961448974183116652550) (lf 3424615) (lf 1044949475108126800) (lf 9961448974183116652550)) (node (lf 1062952877965000844) (lf 95665565122606) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 132505178595473) (lf 9371927891819419615318) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312604388730732592) (lf 7010609501709550452748) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10256777027746147745798) (lf 981880385204600878) (lf 999920078051573848) (lf 10256777027746147745798)) (node (lf 101716973740181) (lf 927840484519936052) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571222) (lf 140752723214348) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986798679) (lf 140749837598740) (lf 7986798679) (lf 7986798679))) (node (node (lf 990879889287708812) (lf 981886982408585274) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 69823216672815) (lf 981902372551442486) (lf 69823216672815) (lf 69823216672815)) (node (lf 811043) (lf 124806919127076) (lf 811043) (lf 811043)) (node (lf 3326211) (lf 1153025968546758682) (lf 3326211) (lf 3326211)))) (node (node (node (lf 598023) (lf 3195205) (lf 1153025969352065062) (lf 598023)) (node (lf 3288670245) (lf 1035953267547095140) (lf 3288670245) (lf 3288670245)) (node (lf 14698504387) (lf 1026938369496236108) (lf 14698504387) (lf 14698504387)) (node (lf 1958091) (lf 122059750137936) (lf 1958091) (lf 1958091))) (node (node (lf 3288473613) (lf 3391859) (lf 1153029269363392572) (lf 3288473613)) (node (lf 97318524510351) (lf 1080959575597350958) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728659) (lf 9298185953719744233562) (lf 1728659) (lf 1728659)) (node (lf 9445818464106941382832) (lf 1153003977508569102) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12416393367) (lf 837768495663366196) (lf 12416393367) (lf 12416393367)) (node (lf 11437512784544503578646) (lf 8043744285419708792884) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 51133398278171) (lf 1022424877485293588) (lf 51133398278171) (lf 51133398278171)) (node (lf 2072827) (lf 1153042460818767892) (lf 2072827) (lf 2072827))) (node (node (lf 12819062935) (lf 1135009369605242938) (lf 12819062935) (lf 12819062935)) (node (lf 5033746499) (lf 1135032458745249846) (lf 5033746499) (lf 5033746499)) (node (lf 9003056068993060733092) (lf 1022435873809694758) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260685) (lf 1153018272367902752) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 286727) (lf 3162395) (lf 7674737335355692335136) (lf 286727)) (node (lf 1335331) (lf 139647037456460) (lf 1335331) (lf 1335331)) (node (lf 47834058006599) (lf 1144016568389828666) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454243913) (lf 124808529903696) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1384601) (lf 3211601) (lf 1153025970023153712) (lf 1384601)) (node (lf 1433771) (lf 1135039056553410672) (lf 1433771) (lf 1433771)) (node (lf 114912858300559) (lf 131949449314380) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 6493893502061884063756) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 3506557) (lf 1153040264614051902) (lf 1812127763)) (node (lf 11216124826914795094032) (lf 9298185929530488422446) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 990910679371776148) (lf 9372081021903331885156) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2056419) (lf 1153024868229808142) (lf 2056419) (lf 2056419))) (node (node (lf 12550627475) (lf 102263507337270) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029098) (lf 1144013269855305780) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718605901) (lf 1044959918186889238) (lf 68725718605901) (lf 68725718605901)) (node (lf 14093884496544902529086) (lf 140749837615126) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1597575) (lf 3457327) (lf 1153049058693939232) (lf 1597575)) (node (lf 12148056227) (lf 1026938371710943318) (lf 12148056227) (lf 12148056227)) (node (lf 1646665) (lf 8486484160886587736122) (lf 1646665) (lf 1646665)) (node (lf 132506789388489) (lf 140752723607612) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624270987) (lf 3539291) (lf 972881985465417790) (lf 13624270987)) (node (lf 11879620749) (lf 8043591159733843034158) (lf 11879620749) (lf 11879620749)) (node (lf 62127843434573) (lf 8855473096552094679118) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911055) (lf 8560009903114404757516) (lf 16040911055) (lf 16040911055))) (node (node (lf 1243006692703223812) (lf 837765192095219717) (lf 999920076843614278) (lf 1243006692703223812)) (node (lf 12148170899) (lf 1135006070465806388) (lf 12148170899) (lf 12148170899)) (node (lf 135804653084887) (lf 1022407284762116108) (lf 135804653084887) (lf 135804653084887)) (node (lf 16980549813) (lf 7010483405318030360596) (lf 16980549813) (lf 16980549813))) (node (node (lf 14832607387) (lf 138547391594550) (lf 14832607387) (lf 14832607387)) (node (lf 16980091061) (lf 131948912148534) (lf 16980091061) (lf 16980091061)) (node (lf 1144036915530088654) (lf 1022421579755667488) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 141304359002353) (lf 1153042460952985622) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1613957) (lf 3391803) (lf 1153018272770555942) (lf 1613957)) (node (lf 88859811120685952352403462) (lf 1144031962157006934) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564270277) (lf 9372026955618059157562) (lf 14564270277) (lf 14564270277)) (node (lf 909355) (lf 124809469526084) (lf 909355) (lf 909355))) (node (node (lf 11745239183) (lf 3391851) (lf 140751985377368) (lf 11745239183)) (node (lf 34637904994347) (lf 7600896323561772761134) (lf 34637904994347) (lf 34637904994347)) (node (lf 131955422773392) (lf 9371972927815693402198) (lf 131955422773392) (lf 131955422773392)) (node (lf 132507191877809) (lf 1153030365653811212) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14429659287) (lf 1035923580867362862) (lf 1153049062452035672) (lf 14429659287)) (node (lf 103916265447589) (lf 1035926877187440692) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777753) (lf 1022413881966198798) (lf 1777753) (lf 1777753)) (node (lf 17114783959) (lf 999902481301864468) (lf 17114783959) (lf 17114783959))) (node (node (lf 990895282853150860) (lf 1035930177802911802) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 17114325167) (lf 117655797940278) (lf 17114325167) (lf 17114325167)) (node (lf 1859747) (lf 1022425978070679588) (lf 1859747) (lf 1859747)) (node (lf 3514795) (lf 1153042461221421082) (lf 3514795) (lf 3514795)))) (node (node (node (lf 335889) (lf 3162439) (lf 999920074696130598) (lf 335889)) (node (lf 11879653543) (lf 125353252028516) (lf 11879653543) (lf 11879653543)) (node (lf 51132727140421) (lf 1135024762163740748) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056395) (lf 140752723771472) (lf 2056395) (lf 2056395))) (node (node (lf 5436219409) (lf 3539315) (lf 7969930291925018607676) (lf 5436219409)) (node (lf 131404458762415) (lf 8412643134799017001006) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698569923) (lf 9298194960918998990938) (lf 14698569923) (lf 14698569923)) (node (lf 958547) (lf 7010483402019495477262) (lf 958547) (lf 958547))) (node (node (lf 14563877013) (lf 927840484519739397) (lf 14563877013) (lf 14563877013)) (node (lf 12416614568) (lf 9371909858729212428340) (lf 12416614568) (lf 12416614568)) (node (lf 104576584816600607743361050) (lf 1022435872601735188) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2072701) (lf 828750302432985110) (lf 2072701) (lf 2072701))) (node (node (lf 14966841499) (lf 1144016568994218042) (lf 14966841499) (lf 14966841499)) (node (lf 13624729795) (lf 1135033558256894006) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 140752723427366) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211535) (lf 122058140024864) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548875) (lf 3178789) (lf 8560181050895361425440) (lf 548875)) (node (lf 11476967587) (lf 981897977524863054) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 8855364999165921312826) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642341) (lf 15235530936) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1138699) (lf 3408215) (lf 1153040263674527792) (lf 1138699)) (node (lf 11745452195) (lf 138547525812344) (lf 11745452195) (lf 11745452195)) (node (lf 131406606508239) (lf 139646433427532) (lf 131406606508239) (lf 131406606508239)) (node (lf 7584210991) (lf 5903624713299868942348) (lf 7584210991) (lf 7584210991))) (node (node (lf 10134659219) (lf 3408255) (lf 1153049060707205182) (lf 10134659219)) (node (lf 132503030849705) (lf 9298239972726016966702) (lf 132503030849705) (lf 132503030849705)) (node (lf 1098999269854576788) (lf 1135033558257041510) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 1859763) (lf 1153035863346249742) (lf 1859763) (lf 1859763))) (node (node (lf 14698111123) (lf 9060319286) (lf 14698111123) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 963872580610506806) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353243) (lf 1022424877887946778) (lf 16980353243) (lf 16980353243)) (node (lf 141304358953183) (lf 8560136009401529499670) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1335443) (lf 3309873) (lf 990893084097871908) (lf 1335443)) (node (lf 15369314469) (lf 1080981567373705302) (lf 15369314469) (lf 15369314469)) (node (lf 7047028807) (lf 9371927876426256826426) (lf 7047028807) (lf 7047028807)) (node (lf 8855486620552901755048) (lf 936853182742134846) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1155085) (lf 3440993) (lf 140750240546878) (lf 1155085)) (node (lf 15906250893) (lf 837765192095285294) (lf 15906250893) (lf 15906250893)) (node (lf 5436448841) (lf 9298239990318203011150) (lf 5436448841) (lf 5436448841)) (node (lf 16040714415) (lf 1153012773467504652) (lf 16040714415) (lf 16040714415))) (node (node (lf 12147925139) (lf 95666437718062) (lf 999917878491414608) (lf 12147925139)) (node (lf 1482805) (lf 7896044232040197341236) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 1022420478901846028) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 6936714443421567451156) (lf 2023543) (lf 2023543))) (node (node (lf 12684894349) (lf 139646432886791) (lf 12684894349) (lf 12684894349)) (node (lf 4228341807) (lf 963883575726948406) (lf 4228341807) (lf 4228341807)) (node (lf 5973352481) (lf 1022431475360464928) (lf 5973352481) (lf 5973352481)) (node (lf 141304291885296) (lf 1153018271965249562) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 319495) (lf 3522875) (lf 122058140074022) (lf 319495)) (node (lf 8486285992611741450374) (lf 1080983766262743130) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638143177) (lf 981897974504865868) (lf 15638143177) (lf 15638143177)) (node (lf 109412288176133264657432618) (lf 1022435875957178438) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13892968591) (lf 3285391) (lf 17181687992) (lf 13892968591)) (node (lf 61026184060967) (lf 8486340039101441851438) (lf 61026184060967) (lf 61026184060967)) (node (lf 6107619411) (lf 9298239994716249522262) (lf 6107619411) (lf 6107619411)) (node (lf 141303419314385) (lf 140752387670028) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1677910037) (lf 95666572296238) (lf 1677910037) (lf 1677910037)) (node (lf 6936804533563976614036) (lf 1144013269854945332) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526426882073) (lf 1022431474152505358) (lf 66526426882073) (lf 66526426882073)) (node (lf 1693419988264583272) (lf 999903580813508628) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14966595739) (lf 1080966174076698682) (lf 14966595739) (lf 14966595739)) (node (lf 4228259873) (lf 1035947767908483126) (lf 4228259873) (lf 4228259873)) (node (lf 107598678076773038304280644) (lf 140752723410980) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211529) (lf 1153011675298037792) (lf 3211529) (lf 3211529)))) (node (node (node (lf 79791760605869320014184452) (lf 3342663) (lf 846777896827060272) (lf 79791760605869320014184452)) (node (lf 12416524453) (lf 1144039658738401380) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114947140) (lf 1080983764853276748) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584194661) (lf 124809469689944) (lf 7584194661) (lf 7584194661))) (node (node (lf 14026940559) (lf 3424633) (lf 8117540273311982485564) (lf 14026940559)) (node (lf 7010555477762724118670) (lf 9298086850338686091310) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14564352149) (lf 1135026961187274842) (lf 14564352149) (lf 14564352149)) (node (lf 974899) (lf 8560009904213916385294) (lf 974899) (lf 974899))) (node (node (lf 7969822190145161576596) (lf 1035926879402246196) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101716906541208) (lf 9371927873127721943092) (lf 101716906541208) (lf 101716906541208)) (node (lf 122610379350171) (lf 140754333892628) (lf 122610379350171) (lf 122610379350171)) (node (lf 14020088513050675216444) (lf 8560009908611962896406) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14966841487) (lf 119855827861580) (lf 14966841487) (lf 14966841487)) (node (lf 1613893) (lf 1144046255204073526) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 1022424879364341808) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178773) (lf 7969840204539308245024) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 8560226086891635212320) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 1080977169327194190) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007486173379) (lf 8043744288718243676218) (lf 127007486173379) (lf 127007486173379)) (node (lf 66527500738601) (lf 17181925560) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 2885804043) (lf 3211609) (lf 1153049059767681072) (lf 2885804043)) (node (lf 12550758539) (lf 1144052852743716988) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125297862) (lf 8855401038958056620110) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523735119) (lf 1153002877862707212) (lf 8523735119) (lf 8523735119))) (node (node (lf 10403111059) (lf 3539327) (lf 1153042464039993412) (lf 10403111059)) (node (lf 1080961229026295952) (lf 837768490630168628) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 47834326425623) (lf 9372081028500401651824) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389599349) (lf 1153042460416114702) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805797005) (lf 119855827861558) (lf 10805797005) (lf 10805797005)) (node (lf 68723570860085) (lf 1080966172666970166) (lf 68723570860085) (lf 68723570860085)) (node (lf 14967070935) (lf 124809469181978) (lf 14967070935) (lf 14967070935)) (node (lf 140204310388959) (lf 1153029266813255702) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1089541) (lf 3473717) (lf 1153024869706203172) (lf 1089541)) (node (lf 30239724216359) (lf 117656804851798) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973352521) (lf 9298185936127558189114) (lf 5973352521) (lf 5973352521)) (node (lf 909421) (lf 1044959920871243838) (lf 909421) (lf 909421))) (node (node (lf 1155211) (lf 3424613) (lf 972886383511928902) (lf 1155211)) (node (lf 15906349197) (lf 981880382318624814) (lf 15906349197) (lf 15906349197)) (node (lf 7583965257) (lf 8412697199984778100822) (lf 7583965257) (lf 7583965257)) (node (lf 13577312605488510992464) (lf 855785093665898508) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12147957909) (lf 927837189810274350) (lf 8560280156475442823248) (lf 12147957909)) (node (lf 11363716796102272647188) (lf 8855274923874838855732) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 135804653068439) (lf 1022435872064864268) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121147447) (lf 855785094202769428) (lf 8121147447) (lf 8121147447))) (node (node (lf 14832279693) (lf 927843786880041018) (lf 14832279693) (lf 14832279693)) (node (lf 8523341871) (lf 1080977167783411766) (lf 8523341871) (lf 8523341871)) (node (lf 1585317652275527712) (lf 1044959918857977888) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3195139) (lf 1044936278955327514) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1368199) (lf 3440961) (lf 8117414160427787976742) (lf 1368199)) (node (lf 1384489) (lf 1135026961791287386) (lf 1384489) (lf 1384489)) (node (lf 6107553867) (lf 113257751363660) (lf 6107553867) (lf 6107553867)) (node (lf 1941707) (lf 140752723689542) (lf 1941707) (lf 1941707))) (node (node (lf 2214731791) (lf 3457393) (lf 7674701321951836094524) (lf 2214731791)) (node (lf 34637770711055) (lf 9371783754641110941742) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107586579) (lf 9372081014206750490710) (lf 6107586579) (lf 6107586579)) (node (lf 9445818464107210014928) (lf 5903633721598635327502) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5972893717) (lf 1144009971790233646) (lf 5972893717) (lf 5972893717)) (node (lf 9002857884217955877012) (lf 8855364995867386429492) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384969) (lf 1022405086275698708) (lf 14564384969) (lf 14564384969)) (node (lf 1024123) (lf 1153030366190682132) (lf 1024123) (lf 1024123))) (node (node (lf 12819112079) (lf 102263507845178) (lf 12819112079) (lf 12819112079)) (node (lf 1441185969645944864) (lf 1144034160575987766) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 128108474179749) (lf 1022421580158320678) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326217) (lf 1153012774809681952) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1646727) (lf 3457357) (lf 1044936280431722544) (lf 1646727)) (node (lf 15637881001) (lf 1135033558861054054) (lf 15637881001) (lf 15637881001)) (node (lf 44535523106831) (lf 1035953265466703948) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315693645) (lf 124809469722716) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879587985) (lf 3539321) (lf 1153042463503122492) (lf 11879587985)) (node (lf 8781505959783715618958) (lf 8855401021365870575662) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16443482329) (lf 1035953266674679908) (lf 16443482329) (lf 16443482329)) (node (lf 111830139851395718072385586) (lf 7010555459613533536270) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1270046982567772170) (lf 98965107179572) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 33539064422427) (lf 9371972909123995729972) (lf 33539064422427) (lf 33539064422427)) (node (lf 9224371956933029675210) (lf 1022408384944848918) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224522429) (lf 6936723451720333836310) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 999903581619568782) (lf 131950321729612) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 11953832472922519257092) (lf 927843783054819386) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076870068535266394278) (lf 124809469362224) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293461) (lf 7305766425083811184672) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 155653) (lf 3277079) (lf 8560145022098342395936) (lf 155653)) (node (lf 270353) (lf 138546787221511) (lf 270353) (lf 270353)) (node (lf 15369576645) (lf 1080966172667117626) (lf 15369576645) (lf 15369576645)) (node (lf 62129454243941) (lf 104465953480766) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1253521) (lf 3457359) (lf 7674701315354766327856) (lf 1253521)) (node (lf 3959775267) (lf 1135039055815114757) (lf 3959775267) (lf 3959775267)) (node (lf 12322920480632667160590) (lf 1080990361923141708) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16980484325) (lf 17181728990) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812111379) (lf 3416479) (lf 999913479236878398) (lf 1812111379)) (node (lf 7583703087) (lf 981880384332185646) (lf 7583703087) (lf 7583703087)) (node (lf 16443482309) (lf 9372026978707803340900) (lf 16443482309) (lf 16443482309)) (node (lf 2023651) (lf 1044936278150021134) (lf 2023651) (lf 2023651))) (node (node (lf 1269899) (lf 1144013269854748679) (lf 1269899) (lf 1269899)) (node (lf 94905178115550791936065562) (lf 9298239976024551850036) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1810525) (lf 1022435872735952918) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 855785094336987158) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1138823) (lf 3309863) (lf 1153042461624074272) (lf 1138823)) (node (lf 10773348921001831055364) (lf 1144027564110495822) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8486466154191170060422) (lf 9298122885732774887482) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608659625) (lf 124809469460540) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 13624254603) (lf 3440987) (lf 140750106329148) (lf 13624254603)) (node (lf 11476967565) (lf 810743595539005486) (lf 11476967565) (lf 11476967565)) (node (lf 8781650092016033906830) (lf 9298140911126400680014) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 7010483400919983849484) (lf 16175194319) (lf 16175194319))) (node (node (lf 7748434236364146507923) (lf 95666437537838) (lf 1153035867104346182) (lf 7748434236364146507923)) (node (lf 3691405347) (lf 1026919677798301748) (lf 3691405347) (lf 3691405347)) (node (lf 119311441748167) (lf 1022399588180606988) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852564533) (lf 1153003977911222292) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832328853) (lf 8926462006) (lf 14832328853) (lf 14832328853)) (node (lf 16980091067) (lf 117653516156982) (lf 16980091067) (lf 16980091067)) (node (lf 14967038159) (lf 1022413883174158368) (lf 14967038159) (lf 14967038159)) (node (lf 9445881521099733975230) (lf 8560262110191096102934) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1155205) (lf 3473719) (lf 140752387866660) (lf 1155205)) (node (lf 88859811084653856798556166) (lf 1144031961552699397) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270279) (lf 9371981919621785370682) (lf 14564270279) (lf 14564270279)) (node (lf 909411) (lf 1022431477776384068) (lf 909411) (lf 909411))) (node (node (lf 9961593089371192508422) (lf 3457383) (lf 140751448506448) (lf 9961593089371192508422)) (node (lf 1062952877562298508) (lf 1135002771930923054) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 131955422773448) (lf 8486529212276024311894) (lf 131955422773448) (lf 131955422773448)) (node (lf 132507192074449) (lf 1153024868095590412) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 84023517546404981246148614) (lf 981880385338818606) (lf 8560280160873489334360) (lf 84023517546404981246148614)) (node (lf 103915996995749) (lf 963869282075770932) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076770979996205891734) (lf 140754333827084) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798647) (lf 7010609506107596963860) (lf 7986798647) (lf 7986798647))) (node (node (lf 990895282853200020) (lf 1026922978548154426) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12819325103) (lf 1026938369496236086) (lf 12819325103) (lf 12819325103)) (node (lf 1876195) (lf 1022420480512458788) (lf 1876195) (lf 1876195)) (node (lf 3416479) (lf 1153029267081691162) (lf 3416479) (lf 3416479)))) (node (node (node (lf 335877) (lf 3227973) (lf 1153030367398641702) (lf 335877)) (node (lf 7046766629) (lf 1035953267681312868) (lf 7046766629) (lf 7046766629)) (node (lf 14698504331) (lf 1035945568885194828) (lf 14698504331) (lf 14698504331)) (node (lf 1958059) (lf 124809469624400) (lf 1958059) (lf 1958059))) (node (node (lf 5435957261) (lf 3424627) (lf 999907981544439868) (lf 5435957261)) (node (lf 105015240155303) (lf 95665565302830) (lf 105015240155303) (lf 105015240155303)) (node (lf 14698602707) (lf 9371972930014716657754) (lf 14698602707) (lf 14698602707)) (node (lf 9445818463007429755056) (lf 1153006176531857422) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14563877015) (lf 837768495797583924) (lf 14563877015) (lf 14563877015)) (node (lf 11437512780695877238806) (lf 8412679166894570913844) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12765696388745191374922) (lf 1022425976996937748) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2089211) (lf 140752387735572) (lf 2089211) (lf 2089211))) (node (node (lf 14966546583) (lf 1135009369000722439) (lf 14966546583) (lf 14966546583)) (node (lf 13356277955) (lf 1144039658134208566) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 1022438072832983078) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293453) (lf 846777895753318432) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 548871) (lf 3195163) (lf 7969885240535582031904) (lf 548871)) (node (lf 2617548835) (lf 963883578881130574) (lf 2617548835) (lf 2617548835)) (node (lf 56630687948871) (lf 7896134307331279798330) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243881) (lf 124809066774616) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1646745) (lf 3244369) (lf 1153029268558086192) (lf 1646745)) (node (lf 1400995) (lf 1144046255673950320) (lf 1400995) (lf 1400995)) (node (lf 122609573945543) (lf 1135039055815114828) (lf 122609573945543) (lf 122609573945543)) (node (lf 7584211047) (lf 6936615359831718608908) (lf 7584211047) (lf 7584211047))) (node (node (lf 3422740499) (lf 3539325) (lf 999920076306743358) (lf 3422740499)) (node (lf 11879702697) (lf 8855473078959908634670) (lf 11879702697) (lf 11879702697)) (node (lf 1098999269854691476) (lf 1080990362460094566) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2056403) (lf 1153025967741452302) (lf 2056403) (lf 2056403))) (node (node (lf 12550627467) (lf 102258474139655) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029082) (lf 9372080995515052818484) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389369933) (lf 140752723296278) (lf 8389369933) (lf 8389369933)) (node (lf 1720444884832141374) (lf 7010609507207108591638) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1204363) (lf 3211569) (lf 7674593222366639472676) (lf 1204363)) (node (lf 15369281699) (lf 1026938371845161046) (lf 15369281699) (lf 15369281699)) (node (lf 4899528773) (lf 8855419042361449857082) (lf 4899528773) (lf 4899528773)) (node (lf 132506789388457) (lf 140754334220348) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476885643) (lf 3318163) (lf 990896383974932542) (lf 11476885643)) (node (lf 15906250917) (lf 810743598491795502) (lf 15906250917) (lf 15906250917)) (node (lf 5436465225) (lf 1035941172046774350) (lf 5436465225) (lf 5436465225)) (node (lf 16040911023) (lf 1153009474932572172) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182836929063844724740) (lf 837765197128482862) (lf 1153042464174211142) (lf 10182836929063844724740)) (node (lf 12550824099) (lf 1144013269854765108) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881943) (lf 1022408384273760268) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007269) (lf 7674566191972782178324) (lf 2007269) (lf 2007269))) (node (node (lf 10805747853) (lf 138546787041287) (lf 10805747853) (lf 10805747853)) (node (lf 2072765) (lf 8053686326) (lf 2072765) (lf 2072765)) (node (lf 6241853521) (lf 1130507970812559392) (lf 6241853521) (lf 6241853521)) (node (lf 141304291885296) (lf 140752387751958) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1105927) (lf 3440955) (lf 855785095410728998) (lf 1105927)) (node (lf 127005338443943) (lf 1026940570734198874) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638012101) (lf 1135009369001230394) (lf 15638012101) (lf 15638012101)) (node (lf 811083) (lf 1044959921273897028) (lf 811083) (lf 811083))) (node (node (lf 13892722831) (lf 3441003) (lf 122060556140636) (lf 13892722831)) (node (lf 26941189349391) (lf 7896044228741662457902) (lf 26941189349391) (lf 26941189349391)) (node (lf 1080978823360086160) (lf 8855473100950141190230) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132507057856721) (lf 1153035863212032012) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14429642899) (lf 1080959577006932014) (lf 140752388325468) (lf 14429642899)) (node (lf 103916265447573) (lf 1080962874132234292) (lf 103916265447573) (lf 103916265447573)) (node (lf 8120901719) (lf 124806918946830) (lf 8120901719) (lf 8120901719)) (node (lf 16577781975) (lf 8560136008302017871892) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805797015) (lf 1035930175722176519) (lf 10805797015) (lf 10805797015)) (node (lf 139650796044462) (lf 1135024762163740726) (lf 139650796044462) (lf 139650796044462)) (node (lf 1876069) (lf 1022431475628900388) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 140752387784730) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598033) (lf 3211591) (lf 1153042462026727462) (lf 598033)) (node (lf 12416524455) (lf 125353386246244) (lf 12416524455) (lf 12416524455)) (node (lf 44535388872717) (lf 1144031961552699468) (lf 44535388872717) (lf 44535388872717)) (node (lf 1663147) (lf 140751448006736) (lf 1663147) (lf 1663147))) (node (node (lf 9731956877) (lf 3252619) (lf 8117504244514963456060) (lf 9731956877)) (node (lf 131403519221903) (lf 8486430111093989425198) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698569875) (lf 1080983765390327898) (lf 14698569875) (lf 14698569875)) (node (lf 958515) (lf 7674566188674247294990) (lf 958515) (lf 958515))) (node (node (lf 12416458905) (lf 981883683873701940) (lf 12416458905) (lf 12416458905)) (node (lf 12416614552) (lf 8855419039062914973748) (lf 12416614552) (lf 12416614552)) (node (lf 12765696388194831515674) (lf 124809469132820) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 68727329366109) (lf 7010483406417541988374) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12819030159) (lf 113258623778892) (lf 12819030159) (lf 12819030159)) (node (lf 14161600707) (lf 1144040757645852726) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 124806919225392) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244303) (lf 1044936279357980704) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 286739) (lf 3195173) (lf 1153030366995988512) (lf 286739)) (node (lf 12013838499) (lf 1026933973664432206) (lf 12013838499) (lf 12013838499)) (node (lf 118211393167559) (lf 927843785873408058) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129454227529) (lf 127558584041576) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1006739467) (lf 3424599) (lf 999920075367219248) (lf 1006739467)) (node (lf 12550791339) (lf 139646903238776) (lf 12550791339) (lf 12550791339)) (node (lf 122609573945487) (lf 1144052852273938508) (lf 122609573945487) (lf 122609573945487)) (node (lf 8523735143) (lf 6936642381429482881036) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403094675) (lf 3441023) (lf 1153030369411907652) (lf 10403094675)) (node (lf 132503030849681) (lf 1135002771931463726) (lf 132503030849681) (lf 132503030849681)) (node (lf 1761367) (lf 9372081023002843512934) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 999917874062229518) (lf 1728691) (lf 1728691))) (node (node (lf 14698111115) (lf 113258757996598) (lf 14698111115) (lf 14698111115)) (node (lf 1548349) (lf 981886979388424246) (lf 1548349) (lf 1548349)) (node (lf 2072797) (lf 1022425977399590938) (lf 2072797) (lf 2072797)) (node (lf 141304358953151) (lf 1153024868766679062) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1597587) (lf 3375413) (lf 1044936279626416164) (lf 1597587)) (node (lf 15369412773) (lf 117655797940229) (lf 15369412773) (lf 15369412773)) (node (lf 5436416069) (lf 8486529196882861523002) (lf 5436416069) (lf 5436416069)) (node (lf 1049465172316979368) (lf 1022431477373730878) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1206973497100812292) (lf 3490145) (lf 936856486981271620) (lf 1206973497100812292)) (node (lf 12684927117) (lf 95662612332590) (lf 12684927117) (lf 12684927117)) (node (lf 62127843418185) (lf 9372026966613175435342) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974385) (lf 6936768482219049484300) (lf 1974385) (lf 1974385))) (node (node (lf 1220755) (lf 95666571935790) (lf 8560262142076933308496) (lf 1220755)) (node (lf 33538661720085) (lf 8043618184630142189620) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976631447) (lf 1022424876948422668) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523817079) (lf 828759098391920660) (lf 8523817079) (lf 8523817079))) (node (node (lf 14832377997) (lf 139647037456438) (lf 14832377997) (lf 14832377997)) (node (lf 8523341883) (lf 981897974504865846) (lf 8523341883) (lf 8523341883)) (node (lf 193520221225040) (lf 1022435873407041568) (lf 193520221225040) (lf 193520221225040)) (node (lf 17249059056) (lf 855785094605422618) (lf 17249059056) (lf 17249059056)))) (node (node (node (lf 581639) (lf 3350935) (lf 1044936279760633894) (lf 581639)) (node (lf 1035920284480454790) (lf 1080983766396960858) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663051) (lf 1026933971449659468) (lf 1663051) (lf 1663051)) (node (lf 1958125) (lf 1022438074980466758) (lf 1958125) (lf 1958125))) (node (node (lf 7600842263877932630150) (lf 3375473) (lf 140753059119208) (lf 7600842263877932630150)) (node (lf 34637904994319) (lf 8855274920576303972398) (lf 34637904994319) (lf 34637904994319)) (node (lf 5839151171) (lf 9372026971011221946454) (lf 5839151171) (lf 5839151171)) (node (lf 141303419314353) (lf 1153049057351761932) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 2214797335) (lf 1135002772535476270) (lf 2214797335) (lf 2214797335)) (node (lf 9002857885867424759972) (lf 7896134304032744914996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120901705) (lf 124809469083662) (lf 8120901705) (lf 8120901705)) (node (lf 1693419988264583256) (lf 1153025968144105492) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10805764239) (lf 1080966172666970119) (lf 10805764239) (lf 10805764239)) (node (lf 4094042145) (lf 1080983764853276726) (lf 4094042145) (lf 4094042145)) (node (lf 107598678076773038304280612) (lf 1022413883576811558) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227913) (lf 828753601639006240) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1187975) (lf 3375437) (lf 855785096081817648) (lf 1187975)) (node (lf 15637749925) (lf 1080990363466727526) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939109294114947084) (lf 119854821228620) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389533805) (lf 1044959922616074328) (lf 8389533805) (lf 8389533805))) (node (node (lf 10805715085) (lf 3449251) (lf 999917877149237308) (lf 10805715085)) (node (lf 8781505959783715651750) (lf 8043744282121173909550) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832787653) (lf 1144034160576233562) (lf 14832787653) (lf 14832787653)) (node (lf 811091) (lf 1153009475066789902) (lf 811091) (lf 811091))) (node (node (lf 1269787) (lf 1080962875541815348) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 8486529193584326639668) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 1022401787874983958) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020088513050138345532) (lf 1153009475603660822) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 855771900466610318) (lf 125353251864652) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 55530236715075) (lf 138546787582006) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407143297191) (lf 936845486160740400) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195157) (lf 8117414157129253093408) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 1153035864554209312) (lf 1138821)) (node (lf 1351717) (lf 113258624122958) (lf 1351717) (lf 1351717)) (node (lf 127008023044291) (lf 8412679170193105797178) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642313) (lf 1022421581634715708) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2885902347) (lf 3277145) (lf 855787295641944124) (lf 2885902347)) (node (lf 11879669925) (lf 1144052852273938439) (lf 11879669925) (lf 11879669925)) (node (lf 8191291231262545068174) (lf 963883578008715342) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523735087) (lf 1153003977374351372) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013723795) (lf 117656670355463) (lf 140752388128836) (lf 12013723795)) (node (lf 1466419) (lf 98961147215924) (lf 1466419) (lf 1466419)) (node (lf 12618104419557713788998) (lf 1144052852273938552) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8121131109) (lf 140752387686414) (lf 8121131109) (lf 8121131109))) (node (node (lf 12684894363) (lf 125353251864630) (lf 12684894363) (lf 12684894363)) (node (lf 8389107765) (lf 102262634922038) (lf 8389107765) (lf 8389107765)) (node (lf 140202699612367) (lf 140752723329050) (lf 140202699612367) (lf 140202699612367)) (node (lf 140204310257855) (lf 999907978994302998) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 106501) (lf 3522869) (lf 1153025969217847332) (lf 106501)) (node (lf 56628540153895) (lf 1135024762163740677) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047094345) (lf 9371972912422530613306) (lf 7047094345) (lf 7047094345)) (node (lf 893027) (lf 140750239850558) (lf 893027) (lf 893027))) (node (node (lf 1187981) (lf 3457381) (lf 122059079745606) (lf 1187981)) (node (lf 846773498378748044) (lf 1026916379263418414) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 7583965201) (lf 8855419057754612645974) (lf 7583965201) (lf 7583965201)) (node (lf 13577312605488510992432) (lf 936849886958714892) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1482901) (lf 963865983540641797) (lf 1153042464845299792) (lf 1482901)) (node (lf 93091568025196665124454420) (lf 837768494790950964) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804116066455) (lf 1022438071088152588) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800679) (lf 936849887495585812) (lf 8523800679) (lf 8523800679))) (node (node (lf 14832607381) (lf 963872580610506757) (lf 14832607381) (lf 14832607381)) (node (lf 34638576148527) (lf 113257751363638) (lf 34638576148527) (lf 34638576148527)) (node (lf 827491) (lf 140752723378208) (lf 827491) (lf 827491)) (node (lf 3227907) (lf 140749837647898) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1630343) (lf 3473729) (lf 999902482509824038) (lf 1630343)) (node (lf 2751782949) (lf 1135026961925505114) (lf 2751782949) (lf 2751782949)) (node (lf 13893198019) (lf 1135020364117164108) (lf 13893198019) (lf 13893198019)) (node (lf 1941675) (lf 972891875365814352) (lf 1941675) (lf 1941675))) (node (node (lf 3288473615) (lf 3482023) (lf 7969849227131725791292) (lf 3288473615)) (node (lf 61026049777679) (lf 927837185985052718) (lf 61026049777679) (lf 61026049777679)) (node (lf 1761491) (lf 8486529214475047567450) (lf 1761491) (lf 1761491)) (node (lf 9445818464107210014896) (lf 6936651389728249266190) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 5972959257) (lf 1144009971924451374) (lf 5972959257) (lf 5972959257)) (node (lf 9002857885867424645268) (lf 927840487338524724) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564384921) (lf 1022413882368851988) (lf 14564384921) (lf 14564384921)) (node (lf 1040507) (lf 999913476418306068) (lf 1040507) (lf 1040507))) (node (node (lf 14966595727) (lf 102262634921991) (lf 14966595727) (lf 14966595727)) (node (lf 175926021586976) (lf 1035953265466703926) (lf 175926021586976) (lf 175926021586976)) (node (lf 9003074085041039229124) (lf 1022424878693253158) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178765) (lf 828759099197227040) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1187973) (lf 3490125) (lf 140749837828144) (lf 1187973)) (node (lf 1400875) (lf 1135033558995271782) (lf 1400875) (lf 1400875)) (node (lf 43435743043599) (lf 1080989262411497548) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389501005) (lf 1044959922884509788) (lf 8389501005) (lf 8389501005))) (node (node (lf 14027071633) (lf 3187075) (lf 140752388063292) (lf 14027071633)) (node (lf 8781505959233624260750) (lf 963865985822670894) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832836757) (lf 9298194966416557129828) (lf 14832836757) (lf 14832836757)) (node (lf 2023669) (lf 1153018271159943182) (lf 2023669) (lf 2023669))) (node (node (lf 1270064574753816586) (lf 1135006071070359604) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 34638576050203) (lf 8855473082258443518004) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029675162) (lf 1022413882503069718) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345131228) (lf 1153012774138593302) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 999903581619536014) (lf 131950455947340) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 97926681079912863791333380) (lf 963872580610654266) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8781695141208057757862) (lf 1044959919931719728) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3326229) (lf 7674701306558673305632) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 90119) (lf 3293463) (lf 1153025968949411872) (lf 90119)) (node (lf 1319065) (lf 138547525812300) (lf 1319065) (lf 1319065)) (node (lf 1026930679425286276) (lf 102262635069498) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500755045) (lf 124807321944126) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1384593) (lf 3490127) (lf 7969849220534656024624) (lf 1384593)) (node (lf 3959775243) (lf 1135039056419192944) (lf 3959775243) (lf 3959775243)) (node (lf 114912858300615) (lf 126451891093580) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941733) (lf 140753059471464) (lf 1941733) (lf 1941733))) (node (node (lf 3422724115) (lf 3441021) (lf 1153035866567475262) (lf 3422724115)) (node (lf 7583703081) (lf 9298140893534214635566) (lf 7583703081) (lf 7583703081)) (node (lf 14832672917) (lf 1135032458745413732) (lf 14832672917) (lf 14832672917)) (node (lf 2023635) (lf 140749837549582) (lf 2023635) (lf 2023635))) (node (node (lf 1532059) (lf 1144013270459334708) (lf 1532059) (lf 1532059)) (node (lf 94905178124557991190806554) (lf 9372026952319524274228) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6241869901) (lf 1022438071759241238) (lf 6241869901) (lf 6241869901)) (node (lf 2089087) (lf 936849887629803542) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1204359) (lf 3244331) (lf 1044957170078908448) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 981902375437156438) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466157489772093574) (lf 9371909862027747311674) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 132506789404873) (lf 1044959920737026108) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10403045515) (lf 3473755) (lf 891817192172601406) (lf 10403045515)) (node (lf 12684976269) (lf 7600869301964008489006) (lf 12684976269) (lf 12684976269)) (node (lf 1712209) (lf 8486529207877977800782) (lf 1712209) (lf 1712209)) (node (lf 16175194287) (lf 7674566187574735667212) (lf 16175194287) (lf 16175194287))) (node (node (lf 1220629) (lf 95661135872007) (lf 999917877820325958) (lf 1220629)) (node (lf 12550840499) (lf 1035926877187260468) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748119) (lf 1022401787203895308) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549861) (lf 1153006176934510612) (lf 16980549861) (lf 16980549861))) (node (node (lf 12684845197) (lf 9060679734) (lf 12684845197) (lf 12684845197)) (node (lf 1548469) (lf 119852807847990) (lf 1548469) (lf 1548469)) (node (lf 17114587351) (lf 124806919094304) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099197104318) (lf 1153040261929697302) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1220741) (lf 3522871) (lf 1153049058962374692) (lf 1220741)) (node (lf 88859811120682653817520134) (lf 1144031962022789206) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638012103) (lf 1080966173204283450) (lf 15638012103) (lf 15638012103)) (node (lf 1007727) (lf 1022435875822960708) (lf 1007727) (lf 1007727))) (node (node (lf 81605370723237347941498886) (lf 3309929) (lf 122060287705176) (lf 81605370723237347941498886)) (node (lf 1062952877964951692) (lf 1144009971319881774) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 114912791167120) (lf 1026938370838528086) (lf 114912791167120) (lf 114912791167120)) (node (lf 132507192074417) (lf 1153025967607234572) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10256777044238889312262) (lf 1026916381478387758) (lf 1153042465382170712) (lf 10256777044238889312262)) (node (lf 103915996995733) (lf 981883680853688372) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798002144061472918) (lf 1022399588314824718) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986667575) (lf 7231970434992514236436) (lf 7986667575) (lf 7986667575))) (node (node (lf 990895282853200012) (lf 1026922978682372154) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 140200551866543) (lf 1035945568885194806) (lf 140200551866543) (lf 140200551866543)) (node (lf 1892579) (lf 1022421580024102948) (lf 1892579) (lf 1892579)) (node (lf 3449251) (lf 1153035864151556122) (lf 3449251) (lf 3449251)))) (node (node (node (lf 598021) (lf 3260741) (lf 999913477626265638) (lf 598021)) (node (lf 7046832169) (lf 1080989263820882020) (lf 7046832169) (lf 7046832169)) (node (lf 981897982089117834) (lf 1080981565829988428) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859787) (lf 1044959922079203408) (lf 1859787) (lf 1859787))) (node (node (lf 3288604689) (lf 3473779) (lf 8560181066288524214332) (lf 3288604689)) (node (lf 97318524477583) (lf 1135002771931103278) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134467) (lf 8855473103149164445786) (lf 14430134467) (lf 14430134467)) (node (lf 974965) (lf 6493974567954688507918) (lf 974965) (lf 974965))) (node (node (lf 10805780629) (lf 98964972601396) (lf 10805780629) (lf 10805780629)) (node (lf 93696104730988573316399126) (lf 963869284357554228) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12765696388745191374874) (lf 1022431474555158548) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2056411) (lf 1153049057888632852) (lf 2056411) (lf 2056411))) (node (node (lf 12819062927) (lf 1135009369739460666) (lf 12819062927) (lf 12819062927)) (node (lf 13624713411) (lf 1080990361923141686) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 124809469280294) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 855785095008075808) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155659) (lf 3244315) (lf 8117459193125526880288) (lf 155659)) (node (lf 2886000675) (lf 963883579015348302) (lf 2886000675) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 8043708259921224646714) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755017) (lf 124809335210076) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1646761) (lf 3260753) (lf 1153030368069730352) (lf 1646761)) (node (lf 1532075) (lf 1144046255808168048) (lf 1532075) (lf 1532075)) (node (lf 131405666967751) (lf 1144046255204073548) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523751535) (lf 7674485122781442850828) (lf 8523751535) (lf 8523751535))) (node (node (lf 5570224147) (lf 3359103) (lf 1153042463637340222) (lf 5570224147)) (node (lf 11879702673) (lf 9298194936729743179822) (lf 11879702673) (lf 11879702673)) (node (lf 1098997070428668052) (lf 9298240003512342544486) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2056371) (lf 1153029266276384782) (lf 2056371) (lf 2056371))) (node (node (lf 14698373275) (lf 102263641554998) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150619963546) (lf 102259682132022) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353243) (lf 1022405086678351898) (lf 16980353243) (lf 16980353243)) (node (lf 1720444884832075838) (lf 7231970436092025864214) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1335435) (lf 3244337) (lf 828759099465662500) (lf 1335435)) (node (lf 125906229436579) (lf 1035945571099918422) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436416071) (lf 981886981401952314) (lf 5436416071) (lf 5436416071)) (node (lf 1080992019110461640) (lf 1022424880303865918) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624369291) (lf 3375457) (lf 122058542874686) (lf 13624369291)) (node (lf 12685025421) (lf 9297969756748374245422) (lf 12685025421) (lf 12685025421)) (node (lf 7583965263) (lf 9298194954321929224270) (lf 7583965263) (lf 7583965263)) (node (lf 17114718415) (lf 7674584201973245181964) (lf 17114718415) (lf 17114718415))) (node (node (lf 1243022085866012676) (lf 837765192095219719) (lf 140752388145222) (lf 1243022085866012676)) (node (lf 12550824083) (lf 837768491838160948) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415303) (lf 1022413881831981068) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443547829) (lf 8560009907512451268628) (lf 16443547829) (lf 16443547829))) (node (node (lf 12684894357) (lf 138547525812278) (lf 12684894357) (lf 12684894357)) (node (lf 1564735) (lf 138546787221558) (lf 1564735) (lf 1564735)) (node (lf 6241853473) (lf 1022424878290599968) (lf 6241853473) (lf 6241853473)) (node (lf 141304291885296) (lf 1153049058022850582) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 122887) (lf 3473723) (lf 936849888703545382) (lf 122887)) (node (lf 127005338427555) (lf 1026940570868416602) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564335817) (lf 1144016568390189114) (lf 14564335817) (lf 14564335817)) (node (lf 811051) (lf 140752723673156) (lf 811051) (lf 811051))) (node (node (lf 11745222795) (lf 3457387) (lf 1044956072177893468) (lf 11745222795)) (node (lf 34637904994343) (lf 8043618181331607306286) (lf 34637904994343) (lf 34637904994343)) (node (lf 131955422724240) (lf 9298194958719975735382) (lf 131955422724240) (lf 131955422724240)) (node (lf 141303419347153) (lf 1153040261258608652) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 963853893275631750) (lf 1080959577141149742) (lf 1153049062720471132) (lf 963853893275631750)) (node (lf 101716973625493) (lf 98964100186164) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401625) (lf 1022424877082640398) (lf 5973401625) (lf 5973401625)) (node (lf 139654554501334) (lf 1153024868632461332) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 10805797007) (lf 1035930177937129530) (lf 10805797007) (lf 10805797007)) (node (lf 4228358193) (lf 1144031961552699446) (lf 4228358193) (lf 4228358193)) (node (lf 59930430971973) (lf 124809469263908) (lf 59930430971973) (lf 59930430971973)) (node (lf 3383707) (lf 1153049058291286042) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598041) (lf 3260743) (lf 140752387883046) (lf 598041)) (node (lf 15637749927) (lf 1135032459349426276) (lf 15637749927) (lf 15637749927)) (node (lf 51132727140365) (lf 1026940568519524428) (lf 51132727140365) (lf 51132727140365)) (node (lf 9224444023323630321834) (lf 140754334384208) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10805715087) (lf 3375481) (lf 8560226102284798001212) (lf 10805715087)) (node (lf 105015105872015) (lf 8855364992568851546158) (lf 105015105872015) (lf 105015105872015)) (node (lf 14832836819) (lf 9298239996915272777818) (lf 14832836819) (lf 14832836819)) (node (lf 974947) (lf 7969714093854136991758) (lf 974947) (lf 974947))) (node (node (lf 14563942553) (lf 1026919680013271092) (lf 14563942553) (lf 14563942553)) (node (lf 101716906541208) (lf 981883682867068980) (lf 101716906541208) (lf 101716906541208)) (node (lf 122610379350227) (lf 1044959918052671508) (lf 122610379350227) (lf 122610379350227)) (node (lf 14020088513050675347548) (lf 7674566193072293806102) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14966513807) (lf 113258757996620) (lf 14966513807) (lf 14966513807)) (node (lf 14161633475) (lf 131949449314358) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563297027211302) (lf 1022420481317765168) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260687) (lf 140749837697056) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548883) (lf 3227941) (lf 7969930276531855818784) (lf 548883)) (node (lf 11476983971) (lf 1035941173053407310) (lf 11476983971) (lf 11476983971)) (node (lf 127008023060679) (lf 9298086856935755857978) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454227497) (lf 17181376611) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1812045835) (lf 3473751) (lf 1153042462697816112) (lf 1812045835)) (node (lf 11745452171) (lf 139647037456504) (lf 11745452171) (lf 11745452171)) (node (lf 131405666967695) (lf 8043744299713359953998) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449927759) (lf 7231790286609372577804) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013707411) (lf 3473791) (lf 1153035866970128452) (lf 12013707411)) (node (lf 16174686377) (lf 1144009971320422446) (lf 16174686377) (lf 16174686377)) (node (lf 48934106587159) (lf 1135039055815180400) (lf 48934106587159) (lf 48934106587159)) (node (lf 9224480056518695862450) (lf 1153040261392826382) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14698373275) (lf 117653515976711) (lf 14698373275) (lf 14698373275)) (node (lf 4094124085) (lf 1026922976333217846) (lf 4094124085) (lf 4094124085)) (node (lf 122610245099727) (lf 1022431474957811738) (lf 122610245099727) (lf 122610245099727)) (node (lf 141304358887647) (lf 7674701301061115166742) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1597603) (lf 3391797) (lf 7010609514903689986084) (lf 1597603)) (node (lf 8412526037914533249156) (lf 117656670634070) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286981) (lf 8855464078357723643962) (lf 5973286981) (lf 5973286981)) (node (lf 1080992019110232232) (lf 1022435875420307518) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9887797105876965343236) (lf 3514795) (lf 1044942878038360132) (lf 9887797105876965343236)) (node (lf 15906349221) (lf 927837185984872494) (lf 15906349221) (lf 15906349221)) (node (lf 7583965261) (lf 1135020364117508174) (lf 7583965261) (lf 7583965261)) (node (lf 62129722499121) (lf 7674638245168773726220) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12147925139) (lf 927837189676056622) (lf 1153040265822011472) (lf 12147925139)) (node (lf 11363716799950764785700) (lf 8412553066105004310580) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 118211661586583) (lf 1022425976460066828) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147495) (lf 6936768486617095995412) (lf 8121147495) (lf 8121147495))) (node (node (lf 14832607393) (lf 102263507484730) (lf 14832607393) (lf 14832607393)) (node (lf 4228309039) (lf 1026933971449659446) (lf 4228309039) (lf 4228309039)) (node (lf 193520221224992) (lf 1022438072430329888) (lf 193520221224992) (lf 193520221224992)) (node (lf 17249042672) (lf 936849887898239002) (lf 17249042672) (lf 17249042672)))) (node (node (node (lf 1171591) (lf 3375425) (lf 140749837746214) (lf 1171591)) (node (lf 1035923583082487942) (lf 119855693889626) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5302231115) (lf 1035941170838618188) (lf 5302231115) (lf 5302231115)) (node (lf 1941731) (lf 124809469542470) (lf 1941731) (lf 1941731))) (node (node (lf 1187857) (lf 3408241) (lf 7231979464182001549372) (lf 1187857)) (node (lf 25841409253391) (lf 837765196256067630) (lf 25841409253391) (lf 25841409253391)) (node (lf 5839151123) (lf 1135024762164019286) (lf 5839151123) (lf 5839151123)) (node (lf 132506789224625) (lf 999880490666328078) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5972893719) (lf 1135002771930857479) (lf 5972893719) (lf 5972893719)) (node (lf 9002857885867424759956) (lf 8043708256622689763380) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120901657) (lf 140752723230734) (lf 8120901657) (lf 8120901657)) (node (lf 1693419988264484952) (lf 1153029266679037972) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12819112087) (lf 1080966174210916410) (lf 12819112087) (lf 12819112087)) (node (lf 175926021685296) (lf 119854821228598) (lf 175926021685296) (lf 175926021685296)) (node (lf 107598678076771388835266596) (lf 124806919143462) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260681) (lf 7010510433512864399392) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1253511) (lf 3391821) (lf 936849889374634032) (lf 1253511)) (node (lf 12416589993) (lf 126452763656294) (lf 12416589993) (lf 12416589993)) (node (lf 100344827939107644646129676) (lf 1135026961187029068) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194637) (lf 140752723837016) (lf 7584194637) (lf 7584194637))) (node (node (lf 11879456909) (lf 3473785) (lf 1153040264479834172) (lf 11879456909)) (node (lf 8781442908838841073806) (lf 8412679163596036030510) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832787605) (lf 9372081016405773746266) (lf 14832787605) (lf 14832787605)) (node (lf 811059) (lf 1153012773601722382) (lf 811059) (lf 811059))) (node (node (lf 50031738707987) (lf 1080962875676033076) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638710399019) (lf 1026919679140855860) (lf 34638710399019) (lf 34638710399019)) (node (lf 122610245066907) (lf 1022405086409916438) (lf 122610245066907) (lf 122610245066907)) (node (lf 114852565098911132447113276) (lf 6936714444521079078934) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 999887088542466190) (lf 125353386082380) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 55530505150531) (lf 139646433427510) (lf 55530505150531) (lf 55530505150531)) (node (lf 135805189808295) (lf 1022431476434206768) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227925) (lf 1153024869437767712) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 8560262115688654241824) (lf 1204357)) (node (lf 55528894275619) (lf 113258758340686) (lf 55528894275619) (lf 55528894275619)) (node (lf 127008023109831) (lf 8486466146488078221370) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642281) (lf 1130507972691607612) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9597722763) (lf 3342681) (lf 936852088934760508) (lf 9597722763)) (node (lf 12685025451) (lf 1144052852877934716) (lf 12685025451) (lf 12685025451)) (node (lf 8781587041621250719886) (lf 9298122896727891165262) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7449731119) (lf 1153006176397639692) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161207443) (lf 126452897726469) (lf 1153049061109858372) (lf 14161207443)) (node (lf 3691421747) (lf 927840484519755828) (lf 3691421747) (lf 3691421747)) (node (lf 12618104419557713788950) (lf 124805308178464) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121131061) (lf 1153049057485979662) (lf 8121131061) (lf 8121131061))) (node (node (lf 14832378011) (lf 126452897726518) (lf 14832378011) (lf 14832378011)) (node (lf 12685107381) (lf 1135009369000722486) (lf 12685107381) (lf 12685107381)) (node (lf 14967070927) (lf 140754333941786) (lf 14967070927) (lf 14967070927)) (node (lf 140203773386943) (lf 1153030366324899862) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 172037) (lf 3359031) (lf 1153035864822644772) (lf 172037)) (node (lf 30239724199971) (lf 1135024762768031830) (lf 30239724199971) (lf 30239724199971)) (node (lf 7047159881) (lf 8855473085556978401338) (lf 7047159881) (lf 7047159881)) (node (lf 1007725) (lf 140752723623998) (lf 1007725) (lf 1007725))) (node (node (lf 1171471) (lf 3359079) (lf 140750777417798) (lf 1171471)) (node (lf 1062952877965000868) (lf 1035923578652377134) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 101553901283135817486237712) (lf 981902374564741206) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510795824) (lf 1044936278015803404) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1237015) (lf 963865983540641799) (lf 140752388227152) (lf 1237015)) (node (lf 103916265447603) (lf 9297996781644673400884) (lf 103916265447603) (lf 103916265447603)) (node (lf 9076798002144061571270) (lf 124809469067276) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800663) (lf 122058139926548) (lf 8523800663) (lf 8523800663))) (node (node (lf 14832607373) (lf 963872580610506759) (lf 14832607373) (lf 14832607373)) (node (lf 69823216705591) (lf 1135020364117164086) (lf 69823216705591) (lf 69823216705591)) (node (lf 843875) (lf 140754333990944) (lf 843875) (lf 843875)) (node (lf 3260675) (lf 7010609509406131847194) (lf 3260675) (lf 3260675)))) (node (node (node (lf 139271) (lf 3522881) (lf 1153024869840420902) (lf 139271)) (node (lf 3288670247) (lf 1144034161046044762) (lf 3288670247) (lf 3288670247)) (node (lf 14698537163) (lf 1144027563506122828) (lf 14698537163) (lf 14698537163)) (node (lf 1958115) (lf 1022435876628267088) (lf 1958115) (lf 1958115))) (node (node (lf 5435957263) (lf 3539313) (lf 8560145037491505184828) (lf 5435957263)) (node (lf 91277957943850287122169894) (lf 963865983540887598) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1794259) (lf 8855464095949909688410) (lf 1794259) (lf 1794259)) (node (lf 8892402629997261095088) (lf 7305586271203111387150) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10268893333) (lf 98964972421172) (lf 10268893333) (lf 10268893333)) (node (lf 34638307581975) (lf 9298086853637220974644) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311374549144) (lf 124806918995988) (lf 119311374549144) (lf 119311374549144)) (node (lf 1007707) (lf 1153035863748902932) (lf 1007707) (lf 1007707))) (node (node (lf 14966841505) (lf 102263642062906) (lf 14966841505) (lf 14966841505)) (node (lf 1597507) (lf 1080989262411497526) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229092) (lf 1022425978204897318) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195149) (lf 7010555469509138186272) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1253509) (lf 3359055) (lf 7010609521500759752752) (lf 1253509)) (node (lf 3154468899) (lf 1144040758250029158) (lf 3154468899) (lf 3154468899)) (node (lf 12322920481182758551622) (lf 125352379449420) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16175177957) (lf 140752723869788) (lf 16175177957) (lf 16175177957))) (node (node (lf 14027202705) (lf 3219847) (lf 1153049060572987452) (lf 14027202705)) (node (lf 1450033) (lf 9298122879135705120814) (lf 1450033) (lf 1450033)) (node (lf 16443449541) (lf 9371981942711529554020) (lf 16443449541) (lf 16443449541)) (node (lf 2007267) (lf 855785093800116238) (lf 2007267) (lf 2007267))) (node (node (lf 1270064576834265106) (lf 1135006071204577332) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 94905178124558541550665770) (lf 1035926878395613236) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029609626) (lf 1022424877619511318) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345131196) (lf 6936768487716607623190) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 999903581216882830) (lf 8926462028) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 11953940559313576148996) (lf 981886979388571706) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076843046387410583718) (lf 140752723509296) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162391) (lf 7969849211738563002400) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 155655) (lf 3326231) (lf 1153029267484344352) (lf 155655)) (node (lf 1319057) (lf 139646903238732) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 1135009369000869946) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 124807724597316) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1646737) (lf 3178833) (lf 999903582692556848) (lf 1646737)) (node (lf 10994520702000933650442) (lf 1135039055815114759) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 122609573945547) (lf 1135033558256894028) (lf 122609573945547) (lf 122609573945547)) (node (lf 2072813) (lf 5903597691702104670220) (lf 2072813) (lf 2072813))) (node (node (lf 5570207763) (lf 3473789) (lf 999917877283455038) (lf 5570207763)) (node (lf 7583703057) (lf 1026916380605972526) (lf 7583703057) (lf 7583703057)) (node (lf 1098999269854691524) (lf 1144039658134372452) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2023603) (lf 7010609502809062080526) (lf 2023603) (lf 2023603))) (node (node (lf 1794203) (lf 102258474139653) (lf 1794203) (lf 1794203)) (node (lf 105016045559987) (lf 1135006070466347060) (lf 105016045559987) (lf 105016045559987)) (node (lf 8389369947) (lf 124809469149206) (lf 8389369947) (lf 8389369947)) (node (lf 1720444884832141422) (lf 1044936278686892054) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1335431) (lf 3408175) (lf 140752387833888) (lf 1335431)) (node (lf 10773348927599102173188) (lf 981902375571374166) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 8486466157489704943750) (lf 8412697184591615311930) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789404841) (lf 140750105632828) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476787339) (lf 3490139) (lf 936853188446388286) (lf 11476787339)) (node (lf 12685025445) (lf 7896017207143898185774) (lf 12685025445) (lf 12685025445)) (node (lf 5436465229) (lf 9298185947122674466894) (lf 5436465229) (lf 5436465229)) (node (lf 17114718439) (lf 7969714092754625363980) (lf 17114718439) (lf 17114718439))) (node (node (lf 10182836929063844724740) (lf 95666571755566) (lf 1153040265150922822) (lf 10182836929063844724740)) (node (lf 12148170915) (lf 98964100005940) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881991) (lf 1022405085738827788) (lf 122610110881991) (lf 122610110881991)) (node (lf 2072821) (lf 828750302298767380) (lf 2072821) (lf 2072821))) (node (node (lf 14832328845) (lf 138546787041285) (lf 14832328845) (lf 14832328845)) (node (lf 16980091061) (lf 125351037075510) (lf 16980091061) (lf 16980091061)) (node (lf 17114587343) (lf 1022420480244023328) (lf 17114587343) (lf 17114587343)) (node (lf 9408965512754617893054) (lf 999920073622388758) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1351813) (lf 3359035) (lf 828759099599880230) (lf 1351813)) (node (lf 88859811120685952419553286) (lf 1144031961552699399) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027399365) (lf 9298239979323086733370) (lf 14027399365) (lf 14027399365)) (node (lf 909387) (lf 1022438074846249028) (lf 909387) (lf 909387))) (node (node (lf 9961593105863866925062) (lf 3359083) (lf 1044953873154637912) (lf 9961593105863866925062)) (node (lf 1433647) (lf 837765193303277614) (lf 1433647) (lf 1433647)) (node (lf 1080978823360086160) (lf 9298185951520720978006) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 141303419363537) (lf 1153029266142167052) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10256777044238822162438) (lf 1035923580733145134) (lf 140752388292696) (lf 10256777044238822162438)) (node (lf 99517816152213) (lf 1026919677798481972) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798001593970114710) (lf 1022405085873045518) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783975) (lf 7674692292762348781588) (lf 17114783975) (lf 17114783975))) (node (node (lf 990895282450497676) (lf 1035930175722176517) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 17114325179) (lf 1080981565829988406) (lf 17114325179) (lf 17114325179)) (node (lf 1859779) (lf 1022424878559035428) (lf 1859779) (lf 1859779)) (node (lf 3482023) (lf 1153040262198132762) (lf 3482023) (lf 3482023)))) (node (node (node (lf 204817) (lf 3342661) (lf 1153035864956862502) (lf 204817)) (node (lf 11342766245) (lf 1080989263955099748) (lf 11342766245) (lf 11342766245)) (node (lf 42336231399437) (lf 117655797940300) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859755) (lf 140751447810128) (lf 1859755) (lf 1859755))) (node (node (lf 5436088337) (lf 3506547) (lf 1153030368875036732) (lf 5436088337)) (node (lf 105015240155279) (lf 7896134300734210031662) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 1035947769116541018) (lf 14430134419) (lf 14430134419)) (node (lf 958563) (lf 828750301896114190) (lf 958563) (lf 958563))) (node (node (lf 12416393365) (lf 98965106819124) (lf 12416393365) (lf 12416393365)) (node (lf 101716906541208) (lf 9298122882434240004148) (lf 101716906541208) (lf 101716906541208)) (node (lf 12765696388745191309338) (lf 972858890016981012) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2056379) (lf 1153006177068728342) (lf 2056379) (lf 2056379))) (node (node (lf 14966546575) (lf 1144016568860000314) (lf 14966546575) (lf 14966546575)) (node (lf 14161584323) (lf 126451891093558) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 1044959919260631078) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162383) (lf 936849888300892192) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286731) (lf 3277083) (lf 999907979665391648) (lf 286731)) (node (lf 11208532131) (lf 981897977390645326) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 8486430117691059191866) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500754985) (lf 14899675235) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7379454317793767374980) (lf 3359063) (lf 1153035865627951152) (lf 7379454317793767374980)) (node (lf 1400971) (lf 138547391594616) (lf 1400971) (lf 1400971)) (node (lf 114912858267791) (lf 138546787582028) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211023) (lf 1152999579327774732) (lf 7584211023) (lf 7584211023))) (node (node (lf 5570256915) (lf 3383707) (lf 140752388079678) (lf 5570256915)) (node (lf 16174686383) (lf 1080959576134516782) (lf 16174686383) (lf 16174686383)) (node (lf 1098999269451923604) (lf 9372026979807314968678) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1859795) (lf 1153030365788028942) (lf 1859795) (lf 1859795))) (node (node (lf 12550627475) (lf 8926101558) (lf 12550627475) (lf 12550627475)) (node (lf 9224218816401005428890) (lf 927843783054671926) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810651) (lf 124806919045146) (lf 1810651) (lf 1810651)) (node (lf 14093884496544902529086) (lf 999902481436082198) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1597579) (lf 3260721) (lf 1153018272636338212) (lf 1597579)) (node (lf 12148088997) (lf 1080981567239487574) (lf 12148088997) (lf 12148088997)) (node (lf 5973286983) (lf 9298140900131284402234) (lf 5973286983) (lf 5973286983)) (node (lf 1080992019110461608) (lf 1022425979815510078) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7453250302387237781643) (lf 3408225) (lf 1044939579503476798) (lf 7453250302387237781643)) (node (lf 15906349233) (lf 9371756733043346669614) (lf 15906349233) (lf 15906349233)) (node (lf 5436465169) (lf 1080977168320561230) (lf 5436465169) (lf 5436465169)) (node (lf 17114718383) (lf 1153011673955860492) (lf 17114718383) (lf 17114718383))) (node (node (lf 1243022086067363844) (lf 837765197262700590) (lf 1153049061244076102) (lf 1243022086067363844)) (node (lf 837768498751226002) (lf 7600896326860307644468) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311441649815) (lf 124806918930444) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007221) (lf 1153009475469443092) (lf 2007221) (lf 2007221))) (node (node (lf 14832378005) (lf 139646903238710) (lf 14832378005) (lf 14832378005)) (node (lf 4228341815) (lf 139646433067062) (lf 4228341815) (lf 4228341815)) (node (lf 6241787937) (lf 1022425977802244128) (lf 6241787937) (lf 6241787937)) (node (lf 17249059068) (lf 1153009475872096282) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 188423) (lf 3506491) (lf 972878685722574886) (lf 188423)) (node (lf 783718705347707014) (lf 1035947770123173978) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638077641) (lf 9372080998813587701818) (lf 15638077641) (lf 15638077641)) (node (lf 614443) (lf 1022431477910601798) (lf 614443) (lf 614443))) (node (node (lf 13892706443) (lf 3506539) (lf 140752253812828) (lf 13892706443)) (node (lf 26941189316623) (lf 8412553062806469427246) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728595) (lf 1080981566367072342) (lf 1728595) (lf 1728595)) (node (lf 132507057660081) (lf 1153042460281896972) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1253401) (lf 95666438078510) (lf 140753059430504) (lf 1253401)) (node (lf 134702591025317) (lf 1135006070465986612) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526426882121) (lf 1022425976594284558) (lf 66526426882121) (lf 66526426882121)) (node (lf 13872496543863466164312) (lf 7674701299961603538964) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12819112091) (lf 1080966172666970117) (lf 12819112091) (lf 12819112091)) (node (lf 4228358177) (lf 1026940568519524406) (lf 4228358177) (lf 4228358177)) (node (lf 57731139018789) (lf 1044959919126413348) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178761) (lf 7010501426313609642016) (lf 3178761) (lf 3178761)))) (node (node (node (lf 598057) (lf 3293511) (lf 1153049059096592422) (lf 598057)) (node (lf 11879653541) (lf 1144039658604183652) (lf 11879653541) (lf 11879653541)) (node (lf 51132458639373) (lf 1035947767908483148) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941613) (lf 1022438076188426328) (lf 1941613) (lf 1941613))) (node (node (lf 11879456911) (lf 3408249) (lf 1153035866433257532) (lf 11879456911)) (node (lf 131403384938639) (lf 927837188803641390) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564352197) (lf 9372026973210245202010) (lf 14564352197) (lf 14564352197)) (node (lf 974931) (lf 999887087736193038) (lf 974931) (lf 974931))) (node (node (lf 14564139161) (lf 1035926879268028468) (lf 14564139161) (lf 14564139161)) (node (lf 12416516248) (lf 9298140896832749518900) (lf 12416516248) (lf 12416516248)) (node (lf 122610379350219) (lf 140752723279892) (lf 122610379350219) (lf 122610379350219)) (node (lf 14020088513050675347516) (lf 7969714098252183502870) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14966841495) (lf 119855693643852) (lf 14966841495) (lf 14966841495)) (node (lf 8338874188302428700867) (lf 1135039055815114806) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288167) (lf 1022421580829409328) (lf 135805324288167) (lf 135805324288167)) (node (lf 3326223) (lf 7674692299359418548256) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548899) (lf 3260709) (lf 999913477223612448) (lf 548899)) (node (lf 12013854883) (lf 1080977169192976462) (lf 12013854883) (lf 12013854883)) (node (lf 118211393151171) (lf 9371873833230728282170) (lf 118211393151171) (lf 118211393151171)) (node (lf 66527500738633) (lf 17181728952) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1812062219) (lf 3490135) (lf 140752387964976) (lf 1812062219)) (node (lf 12550758563) (lf 1144052852273938437) (lf 12550758563) (lf 12550758563)) (node (lf 122609439662223) (lf 8486466157483194499150) (lf 122609439662223) (lf 122609439662223)) (node (lf 7449927727) (lf 7674512144379207122956) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161191059) (lf 3506559) (lf 1153040265016705092) (lf 14161191059)) (node (lf 16174686353) (lf 9372080992216517935150) (lf 16174686353) (lf 16174686353)) (node (lf 48934106488855) (lf 1144046255204139120) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 999920073085517838) (lf 2007157) (lf 2007157))) (node (node (lf 10805797013) (lf 117656804573238) (lf 10805797013) (lf 10805797013)) (node (lf 8389107771) (lf 1035930175722176566) (lf 8389107771) (lf 8389107771)) (node (lf 140202699612375) (lf 1022435873004388378) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304358756543) (lf 1153025968278323222) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 7158066364012550996100) (lf 3424565) (lf 8117414159328276348964) (lf 7158066364012550996100)) (node (lf 1368103) (lf 117655797940231) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 1026922977675739194) (lf 7047028805) (lf 7047028805)) (node (lf 1080992018976014504) (lf 124809469476926) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1207006482650996740) (lf 3391845) (lf 140750643200068) (lf 1207006482650996740)) (node (lf 15906152589) (lf 963865983540707374) (lf 15906152589) (lf 15906152589)) (node (lf 5436448785) (lf 9372081009808703979598) (lf 5436448785) (lf 5436448785)) (node (lf 62129454063665) (lf 1153018271025725452) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1253525) (lf 927837185984806919) (lf 999920077514702928) (lf 1253525)) (node (lf 11363716799950764785684) (lf 8486340042399976734772) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 122609976533143) (lf 1022431474018287628) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147479) (lf 1153018271562596372) (lf 8121147479) (lf 8121147479))) (node (node (lf 12684796045) (lf 102263641702458) (lf 12684796045) (lf 12684796045)) (node (lf 8523341879) (lf 1035941170838618166) (lf 8523341879) (lf 8523341879)) (node (lf 193520221159456) (lf 124809469231136) (lf 193520221159456) (lf 193520221159456)) (node (lf 3162371) (lf 122058139975706) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1237127) (lf 3408193) (lf 7010609516003201613862) (lf 1237127)) (node (lf 1035923583015338118) (lf 119855828107354) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107537483) (lf 1080977167783411788) (lf 6107537483) (lf 6107537483)) (node (lf 2056429) (lf 1044959921408114758) (lf 2056429) (lf 2056429))) (node (node (lf 1140973581) (lf 3441009) (lf 7305766440476973973564) (lf 1140973581)) (node (lf 34637770743823) (lf 9297996778346138517550) (lf 34637770743823) (lf 34637770743823)) (node (lf 6107586627) (lf 1144031961552978006) (lf 6107586627) (lf 6107586627)) (node (lf 141303419117745) (lf 1153002877996924942) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 2214797333) (lf 1135002772669693998) (lf 2214797333) (lf 2214797333)) (node (lf 9002839869819446395028) (lf 8486430114392524308532) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691900403601495359512) (lf 140754333843470) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1693419988130267224) (lf 999907978860085268) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14966595735) (lf 102262634921989) (lf 14966595735) (lf 14966595735)) (node (lf 175926021685280) (lf 1135026961187029046) (lf 175926021685280) (lf 175926021685280)) (node (lf 130307766132901) (lf 1022420480646676518) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293449) (lf 8560036935707285307424) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1384583) (lf 3440973) (lf 122058140155952) (lf 1384583)) (node (lf 15637815465) (lf 126452897874022) (lf 15637815465) (lf 15637815465)) (node (lf 1695823) (lf 1144034160575987788) (lf 1695823) (lf 1695823)) (node (lf 8389501029) (lf 140754334449752) (lf 8389501029) (lf 8389501029))) (node (node (lf 14026940557) (lf 3506553) (lf 999920076172525628) (lf 14026940557)) (node (lf 8781505959783715651726) (lf 8486466139891008454702) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14832836805) (lf 8855473108646722584676) (lf 14832836805) (lf 14832836805)) (node (lf 679987) (lf 6936768483318561112078) (lf 679987) (lf 679987))) (node (node (lf 50031738707979) (lf 98964972961844) (lf 50031738707979) (lf 50031738707979)) (node (lf 34638710399003) (lf 9298185932829023305780) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610245001371) (lf 1022407285433204758) (lf 122610245001371) (lf 122610245001371)) (node (lf 141304224653501) (lf 1153011674626949142) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 999903581619568790) (lf 126452897726540) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 55530505183301) (lf 1144052852273938486) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870068535266394310) (lf 1022438073504071728) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277077) (lf 7231979448788838760480) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 1153040262600785952) (lf 1335429)) (node (lf 55528894308389) (lf 1135020364721520718) (lf 55528894308389) (lf 55528894308389)) (node (lf 7896134315035445444742) (lf 8855401027962940342330) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108807751488355205353373736) (lf 1022424880169648188) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10403029131) (lf 3359067) (lf 122058408656956) (lf 10403029131)) (node (lf 11879669901) (lf 810743594062610478) (lf 11879669901) (lf 11879669901)) (node (lf 8781650092566125297806) (lf 8855419053356566134862) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194343) (lf 6493974566855176880140) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013756563) (lf 9060679685) (lf 7969930297422576746566) (lf 12013756563)) (node (lf 3959857203) (lf 963869282075590708) (lf 3959857203) (lf 3959857203)) (node (lf 12618104419007622332438) (lf 1022395190134030348) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566565) (lf 828744804740546580) (lf 8389566565) (lf 8389566565))) (node (node (lf 10403094669) (lf 131950321729590) (lf 10403094669) (lf 10403094669)) (node (lf 12685107381) (lf 1144016568389681206) (lf 12685107381) (lf 12685107381)) (node (lf 17114587355) (lf 1022407286104293408) (lf 17114587355) (lf 17114587355)) (node (lf 9445881521099734106334) (lf 999913476552523798) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 303109) (lf 3408183) (lf 1153040262869221412) (lf 303109)) (node (lf 56628540203047) (lf 1135024762163740679) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512069) (lf 1035930176930496570) (lf 13490512069) (lf 13490512069)) (node (lf 893003) (lf 140754334236734) (lf 893003) (lf 893003))) (node (node (lf 43433863536651) (lf 3408231) (lf 122059750834256) (lf 43433863536651)) (node (lf 1062946280492531852) (lf 1080959575597170734) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 132505178595529) (lf 9298140915524447191126) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488242360368) (lf 140749837533196) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10256632912558071889926) (lf 963865986829303854) (lf 1153049061915164752) (lf 10256632912558071889926)) (node (lf 101716973740197) (lf 9371783757939645825076) (lf 101716973740197) (lf 101716973740197)) (node (lf 8191327264458147414166) (lf 1044959917515800588) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800631) (lf 1044936278552674324) (lf 8523800631) (lf 8523800631))) (node (node (lf 846764701211852940) (lf 963872583899070522) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 69823216705583) (lf 1144027563506122806) (lf 69823216705583) (lf 69823216705583)) (node (lf 811075) (lf 1022408385884373028) (lf 811075) (lf 811075)) (node (lf 3293443) (lf 1153024869035114522) (lf 3293443) (lf 3293443)))) (node (node (node (lf 204807) (lf 3547567) (lf 999903582021468198) (lf 204807)) (node (lf 7046766631) (lf 1144034161180262490) (lf 7046766631) (lf 7046766631)) (node (lf 13893197963) (lf 981902372551442508) (lf 13893197963) (lf 13893197963)) (node (lf 2056431) (lf 1022438075651555408) (lf 2056431) (lf 2056431))) (node (node (lf 2214731789) (lf 3359091) (lf 1153025970828460092) (lf 2214731789)) (node (lf 91277957943849737030778894) (lf 981880382318805038) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1728707) (lf 1026940569861783642) (lf 1728707) (lf 1728707)) (node (lf 9445818464107209818288) (lf 999881590177972238) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10805780631) (lf 98965106638900) (lf 10805780631) (lf 10805780631)) (node (lf 11437512784544503578662) (lf 9371873829932193398836) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 882786897469407252) (lf 1794139) (lf 1794139)) (node (lf 1007675) (lf 1153040261795479572) (lf 1007675) (lf 1007675))) (node (node (lf 10403111055) (lf 1135009369000722437) (lf 10403111055) (lf 10403111055)) (node (lf 4765294659) (lf 125352379449398) (lf 4765294659) (lf 4765294659)) (node (lf 8707908163813707907236) (lf 1022431475763118118) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244301) (lf 7674638256163890004000) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1384581) (lf 3408207) (lf 999902483180912688) (lf 1384581)) (node (lf 3959808043) (lf 131950321795184) (lf 3959808043) (lf 3959808043)) (node (lf 12322785372643846045710) (lf 1135032458745249868) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 16980517101) (lf 140754334482524) (lf 16980517101) (lf 16980517101))) (node (node (lf 1204243) (lf 3375485) (lf 1153029269497610302) (lf 1204243)) (node (lf 3288719401) (lf 9371909855430677545006) (lf 3288719401) (lf 3288719401)) (node (lf 14564237461) (lf 1080989262948466788) (lf 14564237461) (lf 14564237461)) (node (lf 2007251) (lf 936849887092932622) (lf 2007251) (lf 2007251))) (node (node (lf 1270064576834265098) (lf 1144013269854748677) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 94905178124558541550665754) (lf 9298194940028278063156) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224362949183415074970) (lf 1022425977131155478) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445872513900345000124) (lf 7969786155846221561878) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1318945) (lf 9060679756) (lf 1318945) (lf 1318945)) (node (lf 11953940561512800755716) (lf 1026922976333365306) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9076870067985174806694) (lf 140754334122032) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211543) (lf 8117423164328507850784) (lf 3211543) (lf 3211543)))))))
set_option maxRecDepth 524288 in
private def p38857 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e045558b7d0ce62c9c1da87c716760f1c3508b810d5e2aac18190890f2a421a3e3c7430eb209fc19087c706fa209e1c982bc8f8f16f4424884d0f861f1c41388bf119a0b7c2f6847b0ca147ce329866310520eac8dd51e98d622d6a8f3c3b7164d1f163ad878f12261f14420832106bd478e47988c0905308dc8f3820f10522aac12686a50d5e2e245c08b7d0e7616f4344878712261f1446085eb0c062dd439591e886d70dac32851dd881617b2414c2c710522e244bc86a704a9232646188db112920a68f391ed23c62db43ae820f0d1208dc4148b5b0d462e048f988c90c9e0ee48ee51f3858e198c32982bd058647c607a8318a3db1cfc59348c98726478c5b6875d0d120e8459d827f077e1e3c48887c3109223241be86f50ca20eac5c391db8cf62d32414c2c712f220a45c0869f04a920a68f18b6d0eba1a2411b8b2707821cfc3c7890d122a1f343e388d31052220c8ed91ed09522d328f6c68923d5478e8f38217046e478c5be86ab0d3e1aa43538aab17022e2459391ed0d122d6c5c4873f0eb61e3c48a87c71052220c48687cd11a612b48f591daa3df0c841be51eb8c82193c35e82cb0901478e8f18743164d47a632e865323d1478e2f291e7041e197432991ef23c62dd48f5863508961cac2f151e3a3c62e1c8f78b810b7a479c1078689046e180c38f85eb117a1f3446988ff0ce61d6434486630ca61dbc35d839305fa0af28f5d1e7041e1974329872b0bb9478e2de91e7042e083c344823723d617ac30091e316ea180c8f78b80a3c7197432991e2a3df17944bc86a504a947b6331865f23d947ae46087c5122647aa8f6c3ad077e2cec0ca8390a3d71a24330865f0cba194c26e87270b1a1c548a8877b0f222e243c3c75b0f0d47a62ee916f0bc5479e4bc91d0a3cb1c9c3bd51e38e4a17728f0c56308e6227c4878872a3bf05bc1b851dd8f1e24543e3882923b70c0c16e51d9830a0e428ebc89f23ab243c47f51d391b620a28e8c24f0d56094a8e7c059049e1aac8d251cd91a21f528e5c3e308410d6e0238267041e08d21a8c3510e020d6a0bfc05904d20b8c127417d89c615ea08bc17f001a05f208ac117022a1c52031c06900c6025405951c9864a0e2280ad1c9201610b480a51c9885e10e480451c7808a059c04751c58be211148da45f38b8a17cc33651c38e5e0d528e0c487098946fe02c8289051609428decff90862400a8ddc26904ce0af28dcc767051a19b28d9c28923650006008800107f13f5e12e82651fad46d602c91b4a36f0164135808ea36b094c01a8422a3671aac17a51b180b6111404751afa0521adc80d51ad8b8a1d8c3a38714a3571b4c8d4c36f011618d28d3c44f0da218d2415c82b102723f440951a584ce01641078252a34701641348254a3430044002800100e210343e7886991f621a28cfc759108e213c3e687c911fe229c2b285670dd218fc3ba519d889e023a8cdc63b0eea465647f87cd108e237c1be864d0df118ee31d86410df20df447188f31095463643d86510f92233a8c4c6b10945064e0c88193006d45ce4878846a2b71d6c190873f070a46143c44cf7a32216ca672c90f115913263e189108987130c04384c89953129c22a847289d713ac2c04be5882e00da5bdd0d51d8211ac86c4645894e16da274cd0f0eb645a46868b7b11fe1f34423889f121a2f946728587232e191465486ef22b613a25f2c7650b1e2f925bdd1691a1a343c3ad918916f646548cd83a50276463467b867722e61db28c6c72f04660d64192918ca3370e9438b871f19ee0e5c119813b187a46661928358a32b320c33d858b0ee54626390839b231146368c68c3ca2d31c9c8b451938ec245ea8b4c68719971d841d5917a97cb061c3ad91950afa15ec22e84e32325176e2e185da9617200447587ea90bb04ec0e144e990ba1d6c5398be519961cf43c386450d121a6c6728b0b0eca11740688581093e128c274844108452f9642e8be522d233925f2cbe50c89456e0b9818719ca161c2b246458eb61e1c323878b075a161c2b1915b0c8a30f242ec75b232a33942c391971952168c665873d09a221728cbc75b0d3211643c386ef0ac546563ad85990b3a464e6658ca90e7a464a8b4c76522d1464e34c878690bb1e1c32385628f971f2c42e5191a2be22b28c7c7730c820df28c6c397231116563b284e30b2a11742bc518b8eca138c2ca845d0b012f9639f8be4a31345cc3b851878eb6461a8c0c75b23021f3447f917110921f0c48891878f161e3437286390edd45c61bf86eb22e146164889183920621228c0c75b108e24341bf86f10f1545fe18f837ca2fb164c3bd517b8b261e0a8bcc7610f6645de34387270ef945d625385b2a2e7162c6415171870219043b7516f889618d28b6c75b113e22843e687c311fe24443b686390f0d45ae146838ca2b71d9c3ad878722b6191c34d8567161605cc1498390a2d31174271858086d7240c464436986d602241b451678e3219ec3b746458dee19243229167072e0df28b3c3bd17c945962a5873722c71c743a9516190aa457e487890ca2bb1c9c3c1515b97ca1cfc1958a730f161e1c1d683c10d121a645858ca90526034417d82f704d2094a8acc57f0e260e3a8abc4dd0afd45562bf84eb89d213ac01b515387d2109a8a8c58d0af118be22a840b08f918b6316808d0c5d) (ReplayFast.packedGroup 6 0x2e24450865b0cae194c1e3922fa4ca1e82449c8f311251e363c6922ea2a313748a851dda22a173c81e4885916a2212486c0fd011d211e42f88508f1b211c5a6875f0f1a2e242c591dd11fe243c44f859f24862db23c6c68117021a345a6875f07661e34486890f11fe162c8ee4847969a1d7c4238b8924e6477447f890f121a1a045c0868d248d49ce2c4927309ba2db293ac44d0a7d211e1cb8846a45b210c461c8db1185211e5a688a10cae194c3cf870524e62c9c190925b16ca1cc43d283ad0d0a2dd438f875f0cde19643ba919b11fe13444878b6d108e48b42c052738cb2195c2c185890af22db28f7c75f077a47ba921c5a50b4e2d945ad858708b2455a3c4c90d108e1d6c3c486f106f948be3438b86a45b05cc1bf5209a2e623fa8f4c2fd05e5479e3af83af23dd47763af866f0eda1c7c3428b74a2af13442b148a18d0e1a043da487d920622ba2bbc767078a1abc336857708c6118490483908f9b23fc3e1c90f10f91e3e2de91dc8ae715cc45087c312221d6c8f392428ae749cc5c3875b0ae62d343c7926d0c8e1a645ad858b0f9a2db42b184d10b462d923e6c78f24da1a645ad859d0ae51e3e5a6922d0f1e19bc32c865324e62e1c3ad8767121a47cc3e68b6d11fe48bc2c19156a3b71cec34987868f1f49cc5c3878f15560a4c3b3922d24ee476c2e185c50e222dd45be83910e3e19dc1d69224a3b71d6c93a8393245a49dc8ed8b6d0ece1e3c555829323d2158c37786e924e62e1c4bc89770ee223fc3e6890d232e49b43c58b5b0d120eb4336839108b6117c904c32b2411476e9398b870f1e2aac149875b0ece49f4936890d0f9a23fc8ed527f8cca1c3c2bf527d8d121a64336845d16b549de9398777170d48d620585e8a45b05cc9398b87246a48b4902c8b3240949d693a817324e62e1c3c78aab05261d6c3b3897912ee06240c6818b16da480c8f485870acd49d69398b870f1e2aac149875b0ece25e44bb838d075a2c9c8bd927724f649d45b652778eb61e3c55582930ece0e3459383ad22f649dc2c78b6ca3d3114c22c91e90cd949e613a8370a493112c047478f87721a6c3ad897912ee2c9c39f878f121a1f3447f924924f22db40ca927d170e0e8c2c6927aa4fb1d6c93e839323b7476c3b9527d832a25e44bb858f24f71d9c8aa838f22b20cac196920ca4f30ee434d875b164e1cfc3c79277a4e62e1c93ad1f3169949ce3c2927187461d9c2c9872722ba1dfc937c67f0f65202647d8808a39b473403852498b061d9c9378b6d032a455c2c187670cb21ddc9248b86a2ab1d9c335829705324552937c585169949b63ad9246a4d709cc31a526989a21472933c767078a1e92932c7070711498e3468786919b233432852618d421e7a92fc68108ba48a292ec6a505e5496e3a4879ea4171d9c389832b065a482c2c052598ece15ec3898390a4af1f0c480525589521af28f9c75d08ae19ec8f95253852619b2928c0d1093d493e38087130a1549362a4850aa497243c44f52058eba159c2b28647240949261d1915ca48f479c3c652458eb61e32921d17b164d490634c878ca47f1a843d2523d9202240c42b523b8d4646e28bdc73f0f1522ce3ac890d12221f343e188ff114245ea3e4c7c9116548d62c3922ca2f7159c2b2863f0dd21db23cac4db0a811dde2c58b4c8ae71ddc335879522f615cc3d78185246915ce1d1866b0cc219643b3897912ee0e341c4818f164e1c04383832b0f0648c49138b8916b61cfc34c8572a4731a3491bc73f0f0d45ee3ca87770cc21d9c3d292368f2b1ddc1e383690f2a1ebc86847958cd61d9c1d18795030a0e3a3cac6590ece1c048bd47778ece0a340c292350f2a417c91c8391071a1c4433687770f5d48e614681850f2a417c91a876712f20f0c59387af0f662aac33f866d0b8a17245be8257047e379291bd23717111e563ca905ea46f2c9c1db910ea0bf0da486847958f2a48d482f83c3164e1ecc1b48aab0d3e2df411f9050a0bf1e545c48b270f661a9434f8aab16fa0f0411f905ea46b1d9c1e383910e0e48c459387950d5e1a9c5558b7d047e0ed482f523389be138401b52318ece0f1c3d3522f8eda1c7c3e38b74a45b06345b64545913e1f3446986bc8a7f1514382853ea4571a6c3ad873f07821e22914c6a30cd9489e22f845b006d48963ad876d2447209c910c75b0e761a4c3c445ed8b7a17b290fc5c50d5210743a585fea43b0f143d0521b84da099c2ee52198b8a172412848c78f9a231c32848a78f92229a90bc67b0b1248563ad92110eda484e47f87cd113e24348cb521188b21a643ad86e50dd21e1c2648562a41f240c450520d88c6482e23080368ae7160c229875b02e615cc5b685670f0e132626488a0a4130cb401b52078c0617aa902c6ef0f0d480e2e385c9006d480627185990b0147fe39e8786a3fb241c43cc8db10f147ee480890311a947e68af88d2a3ef136c2a151f588ae1d6c8f9c9110f86228448687cd11fe16243b686e90ac547b634691d98eb61e22424c76723b120a610b82568f8f170c34291b88f2b1e545c491e723e62e1c8ed87c6904f475448647c78ca61974414826d04ce47cc5c387c70f2a2e248f6875904d21a243318789121a1f3447f88270edd1f1e38b871f0bba2dd23cad1f3170e20a413382690d12198c32982370d5a1a8435786a716b6)) (q (ReplayFast.packedGroup 6 0x88e01f8222844b00fc1124221807e08821fdc04107f50fe602083f887fb01041fe40b3807602ca05ac03b016902de01d80b68287013c0a14141809e05020a3c04f028d05160278144827f013c09f412b807a04aa060c04d0181031602680c48187013406140c7809a031a121c05104850916028824484830144120424980a20922097c03d025d0ffe02083fe844f00fc113424780a2091a096c03d025904a601e8128881f014c207441180a61042206c05308191e2e3ad878a8bd716f42f54875920621d245ac903116d1f6648787d8911f243c45e488d921e223a41ec90f10791ef646887bc90cb2344432482191a2208240bc8d1102d1f8646887e0905f234441747ed91a21fb2436c8d11119218e468886c8f7723ac3dd485f91d6218a40fc8eb103d200647588008feb23ac3fa484590be211241dc85f1075225e45a889690f722d443d48cd91b62332462c8db11b1219e47988f0906f23cc41b485390a6219a44ec853113921c64298870915722ac4624831915620c2411c8ab1045206645588188f7323f43dc486191fa2182405c8fd10151ede47d87b6903723ec40d46f991d21be2465c8e70df1209647286f88fb3237c37c4651919e19423ebc8cb0ca10a1e412828680e31f6403847d18fae01c23e7c7d100e11f063e7807080331f0400c47bd8f7a00623dfc7bf00311eee3dd80188f731ee400c485190a2217c48c91d8a40f1a2c2de9206a4831d6c920437d8ebe0df21c2c75f07090dfe3af837e87071d7c1c1476d8eb21db23bac7590ee91dce3ac8772a2cf1d648b345678eba159a2b5c75d0ad5158e3ae85628acb1d742b245698eba15a22e9c5bb0ba517562dd85d4a5831d8c961527d8b8a4b028b5c76722d5491e3b39246a4cf0a2493e523f8ec648fa930c76324c1496e3579266a3a31d8c92d482980b220a28e7c267239d457602c91d08ec31d848ae51778ec245da90dc5c32435472e02d91caa6231a648ff52018eca48020bec76502f947263b391c8a38b09b48e251a784f2469a127c059049d094602c825084a70164129425780b2095a211c05b0845109e02d84268843016c210441f80b6107a212c05b0849454e02d91528f471d8c3d147a18ec61e823d2c7630f491e7e3b1879e8f4f1d8c3d3425580b209522bec7650af915ee3b2857a87231d9c1c845818eca16022bcc7650af115fe3b2857ea2a31d948a8477f8ec21dfa10cc5c904310fbe2e383ee81a7015406945ff8b8a17fa0a6c057029917762e185dc8bc3170c2f045fd8b8a17f22fdc5c50bf517e62e285f88bef17142fb4235808e08d2202c04908090e263b3838887171d9c1c5438d8ece0e321c7c767071d177e2e185de8bc7170c2f147838ec21e0a3c0c7610f011df63b0877c8ef71d843bd52f78eb24bda97ac75925e93d5e0238f56a5a71a04969527f8eca49fa90cc05924314c3e2a5874e8f6f1edc00c530d815219b2093c071024e1fcc3e8530ba0de1adc83353098c0e434a983cb13060634521f5c4230b8e0fac38a53058e2a048c97f53038cce0a6414b871509cf13942738036a6033fd487785b121e94bfe3338665015e480a97ec0330056119297dc28901e203dc17a91a5057d4be602a805905e94bde3ae875f185d4bd63ae875b19e94bce02d853ea5e317243338235057d4bbe2dd85bd19f54bb622a84a709014bae78582cf20c14ba634d869316194b9e26d850c9eb7117c06780ae9eaf01dc01382349dab3d6c76a84791ead4b962de86970e864b92480c5b910fb21f448052e5847e17aa3c4c7590f114b8e38f86770edf1d643b7484191e621041b052e18d461b6a8b0d16107ad4b7e4048178a3ab09fc8f347718eb21dc28bfc27f22fd1e263b791d50f11220e46d8882a5bb0ee41d9892aa5b7242c3e583d4a4471d64911876ea5b3148c38a52d7863e0cd295cc043008e4ae296ac325073e0d62969c043008e0c3c14482bea5a30c741af52cf8cc61b7a966d1d310994b2e12d8de6a5534aa403852c985c20b9c1c852c780e24aa405b52c58742278295cc28d25714b0e35087a0a5831a7c2fc52bf8b4a498295ed17310a94aee26e858f0a1d227e44f890f115a16ca460c8c111e6220295cc3a1058522ee46d88ba8fa723ac3e98070a5174a2c03848b9917223cc48252b782c2023a95ac2e304a11ff647d87fca567230c452529782d64a5a470c90311c21be2958c58724294abe28b8a0c8fab1f5403852ad859e145c49f47f391fa1fca955c07101664aa63ee87d0a54f04040a0529ba536313c1dc8ad6a5370ecc94d52a5863e0c8459452a386c2244c950c8f310814a7e39188e391e6238c37c4835920620d23f3c8fb0fcd4a761d983b7173923263a0851b119217a294dc3b1162d1f7647e87dca53305b494bc0f9011d4a5607d808ea52702ec1604b3587360e5c59a52918fba23f43ff528f80e2088c40987d0a51b460c41f47d58faa04a446887f6a5171f4c475888aa5131fac40ac8eb10294a1e5378a71011d4a16078808ea50745841ea528182de023a93ec30f24ef1a9417b52738ec2164c8ae451184c20882284c5090dfe1442932c3eb07c6141a923c18522d70e848b5521d8ec61abc90e52438ec61d1c35387a0a3cb1d7c1de917a99cb16dc672889ea2fb1d942c691e491431d84393917c8f1b22843c683a1167522863c68b3b0ae6) (q (ReplayFast.packedGroup 6 0x10a420285d91f9e172c21c8ffb00de1084a4985e50be203f47ea8fdd04160b3ca4f54a38416088aa50c1030251527e121949104455276035806f059e024c12180b529371f7440e548f891614dc20f547f8852523c7fe842f1ff210e47fd8083087a400c800947ea933237ca4bc7ff292b1fcc094549388421884263549190362042a47c16f1fc9523640c87f8a917024ca3b54898fba1fa2a43c6850cda0a8c2ee548188525202800c48b200150ce09594330281521604184c4a9070ca401b547fa8fe132aa40c4cd28ff1b4480240c581260312a3bc0c328ee1fa2a3ec10902f60504400880ca8f710a423b842d08723fe47fe83e3083e51e62939000a8ef1f7405a547590121f6aa39d1d928e346141be543f88ba16742c04be589ce50fc29e814b17c951be146933f07420c9419582c1058651b61378234a863489ca18546b863a0cd2a34c153289e04243f58801028149260249248a8cf03441e55465983a0e5c666546390ce1d42a30c7370a96146aa2fc72f24661432a2ec63923b1516e39c8737179551663ec88eca2b30c848ac545791721742a2ac6f106f9514e084813ea8a3059c1a58370a89f025c061544d8d3609fc3c4544b88723992a24c16706b1511e40c87d0a88b02140418370a88705841b75441a6921dc2a1fc4e70a8150f6045836ea33710fc8cd543b90ce244aa1cc20b0441464692291910b6d50de17e82f4a86b04aca19c7f30ffd50c6354866ca85f1a6c8ec542d8f8621ca8e4c293239150ae13191cca8531c643b8542787160e3438386630f41509605994238fc21fdaa10c31f072a0dfaa0fc0830631226e8e6889a91f71ccc3c543c5878a23ea44dc89b0aad507633d8772a8371bbc3238562a7ef0c741b0532f85264fdc9974849851a2122a0cc917121249143c586390dca1db2a09d4131821505e1f894158a924f52a09c4a71805504639993f2a81f1cbc38a540d8d521d2c20e85f6a817114431b5409863a238aa03c677186950161cc88e4a8071ca43be53d78e6a238a1c1d3d707051dd63208774a8030a2416053ff85120bda9fec0df016d4fee1198358a3930e7c8e453db873e4f6a9fcc13b23854fde0d48390a7eb489c33653f38eda209c3c5464b8c96158a9f8c60125c94fbe11f835ea7db0e440d48388a7d7027401b53e98e861ce468553e78e7e1ce468b53dd863a1c849ee520584660d428b6d16d24094f9611985dca7c71d2c2fc53e18e864f7e11f92e5245b48b41af53dd8b7a1d0c47153db864a0e2a9ecc8b30f154f5e3278566a7ab1cbc09d850ca7a70a641c653d190ce1d4a9e7c7d911fd4f363e987eaa79708fc83053c98e324c5a9e3c66b05814f16190837e8df320ec37c53c384d6095247dc6af052623ea9e0c3a9277f1a1c3b053bd8e5e04ec28553bb887e10129dcc50b0a121cac20253b789b614f29dac4db0a154ece0b5836ea763020c26653af864a0d529d6c4a7226d4cfe1d0933e856b0ad433653ab8fe61f3a9d4c233274f1a142f153a5831a49ea9d1c68707561e0a9d0d16917dd4e7e433884aa73b143c0b684490ab94e6e43e85b4a7331da43da528ba51612f29cbc91124ae1db29cac6770e3e1db29c9c28d23914e4614b938f853248ca9c6c22905794e2e203853ca713454432c917ca70f1d1c353879ea70b45b42b1863f0c8e1db49c1c8270f0d4e062a585b4a6ff1db431c8786a6fb457c2b186470f0d4dee30084070bed4de64538564a6ef42f428b8f88a6e317dc2fe86530d56486c9b8824ea6eb209c3b753738d5617da9b8c20f0bb94dbe1f1841ea6db162c98b84a7252f4a5c484536b8b16129c2c7913aa6d31dbc9b3d20906fd4d963538747088611442fb53638d4e1d1c2ff85f726c309b431b535f89b6141a9aed01b202611e4779535b84da093a9acc16706cd4d5e9078562a6ab0fe44298070a6a71d3c44788eca6a3407c80985171ee54d3e4708910a69b0a4c17d534b914e232a9a4d25711dd4d1e0b7855ca68b09e431853438e364d063028750a67f0a341c7533d84f218d299dc59322754ce643388a2a66f0e7c1c7533585ee0be41488252a667146c44988a2a663097c3e9532f85260e22996c56723ae1dd2995c45d09ba163c2bc53298202050c993c7fd0f814c9634388a0a6471cac2ed53218d06228298fc58508ae233a98ec58b0b1e452a98dc6af23a14c662c2922ea62f162c98ac67b0ed94c4e8eb87708c5f129c31752fb8e324bc633d8589246a4b268eb876ca58f220c45252c38d5a474295fc54b228d4ad607d84cca54f149c2ae52978f9216ca91ac4d10b1248be22b8562a44b09dc31851f588b2158a8f5c67b0b1648928f0c6770ee946ae13b8634a1731ab43cf48819102224c28d449b8cc2126a827d04f0bce42e28cdc3e308450b5616a88cca31f18143a7517f80764b1a2bbc2930aed45ee34e91eaa2e31d748f047c5877e1f128adc27106d945663ac919aa2af1d648c7490f861a4bea464c5c325e118f62de88c889d71d94275463b8c7a18ea481c75922e123f63a0923491f71d8c91748f38ce647d2478c275235523ae3b3915891d30ef48ad462f8d2a18ba473c767259123963af917e91bf013c95348db8ec64afa46cc0592569234613a9296919f1d748ab4511807e144245ec75b22f522de21a800087031d7c1c045d18b7617422f4c5bd0bd1) (ReplayFast.packedGroup 6 0x457c3c354d18e420e643b751f9a3f21e1aa67c5e7229953360b98384a7cb1a149f254cba3f21ae2a64c4c3099a03c425154c785b20902a62c14d0237047408d87148fdf21c43f754c38522093435582f2a98352bc3e054bf820204aaa5ec32b052e0e3aa5dc42b07be04a43fd83f8a973179c12154b7845652d634285dca9670584135836ca95f1ff409f46cb81be00ec02781010fa91b0e36586c30cd9527631a94878cfa18caa40c72d0bc5128643888068937126c25054478d4e1e9a8dac7d1106320c41844fcf87720ec41da8b9e81eb03d4045808d06de4342296c5b1228d03d67e7902701ea14b489e85b1228e15740b790d08a5b1acc2969477212d1826028803f04161824121881b10221f0430982228a5b3f3c8138203040203d49c386b306060c1486883d3267a43ec8a7836906620d24821803f0a5a41b413591b504a644b410480530862511c288452d80a2082c28886090a5a2042a3fc3f928f7214c3f2531ba63618d2a3cc08d287951de07e84cca83f020c2ae5377811a4c6e044855ca6130224a0f51bd827e004c12051a384ea0c627fec4dd0b1e061c2bd4fcfa37a03d43598ffd22fe021c04684511f9e49d48d14ffda37a03d493a913d228e12d43598ffd212e0c0c571854b15b93ff607c8ffca51f1bec382850aa4eb1abc1e487a4a37b03d49c388dd0d5a1e941e486b3237a0c0c93a928f22fe451a947c44d228d49d607d86b3099a022c046844f08820dbc0ea937715ee4c2457d51bd81f6133404691a38632425a3fdc8530ff545fe0b6855c89730564a5040f58d664b0c3a487a3097203d407d81d50996110493a40f5a27a03d4181931b2586400e25684b515b540068b98fff90aa0f5a7e7d13d126f1adc8a74609807e1824301928e8973409c7e780f5060e0c14181931b258608041e9913d21f612b425a84b90b5e24dc8bf914b037a3b427fcc16f06dd3f3e96188dd8d66130a07ad31b25861acc07a8ff9212d03d698d87490f4603d47ff83ad23a21a247e784b50cea1af446e87cb07b53ffe256913c9f9f4b0c9c38c5526362b6c5d0823f1f9d03d684b82030d6603d47fec31904ea43427fdc4310fa503d607a80ef227a3b4478d84ad096a522a7fcc0fd09963fde04683189f9f425c8d1906c9dd319cc390839b0edd36ae394878287e709e4a05406180d640047fe80611fba0fcc07e80ef01ea3fec7748ea30866024c7fb947b09ee3ffc236947687e70fcc7fb8437200601847ee84331ff61b5421484cc87e701847ee947f00920fcc7fd842d08763fe4801827723610fce0308fdd08520fcc36a84cc87e70fcc8de448d891e034a1f9c0611fba10a4024947f00b6023c13a8fe480c30fcc7fc842d1ff6018475180f729021232296c81b048512362148da91b56400c8de843b086e3fec7fb80f707c6101439584c5091a1214a434523825213be3fa87ea823f047c38a406180c213ba27ec101025113be8de83f3a0023ff4a3f84290aba4004a3c8ffc80c301847e7804720023ff4a3f842904e60fcc39584fd09f21cbc3198ff71ffe3d5c11a835b0bca10cc237808f04123f547fd80f129390fce0308fcf04e640047fe947f085236a46d583f31ff210ac7fb84ef0bb2148c38a8213295e08d2291c6330e9615721f9d0011ffa51fc21483f30a5a15721f9d47f20023ff42148da91b560fcc29194b30e29148e291855ca96701847e794af867e3f92a56c7f510590fce0308fcf04e640047fe8da91b560fcc7fb84ef0bb21c54a55c21304690fce0308fcf04e651fc02391b107e63ca42198ffb01e23ba404990011ffa51fc036806b085202cc3ef87f5025204047b594a58a5e15723dbc5d90c6d0fce0308fcf28fe04ec8ad8fe480c30fcc03094a51e521edc02290011ffa51fc8d88ff9085613fc7fb47e380da01ac037822110321fe43f194a98256003405954a587e60184a3f87b7293e52a47fc842b1fee492402b80551ed63ba408080932949527e036806b001e004ca4f54a980c20fcca3f805b0f6e49247fb806d29521fdca56549da93a3ba2a54c06b00de1f8440b80b707ee088a3dbc2791fc917c6a46822087e740047fe806d00d601bc2149003237a10dc7fb83e309fe3ca41f987df016600340078129080a1fdc2e5881704450fce8008ffd086e3fdc27f8f2928fe01b43fa812901fe04047b580658a5e0532030c061200646f421d84371ff63fdc0788ee901260f8c21494ab0b961012030d4af1fee10cc7fd80f11dd2024c03594a9010a52bc7fb84331ff603c47748061002610ac7fc806f0852088c2e583f700ca17942f8949d1fa90196042863280c3024c2158ff900d601bc21480b30fbe1f8c3ed881510620184111820904163f542f88251058e0c24359863480c310ac7fc806b00ca018403784290b960fcc3db820904163f542f882510c620b1c3598308a95f52bc00680931dd203c47fd90011ffa01b403584ff09ee3ca47ff812908da1fdca58c7e1016d52be04290011ffa51fc036806b09fe3ca405987df0fea52b6097833106da3f92a55c06b00de5294009822329532054a53c7df016552968008ffd00da01ac27f8f29293f02cca49d4230251400621c842f1ff63fe4a4980f11dd24004a4f5493886a3fdc2178ff908723fec21e900308520f8c20290012925527e21e9003086a3fdc2178ff907c6)))) (q (q (ReplayFast.packedGroup 6 0x24cb18563381ae3acab18c0d701690a8e151866cac5f082c120562d87be10ac1fc401d804a00740b4844d011d58ae221808eac53025caef56278076039c0a9804f2c4b1f3ca45c7dd2b4551fe236948a858b11aca3f95d885770aec32d82c4a94b058ca52545f8056009400e803128bd050e0a184a10821588e585813eaba705b4ae954958aae525444c562182de57e2b0fc445084558760b7961b88a21572b0cd48f0469585e08081510a265262b0ac10102a21fd409455d981c65762b09c095016958463a485a12b99583e216840cac1b09e4047560b8b1e566e26e857ea92f0544a4b959aac1305b4afb56078126035c06156058cfa1b6ab01c7970f5d58060b1855cabff11a41fc55fd84e646c2afdc4dd0af557e613c8370abef11342ae4ffb80a63feaafac213065d0d3e1a7833f0e2952a63ee94a8abe711bc05a55f1889a57be07d84c4abdb0f9420255eb91c222fc2f655e985124c22037c06f293e088c40a88170fbe1fdc059800d0251579e13c8632abcb0f8c8cd841f0d5217e2af1c1572941028605080a30cd917662ec8404abc30b6406055df88f2030a3eac03d0fa9577601e815908721f52aedc3df0bce103aaecc46b0169575e393877eabab136c2a355d3808603cc04744958912125433655d1889a1332ae7c42b07be10341fc886110d5573635687a6ab970e541d888e4ab931c643b752c38b424b0a941c73f076e4a0c8ec42eb8b3a15e2170c2e105d619b2ae3c51702811ede22587b6848b208c12255c5807e0554027843d2855089612d820b0449570e13c82710bb9042e084810b269615a2ae0c0a705c2034a8cec0fd233956fe1728251005a034aadec09701811ca63948725046937b61e883cf1bd937ae70083d31bd556ee1e78e04ab730294901546981b251a26cbcd970b623652ad9c6672b6556de02a807305f60c626e0cdc11c020ccc6ae55b581b23542ad9c2c328da0b02665c6870dfa332aad8c46b01c602daad7c1a703663632ad6c1512b37040409f4c858c063212accd5991c9610cc73252cbab364b2c6e755ab866650e2369c6d30c5935a60ad81571ad156a633385c50b9246ec12955a78fee04a2ad2c04700860b0aad1c0df2b430254059546d8b861724a36559f81d2036c6a8559d83b60beaa24c36928920dbaacdc26304be36faaccc43b086e390aacbc4772aad50eea1d9220ab2356443e7559581be039c69b55938fa61f3c3ef94a98fe652a2ac8c7f3025d563e1a69554ab1b39942d88e72ab1702740694dd39ba637ec12e8de69ba7099412f8dd2aad3110cab455899b6e561e73185b11ce156166b485b11ac94d1636a9344ab07022c0468370ab03035c8e6557f8b86171413c863301160dc2aaac5c30b925552419d173106555f67048e0708d634baabdc5cf1b5955e60a98140aaef2194401557580a6013c6bf55738e061c3c2e285c70a8615042458420aae31144319556faade16c42d78e6eaadf397c2d68e5caadb170c2e48273046955ae2688564919301ec04280f701fa2322ab4c5c50b8e149c21155679cea39a42d88dbaaacb111c2025563880a1432ab0c31504f21b6aaa7c0452a9d557e2d385a5089a507c265555d888e556e07b84ccaab30d6c179555781ee1312aaac2710469554e72a8e710a2e361aaa8c30f0db5553e089809f240549863d49260aa9b03f4265554b8d1a1ccc8ec53e58e5a4f9229dc04f0a763b82aa4c6530cb60bdaaa3c217065d55161ad948f8d0a176a29dc0511dea14eca598f0480cb058c032453b80a63c3c29d85371e3514eea4795450e5e014477a80531e1e355c6aa853aa91f057c0b18ef3291e3c52aa2c13b00a63c3c221843f01161cbc286954389b613840a6453b829a00cc08d85f5084514d629a853b0e2955061358252a91f014c78785b11e223c6c220848b291e14dc0199485029951862689460aa7f1c1c38085db07c64dc2a9ec5ff26b617daa9dc5e304e6176aa6dc71b29b5482e36786c90cd913ae02b805503f90a660ca84eb032a0a641c844eb8e26482a14cc66b052e0a64275553989a215aaa9bc3b7117a4f4448955358e7e4762a69d4d311d954ce3f6880ea81f136ca07553191da1d4aa97c73d09a21b8aa96d3750f0d23f6268952c8dc7161c9c246e18dc6194c37045758b7a23f22b6c7130ada15d48aa8390aa5b161ca95c76d23ae47d2a94c7370b0e152ca93c76d2a4b4d243a75523863a1d143ec55218bd21d3c20385490a7918261318608911f223c47f551f920e231435c551d8a921502905c58108c6482aa8dc41d0e9614f2a8cd2570edd545e34282c0aa2b115423e55138c221d3aa88c58d0ec1520e145828f2905543e0ca943e916b22d43a74115865204541ac550da3b219241be550b8ea2542643388d6aa0f1d2c2fb55058c421a7c36c4825919a2092a81d43b23b11be6a35831d0df1540618e87d8a9ff112c20254fd88164c4448a94fb910611f2a7cc3f108e153de2c391f529eb229c4848772a9e7102c31e54f1a57a0f52a77c68d0cea53b625a86b8a9d70ebc85854e9841e093aa73c27906dd4e3e38994bd271e0e3aa72c4610809538e119868505795386a318912a9bf18442e988b50ea1537626d855ca9b718442e848b5916a23ba479c68d11e61e1aa6cc32902620d52a6bc2c5058208a41478036a9ab13742c793bca9a7) (q (ReplayFast.packedGroup 6 0x126aba0c7490d5e5d02ba9c5a50f4d5d462d39446ae9b0c0cba6574f90ce5cfaba0c5a52e815d3634886bcae97012402385e2ae930f1c9c957478e9214f2ba2c3c7248d53e630094f8ae871abcba0c3c90f4d5cfe39c8752ae7b02ec0e4454586061a442a253d78b7a4f5ab9dc7bd0fed45661cb83af22b15ce60b09278ae6f0e5c3ac83af06421d1431d91950edd5cd68b9864c8deb1bd4906c6650e291bd6193920c8c9b193437a837cae6751ac1ea821b05fa0afab98c86111110fee2e783faa66f0c9499b438d87860e32b97c32526ad5cb610d946aae571154466482f861220bc40157298d3a2332b93c05900b617fab92c66b057d2086b3f8944848309044108802a2b31ce48ac572388ae11cab90c18d2d7d5c7e8cd8498ae3b083c1285435a86a04fab8dc10302555c6630387350ea15c5e5648acb281a2b42b80c5bd2e015c560b981ff03855c4e22e9250ae230ec413f8380ae1f1cd42f4570d875e4f12b85c8670fad5c262de869511995c1e2b4864f07015c16358845d0cd94b5e1ca92d6ae0709ac17856b7872a5adab80c74111c547a611b91e907a953c613f830329e20df23dfc8190f7d08661938218adff1a9c3a385f8adfb02e40e2421985160862b7dc6590cd60b0ab7cc04700860aeab7bc2370bf14fee33a867118fd1cb639693faa3930f0c8e454098e725022b7ac74b24f95bce0cf82c2ade30f9423256ef846e4b429c9c39d27254956347925481070214041836eaddb345468086051a195bae3088d10add30e44331866b0f4e1c142c054df8ce2537ab73d09b20e60f4c7f256e584ea0dbab71c7cb11f153e6a7c85daadc3180410d85dcadbf016c20d8036adbb19842c04cfd8c0e33f2af5c05700aa07ea92cd2590cd615f2a9dd53b0c6a176a90dd21b04a1232e0c2838c86af0dbc1ab48978e8a16f420595eb11960d7444b851eadb703440fc52518d6249429abc29307860e428ffd1ff09a24d5c48856d98e36542c9cf93c4adaf231c46956d58d021b7ab69c27f06425b4611f96cf86be0b748e98842a71b0a2c9c640cb8196126ab24c71f2c925424a8556498c225922b66c73f22be45cc8ec864923cd5b2e97188ff22e6457c38f867726d20e04378864923b15b2633b871f0ba548363898329241a1602b24c6912c915b1ea248352ad8b00dc02d969e843308a410c56c387965b060c296bf864a4cfab5ec28d05795aeea70954aad7309e431b56b7875e426ab5ac39704fe4b8c90491e6ad6708fc91696b18c0a4b92b57c3970ede23fc8b983b30e7e479c3249374a80723fc3249402ad5b0a3434091baad570a24340866cad53111420f56a78e46542e30896a4a4771a0422e923aa65b115c2c4932c8d77542c35d5375a6ea4762a02d4d124125012b52c7390ea157ae2de95ea8217136408554318b8a50c25f2c5a317c94e5e3399396ad3319ccb4c549582b25252adbc0772b6d54de3999536ab531954ad453038ece4c0a1f5c05b07d545c622b91708f8b1a6c3e248518e7e2142b4bc3952d2d59263399648a24b1ccc892547f81ba51fa365c1530d9553f634c94fca637114498d56a3888e1312b4fc6a72d3d54d63469534ad03058cb40566788a2599a94ac057252958a606e9628abbf0374aef55db886e576aaf2c43f2bc9571e0aa95c6ab57096cad555bf81de56faab0c6812ac15a860ab8128a973097ca5c549d88a252729a1c73526855a160b19684a8bf04d4a2f47b784e61eda2ecc44b0bb10bae22e82eaa873096ca1c48c98caa2322a6dc67129b556ce32a95b28aeb1a542ba55058cfa5412062c0d70189237e0a888de91b71d2446d48d984d22362a74c26729d114ee026853aab1703acac554478e8e511a9d4c72d27514dbe21f936ea39f083c8e751cb887e472a428c3bd10a247bab4fc7472a795a761ca83032d2d5a6e1cd830325b63ba29cbd3972a69598e1949662ad334dd4a9a52d78e3a4b5ab4bc3b129e2572ab4ac30f28015a4e1d58780ad23211c4858770ad1f081c102808ea80745cc1be43a7874e500ab46c56709924762b45c6390c8251cab44cbef188e0eec588528184ea4a02b43c6ab0bf55a16298814cad07238441f835ead0314940a6567f8e561782b2dc3952cb551ee220848b08490ffe1ff947b016d59f63a585fcacf700c40a65679809e05543e9567784be173ca515675811a021c35886a30631570607780d32b824c32b39c5a30a7d0bbe14a82ef261959c6358849cacdf1a0436e549f8cc619ac25147e3a93e1f8ab36c2cf2b794d8e9b1862cacd7194c33182bc80df01b4035806eacd300a420256678da218da8cec0f101a502b613b919c815702b4055866caccb1cacb1d5663864e00dab30c0fd0989597e249965d81e21312b2dc31f2b9620cc19b56598cf6115c2c48470a52b057c94a56578e924b02b2ac6af07921e82b29c39b25c64d249a15651864e0ca4913564f83160624901564d88aa11c2b25d1fb0d79592618186baac471104210541fa89e0424b1142f9810e507a178c2f90cc60bc2b23c9192489591648388bb0ba9590e33994d0a24b1c64a9648e984fe23a2789cf13226211e489256418d3e17da31ec40b0c0a18f2b1fc17b10121fc2a4bc101292d13f60a884fcac7b1f74b09563b8cfa1772b1cc6fb0a1958de40b822082431facade411f8242047ab1ac46d2c63) (ReplayFast.packedGroup 6 0x460c2bd813b0f0a1ebc1a784db0a260dcc1e582c72b8615242aa93bd0b060e140bb817502821ffc40187f30fda13f47b181dd03e23cbc76b82030181570e488920f1226219c39c973f0eaa1ba438d93192b3b18049f28c7e8af71e143d7834f0abe244c95083bd0e720c841b983692fbe0f2c163836121a2168c0f481dd1f763fb410197e0869f244c43383bd0f0a1ce41b987af0af60f2cbef834f2b8632fc2a5959cab870ef43c287af06e60f2cbef858f09ba04ec39794d50a1e11242ae816f21610d3e1de87850f5e0dcc2bd83cb2fbe0cc471f8e3d12264a8439c83212fb62c141b0835f216208e411f823d09b604ec6748f530e9613f41a787f72c6e40ea2bdc7850f5e244c43387f90e7260042bd8cbf0a965ffcacec7530eaa1c6c30093e519c115ee2bd89130e36219c1de87852fd2163c3d783692fbe061cafd81dd2e7e433ca7ec5ad1fd915ee39c84dd0b1e5e8448988672542245444183bd0642061c2be857b0afe567463f8cc7194e152c34c84a729fa11f41af875519f6101c11b86012d0d5676330866b0cb21e143d7891325421fe41de873906420d7c11b959d2b865e14261559d83ba5672ae1c1c32b86600e86790c30b5e3fb2c00c7850f5e244c43398010e365f6ca8596a519da1804aa8c6810d4a5542c00c7850f5e24643e5891310ce245446287f9077a1ce4bed8ce12ffe5e8c9f282fd061e18041ed8ced0eaa16c434686beafff0da45b7839521455ff6351849caff71134bfcc2f909895fde3799318afeb1ba498c57f3895a1af2bf8c4b50cea1af2bf7c68d0d715fb62568c8aaf43193cbd057e98e720c843af858f2fd24792a8ac4a72a295fae1f893d4afd316ec489886711c6133c9de85490ea5517647788ed24ae457ca2e4171829205c29fac6a327e95f9e2c795faafcb161c9f947bf807e1efc112436580a2013c1b2572b8cf65caaae1c72b027604dcae1836caf43114cbd057e38b46546aa7cc67508ae12d4a7c86b8ad1b1c74b5255138e36544aa4ec8672ee9314e25684b518a54f1625a8b40a3df11242874385870a1924327968ca30b09e4a4e43a78d0e0e9a3fcc3ab07261ce419094732fa61fe4be883bd2d9a21541ea82fd2eea4a841af8237278a50dc13d91e5230a47babe8c3a5155950de35897d0a78b0eac1c983bd2d9a21541eb820306421ce4bba92a106c250dc3c287af28e647944889183278a5f841d28368afc3042485890d10b5207c42898f052af22c2cade57df86d242c2a1bc7f907561e143d78393077a0c8439c977525425f4ca3983a5030e0da455696cd216213742c7828906be2154868857f046e0f540f88661286d1fe61c983bd06421ce4bba8867254220dca39871d2d4a0cdc19a836106be097cbe787f909f95f3e10597ceafbb152c2d957db8b1e05f2becc43d0fa50bce14486a5061e0bcab9dd73b09f95f5e8e5850cafab19ac17a57d38e721c64bbb57d181a20bd2417c0e5105d5f3e411881904864d0c111524d824a4932be6c41d0a8d5f2e25685b2af931a645ac57c18d365f02bbbc321077a5ddabe3c28905e95f1632c86610db55f0e3a586ab0bf10a6e14d82ab0cd95f0634c8af08bf71a7c2fd48e9a6de17ea312c6250e961a7c20a85f68fb31a6c47445c1880e11f2191c5c106461f62a8bc28d2a2d5efe0ae814c916b0fc445a57bdad164dd2a83c6ab2a0d5e7634f874b0c4217da0bfc69f2f3a18843a5817f24f95eee34086daaf731a7cbce56998d1a5a62b7bc6a70e8e5bdabdbc6730ed94f3e2dd93cf27290fbe20b83eeaf430ef4190857f02e65e843c557b584e259acab057b3847e5ec642592a106bd5ebe22a937b8d724dec23e57ad84da0bc2325c90511fe238c925864a912f1a5444b4775a306495c3ba837caf570bc41369334af5305840a6579d8cfa5e72bd3c44f09894e5e3469396adb7061cb6d57a584fe231abd1c28929c522d630888b529b5232e1d188caaf4346141c242998b3e0a62bcfc73324c50cee18f833aa8e70efc34d827f28e536ae1d48daaaf3b188436d48c78d3a1154463572988b25ca2b6dc59d2db55e6e06881faaf331a141ad57978b2a06748c557958cc60b02bc9c69b2249176e33e85daaf231a0415f545da8ba1db2bc7d15f22e65432bc6c6990f0d5e2e34082c0ad230e64b485789a7ae2412adfc2692b7d5e1e05581beacdb036cb3657858d0a0a24352830f0dbe1b6c16086292aad05f60c3817ca3030ecc8c0577f8e921c522bec45d0b3a15f20bec59902f90d0e1a187148f471e8cbbf87a6af074584910578189c6165c2c052018b32138c3b2854103c21bd4900551d86c25cfc09e951caeff1a843da577d86c204f42a0542f877250ba937c90926291dfe3bf926f0f055dee310940caef3034417845ed847e17b2bbbd68b2d5d5db63af91832ed95dd642589132a195a46b4888e4a4a71a9492956ab8d4a5aaabb9c7630d5e494a7fbc0871fed5dc62d287a2aedf06348aa56e98b3e0f1c0ca96e8aedb1934470576b8e92169491857698ee25d9e9a4973eaec70ebcbb1973eaecb07cc3cb81f4aec723e43e583d6a86b04040a89434aec34c9c0a0575f87925d762d395ccaeb75d64b8656dfadbe54f2bacd39f2e7d5406b9f88ed0e725402a2cc75f06421ce4a2c973eaeaf1a9c2fb518da31a5932800c3b1072a4004ae55755894a))) (q (ReplayFast.packedGroup 6 0x5db441f885711de0d841af83d707aa5cfc0a9825d01ca153c8da53278a965cfa713c54b2e9d20f6b9f975b11de23b48c18835107a479c19b92d106c2026c106973a8aa30ebc175834f06421ce42a8871b0df2343a2a8c551075e0bac1a783210e721be466c88b51a1f1fe468448b582761cbc1a785cb116a133c2688cf50b1e5354287844916f353940c3857e916b16ec2a594588aa30bac1a785508df30ea433f92728aa31a94144830f074a45a4bd194ec85d72de417585510ed21eb41a7839706d2385438c83210ebe1ce41d797710df219cc3b79369120a242c950886711c61f2cc0683612d4a043c1eb83d50a2a055430d861d2af20c1c52193268df30d3c2a58cd28aa30bac3b487ad16f215422b0c4d12e6d15461cb9771075e1c641a783210ebe1ce414483a51c4e15442b086730ede2414950886711c60d843a885150c024f9466445619a062a2c54694da8aa30e5cbb883af0e320d3c190875f0e724b8c48292a110ce238c1b0950b0a2a334a175c34f116a0da45bc82c71a1e45a43d68cd917162a5c54d8d191a1238542a884cf09a215841754551875e1c741ca83210ebe1ce447094590df25a0c42b88ef0a9e154412d97cf07aa0c1c3e842eb872a428c395871d1c2a0d3c8b48d190ebe537ca8084d119ea0bac65b84c3095a430aa6fd0cf0a9253f42854d0f869e22d45bc83210ebe1ce42dd871b22d233645c58a9715363464b5388ef11c2134c26a96a711da20f4477883523061ce438d94df043a0c841d783952db20df419b836101365cea45ac72f16f20d3c190875f0e720a248b48cd91a322a6454e94db1a1216ec38d950b11de238426784d10ac222d25bccb792e2a343c3b487ad06d20d3c1cb90a309b61c6419083af2ee25f6cb778583037606f40da93671e823afc7f697c3abc65ed6a1195a2addf428c86796ef29fb06b4a7e56efa19e1524285872b0b0e338a687c34f072e1c6439c92e3120a4a844338751268618043088d0f2f862e141d796eeaee31c64b9f88ef2ec7460c92b91e70c821dbab8acb7902760cc426d87690f5a1c64289834f074a5c542c1980b120a4a84433871906421ce41d783972e7e0d847a6815928655c561d28719072e04ec397850b0a925d6cb8a9762ae274d249714b79869e05c438e871b0f662de45c58d0915322a74b82c28929b52de638d871d069e0e9c9908b78ad030c54bda52538ece494a14cc3c7053157d63b29704aa131d24bb853fb8ce64feaa1bc59d2e25047608e96809c33114499e48eb8b220e8c0c6838f0e025424475490fa362023c02a849a8ba70144a6045618b1e33d20b8c34f305645a454e8a990e720c841d794370d4a1584684867d0f5e5f6c67a8585061e1fe4bdc86db0dbe2e2c1b4890f0c5218ac1ca90cf2146023c0dd81b50ab605c22b0d4370d4a0d3cc159169075e1ce419085bb0b9619e43408289061e53b45c58369072a53e436d86df1c2e386430084a5089e19b43a897db08a657b447a88ef11da23e467a90b7117621e441a883d0f9615841fb85d308e60cdc1b083d7043e1b2aa7cd1690f5d53b634084db153a2a641d287af05820af436d86df017608bc227808f0c66555c2ad97e2a86f0d3cc159169075e136c54e8a990e720c841b987ad1a320a24a1b8d090e561a14a6d8b8b06d20e5470c8e152fb633d4a76875111ea23bc43c88c5230615841be864929f153b62e186010c0e177468986ab0e965034336871525fa57d2a6dc685074a04ec9d4823305861cb420080b92cc550de1a78d190cea0ebc39c83212a161844a6f88f511de23b410d88bb118a460c41e94db06be0fc411b943717160e541be864929d950de14484db074a04ec9ea83510ab6604cb729437196d60c60428636b05f115c2c28472a77f0eac9df456186421d7c8c188e10ac25c3245ac13b277a143c2a488b4b05b16b41eb582b869e60a664987270b260eac3bf582782ae1f52bd9c3212f664752c12c0a92de14f7e22684c48ff34f941d286010c42344c9ef87f9162d5a4e3439692aeaf1d1cbab582384e60d42c10d20f119d5d2e341974ab03f01fc023804500fa0dbc1a8581d8c22604ac0dcc8b0c2231fac0cc0d12311463622a918caa27129cb2655098cb21e0a338c6710c22544ca849812b02f22bc2d95815a4124752c09c68f095a1ae2c08c68b0d715ac604b947c911f4e5444796b0b01f101c2a49746b01b1ce4028804f06c5602e3b693150ce63232a19c101286560269d48ce2b00f09fc1be52558cea49529b3c39726ce1dc2be6c74b2f9960163c298018e4e5f4abffc237286d0d3e1a791e4aeeb4a84bba57a1861e59ba3fcc30f2f450d3e1a787f92f421e14be9c5930efd5e86393834eab3b0e5419a434f869e0e5cbe95205827648122bdc28b049d0d3e48992a1077a0c8439c835f046e2444bd0857b069e483c43387850f5e5ffc2a5931f2e7e1d5438d959cafff244490789132ffe1ba498c8c68afff219c39c83210ebe5a94b9f86010a924f9466385bb2a164d0c4718cd1199a133c34f86810db217ec9ea84472fd30f8c20257a18af60d3c488920f2f415f86395948eaf430da43fc87850f5e428c1ca8b67263e2d3aae1d7c3079515ee289891325420ef43c2873906421ebc2bd813b06c2570cb43cf532c6f13f43f887fd11bd570e48992a1077a0c8439c83611222) (q (ReplayFast.packedGroup 6 0x9fcb9457cf8d0259ac36f56cb87665b2abd1c68d24895e6e181839707625df696d92e2aeef0e5c5cd576f8b4e42e2bb6c4ad2e995d8e20c953caeb71cfcbbb544d872e5132baac45d0b015d3e22282730c6d5cee1cb8770a5bf4b7c3f85715a1a24f0c83657058e6a19cc303952695a3116456856e18e665384bcf56d98c0e180c682560daf3e12d467b457988ba166c2bc4c3f894e30faafdc58f2bf645440d0865924e5506628381af0a194b2633d85850dde1b949649318a52716148f994190f16229c3779318988722bc456920f22be4c64377878a987f1c7c3b68c3d90fa16da614c68125253076a1184fc981f11e47d04c01889e583259bc71d0ea12b4634c91fe93971a348ff43db87b630746008b37181e2b442d3859d188630a439e931f114e245c4e5878a972f16cc203975495a32cdc6078b972db20f6c60e8c3d188630fc39b854b166e303c600931f08ae161445188a7249647fc4498917115a1a6c934878b0b6a2b4409e83ad03fe5e6a61ecc3d172e542e33f87a9114130f659b8c0f18022e5c1ed8c1d187a22bc907931f2db130f661e8b37181e2e5ca8596d9adb230a2a85cc01096a0f6c60e85852a155b6622e859d22a12cde60083db183a129c59b8c29263e161492588ad2a17542c2d94b37972e0f6c60e96d90b3e310c39e93111226219cb7084dd030e15fc32c8dab166e30fcb77c54b22c55b862c68b96adb32e5c2c681872bf55a0e39e9262aa17152c61f54fd89ba5392a76c70529cb061ca1f4c41895a19cc2d9887d0ed92e5e6208b97187e1c641ed8c1d0a965394b9f88ef24ae1db433d8c00a9cb162c60049cd8e661e1a1edc3db22d231021edc3db18011e5639c890511fe4a84433924b2e7e47d42a486f72ef90f6e3ca83db08aa129c4e68c430b4a30fc38c93c9172e241c48287391106219c3a9854929b7136c2e09746939b1e5490b97db1851272639585dc8f2b45a462084db172e303c2d189c9139a536c62187630e9258441d68c3f0e721c643ca918b185253b4483890510f24a8443387530a921504a72813d029607ac252836118020c6c18e867b305e2cdc05892ff281d53b69e48c00a9cb2e5c60794db18861d242d18c3f0e7258441d6876322d2310426d8541027a0754ac48c0127922414950836106360c74a078b36a9b72e5c39f916918820f6c4e489cd076e476448892572fb630a4a6d839b166e05c461994df8b0e4e52a6dc58725c630cc4e489cd0ee21c840b88b36a90719fc450540982da023c221844d0935272e1db8b96938f1ba43b643db87b630f4346869118865d0456843db8c720f6c568869b0d3a310c60785a50e9258449308c3f172e0eb462087390e321e548c58c290b0e1db448288ff2542219c925973f0a92136c2a0813d06c21bdc98c8c008f2b1c640f08c0127922414433973f0a921e521edc3db138e061c61449c787b605ccba08c431802191c5cb84c9876e16142b384c911790f6eba08c430d32303c60080d12e82310c5cb873f076e462c61485130b0a1e2c488920f26321ba437b84d9187e23ec48c87cb122e1f24489886725421ccc60e89cb138e168c5cb95372d4a0d7c1b085550aa6097c09e814103ea200c0ff91cd0b6e03a41ed53af8dba1b8433f87aea37b200440f91bca6d3024c06053678892012402a80ef25014d2e1d0838ca4df1c7441b886728d65b84b4651a387a242c28bcc1590206049a687c75d263e13449a548eb91d61644bb74ce38f7a203c0bc438d852606141c64a9b8e5e0d6254bc185267d29161cf813b0e5e4eba4bfc8a724dd22d626891f4907b1804416d6c911724e523fcc435087259621b2c8c5109905c61d2813b2752536c39684012905000e0b887190ed20dcc00183cb06421ce41d78397105e5dc441f885711de0d941b0835f07ae0f54b52815301ca097421e82eb105a1fe41b4482d8f5e42c23fcc397075e0e9409d8f4285d704043ea4171869e0c8439c83af05d61c7438d817122d2343c5c54171875e0dcc00183cb069e05c2175c34f00060dcc1e583af05d605c439c91690d022c5c8ea97b3109645cc689886710aa1a7cb5283d50c020bf42a8c7af0db505c68b4817085d70bac1ca8393075e0dcc00183cb069e0c8439c9169171604ec3fc8d09116a1ebc8588f532d020dbc0a7816128663e5a175c393075e0dcc00183cb069e45e40b8cb170f5a346485883030106468c844410f8c025a32001c1710e320bac35982c7069e0c8439c83af072e5dc4087882f107e215c477836106be0f54b52825d087a60341eb815301ca0c248da882d000625fc40085510a2a0502417c3972ec515461cb83af0e320c843af87390c761dbc48288ff2e6a5022087c719072e5dc42a486b3058e0d3ca6a810f0aa220bcb9b84d114ba297cb828ce2905f291452497051991154638c83972ee20ebc1a783210ebe1ce42dd92e3120a242c950886711c61f2c1b2836106be5a941eb83d502a6145412e843d01ca290c8da410f8e320e5cbb88549075e0c8439c851309b64ef42c1915926ce1dd4087883f10ae0d841af83d707aa55e412e882e8a9f0a2418783a529c505c61a7855102e21c7426ad1691715134e22b88cc82e3154417586b3058e0d3c0b8916919b22a5c54d8b8b0a9e134c26a9369072a0ebc190873910794da62a58cd88a9f0e541d783210e72) (ReplayFast.packedGroup 6 0x486263bc5870b1631dac42c5c90b8e6212c45c31f07320cd2c44c08100f21c0c38787110e121bf40d7819d2609621e381870f0e221c2437e81d5039e4c12c42c19324fd341e0d08133036e4bfa67ec5c30b8a33f46834dfd8d6e37f2c40cdeb1b4961fe38786fd30eb112428556259b5a34cc6c880df02ae5892c39c50703761432adcc15701be1f4c8e687df0fee02cc00696a0a6a70464adc45eb8e6a1c6c30293530bd561c622684cab097113cc3457b18cb6198c36d5285889a4a12b82c67324295ba681191450b6244eab6ed095221a0f4481156bb86064252afdc5af0b5a44d2a8fc3970ee550fe33d87190c0e547c98a5129a26e3c5c23c9128a75b1c64b8253898c02176a8bad13d225a11e478d5151a2a25aec4f4515180ea01e42ae938913ca19c403c89b722ea160c2c289c122a21c9c26e85952bf6277432c89b90a1e54446d593372bda0e4c4b1898d24de244a8bac9b72712279433880570a924eb44e09175115e22b4a1f920f22be26e498c91db099e5f341ed517580b601542d99175094a126c4dc53ad936e19c4039807922a2163422e89b9098a4eb29c4c67100b6015c9c489c12d7627a491684e30a8e1d2c1ed89dd131a1c644db83b723d55aee3389462ac571d242718c44abfb1174c3a5389a71226daa31c07500f24c842ae543f88b2016c02b88af115a483c8af91f5119e465c26789bf13d21d242a353898ce2016c02a85492712126c4dc93e9894e27129c4c549094a2712990c74909b631124e2c587138a605a98ed1db07b52716907925726321ba4c3e46718ce226e403a80790b461572338c6710a9227744e2932113ca1c6498e49c580ea01e42ae89dd138a1c6438e89e512c6169437c87b2938b15248b4931d13c919c62a48671138a27928c7c735231d4cde34c89cc938b271438f931da6da26da338d31d13d215244e293371a2a0f6c23b807700f2277431987350ce2275433f86a12cc14cde68a83db0f522754c2589dca63b27142a489dd0e3654dc4c6522d80ea01e42ae4d178c060f6a68ac6a70e8e5c9a685c6a30cb2121c36c4cff8886113424c4ceb8e3219cc346873319d633fc1e686ba99ff1c6439996ba99d719cc38c94632b91333e98f8c2b2d0630c2657c0472bf9322639f83b725a1311602b805b0a8d2fb650c8a17006d2e0626e943e961f0654b7487070e265b72540c15528f929fe1e983d121bd23ae02d962a8eff0c841d78745047e48b43c7429985323114c388ceb150229fc4758d150f6a0a64622828d30e233ac0c69337074261fa14cc77f30e233ac58782991a2a1eac2c78595195e322426183a6961f2c3c68a877f87561c9cc388ceb0b1a0a643bf4b0f950229fc587891124ae2fb41cc8b8102e233fc38f931719112fb6c39858b19112c3e58782991a2e333cc388ceb262216746574b0f853261c46758c89161e34543d5931c961f0a64c388ceb0f664e2214cd2cd0531160622e84dd0b010e9e253858b22750a66c388ceb0b3e49d49c38bed161e342c9f497b10532572c1cb83a6af630eec11f83212f614ace22c88cf25661e3ac38d16930df62045c08d150b0e1ed41cd986f30e623fc92591732e8a3114ae58b0f310a49d2c37cd1730e261bac41c75d29ee1bccb94586f9a2e61bc4139872b1030e94c4081732d7e3114c418d150b0e0e5c3da987321f623fc925915f30de345cc42c5a50b4e333c45a8caeb10762040b996bf31056206c408d14b10731141d78becb10329fc54085873102159c4538909272a05c467f588188ae32221d3cb81074e345216ec69705b91e2634d8788b0ff2e041b4839b214561f62c49314b0f711642415873b0e61dca44bc4d1112d416e11f905ab0f313742c78578b0ef1d1cb2a58758d5a128a14cca8114fe0a642cf8bed188a49d48ea8b0eb0e719ec6445871876e2fb2c37c8bd17d95e0622084228f1f1d043c7520d8eca48342c046f58e5e1d9427185970e921bd4bc0586d8e865ecaaa3c5c50e96107435497cd0e2a17fc08d9546819f117c06784a2b0d70ec484457358ebe1dbc48388ff2e6a602ac34c5c50b8618cab91c67b0b125c8ab57c3a90efd51c638f96ae8f131e24c3486eb28e161a68ec86e50f11619e339876eaa1b0c7ca8646518b7619e422a8650b0cb229c48b88a9108e60d2b54c5ff0bf20fa4b5452cda2d21ed216ec3bb23aa08fc96682dc852f0cac14b8390b0c7196c93958618e5e0d641aa82712765617e200850e8acb159c2b286470dde47623c7c6950f1d617626888e2b0b711642b342dba9d2272216ac2db05a9616635987b2b0af1bdc37786e9072e5ef61d99403ad165ef4a01876eb0ab23fc3b75853830a4cda1abc72f00fe011c022807d06ad533690498068f770c6ca66463d8d2a18f202fc7f50f76017c09558518b4a1ed49c3584f8e6a1ce45f4584d8d661ed2c25c7350ce1533613f94cc987f19dc2c58c3eadbb5b743d35771872e5dc2c24d1fb3025611e3da92c2a61f1cdc98758458d3e54f2c21c6970bd15a563409694af4b1d7cbd255218e6a5482b30c6d92cc21b6ac20cc2f069e2f5aa1dc3b728765a92a31c73328c62412c1fc6a309314df6925937cb07b2fbc1a78c46b07745d463a58398e660ecc3c55837876e22f2c1ac3b328a960ce34d83b9248960ae4139244a8ab49143c5864928a960362cf9742b017))))) (q (q (q (ReplayFast.packedGroup 6 0x563cc6853fd8dae51da94ac1692bed469e08892029c9b1b443164df180aa62ea6e3c5c50b8e5e0267ec7dd2b41108613483eb85ca48620efce071c9a049438786fd0a1a10846d68157007a077c6f880e50b8a4ff48d38e4b04ca62e494a8d7d19fa01c4438816107d61f746e387f3089a62542ae8e410a2604a4262801508ee103294ac3eb0fe613f27fdc2651ff5371e07b80f12c4a34ca210d295024a1c3c37e842083bf4a541f587f303be34cc021809f055206946e38e1f066606646d68157025603fc080920300ae35f20efc3eb0fba634c0ef9625b1c635320efd625252a0fac3f981cd1b5a055c095810103be35f2c69d29501be035c6d681cd1a99589694a83312aaa371c1998e1f2c4a037c0cd8dacac4b0cc41f587dd0166003493c83eb0fe6053c0945295a52a0fac6c881030fe604b294ac3eb0fba364494a8d33315258946f858a981c25682b12d6251b5a0cc40b59278a52b364494a98a8b1730144c598ddaa52b4a54c69810307d61fcc0958331066655546e3529582d64ff407b804307d6204c0ac81511c8a35f422691b7252a376c13898e91b8d62a66d696259b220facaccc7f32bc54ff61f58813024a00f438787110b92171cc598ddb00a2635c9fe8df104ba62a46d6815707a238b4c7082cf1a9a0154c78959900860274c5c8036ab3363c4c5498b31bb64ff46f8825d00a2566401e9624b1e34ff46f898b31bb600f402883eb1026635c12e98a91b5a055c1e88e2d31c20b3c0f28d4cb1c3390cc709599236962a61f588133166376cc6b87dd024a1c3c37e98a91a6663b60d9850eb15302c4ad080b71b2262a40ce8e46b1c7024c05953fda7fa3534c718d3301260fac40998b31bb6635cc75c7dd0165638e15682a91b8e62cc6ed83eb1026638ac67c103319d4ff61f588133166376cc6b87f300aa63b46e398eb1b5a055c9fe8043013a480c07f82ad1c3e63be199812aa7fb00f4c598ddb07d6204cc6b98ed1b8e096cacc805131d636b43ee8d332b56387cb1293fd315206a472358ed80aa0fac3ee80472aaa0aa41988d33295256840a88d9126a635f2c75c3eb102662cc6ed8dc731d2638c69983eb102662cc6ed98d70fba066c0da8d911c8e62a4b0958e98362638ead58e1eb1af390c07480e301ce37c46998dad03620aa470f95ab1b8d5666214959887d762cc1f54421833a143a1f5c03d1bb60144c718d7d02a2635c21087cf07d663ac72143ebb1c635f408083eb0ffe113422098e91c8963ae07480e71be236b4c25c2752765005ea5c85e7002e10421f5d8e31afa1ffc08087030e221c242e286fd30963914ab983eb31d3571c720584bb1c635f43ff816f11be144c2ae44218b8a171c21495993096392c2188e410842122c72455998b861714acc58e781ae4da2c71d8e331be37c2c71d8e31c5a63a407298e6b1d3376c12e98e31c5a376c028803d0b861714c7487cf085233f4af38e4ab1d3055cc73c1d51b596396042836eab33579cacc58e3b1be37c472483d103ae36b2c70c5c30b8a1acc35b862d1c95637e0b096e4b1af097412f8df131ae392ac6ec05104be1f3ac6dc13b28d963663338655058533f62148cfd0862625472043558e221bf4153835528d9049e0808126b1af170c2e286d31c99635621498ab2b31634e0d88e1eb1a350e46e358cf82ae04aac66d8b31c0d632e0c19202b1930edc55858c78b8a172416382d904ae376ac4ec0d901ca3522addc6670caa6272700d5bb1c01624602298909a0f011468358c58c0a180c14c4d5b9af604446ad58c38cba199cc60c05500b20beac5fc3a1079562f62e285c904d2094a9d5c12f00a610c49d558bb808a17242e380a5022600da2a8c5511c2e332c3d758b983d6048ac5bcd791b12179c6bf483d907a1b72b69c7430d2e0eecb694551a8f21542c39d8731c9d5916b228dae8aa3629c2a8544ba89610f421d8e5ca897512c73958b58b86171cab258739cca179c6ef56459b42179c6dc4de99bd23a12a1ec2711ff1464e33b871f2c8a4e5267ec437087a39122a8d1930aa2514438786fd1ff214322a8d43d0caa33f432e82750db6464cc3998b50aa162ce2e285c92a81464e67e943d0cba1954c5b91930db662ccb7251938f5e195437e9192b16f05bc67e943d0cba1954c5b96e50db537a66f485e71cb162de0b787110caa1bf41b4836f0f5e09c4c5b5873a87a1c4432a86fd1d0a61cc0b7836906de09c43d798b5316f0d6427d8782b16b1de4c5a5873b16e199c32a827104ea0af438786fd30e562de38786fd0a1a059c9ea836699fb33f413895550e1e3fe49ea4cfd99fa19543d8859324e662d638786fd0a1e0d2e1a583689ba33a1472685cf1ba1340eabd8db899fb50f42e18e851c9a37442e78cfd1a05593e33387112c9d4d162e185c5089e4d12c59c70f0b86171c37e808b02ce558aa1ec5c504f2170ca1e8632b1631124c5358af88a262aac56c65d0caa1b6c36f8e17309709e4c2558ab84ee61a2c54cd3308da390ac53c5c30b8e1012c52c395189d628e1cd8397167d628638786fd0a19594e39a9652b13f09b4128589d81720b0ac4dc45130d1626633b9404b12f1c3c37e850eb12b17142e3852f0845624e33d858b0ee5154630086550cba1542b27d64f071d55eeabd8d9eb12306ac0cb92feb11f161467a588d8cce195415f830f062a) (q (ReplayFast.packedGroup 6 0x37f4c5a85052b09469eb1e87ce9ce362cc71b4e6f819a056c05798b51c9e014c28b8e631b02078c6ca8e690a0a35926a6cd4d015d382e05780cd316a382c2d88e089cd3040c3ea4e5184ca09846e7958f1c25393613c92489c97015c8d34dfd815e62d46fe4e4181ca037c6964e3780a601446ee4dad9b5a394a6fed56f019935f612c921925952bb607395b489331974332958b03e212621f5cbe70c062f7a066c0af07d603347208aed1af9358636b87b495db06b40d5870f277a56ca082c7790f6903361f580af316a13dc0828dfd036606bcc53808d087e512c02a80490b92171c576803703b2074c0ed80cd2aea554c90c8de51a7a398c7388d871d0238dc6b5825f06ba00ec0718159265104161f58105015e35840d998a73112075c6a94dfd9bb602ba2f8c5c30b8a39321f5c0af020a351c2e185c729fe62d41f584ff1b6636c42828dfc8ba70ecc1ed43eb9b7236c421d8d590be2349c0718e4b07d605646d293671b650fae1f58d9f084236840288db904c600fc02487cf0fe6174ca508d8c8ba710846d080550b92171c0529353006e35d407f85d306ba07946d44e4b8be20fac6b1c6670caa0afa2f8cd590be2053c0a881591aea36cc224855d0a5636da2f8c0550b8e1724024809d006e03fc6ac8db11b720fac6cf82631c9603a46d184211b42082c6b182e71ca239a42f8812a9cd30cc4b9c8da49ca336a46cf84211b4203fc6ac870f0e2235d4091835d034a52bc6d387f131dd358e02a85c70b92012404e80370e1e1c44ac58e511ac6048a728c65d0cca17140f6814b2e3d392e6dc83eb1b3e098c6d8843b1c9601542e385c90092027401b80ff0faa3562725c5c30b8e014c9dd8dae87d736946dc98b51b6210ec2e185c704e25554ac783310692356401e98b11b6605646be83eb055210146d1843f2b5e03a41328daf00a645e21f5c03d0876199c32a8d270582038ca5498dd07d63682724c279238d390627f8d7c95db015438787111ac6074c0914ae98e061c3c0ed81d30a8d247632e85c30caa171431698ab0dbd0416057810515d202bc05e8e4115da171423b91cb123a02f438785c30b8e1bf4c58850b036610140eb98889c870544a194e41b16a02ba68ec1ad27d52ba62e28477239636bc23c8d1c820b02bc0828ae91a9a36ba70fc48b1b6d37f62d58db495d302bc2e185c72aca2ba26b1c18131952ba605780bd15da2ba40d98d7c95d335346b18ae901ba170c2e38d35012610146be84491ca205640ce8d93284a52826c8c7e1016535362e185c727752ba62e185c72776393a082c0bd015e041468e8ae915db06bc6b04ae99bb662d473284310cca101c32e80bd093a199c2e28d4d1c662ba4c5e98731bbe0bec16c8aea95d338cc73280bd0cba199c2e186550b8a1b746fa82f705a62ba4575860315d935366b286650cba02f424e85c50b92353446c98731c12171450a804911a2112438786fd0a1606ccc434d4d9cca013405e8df52b3e099417581d51b010bae0a882ea820f170c2e281069a3b170c2e395651b61041e36a9224820b364405784a50cca101c32e80bd093a376c2e185c50b92171c202808d020a041c65241058b86171c05784a50cca101c32e80bd093a35346c88db5080a02342828d590b2613dc6ed8db91b66347406e804d0b8a17240828cad020f094cb22410582b200f4216871f272a464c48282632bba01c400a8107020a21c420797012c1d376e2e185c729fd36466c880ae9b5b39bc28b8d849b2302f406e85c30b8e36446b084053112075c69e809301665224aef4d91836636426a6c0bd015e160c6b08d4c9b2306ac6bec70f0b86171c37e9875080935862e185c7080a01e4c3f8133312135362e185c7080a11242d58db29a673a146fe8e68923b398c23c8e5483bf5224059411388866252057c1df1ac2011472480af022619c448e81111a66068c0dc81ed25fd34ce08987da923b044c70f46718e061c3c02b805b0a85044e05785131c921714ab4852b1c8255d46be8d3300aa01646a68ddb0ce236b40a980d91c86392c21885e704be24743e081130ffa3644723c1090281390e6998e2d80ee01e4c3446719a6601646ed807700f202bc724852b1afa19c472395691c82077c6b086650e1e19542e286fd032e06b42bf87831c5a179cc348e4a9a67077c6b0813b1a6636b40d581ad2b6534ce0ef8d61008a04cc9018091027602bc724852b1afa19c4723851302a65e046c8810928fa05043ff87dd1c8634cc06f85850169390e0578e490a5635f40a9851303be358409d80450266480cbc08d910212050440187ed0ab255a4720809d1a9a58a4a3495971c855e060ef8d610342067cad956258b421eba9f5c13b2b6538b6527858714f5387e6be86710fb71c3c37e85068ce3077c6b081a3035e36443ed8dac815f39240ef8d61008a1994333867100ae04440eb81e303de07b49018dad1c5a02bc0db83cf1c3d19c66be81130ce23642089ce4903be358402281131be2060c0f492031a9a38b402c98c31bb6631c703c35d124d19c672481df1ac2011438786670e221bf40b98e07035606b40ed81dd1c3e0e3c71683770266506433892fe9c8b01549f54e079b5a1f6c72381df1ac216bc2d68e43252a39123edc10903be35840dd81b91c3e34cc04a95a30fbe1f6c40a880902f20e54c668e071bb6) (ReplayFast.packedGroup 6 0x2bc24c8dc7003a019c0358069002a239cc258db31b4259146d783df0a2e10440a1886f00260912473c5cd020e02bc24c8dc701fe035c00e85c51aea3514c5b81db2aa62f1240ec5cd0fb7332c6b08e1689331c0c38784990a85173607f80d701c600746d88d5103b6398a057c0ff01c2038c00e80af1b6237d40b696e501fe038c70480af8b9a57c405780ff01c2035c6a484931bf102be07f80d70b9a1f6c2a880ae8fb7612c6a5844d15d245fa2e6c44d01fe038406b801d01aa351c6d185cd0926132c36b8dba8b9b00746db4519802a0fc43ed4499888255ca07fc0ff1a6a0074693801507e21c3c37e8499035e141cab48d3c89331c3c00a83f10dfa03fc69a8d3d2ad21432111c01507e2628207fc01d1a4e34f407f81db1a3d03fe07f80151a460fc438786fd0446143c00e8d2701b634b46908067036a34c4a198331066651b4694422381ba34dc06d8d2d020e34fc00e8d271a42040400a83df00ce01ac1f8870f0dfa14642878583033a349404b84fd29761fc43fb880910ca05ec1fe85cd22e103fe69180ff0a26145c69e8d390446347c06e92951a6d03fe07f8d371a7a037468f8223803a076c69340ff803a349c00a83df1a46019c03580ff1a3e036c69681071a7e065c69281090282200c43184110bce35a207fc01d1a4e00541ef8d231be23494084881d08ee06bc00a83f10e1e1bf4af88506803b01ac06a801501be03646ad801d2b2a347c08384211a7e34ac2a88d3507be179c07f8d2304463494084849908221284abc44998aa234d428b8d3d1a72124c9ef422383ce34f207fc01d01be036468f81ed1a7900766ad80e7003a2bb41568055084238846ef80ff0932088c0f588e689330aa46e5954f2b563592111c0e7003a356c00a82a91b96088c2e78e6515da0154021809d24060ab471080d50e1e1c44091849911cf0f3c719449984ee010c381870f0b8a171c173849903e2587c8d881690a8103fe073801d002a356c1548dcb0446173c7328aed0842377c02a8043013a480c07f82ad00ce035438186670e22171440888170fee239c6c08c331c66382417388f103ca034cbb7838f28cd239e71080431ad5088e0738d5b055200746e58aed0842377c02a8043013a480c07f82ad1c42019c4738e330446204440b87f7186636046b5ce4b31de3592619c06706ba52ba111c20b00d2088a473c0e7003a2bb40f88e62803b036400e8d5b1a9609d415487110dfa0ab4a24481d80ce01ac6bd4551891e366200ec01d0dfa069c00a83f100aa553c387850e803b0154021809d2406356c21081070552017406a87030e22171400e8c3301a60b1c17388e71ada366440e81ed1ad65d0c6df8dc91b8a15442f385d2903b03fc00a86650e1e1c442e28d73024635dc6bc8d7f316e06e410583df29720f6c2bf8d87103936662e285c72c4535ae6b6809d1ab6010c72581ed1ad6027400a85cf00aa010c90180ff0842366419982ad1c453666033812b0fee205c1128de49adb356c04e801d00aa010c90180ff0842041c15480671b12379c6e78e4b1ada366409587f7102e50e26cccd6d0552373c19982ad1c4930ce6ad82a9020e027402a8043240603fc00e84770926123c6194d87802a01042e185c50416173c3dc817719b530ce38886fd0e061c3c9068d5b0842017400a80410cce170c2e28de51b9a36646c38e551d02082c1ef85cf0bce576c66d886b03d61ee41c881771865041e2278106803b356c04e80550086480c21080d51b86034c23b8493091e00746f24d7b9af6050200ec70f0e2204f409180ff1ab603546ec95792aa6007413a8e109bb3356c035880310c6395409e801507be1034aed95531d0211340834dd787be10326e1cd5b013a015402192030e1e1c4409e812305ce370c07f8d5b0842015403380d52af204fc2898dc71bae0d747178e052b8e09d40b392851c69375e07f8ddd2b8e37546f082750039370e6ad82e7058e06dc02a8421055201a440288231b86376c6ec83cf1bad376e154804300d203541ae8dc51c0a082c13a934502ce090c0478e390882179c7174dc39046370c1e78dc52c5e37626e1cdd72c5e370a120c241027d35ee40188630819356e07280e70e1e1c44c4e8e411bea015404e80432406356c09e8d7b1bee069c0dc81229af73904c4e80550b06010c04e9203002a0fc438786fd0266143a6adc05500860274901801507e21c3c37e8d5b1af60494287805500860274901801507e2199c32a81bd1bd60af40b082712aaa4a14a2f4d5390c61fda057d5691aa5005605798b10029365e06f95e31b07508cb094d69b17a34aa066c42d239901c621891cc802b02bc6ed8e0b002a01c4739825f31663782038c01500e2097c05798b5019a35a42d88dde9ad362cc7054d4d961656b2038c0af316a56340664015802a02bc6fe98b5289603342e2958700e234e46a6919b0a6e14146c186cb2b0935367058071002a34e405798b5289639c406680af1bfa62d4ac38e5d01ce14146b495850d9639a46c181e31b2d01c606680af1bfa62d400a8e5d01ce382ca2585c30b8e14146b49585080a10fc7388e69034e365a00ac0cd040603342d88e0b015e37f4c5a944b1a9a39c40ad91c7007a1f3c03887f310e239bc7348d97002a069c69b40159c9e5a84365812f002a36041988411296661ca8e3c0cd015e))) (q (ReplayFast.packedGroup 6 0x1e2414c87190e66050c4a5869b12ca4e0c98b486f8e661d4a3c4c045008e250439792d5128201249d4868112ca19ec0a189b50f1224ac4e1869b07721c7c9ba873f13111e264b2867b02864b741d280492752050cad2886f04f61e244a249b58726607a4a0c9650cf626d44a08ce5289a1a0468183932b4a0a341cd89609a0733944a0869b136a259433d93750e6629444ec4ce58e3e1c8452c4941936a259433d814312421c84509894507364b8c91188ff128e457c8b985c519ca476434c89352a1a24ac91d97e5128133960a18733129d26d61d9868102860ee495c892a92cb050c62089f90d0224c44b283b9142627cc33b814312621a6c0218047280a26d414682bf07360bf4941898e98830e94c0f4b7384fe1e2252ec7190e4225da52cca1312d9294634092b8945f08fc6444827a4c6209cbdb49ef922a2314bf7486fadf2177e17e977c85d7013c17545cd8e3e4c5a1abc67d0bbd091622b858923fd050e0a18a51145e091403e8045009202044c7834f136a0d5c4b28a1b140217342c185870a1227bcbed855c8b9b19dc38d876d120a4b4c43396a713f1050e4378a5d145e29440a192d30b9601ec04084cd286e17320a1ca2f14a2297430881430c2209149e488ff22be4cdc52c4a65a66e209c9e44a5d945e172c122878500f601fc04092d30c6e13343d9804300923b4c88e846b227d0d5e192835690df09145178a5114ba21bc0a1d2d30285297633c868d0c2212d4a65979e8287050c542486f848a28bc528871b0e66172c3c2807f0102485c97891f311e6476c52c92d30c6e21ba52cd2d3142d294651782450f0a286c96989fd0b9601ec023804900fe020414c8637099a1eac25a91dd227d292e3779262945f011c0248a2f149629a2517c047009228bc525c72b274d28be51789f3143629b438c93c9120a219cb52899a945f09143c2807b008e012404086012cfe27cc9698a65099a12d403e807f0f660dbc8614a1b8e4e286a503c6992a5921be517940d09d117365288611149509164378a0710de4b4c545807f01022964122863715262dcc2e6833100fa01140218047009201fc1b690b520663cfc75e90d3066611bc85087792199173643785cc94b321bc022804914b226043978c4125762972620c86f25a62a2c5498a990e322dccc3e89af920a219c3a88739135d2dce03e807b008e012403f80810c021844b3f928694b321bc9698a8b15262a6438c80470092162cbdb890510ce2964b3f86012d1a26ba52cca93151601ec03f808114de18dc30884cd0f5612d489f4a3d80fa011402480810a1253742874a1b80fa011402480811436136c52c4a1b808a012468145cd8b9a2602509c04700921cac33e85e2941f16ec94f486f941e5d7c03e8045009202044374a0f80fa011402380490102339451e8d2316e6310426d855d0a12160c5078a351436295445a88a5114e2314484939514d259fc2f186010cde19f4c09986e941f339451e8c4109b6348c5098a0b141e4bec4f54a1399ca28f46918b731882133c26d8045009201f4040855d0a12160c38c8047142659fc2f186010cde19f43b6952b30922942620cb7300fa011402480811a3e14325b9cd2319ca28f403e80450092020438b872b2e8215742848583142628d450d8a6914aa19dc47e4a13ae822dcc5098a290a9631049698a6496e74e54482886716e6282c694c54b0e6e1d4a5b9d395120e231433b981d25a62dcc5284d23808a0124691858f0a11348e03e80811a3f5d042ae4d038b26143a672c07d008a0124040974114b315742c98508947b01f402280210092020450f8a8f2e82157420f8a3d0a12152c39b858319ca296445a88a31126219ca30840b14f25d5c300875499cb011402484dd2c726032619cce5263d2dce47e8a2e95db1344a7b4ae98ce61dca478c67b2659239e37d87050a1d21be37d87050e921574286481d896a423a3dfc7192a511c9604980d703be4da22e6ca93135e0d5c001832513cd12669a48756848b1c94ba5414387560a2434395a48263016402a866b0cc20bea083c43f2fd102be01d804d2b0101ae2d0951a80bb1844b704013803a00541f8870f0dfa004c02e8d75036606ac287405d8026007405781ab00ba36c406e814280bb007400980af035609141548d9f033e363408487110cce06dc1c78da70caa1bf40dc878300ba00541f885c5020e340c0358d47012e04c46d783df093262f46d0964504160f6c1cc87be8933170c2e285c919f607cc46c96448263007470f8d9880d7170c154801507e206ac0838d030e22067c33381b7071e369c32a86fd03721e0c2e2842100d61544b22813107b62dcc1cc8cfa848b004c057801d0356368c06d81439a8e04cc03540af802600541f8870f0dfa02bc0d3850e815f004c00e8067002a0fc43878711024601ac0578d591a8e040406e80db1b62368c1548107317a367c6818da101fe06f46d383330256523411240ff802a0fc4c4b40af8e1e004c00a83f10dfa63b2035c0430b92171c7224013803a00541f8870f0dfa03fc07080af002650646d140138b9a02bc24c8dc701fe035c00e801507e2170c2e28107103a004cc5e984b1aea351c6d98db91b4259146d7835d0a2e36a4661957b03ca0a9cac781be802702bc07f80d7003a00541f8870f0dfa004c21094191a8d004e40e85cd020e) (q (ReplayFast.packedGroup 6 0xc7ca68864106f925ee00d96bf073a1cbc09d818b233208a491949778e7a5ef24b9c6530cb212724b7c9e512db2a441a789ac92cb1bec37f854292c326dc4c8834f13fd1a0e3418daa92bb056c3a949599f3611e47cf4953874649ca4a7c05b00aa405c7778479201d252e98f92c70c5d251e00d8c00928b00ec8d3440d8fda218c06180110819250608095c6926b0f7c21583fc92630f7caff492381be039c76549218816518248dc7370d1e102c30385e98bd2230423e454781a21ac41e1934c89cf006c358874b083a17fcc0c80cf049a489c273814b0a8d22fe22693fc907b037cb09483382c614942ae4821807a00ec74844c78d1e231444184a92f5d123643392a10e725a341af86012ded0d668b487b086af45a458b421f8d020b0415d8663043620f20a1c4b5263e492c45697dc821f468c7f6408181e2123203fc43507f101f600d87070e2631141f7803680f700fca1540658e5e0ca41ac405d82aa0502024c84f108e229c4858569008f18fc3b940458036015c95b40398a5e019401984228043194c33182c28037310450d801b1402006c08789eb004227e40a189310ce600e47748907118a5db2021c479225d007e78e911105b241ba00dc10f0286006c49a8021142e1a4450d8a1f0cf600e47748303120e231425a86bc8037050c010801b129612a43478a1b12a619ec22a807b0102043c263805d0072007c023807f008a010c4838883118a11f435c84070c0201f4bab8251128e179c81540458092011485940438cf61c843b7876d08de010a03ec143008e012430085cf1041006e253802100f6020408784c70036050c069807d00fe087c1b38efe843f087c0108a1b150a19ec01c87210eb201ec040810f098e0d5c16982d71066231c47f9316906700840a1807b00fe0c646f943578042286c542867b00ba00e4a02974513a1087e03d80810042043c26384a90042050c03d807f008a0c641819074808b01f403f83708087011402180471d2e0ccc756410f821e017602e80211516050c01c807b00fe0c6402e814312b2286c54c8ee911fe45ccae589e70086011c35d410f86ae087c50d8143021e0c0c4a9410f8b4e043c1ab86ad007219cc45f8143129e268c41989d8917f00e439087590042050c023804900fe020491883c72ed62c3c37d87310e8e28d452a863514ea253c4d184d10bc216f418e823f11c229a445f920690670eeca02410f80721c741ab821f1436050c00f807f0606254c774890510ce5c644a3824f1246043cb7f46bb87420aea1abc21f05fa008402180470d760aec1ab80390042286c54281431296501433d89f88d973bf4167904a8d7700840a1894b076a267a1abc3a113a1087e03f807d06e2050c03d80210632286c3da907a8073008450d8143008e01244bd892112e619cc348830312ba25dc52e87392c921aec4b686012cfd008601089770042286c4bd8357004229444b08a1b12f60e5c38c8039043e57221abc67714b1087e48288672d4a257201cc02112ee0084300803912da01744c08143003e01fc302896f049e5bfa010ca1b00ba050c03e807b00fe0204010895915320e6c10f860100724a1c97188ff0d0245ccae592b913cd087e02e8a93043e284c537421f9436017454c839b0e4226bc9714039808e01241ab402180fe01f41b889410042284c53481430042253c1cd868125c623fc8b995cb25722762010c39b0e4201fc04080210b9619dc9718907120a242c45d883710ce1f2c41986010c661d44b6485d10eae1bbc3788737043e10d419b86cb0da200e41eb83ad288e5d442d2859f141653dc51240398072246c02185b11d75246e06f95b9000a001c05994232d411b2e971890b0f96010c01c8ebf270e490c1d683d70d9656e47c48053123614dc85e483380420e6c971890510ce4d0c47f9173028620cc4a395cb2e8a0f6a010c047009225941ab896507361a840a1807d003e008403f8081106609445308735128a108c2ae8a290a96413c863494582862514bb589c313360ec4bd9496582862594509894492cb1c841cd860100fa02044b2855d142601140248a290a124c3c2c1944092cb1804350976b1426270c4cd95cb273e5a324a0ca1b1282284c536494194362a3c38e814312a629444f095cb1096219c50d934314f220cc30096a5135120ce3a38143003e01fc127927c8f130c7cae588332b390b7613f82dc8e2f164c3bd45cd8e6e343a02ed16900ba1e2454285cd060625044b2805d151e01f403f96f90e2e27841ce837120f525963c4814300f601fc18c49418f121e143d8492b8e5e46623c4c5cd00ba1e248b496f90d020bf4ad2981f051a25ecb4b89e08f13173434d805d07260eac3c4827f10a226a23c4c05d25891c5e39983930b9a0174a39831f074a25ea2e6c14300ba45a44a94467872e0b261df8b7280bb050c164805d11fe457c498922b131d0176164878900ba160cbdb871913f90b2602482c9120e4f2498b85cd14ba4ea453442c980f602043c486b3099a010c25a87690f0a1eac7658049222a119c023903d1cce1a3402e85830e2e19cc3ad8143118a233435c86bd0c02173cb3f8a69128a0b24aa54717896a19cc48a8911118a495c35e877305fa0e4cb7c405d8f121acc3b4878500f6020402e84cd0f56162c25a913a80bb1e2451e89fd0e2e1cac02e89f28f13) (ReplayFast.packedGroup 6 0x238c2dd85bf0f7a00643fb8853025a357c6b3843507f923ce38f93a919911a2633d84db1492547c4bd8c248c87136c26786ff063a335c9e489d9120a3324433968d0c02523a28dc1f903fa08140a64389845a136c2c9858f0a360e24660874517b1146e66c874517ed0e2626d822d259231ac3a28bae845b136c2c7851b0712190c116873d16864b245b0422d8c86146c1c4822d09e6136c26786ff0b1e160c5b28b6d169a2c3c12288f30e3e1a4c14c8b7507c22df2321c51b045a163c2c992f509b61c4c26785830e422dcc5878c730cf64c5c9f9890511fe0eb48af87870c861a6c4718b03063e4cbc61643898a3608b427984db099e163c2c1838905324ea43444b738dca1cf45878cbc8d131a2458786e50e3e23cc63e438989e6136c267858f0b064ea434483890e3e2c3e9c2952f2592319a344ccbd18e6337c39e867b0e3e4fcc1db8bd4871313cc27a87130b1e160c1d2872d19be31f438284cf0dfe4b249c291f30e3e476c3c3868910d60e2458791e507b60f8461b4b0f97be0f845f3486bae4e29da371c39f161d174e18f8a0e8a37164c1168c8f0b1e164c267822d0a36229c98c8cf08a37136c2c989170a36245cc1b8bca8a371cf43c5878723b60eb434487130b26146c974932f0ba5146e1d687050e26164cb93929d16e64fb21f0c6210bb508b62c785930dc6133c38984db18be1ccc27684f309ea1c142c18d9f1226244448b889310ce483c3e4854b0b66146c43584a5080e0f841169319140a372438d871d18fe05c45a74dc98a961d4a116c54b0dfe31d4651960d19da08b498786010c0a176c670422d8d46296c270870f0e161bfc38d871d19c22dbc33e85e3045a29b46958a69014e1272435c8b530750f86399854b0b66146c28e8407085a0f8463a8ca319d2583435485f719da1804310874f0e3633821f0c8cf07c2103c43587af0fe613f47af4d9f8e66160c3c3878b0d360eb46cf8b05265e61026cfc7330f0e191c2a5937d0ac623b445188930a3a458cc1b87af286a3d7a62fccbf18d24c6445389171b3e27341d6869b15fa4cbc611834f17951b8e399858f09b61c4c3718dcb18be4f2447f915f1b9230641a78bc09b9713cc37f858f0b06372c38c89131222219c92b9395262a5edc6368c7127124c3a6e5c7190e66152c3c386390eda4f444824dc9830a4d5ca178af28dc71c6439984cf0dc537166e28dc714d2060c05c81c69b8f47bc2854dc59a6a5cf40474dc3891616a202fc09502f1002e144857a801309d413882ba800f002c0048007000a017ca534dbf807603848e64db7876e4584c1b438f871e52f4388832d1a5536ce4418879195236be39292ec93030e644c04dab830e462a6d0c10902f509069bc88bc818322f43c59245114e506a006c25d237a1fac060800d001e09026ccc1f728ce07d245ec9172f4622f447d82989b0f1104247965c917b22f448b88fb1b32361c5f94d99922e23ec48485871b3122f66cf88bd0ec319fc3b048bd922e22f447d884f072651541d18b9a86ff1bdc1bf4d9f8b26245c47d8583121236663c59245117a1b9431c876d17e5361e48b88bc9aff0ec46bf4d818dd6619a6bfc3972e6935ee133971c9af30e5c8cf971083bf581c04981de96172c2cb034d77851e02e40c18f5a91cb0f6495e88e49aeb113c266439d873a5afc14683250e5a1a1411996f28bdf17bc8d24d738ce60c0c96d877289a71d742694d6d9ada40342d590089adb16b42d8912086771c8419d4d6baa2650b43174d518cf635426b4c39707664764488918324ae1dc437591569acb0ec4a784d5bafaa59c26a8c03b0082115c2c48474867700fc01e8399067522e633b92e3117200fc020871f0ba9352e1cd83971659352608481789a8f56ac19988170fee2802440c74108161a5422c84d1110211f200dc01b2509351600d964e9a73006cc4246f580361bd269ac01b2d1d23ae00d88ea9a63006c9d24d2d803650220b8c01b02e1243e00d890e9a57006c9fa4d2380365b7a68fc01b2401340e00d96c499cb006cb284c418036598a600c01b2501064e00d8192815b006c056456d803615b25f2c01b29ad2dce00d9390961f006c9c74a99803650c2549c01b17c92a3e00d93029517006c9824a8580364bfa53cc01b2531234600d88d094eb006c8aa4577803615da537c01b24f529b600d922694d3006c9194a618036480a52ec01b236d296600d91b0806f006c01b408f8036023a52ac71f23c129463b1977e947b006c386832d06560a349fa438980364e44389938f071205cc1d693d8946b0be4ae84a298b761c8c18e88e092570e74397813b12f62914495943d0a151df6c1598668e531ca43be490d80361134486405f807a017a066c0530199289639c8360943f1d74c0549d98e3e2762273c5a309cd050e2c28142943719dca384a178e42622a509c6612d51282e1dd986c94030544a5f49fd8856375a01cc443007127e612d962e93e70364ade44e5878e2c3a1f7c4e507dd27ae2cd95fc93cf1cbca6c43538e5e0d4a2cbc5972c55278638e950093b31d649e7464b8eba192a4e8c7432d65042e3ae810a93871d64b9549b58e425a424d7c75d2e5126a638c915893470edcb66499f889e4a9a4cdc0592b6d045639781148f8b1cfc3e2498f8036114413b9298819b039c066498988d620f24c0d2572306)))) (q (q (ReplayFast.packedGroup 6 0x4ec07d8e2f0a113ed607d95d102764ef428484df088e4f942024ebb82761acc0e480f72ba23aea7c3d02907a643f279dcf2f1e070f4c7a64ebb82764ef4284871309be111c396840482bf04ec39783310d66057c35b8f031f0e06740d981b527f21c4c1338f3b1f6a3aec825c103209662a27c3cf030b26057c35b86b31f0e1ed48614f879e06164c09d83310d66413c7c381a9309a3fb47a08ebf1f764286bda98ce9f0f3e1c829cfed07a6428a7c3c6b3218e3c0e781815f0d6e1acc96690c280e3014c0384f0382760cc43598f0301f6414c7a090cf1f0e06c40cd8ebf1f7603840818095025a1fdc3f095f31c5e42da829d0531e0704ec19886b31e063fb47a090cf01ca055c09787f70fc216b4864844d2ab63afc0598093099a03c47824f038d663c0a002c43d025e206c3fb80051b2141be35b82fd1d9662a46d950538d663cfc7c3504f82761cbc0de8ebd0e264fe27f5c43705d5046608c814c84cf03ec1334fb9875261327c3d3f90e261cbc09d8dc725693c0e7818f3f87521ed2781d3f90e263c0a133c4cd1c5e099a2fec5f7239e17f2781c13b0e5e0724aae850e82bf0e940af8feb07a6428275ed55b2aba099e226850c82bf04ec19886b3209e3cfc0af81b1033606d475e8fb9219a03840818095025a1fdc3f096132be611b485a90c101f638ba0afc13b1e7e01649fc83510e26099c0af84151f0e3af40708c1d0126025478181cd1f71105609d872f0366371cae993bc82bf057c02c89e706a2053413391a529d2081ca838415011d413e09d8331209e3cfc82984fd0fe21f9c83790b3215d431e2c987b4a167073c0ec8fb92cda3c0a837c35d2869413e09d8f3f0662413c85781d51f0d413e1e68307214206c40cd8ebd1f725684081904b8fbe1fd40964f2d9e5a0bac7b85047ac2e1572815c4432949405e0209354a01f145c516500d98620ebc5ec5009812a0f7c1624f9f82225efa7cdc4792c521fbc4fe4f5b9eb6099412e90529eb7411c12f90789dff10cc04982c48ff71fec49a4eef82c623aa0c7c18f03a24f4c01b4ead853212d42568c589d2f0d840aa875289331c641cd84992b910036167800c983b30740594e739ce63a5c76784691d8d3a5e235846d22313a4604283669ce74454765846f227539be3cf81dd0f41398e77d84792119397633a827f0d220c0c7024e4f894e16cc45888af10ce483cbfa8752913f152c44f88b49c971c942404e458ebe09fc34896d72e993906b4f83da8f9b12b434784590b0e11f43e697b69c73235cc094e358d2a53ca719c39729ed38be22384cc9c4b134499988b4945360dc39f8a29122127862a589e09c471c848f54e2182d603ec4a34e1f8512170c342866c86871cbc1a14e118b0a58c2705c4db0ab21432702c75d096a115c35e88d5241e5fdc1b5401b80aa006a6fec44728ed37e638087130a0d37de332865d093937d60b1826b11d6094c8ae96850bed206e01e9592802f206c434801690e303dcb5147e590e21f926f9c2e52b8125de18f83950e4225da6f8c867166d23961d8839511c9373e3588dce9bd7085c1294de7863e0c845954de58b1a45f432c959a9bc316c47e2490f8196243a6efc5b11eb93776077808e9bb73d7479785b11ebd376634697c89baf0164136808e9b9f034499a4dcda81a2c7267bccf72f452bae348868f0d162baa296c52d2279343e3a28d0e9b97504c6e4c4b5095a2fe26d9cfb11f8a1adc7e64d9f896a31226b3c65b0ca663026afc2d30e49332639f835e9983250c4cc8a0b149d32065c6831d16592cfe5cf831d167d317e22b85850acd1dae31f86e90ed6158a415c82b06112f9e39083992eb52dd63998b3696e7180459b4b698e325cea587c54b11010e0613f83bf0701290e2cf8ffc9347061cacd48f3863e0e541be48e38b1616fa43ec5b710fa1dca429c6b327311b8e2c488e287171c5428383f10029063e196818f071517b634b85ec8d13282425a8a8c8ba719d425a86c08b7f0edc39f83970642268cb4588ff2a3d132622b84c889eb022c9d84389836a6182191cfa108d63a6a116c9730dbd006611685bf0b261a2400c88531926313c1918a9d072a2e2c1c9871309ea2a6c1148a6901724c7c92588ad0b061b8c0c18cb7037e129c0ff85b6864700644298593045a1a24649931f11460e2427985d306464ea45c545d38032214c2c9822d0d12324c98f88a30b7e313c1c4858f25ea133c68488f30ba62e2a4ecc3a527f123ce2c9822d0d12324c68486790032214c98f88a9108e22942df8c4f153a13d42c18bf723aa479c32489d91b6632da344c8530b7e00641c4822d09e6133c2c188f3161e0e5c2b48c810cee290c3444b0f981230ec523c71f25e1290e38984f50b0608b400c8853099e0e9454d856929ee28243718c5c93b31c4c1d2897b8dc62a6a479d3a90d12628c2b446899812352c5a88721063e1a22471c3970ad1214e2df8019071208b42c7859309e6133c2c18cf51862214c5b88bd906422764c044853899e1c84b9b8bd88dc708a46bb8a688d13192c3b846438cea12d4c08432390ce0c8a2dfc713152d15a633d94f5263d0c8eb778d1a803308b426d8bcd0b1e08b426d8cc118d6115c5248a43148e164c66c838925ea13b427984f5099e160c3218b690d12241447f924b0ad205cc3718c2511e60c8c190817502ee) (q (ReplayFast.packedGroup 6 0x4f542258eefad720dbc03a81709ddb0e9454d4ed9800a3aee2198df582de539a498c07506dd18c6971871f28ad10ce1d28432882b24c43184307860e18b420a916e860f1aac1834d039e823e2475f91551e09276688d912d1e3644f476883df1dfd24c6355972688671acc002843302760d441398451240a18da219c43310431c4c4ec47e39a2a1a0e1148a6888671acc002813b27aa1edc1d28350882b01dc2008c40860f1c1c225972718820f8c20093610bfd01be3598f3f00dd02ae3b186a70156340a113c0ab14d1057e14a930d05e901be002806f0d66431c08e83f30d061ed208ec13b277a142438987b7153501be7dc800502761acc9fc83510e26431c09d872f00cb1edc287400585fa04ec198882100de03346d9800500ca1adc7ae8103025a1fdc3f0906e80cb0cc4769904b1ec90016410806f05fa03346d9815f000a05ac09d8331036606c407984330d6e09947ae803d020604b43fb881700ca3e840a8811d044e09c447587e32245089e8778f5d0e5e2a6c776903c823b10cc35b813b019a20847ae80651f42013c01e826500de0bf46d98331226a10f4183917880cb0cc421986b7027603344108f5d00de0bf46d98103025a1fdc40b8005036206cc079815f00ae089c0328271023a1052032d0ef1eba2a6c0328df5207910ce00280f3036206cc410806f05fa03346d9815f02d604ec1988f65020604b43fb881710ca3aec219913f01d245347d68eef04e223ac897842d12620bac88e825d08923b62777d0fd1eca1cbc54d90451ddb1c4cad58dc71db3297498544339d760cc409d8821019a3d9403782fd1b66040c09687f710ca205c00280f3036206cc0af816b00ae3b648a684331dda09c4ae98eef089244bc498911c9ddb43f47b28a9b00ca41146fac3272b5637d49854433885210b4219804514ba44bc88e82710a5e579403296849db32084066913e9d7720840668005036644fc8a685ab22911f8e18380708c27016c21f808e844f05acaa193bc80df057c002816b104204ec0ce8199019a089c35b82651eba3b2c07081cb1f420bac60e84290862184c049912300de3c4402d903d01da09c4047422786623b4c7b280e1227e453423680b70fbe1fd450081cb1f59001641082fd02760cc400280cd235e03943f18db3044e070427b8f2b0d6e09947ae8ecb222a055c77642279042033417e87e31b6646bc072815f02760cc475d86b704ca3d74c6787f10fee1f9c40b8ed9069240f47968fa105d6184c1134f2d86060f444f9910503d63c4276cc821019a46bc76c8ebba35e3e1c0de8f2c8fc7208406691af01ca00140af813b06623cec3f186b704ca3d747658157025e1fdc40b8f6d069240f411380071d753db609d8f5d02ae3b2c13280e50662072427b91151ddb001c21b881a8fc746bc1988eed06921f8a79dc821019a06947764f2da27e16bc8a647e381ca3b4c7b28157060a001c40d87e320893bb677691ae9adb37ac8d28a9a92f709c454d40cd8d664b32002c97b0b26033441082fd02760cc435987b5235e03946b68db3000a3cae76990a11ec935b641086b3019a25ec2c987b5235e039409d83311ada001635b82651eba3b2c89a8157000935b64bd81a90d66164c3da8f8692f720844bd80cd02763ee40e440cd904203348d78d6d037a3bb67c38ed98d6e0f4c8774d6d904203344bdd1af1e561adc89a85ad2275033635990c7019a04ec3598f3f0385033609d81a7034a027c9de84df09c23c0c06682650d6e4ef426d813b251e1424af2882102be0cc44bd8ed91ada10c47768f6d060e0baa776c03d04ca03940ab93aa9adb35b488f40cd90423bb49de84db02764a3c28495e502be0cc44bd80cc9e573cac2d785b122853cae89c85ad22653b6679583d31e8d03367968f3b007a3b640ab87f7060a0f4c87680cd21c93cee1e98f4a9e07016480e4eed81ca03a480c4821874a208276ec12f140205647d24ed9825e28040ac8fa29d77184c40d4ea9809a3b72753c0db01c23a1a6dfcf5f0b5a3d824bdc1610231208609d872f0d66130c41080fb04ce1334389807912f5208675d86b30b2604ec19890c1037e208422684f7099a035407887b51b7e3cec7538ea904ca3dcc7f590069d4f00f40ab8f87025e09943fb853b239a10dc7638f9922aa3c326dfc1e114fe40147798d5f1d5520868608ebb0d66130c09d833120223a9c76c8ef127aa38bc06a80f11dda20847978dbf20493bc638290b900313bb60728f03007a055c09787f71f0e099429d91cd087a3b347d291551e293b66808813b218206fc3598ebb09ea130c19881e11fae00649ea8e2f01aa03c453f8f2f2052099429d901f1d56056421e881a9d4f404409d90c10d66130c198849309163a9c76c88211e5e3aa48908dbe9d533dc47788ea901b6455276cc0e51e0600f40ab812f0fee1f8476c8ed331c63c7276cc2650a7601c48e6843d224d3a9e09d81e3037d36fe1328dbf1dda3b6421e82ea9b7f09940268dbf087a3a9c7b791558126307280ecc41006e083c54d50119d761acc8634fd783c2584408c4dbf9fae04bc3fb91cd1b7e036c7434fd782b205447b74f2d9fae4074808842f1e59448606d8ef2a1833aec359872f02763af400c955b08825d5c3898a9b00f24694859c219017229a275dc6b31d7603ecae890b2a16b3d948238faca167) (ReplayFast.packedGroup 6 0x1acc1f28349037e0a6c28687050032595418c822900e6060c534429b8d660a6c98496e50965137e6ef8f5e855716c4884429b896609d4a2182c707e2005403284f3060e04ec25983e5004208bc000872f06620aac38a8331058e0aac29d83f1002a3a1c13a836f0466022c0a781072bda3cfc14d86af0d561d3428984df1d321c9476b44df8bfa390c3058fac87cb008409d8eec855735c46a18d571cda137c76e4021860e08bc259800100ca163c09d86b30e1a1c1c3888713067a0cfc9ea802100df112c13a8eee80433a1c13a86b306de0084b7d93e502c257a4984806f0cda041c2a189732caa0aaa183c22f096609d400080650b1e04ec39786b3037a47c441080b90e264f5475e83070e261c1c3598275055247c49f283e506de041c04581610a864dccaf68d6d2ce23b64155c5a90a59089e38782ab0452089a410c1bd05522a6a3dbc6b32006372c25a84ad18a65e6c62d43e58e221d8c8f893e501720a7c15886af0cda0f94af68079188112ce359872f027612cc03281b527f21c4c133800127aa1c1c1a88f2d01f206cc2c7859306620c6490282ab020e1ed43db93731e7e279c17088211e810b86388870d00aa0b846729824904323ac29d88210bf923ae0ac90c89043208425d8eca9043038c06b8f108bfb00f4ac844b3800204ec39786b3096637f4410850c89671acc09d806512c2000411783a51e5a4fe41a881bf0e264f542fe84b31e8117f6388870d00aa03bc0528319055631041f282e089670cc409d80650002258411788eb02ae04bc3fb87e112463bac1178065000214ec198813b0d6625841d293f90e0e1c4c9ea83510f6e23ac0ab812f0fee1f8401e89230966473490281070bfa279e30590d291d7406c80f8f2f1d5623ac0ac812f0fee12d4a58497b89de27ca259c43909663c54b188ecc92c306f4154835091d7038c0738eaa8c2b3cbc7b98fd9038e4012270c6b312f5105605c81be86470b64392414d81ce3072096c15702a23da2000c6b30002113427a84cd010a0dbc00086b300ca1134a3b8005218e41ea000c4e1029a3bfc19186b300ca164c3da84e1033a06cc27b800502760cc479b8eb71b66040c09687f70fc22194000908e864701940a684e1036a04ec79693b2829b001475a806509c206d49fc870709ee04ec35980f91e5a0c649d4814d08a210544c7414d8d66019427b859309c206d409d93f90e0e3cb43da80f9063259544f38a45033a06cc30a90c302da03e44758f3f0d6605347928e991eaa40247ac414d82da0c8c2ac814d1a06076c0ec80d11b963f2c87d8377221d0c8e0b68a79208e015c3448f990646258230ac4bb2185138609d80050d66019427b93a91bba0fcc2c987b51dca3cdc1988fe102ae04bc3f9803d0c2a33e484c908f09c2412267cc16f04d60dba30acfe101ce423a305c61d0c2a182c67c4eeb9d96638c7884ee582760e947968ff91bb93b667978fd11fb23fd46a38f7280df3bcc755809300dd37760028ddd1d6b08bc83d4ddd874a04ec1a8806509ee164c19882a9309a430c7f68f4102ae04bc3fb87e11d7e56c485b4dc580aa37726cbc0d51d0e01540474001a132422c21d846b000257624c4cfb11d6e2624845481d903a365a4ecc059011d138621d98dc89bf1fc43fb87e70fc23c7c062422f8d66431c03241c786ba525a032c0650d6613847da84e100ca4f941d2813b038e4ef4284871309be1f8c54d93f902d608a41d2813b0e5e101403c8dc4838f001406689d9045e3adc09d83a5038e3cdc27081cd03963baa117c13b000a019406689d91e6e08bc270816d27ca0e943978331033203cc6d98ed9020608a40968dc50fe201543f38ee493b308bc06684e102da01949f283a502761cbc07c88eb1d6a071c0e681d11db208a46e28079005210144ec4ed9874a04ec7b64eb5874a04ec1548f6c845f0334270816d00ca4f941d2872f02760014198808d010a08bc3f18f2d05760d44389902f1e6e066452e850f1db23ec4824810703a650e49448eb489c301949f283a502761acc0e480bb09c257447b744e181720e9409d93bd0a12137c2708f03080a01e48594f6f874a04ec0e480bb00ca4f9400286b3259a3dbc7b682a908653db63978a9b06a21c4c0b7850f1b8e3db27b7cf2d08653db6b34808e9e7f3cfc89f843122453cfe21d842d225d3bae77587df0fea13f47c04f3b89fa04bc0ac8f7e9e5b09bc13a83509e571fc43fb87e70fc2581c78fc4a92c613bae77d908f2c6a4252772c16d11d63ad68478efb2c52423274fce9f01be039c75a4e9f9d3e038c7ef4e8d94da46223ecc7d91dca035c74f4e879d1a3bac07180dd1d0d3bae75280d71dd53a3606f80e701b23a3276cc089011a411c7c040178862005a75dc1531e3d3a2602a80eb011d307606c8f1092f73ab43088c528fc704ec4bd93f88fb3037c06c8e888d8347f4b2c411da04e44f42d7914a80cb1acc1d2811d1bea019235fc957135a1f6454e45d78d8218e435f44339fc20e2684a80a18b5e423a032c13b0e5e4fe41a8871300c901be7558f2f183a3dca002ced91d761c4c09d8f2b07123cac002843304f21acc8d48ebb00de001435983a500321a9c382871302762a6c11487e32caa02842eb974f2d3d0286387870b01425e1a795c0050d660e9408e4eff84f24eca75dc0051d76001421982790d66))) (q (ReplayFast.packedGroup 6 0x400cb4e8dc8865f169c10984ed038605a42ae961b09fe1acc51a8001019a01bc1e383c91fee0cba037ccc3019a509cbf08ddd00de44fa305c60b191e181c643463798a6182e6ef858718dd13b68bf844926ca05b4b0d86b3146a000410980cd22ee169c0ee94272fc201bc8778b35227d0fae502858514b50d0e572858715bd0cbe13382afa03643bc1e9908e84cf3724801892306060e548404255a0a641ea109c21304aa1acc51a85a70b3e05a42ae93652c364ddc27d850109fe03343b186b30be65144157948f2caa1abc1e4877b0e063e7c0d682671be63c0a150ceb71da61adc7654255819a1acc51a821302d2586c27d8ef126ee06b475e945104a90a7675e82558b5e430a109c2550b26182c12a84f709f2160c3598a35019a169c2cf81b504260a740f881ed248656fc066924300024ddc2a491df291e0fac62a913e8427167c51a8451123a0abc109429d8d66099e9bb85f3055e0a7435783c905f6099c0f9825302c659ea109c5a709ee13b427c87630c6e4c6c2f192430d4e1d1c8d6834304260f1c19782a08c1709543598a35000206d40de87b726ee033435981f124864c6c75e8db323be043c305881d1d6d1e763ce8f368f6f09540da86b3146a06f44108001019a13dc27c87b702c607bcb0d8db31d7a058c2ae8429019a586c9bb91df0a7635b42598c1d0c151ede12a81b50d6628d40de882100020334219d37723be340a12ac6b3019a095467c84330d5e17ca12ac0cd2d260952219d17f0892239c73742558d6628d412a86fb0e0a371c8bf879b0aba05bc219479d9eca1adc7ae4255819a5dbcb2a825503821acc261859f000203fc0668763198610cc3ce83c705720a9405c866d08ca4bf401480350eae1edc8614433819a043c2194255a6ee1acc066976f0986167cb2a80011cde05b48bf81d703ba194c353961b0892560c99182551e070fac8694ef1a276425435b914c9ddf44ecb5d90029dcb0c0c4ab858b12653b76a1194a09db31c7c9b64ebda35e3f822b4c5870ad115e626e857898df181c6374ddd89c2377275dc5ff2d3e085c8d64c558d663ab425a84ad18aa4eb462d41238e221c3c0914eb59882470a754c7370e721cd45e24961809e2582259c4b3205a098c83c490198a619cc48087729d4b1a14a9d427784ee3712661c16f198537766ee8fe69bd709a46f54ca5853e0ac433643eb994a138438583ea9d3f195433382c09d2b19649e34e698ca65e523abca691cd1150e308860718f1099e9b28266825b150c09642b588861092150c2a1056917ce9848ff70ab9099e3b196ff2eae099c2f947558eaa1b943ab46cb8d9641ca734c72b30be00da717c72b296937f65a7858716890ade2568bbc85470adc151432fa5fa0cba66dc6592e49239635989231b96400c18188e49987560c2ae4ca598a6184430386730e32330c66d88fd1949377e2c3858b18e5377685383cf213935b60b1961b0aba0234224967b1aaf586439582349a2f3f9c83a83d1214d0b2e165872499f3070415681c28c17182c7994b3598a62cd41cb8d1698a75b64b758cfa983b055c7344a618e42619a4f3c45124d523ae01e804100763a52170d61929560b82410c8eb104125860298ea8825b04b47934923895a4f1231bc4510c6e4d8c044872c91d7039474f48219d3e03a40708ea48e9b0c0c80144238936110c211472d88864a9a385d0a71f0a0d74826412382462982211c6ad093e126c22d84228c2b1abc99a460b87a23ce22a1c1571d750ffe21b85cf07fd12ce1328261053640ca008c0410fa61f7c23795f300224d521f2c09300764aaa170c5c90e290a6eaa28f5a84cf0fa420f422f8b5e40c413190cc80430164134808e800b1acc397813b000a0194000802104ce0b8411783e503a60a6a183c5b11fc10b8619880050042000403286b30e5e04ec133822f07ca0b840ce81b31e6e423c75b8fb11e76038c3fb87e1060d0f9626180f11c5e124c778850c860f12d4b09426780ca04ec39786b3060e08bc1f284b304ce130c382801903ae42e2259c22f00ca0c1c0d980210002001409d83312122423c79b8efb1d6e0564795812e87cb08bc183806502761cbc35983e504ce130c382976f00310f961178065060e06cc0108001000a04ec198908f1e6e3bec75b8f2b1e750c1e1f2822f00ca1acc17084c308ee0084000800502761cbc19884b300323af48488f371df63adc0ac8307025d12ce23b833121223f8479b8efb02b204bc3f887e701b203d4a2781e31f610f9611786b305c2130c23b80210002001409d833107ca12cc35982e128f2556a259c22f00ca1acc17084c308ee0084000800502760cc482783e59e6e3bec75b8edd060f1fc43f3960685c300140108001045e0a6e8488fe1044f16c484740a5896a12b44f6406f8d66372c2708fcd22220ddc87e4021896609d49d984b304ea0004032813b0d6608bc010805501de0c641d282e5043201bc0df80a514d24f546fe86b304ea03bc18c82e505ce510c0f3852d0c2901be17280550b1e04ec41082b121660b849ea4021800204ec39786b3060e00846fe84c328ee14341d280792cea1c2c3898a9b044e06fa010c4b304ea04ec3598021053601bc7fb83a50e5a18da037c29b045e12cc000806502761cbc359806f0a1a1c14b2a801885370c1c11784b304ea0004032813b0e5e) (q (ReplayFast.packedGroup 6 0xc362d2852b0ab6019400292790d661ed41c9830d03fe06b4861832f1e8236dca4b8f88861b1acc3da855b00ca001493c82ad1d0e340c0dd9802853b1acc3da80f50d661ed4082829d033606a408e429d80ca0a740d686b30f6a156c2ac830d0a621d2c1b6913d216a0a9c71784e0861b01942ac829d09b631142ad81ff000a49e435987b507420c3447290c2853b1acc3da8065053a0474032855b0ab237141378277000a49e427b967f21861384869429d8ab6136c2ac8961053a311418698be865f12d42568c5c845f19ccb258ae8820b1acc032844d28ed035694b877280cb1acc032810500ca03541178d33089a1accaad81b5065e06a42898d9b1a8236ec0a08d8a865f03541178d330d66113432e86650a56044ca6442d38aa21eda117c6b301aa171470c8e1681ab01940da80d483d74bac16682d31de9043e9cd877281ab01940d4877d00ca06f406a845100ca13ec0f5855b021e3cbc8238f72821f01940f580d51bea1acc2ad845109f61dec289832f021e08ba197cf811f623adc79b8757211d07ae06a80650d6614c427b83f31fda1acc06a853100ca13dc1f9852b212e0cbc0f591a2865f0354359853100ca13dc1f9852b065e425a1f9c3f32c420d2419e94810cae503a27cc3df085610421f2c7e731cd0cbe18187d8854321a42084211874a0d6a06ac065036a1acc15084c3281a11dcae880f101aa019427b84f90efa113427d955b094a160c1c985490a2606a42c9877b065e40ac108890107c90cbe261940d089a3a92150c2a10a56033433142a180ca06f43be8065054206a40da832e8efb01943598104881b237c206880284230f941088eb7211a422c3f78efa87cb3b4c897911d0fde3c72108c8eb042209941f2877d02ae3a647aa8ed70fdf27f404987ef01851df629d87d323421f043f58869018627f478643e58a763d647648f0f02ae0f923bdd5d1098603c42d181f4865f3af42898db3065e05060a981090282522c3ff475791be12d441e474d821255e216ec30305b91bd63888a3c8d6f1a343be4257a786095a35ac077126118c633b86308d17379c59f400781be001a334c673302517ce1cb96ca8bd3096ca5145978b2e1bd2272c59f09c90fbe22d83ee8a03168caa344b38d2a17a224cc0df12890e1e345943e86471d2c69142b78e5e347a10bc3232111078624d84b3093e016c672406583c201941b441e1842e06dc0f0429d8a5214c40fa41e1842e06c406690cf019a0e1c2ac855b03c21d5c087c10f1e8207ac8238f8883c3078406683870a9231bc2808757053a430c30080650d6a1acc1d0874d1246372475697410932000c15b4501819a085c39382b90ef50e1e35982170ab2556a10bc5f3035a085c0669802842f17cc0f086b3089a4ad4ae884c300e603c42d1896103ea14c408885250a5e2a14280865f0e2a03341c3821725860f2a32fc65f0cd2128a2f9c1e10ab6156406689e7040e31e486886b3256a168c29581dd03b62c2c83d85f32186023c3a697ad0d6d31e6066969298df168c24d852f03e931563a49752966b168c3a4975d03d65752585cf191d9e3bbc1638724907b4a4441e4a3581f6132a4f3c1e1038125860f9852b03f107860f081cd019a07943d041e1834a06840cd80cd12c207843d04961819a08ba49bcecf1ec23c647d48b0b11bd1f6678287251d7d1e86087907a8967126c96c86650cba127a14dc29b09651e6e2d1849a8f33025c6d0475781423f8235bc79d1b660a8440e94a108da038c6c14663a27a24dc84b45f380b20bc477281c68a87150c2f94231846238ba186c30d0616023a10bc6b1293e3a3410b82f484af53a412b832706a5182e8fc86bc8be7321463e45e182760da214ec29d1de113c607d9870886730541ca8b5c86db11448d5434781ba03a477d40018002099e06680f4845f340c35b87d88457055c0a98f22842310dc218911280df055c7a0400180de00040cf85a700de079c2cf800109fe1acc51a806f0346033410885c90b8a170c32e87032ad22cd43d08d3311b208acc6d8d328423000428084ff0d660d1c3a3821113ce4e9c3164211868e10cc066806f0002068caeb81e30e8e0ad44b0879b0f32140427f86b3146a05a40e893770aba10a410885e102763a1c1b68ddd0c1613b48a6913f1da644741178010842304ec8d2937709fe1acc51a81691aae0db40c2821105f617cc1334347800213c4280806f0ec61c540d0800109e2140427f806f02d203343b193772c3607a43d086530cc64c8c161834705c110ce03781a1000108ae7398dd11bd231e2000c6b3019a01bc00081e924864c6a000c06f0866069c000409f98822a6a000c5a7019a01bc0f4922d26ee1accaaf81d10866027c0d28181000208ac8ef8ddd21a508ae717822b0ead2cd622893628c17408c8148b350c1510ce03781d10d6628d40f38e87019a00040f18432966b3aac811846d2035239e06c80df1d1d20862c585851609071e8448f812092071c79b426784ce345a021c043227d18569218614903b05447c442af855e42623dbc6fd0e221c3c54546b781ca3a9a276c1531f110cbe7d68f810d6e3e82157d0490bce4232005c00b29d20afa006c0db0019084e1ae90b080df0cbc10980cd0d6628d427b80010b4e13b403783c90f6e17cc157406f819a1acc921931b00dd1ede1e383c91246) (ReplayFast.packedGroup 6 0x5fb231bc2b50c6d3e1e268864a9f0b1c74b9f4f7f885a4a2a2e6c71b0b993dc6068926689a716f434b84d29edf0ed41ea4f6d847e0ed418e96ce9ed31c643908b648c6f499421344458b7a18da1b2c3652e990a4624d84451d490936148824c83f3314cb76411983f604640fc4f658e0a143228ac3af0a293d6e38c874e9eb30584a624f558772632279fc7330e7a3082481d3e517fd145638c85148093615c1d980491206475c1bf45c1894a170279dcb29069e2e1a799cac3069e2c4a796c2fd2f753cae42684e09e4f1234425451586421454bb84f21a412507278fcc67069e2e8a326d17307621934bd243f38b760fca28ad737105e145441f8a249e3b0c849f04d6586423592787c72b0bb5123618e848c86ff0dfcb834d73876235ca786c72111e1131e33a84c68967102c2594f03af4e554277ac1f12f8d3bc646193f087171c0c1c54eef86425dd4664419383265d52773c5bb0e365162772c35f046e5bfc300875483ef07cc24981f69d7b1c64a9294289d5b05a43964ea78d4a0c3cb6a4dc59b8a3fa2752c6590cc21b62685cd0b2ff937166e2909e9d43239c06b8ef29d2300ec2bfccfd0f9d0f96a4b84fd076a0f943f8456d8ada15fa1c5c6fd0e221c3c1c54e8d820e08c43094e87ab0613d474884cc9bc337847d74e6f9d5616c47654e1f9c3e0a24aac452d8a5a409a70cc62b0c52023a6f9c095012e3a3a6f3c6a32c0a55926eed1050b5644326e4c15502b23c826e2c3d320ed35d607e86d51ae9370e0ac812a90bb21747f14a7f94fe42041e790889b6f1b5c3d84db3820658fcc674da1a1f60f4c84b4923abda248a6c1cf61292e3ea26b6cee701ae3a82491c10712452cfe22e84c293df27bcbd1432f810e60c217ac32f167d093612682f49aaf301c647834f1759350638c94109a6f196c17a4a298e66534c3a847818e361d4228cc8710a1103be28c80ee848313441204761b06e2e622b5c56b145103be07787610d0e1ecc3c047618ec203ba3e3c7c72dd1347e69b914a945343c47f985b121d51a0e04594848ad735b42d685af21d103be2b58d410ad603bc2af87af0d06452c0f481ef03e21674b7481c52aae110481191451f923ea478c912b0402145cb584931851600da341d023079e44322b5c56b01de16740c381c50f5e1f1caab86832b063fb42d690c890bb5b9c1e68fda8f8f57ec80f85ab203515ae3d78d3682731d9492f40ef8ad604e43d880ef21f104e62b5813910ba1f1c87b485d8ad604e43e3914b228240842d883d3226e1b5c849456b9a3e15ac1cd858b0b0e1a0c5a2456b9aae04e42b58cf510ba33b43469683122a23141c68b0506065fc463a485d82721ebc69b87c78b521a041468767030a0e3a2b5c585192615ac3d884d10b0a04e497a873d1a6e16a44988185071a217493181c3297a2b946fe8913026629b45d683b9254228a49688c7f047e1f1c3548c868ad713442c287af1926161409c8d370b520e3457283b9117a229c2b54d37a04e16b48a3456b8d020a343b3838f190a05cc229856a90434c7c45388bc8273208409c8c2f1846313c603931f114e4a7445e4139904234dc6a08d83072a04e26c1c3951b061a0c5b34d83872a360c3418b8a9b070e541d988bd114e4c7c3418b4e9a6f208469b8c2f0b0a301a69bcd371a3d35b67f885ab1fdd04e63418b6e826b04d409c80370e764e3269bc8211a6e355e65f858518d134de3d78d3719ea33c41d980030a96451c80f91090b52080410181e903de07c423b8fc71f4a507c78a4d378b0a34dc341d3bd027621743898a9b03061a0a69bc3951bf920864108d371a831ebc87c4d3790421ebc0774d23876e2e4a077d023228a0f3c2d8910d2276452c6e185a9225607a40f781f108ee3ea428b80ee9043161c69188209a6723fc8af98371725347e3d78d1e9a471ebc1cb8d1fa1ea16b47fa4d17982a129c6034d0381e24f7a52ac6c714a9321634092289863196433086de83c31d2439786ad03c12f665ec8003186131e614c8c4900062fc2637c74b30892cfe64684a719652c2e00a846f08d234da48ec65d0caa247436c4a858e660ecc18f949d22c5298e0b7927894ab1b34336482197fa162c617434390420d0a51ec6a52f561b6a4f3c451089a1b722fbc69f0c4e17da498c931191625162c38c70926316142c58cec92471a8c251490199e2610467a48eb889a597a472c451089a1b8241ec015086e10ac72b47ef87b62c6439a91628fb3346c627800317ed1df6313940c8ef7211cb23476b80aa016c24d4313a256533c835431186220c4c0474757876226d239dc315062e023a023c587008d165e0c385968ccb30ac58091d517a5198e3b9876b0ee10db62c3836c8c6f1d6c39d934f23b5011ec2b83b301826194488856324ae011a270c3b1300d0fce52a8677143e241a1b6d21124261dc2186d15f232d0a762da87c9117909de48880c0820b37a4531406587560192077cf191f523f24a34902280cb09dc03286b3020a0344077831904ea168c3da90d0820b09dc08285a3053a06a40cd80cd02390a7613b81050f361074297844300b6168c23b80650d66144c8c58c6f01f205b40da81b1035a34b44c787b5216a24dc1188c530b1618da13bc105053a14ac2ad8065000a49e435987b50ab20c3413b8dc503b609bcc0181bb09ee430c85a967f09c1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd5607485c30b8a1144af38e0c8693181467042e18ce238b402d805900ae03a42e28e7b1bc6394c6d6902c85a7170c2e289ff13ee18144fa42238b8a170c2a18c7b318a320a0fcd73107f10416384838b01d3164c07481050e1e1c0c0fc807922fe311411185a50f5d088e38780e90e0604140fc807922fe311403982230537168c26242238cce03a4082870f0e0607e403c917f188a06d432e891d151607744cd41f9a0de04162c980e9024601d4039807903f213ec2ae810504465894262422381d2048c03c81f909f601d42ae81051c5a016c02a865d0caa37dc11186dd05361e5cb728d2f1c010a6e07481f900ea01e427d855d0f5e0412111c5490b8603345338a8914323b644fd41058a2638b402d883d00ae004c039805500f2041426284771b16355472c840d1add0416716805b00b2170c11180051eae0412111c079123a38b402d80590b8a414a0fcc1f904463584074904b0446368c091422381d219c4716805b00b2015c2e28e751b1637a48078e5883f303a411181a32ace015402b97650f5d048e716805b00ae1c0c38785c30b8a31149169553147228ac51686051d0103a62c980e903f2048c6b08e828247048c0d780e9024613ecac441f983f2199c32a812303760b020fcc1b9024707e4091829b036a0d54a3c88d083f307e4333865505820a6e0d9812283f306d4091c123053607e41aa8d8f03f10a6e0fc82d30fb607e409182a719960b4c0d48d2701d2005402083f131aa0a6c187988d1afa37546d2801d1b363652169c1f9074a2362091c711034e07e415481bd1a4e2a6cadd81230446044c210883d05a60c3c5318d7d1b4a370400e8d9b0bfa3572169c0e919960a6e3da8e8283f3199c32a829b05820a6cc4081f90cba19540d382d304e2332c05c80bb0246088c02289e70f690b4e3338655057a0a6e1a481bd1b6206a438786550cba18cc0fc87790f6a1b7400a83f10e06199c38485c30dfa0e9415f82e106b6232414d808d04464ddc262851308ee1b4c08982d28da720f471b8d210da636348268d588da700540208d9b0fa61f043ef88692b4627f46c94349837a1954319866706920afa319c5c30b8a1b4c139863308a2088a369c6d331021c4454d957e8da7199c32a81bd208a0afa0fcce8301d303a40fc86d319963582369cda71c2d07e60fc81b3035e06743db435586aa63620fcc5931b4e34946a280e90da607e4b018e008da7170c2e298af0da6559a6d3c0e920ee363e13a8ff904452366531822283f319742e186550b8a172436c8e291b763a140fc95671c7a0e5cab488d91bd20f6a692c59301d23494697c1bb054e06f40d48d27002a0fc4c6a8e170f6a62346ea906b1b1e34ba6cad2a91b29363e00a83f11b4a363cabe8d9b0931349ec5782229a4b03a413a8ff9209534866938d251a42007460e421181fa113460040e981d20844333865503720b026d1d6031bda36a46d183cd1b4d353e13c9450842306ec074c59301d20844545c6670caa06cc1604211836a03a6111821101d2405474f80b91ba103a63da821131022a2c32a865d0db608441119569107a39c474f80bb034e5744ad480e91ba6353a545c2110446170c2e284512bce6202108cdef044608440d481bd04461c0c32e870f0e221c2432a86fd0f6a1b7480a88eb151508460de8db1035255a441e85c31ac608446e98e371a9d37be111845130d209cc0de8d629bdb37b470d8deea0ef059cb724e3d879e38f26cacd951a5d37560288dd4a0eb09d4a2843eb87d6161c2c589f0a0df1c3c37e801507e250623dbc7030e12076c0eb87b6a0d7384c12f8dd49c0338046d24dd1834e048a082c01507e2170c2e28dd10209414e6f48a72a09f11342628d0300e6341a826cc1d1b49366e0ab8d5c9a9f36ec6b78c1d1b3510866a784211c6d412e0dd8222869300541f887030e1e1c242e186fd04e20d241704e1b9bda0f4c70d4db1803a368c0708d269b2b0054ad095b11b2903a600e8db101d2368a6a7c053009a353a822c3a52ad940ce13983529ab71ac46ad503180f201cc266502d8bce28b2814c43d2cf1405632e8655202928f6aa48a3ca04b13749ce8fe29eff11e47bf42ab855644127dcc7191f7140763978707298940562959014a03329a4285501593ce58026f0cde11f8d00b6016802300560a3c69550138882555a808d06104263e5a7f9d3511fe5402687c90f50b5643ba6eec6e1290e1b7a51acddd221112462488a349aaf355c64950038dbe1b8434f863288974ee422585089ecb1bec7b2449d9cd23a5424e4fff8e66540c3a94ff3a02a3cbc7798f7326ba10348094ea184be01c215cc7390571239e4738ea11d553e6e7cd908e83d707ac844904905b23bea737ce6f1d993e6e8468efb21163e6c7d8465b8cb64b3a799c4db0a1d2c5e58b8f3315ad0ae639a8bea854b0a9415c866c8dff1bec37f854085eb372c1d982f49fe30b1c1e54fef876e1cfc95192369eab0ecc7aa4feb84d645727f3c4db2fae5d1a7f1c4dd0a153e3e87985171f1d3f7e22092b49fb7167c7ecc7b524e93db63a186971ed93f5e1e5910e9fa31ccc18f83b32f1e3ffa619c4b518650c3625685b7115e22b4907830c9c73478c31f8e389f73181cbdb91fb0cd13ed6256889e8f7f4c3c3df88ef0c7e60827d6c601080e5d5c1ed477b877e1decc034fa3894e) (ReplayFast.packedGroup 6 0x85c75b4c33810a02340448a5d20923ec467981ad03623cdc75b8095212e20447c081db03ba3bec84480d7186533ce4088f8104e240bc042808d01122974824908119e6351c79b4cf383560022665d4950c0a104240bc2bb1cd23a5470f481183ae425a315c44f1bad14960468259083e0f7480b448788ee513a207c48b26dd0a960f381e91df6422453f81a507ca3ada151d6850a4a15b212ac255090e425a12acdff088e11dc2f882a5054619c4840902f051618ac0838405211a0f744088089029e04dc79b8333025e1fc43fb8869102e56ac82482510bca103c217909102da05bc12a4811888e101401480f72f76251c83d462b9bfe03dc223867105160a8c81782a5210217c423b97bb0b965ee4315989f209217a440887e71996492474480571df63e046a38f370356067c7f08fb101b2513a665c44700ea34d46ff82a3205e0a948408ccb1e6e351c7c0816104a9332e6ff82a502ce0952008c6810021296613c8a58994b01749488e10852312fc14849598b76343a486c9591dbd0c5607e890d062a5742642c5b1218906261968189267d320e8b48c8e98db001414c4c6b8e7e5f92633cdcd1649318e1bb8d4898c304241ae813e98670d746a695e097f71144047827930452f6611f906c9747152c14c4b4392ba0f5a585d39f166d2b7602b92f2861309840728309295a578a542c39704fe35fc37386eb135e3caa52ac0051805232e1cd872125060f5431c951910ad0ea64658c6b14aa1cbc5428c6907525f4a542cadd0ed25b045424add9e3e47245fd4a55a2d22b74635974518d22fec54286af07922e8c52a8c6695bb2b7478f8bfa95bb2d0c8b48c6907421c841cd934b248e2b741d68ba32d361a6c9158c652506244c34082fd106e5cb4b5e48cb9196319a542ca8518d12a2e8c192571b021382542cbfb15ba2e8c6338a67872e09fc8f3917310aa211c48583b12ee260b45b448cb9196299cba28bfa9197232c5428bfa91970f1c46583a330c52a168b48a6798d2299c56e86af07922e8c52ac3af14a9299e63483970e320ec45d18739064220bc6b296b5141620fc6328c6118c60d7c31096f694ab0e5c38c8739064220bc41f8857051247a41af4a51914e4c7a4fac587072e4c4c2b149e789a251624cdc67311f91ede7e787b692ff1c747ff493186422a7a3dbcf550f6d2476147893091d70554080949891b31c64a9347158cf61c52464c4511d4a33fa24fc6a3093d22fe33d867718f520f62058e248fb71cbcb6345c58d021712016c67d00591ede56283af15b11e0e33d867718d91dee1d98d228447088c54b47799f3e470a38ac64d11fd1c461cb839b16711c3e7c790e28e132c141818cec8e07136cba344b38e8212ca016c27b0b850046008802c8d87004436146fd80224072152c01105491bd60088f588da7004465246ab8022295209cc011027119c60088c848cdb0044a6242a380220a8a055c0110155057e008815e8ccf0044528465d802234aa32ac01124a518ce00897728c5b0044afa45f180225aaa177c01105dd12560088494823f004408f45c98022482a29ac0110a69171e008940e8237004408d4115802204522bbc0110aed171600891b88b870044336456d80221c522a8c4cf27150fe61fc829888230f7c208454397b233ca295c6a52f410056340828d00291086390871f168d0ffe1a78c0287f333bc5e9834f18550e3e624921518210e2ea3c933c86ab1ccc3a84349872a3f42170c58518650b4e34d877a858b342c24d4049872e01220c9c59d03250afe2b692588573379c37041df81ae077a150c3972301011e1cb8046849b0e5454242238d021bd20c7c7330571028e05196f082471aac12641138b1247cc93186e508ae1bbc4bf8562820b161472740ff8e723a5a074c6751c09024607083fe80db07740c740158ece0e3a009c3971ae50046074801101fe06ac68e401181d21714008805900b638b40098db52c8a332c53d858b13ed004e0098011002a048c039807901d21c24169838b245a01b414d8b0a80db03a4008801301fe067c665927f07d5004e00882e10026144c9164015802a004200ec47709890056716807500ee0dbc70940139c5a016c41e80570026016402580e9002a01046c28de31ca639ec0a9825f07be179c15087c08023007403680e91a720b1400880ff020a005432a86fd022611bc0488d3d0f0623ac6834113803a01b407480ff02760414ad980e901fe4a542898015209e341c23b84930aa2573c72a40918b8617142c5858519e20d24674406d858a004407480ff027604140b486010cba195400e8b0b04461b7493c83551b4900762e485c701d218cc07f4011858a041407480150b92171c07f82bf252a10846dc801d026600dc04885431a7e11bc05a87df10be01b47428e81117e55a42958dfb107a55d4728801080db0054036815307f236241ef81131cad150e2e485c70a85108608282bf0b861714c57862d0be262b215fc10501d203fc16286670caa17242e384211b7262bcc4d8273026600dc05c82be884310842d78e648843170c2e284512bce0d562d78e08858b03a408280ff0b92171c162842106aa18ce0998543817200da210c0e9117e39f21aac0e901fe358cac78e0c858b0054074810501fe0d5473d84370b92171c72f8133006e024473c95691ca60f7c16280b91a75)) (q (ReplayFast.packedGroup 6 0x5d1459d42a581da2cec3c68952845b229448a8a4b0ac503b60769169170d03b61cb80ed1556021c5b68587164e47544278847114e242c33140ed81da021c5b6974102732d942b48b4c81db1da43d74087810e2e1c3d787b509ca2cec5a683970b162c9ca0e890711fe220c8b991e723aa09ec5558139301a5d045ad874716ca18bc5be40878b224efa042c0ed01f213043518085010e377420e822c84ab0aac802424788022472121d21f281a0cbc6eb422787fe323210bc501243e5034193935a83f753343b741cd8c023cb20e3c6b51e0905be3fd8128827f2804a46851081430c6400e406980a24cc2026d243056900e62269556803b013477d8cff009a3bec09f908f01e200e47f080691d6e037c00e87dd014242440e68f8102a6013c0848d87211a10bcae38803212e07c42498a7f2f4e426403d81fa827f02848488039060d01a6050909100723f84113804d1df601a40509091039a3e0428b8d87211901a6050909100723f84113804d1df601a4401886301d6071c6c3908b211a27f423b958b1e06130a034c1cd1f0200e409f8fe0803b07347c080391fc21ffc00e8069027f237c3a682551e6d01a60e68f810142424401c8fe1009a3bec28b908d1b0e089a00ec01d0072090a00ec0391fc23adc3ff81cd1f02013477d801d212e079c0f88fb1211229fc0348095075e514412340a180723f840e68f8102a6013477d816f0142425484b81e703e23ec48448109042e1ffc09f82a51d6e025453f83af0376091e6a482471019085e01c8fe102de028484a82170372085c3ee804d1df600e47f0816f211e425c0f384ff1311085e3f9804d1df600e47f0909703ce085c7d842a580723f840268efb02de425c0f880a1212a06f453f416f8072013477d801d003605bc121c7a1009a3bec0f8909683f70acc81741cd848601360268fb1039a07a484b41cd809a3ec40e68f8103c6425a0e6c04d1f6200e47f080bd027a07ec53f81a1054a3cda026c1cd027601320e6c04d057241ea061c3450ad9013615780971e6e040c0268f81039a1fc4404909702f207bcc35404d9e6e040c01c8fe1012e036412387eb101a030c0bc804d2b321ffa026c2af04fe1a740b980bd007204f40f983ad02063f840ab803d012e0364026874d00d21d141909697319e1fdcb67851308ee08e411e91cd0f7a10a420483dd083e4232159c2b318650bd63fa95e2855f41ec01c8fe113e60abc09d82b982ce00741b342af8fd6091e3fa81cd8072085c7f0412382ce456a034c15328a500e64088f81212e07440ed81dd1f623bec8448097024641241ae80390fd61fa4400880b2b5a3cdc63181ad210100e64088f81212e076c0e88fb103ba422401c8123209201a4848816d1df60b6428995bd068e57dc847406986ba3bec16c851302aa145c630908d100a200c41187ed2b7a01a41a38247211e1794a3d41238072144c4088f81212e07440ee908903b600740e68615055e00d414b8123042a49dc6e78427211a145c84884f105ea423a157c1cd212e076c0ee907b1fd64ffa0e6d09703a20774844801d20f6093c9e1829724861eda01cd09703a23ec44088f8102120734848805d0ffe0abc84781db1df6200c3f68097068e030c2538038855f425c0ee908903b63bec15c82af00b20e22157c2af003a34d2157c8111f02425c0e88fb102120734848805d1006218c0ed8efb012e013c00e8429089e111c220908b211a01041ef84110f7a1794157820904a50ae64088f81212e07447d88109039a424402e880310c61fb43ff87f303b63bec04b804f003a10ec214844f088e1104845908d00820f7c20887bd0bca0abc1048251058e639c15c8eb68877425c2d195ee839b20447c0909703a2077484481db1df600740b687c1039a03ec21d41cda12e07440ed87c1003a073402d8d34839b425c0ed908f068e20447c081d11df642347cd81cd085a103467947c1889a11242218f9a88772764047904905e20b647034389a0920bc416c893e80731f743f982b91d6e58c401c42b9835612e479b4217abc63cda01cc0391df50736731803983b6425a00ed07b039a3f8400e8217211e09e401c8271205e0214046808914ba41241c482590572055c0dc8f368573039c01f80510f9e204c0dc81bd1e6e56ac8404217803a0234aab907b010a023410b84cc84ab067c7d842178d4655820e3c8712aba1a8c12a4039a13210ec21b8431211e422c84688712aba0f8c15c401da0f607347f08271205e00fc042808d01122974824805104f2426475b8039038e425c0f781e903e23e047d88efb003a10ec21e84370862423c848908b211a149c207401d81be0964042808d0f82589c3f3908f003a581a0e3cfe102a63e040f79096807307347f08eb704e240bc01f8085011a022452e9049041609e412c908900723bec0e382171f01071e12c8085011a022452e827904e240bc824820b007e07347f08eb7211200e477d80df2132054c0e390912b8a200c6308cff9f62079c84b41c782a604f475b80df04f24264042808d01122974824827104b2071c817803f00a213fc84584370f9e204cb3b4cf389fe3cda619d5a31d6d090e77d821783da425a01cc0df2092014484c809305b257843f5881f298e090c1ae85e5055e3e0401c909102b65f620e6c085011a022452e9049186607340cc81cf1df6) (q (ReplayFast.packedGroup 6 0xffc123c54b263e1614451924b112622b45cb9460832702ac0c8d169068d02aea858089158602ac3a487310e0a064c2d3808917962eb45f981910a96224c1238585228e452c93484fb292e3d8a0c9c0890e922f2c5d687050f26064444980890e925d145ce87310b4e064a123d32b17ad064e5f98bcb0a960ec49958bd70b0a442c883926909f6525c7a84191975a228c98f83fe815702ac2d380890d5a1d8c91895cd24c20eb45ce8ac317e6613c5f48bad0ebe09fc2de869703222f8438d86050cf2091c594872f03260b6c3eb845717ae13745c087bb0ad90b6e8f1886730864c3c3a78407179615249db41938112213442584d310ce2f5c98781931795091e58595ca83232b0c5f98b9d0e5606442b682471652572c38e87891096086c4338b732c75091e33e89ad064e0ca432e8247275106462de8b9d0ebe26b426784db17960e240b88b2881571ab43a380ab0cfa188416d85f88157169c9c387a901122eb45f9874717c21c6c0558bd7032218943be841d281a136caea853d2cce058c487419181122f2c98f8191114502263b4808908325d145588397023e2acc55b8569090a137455c4485956615a4a728ab888331da415bc347042f0f247b841e5930223bc8b2411f8ed20d1cba280892e822ac42d3974115821c641cb9611075a249c3a4876309b6290c55c858716d2241c48288ff1216230c41b8867249645cc3e5837f023e171c18d8ce506fa09ec338411fac220eb449287490a222a7c1be92d70c920f541eb806b066e03941308abd183a1834a904089868e5d140449611075a047c0f282b714862c8410b9404856f1d24b0883ad0ec6171c18d819317aa1c641cb81fb042f19ec5d241938ec61d242e383270b4e136c62296110af20adc0c984f707dd07965218b92823f161c08f8b9b03ca50a49e4841883cb169c5cd87192c220eb426d8749058e1d643568763120a242c43387cb03ca2c641cd83d507ae039417f806b07b6085cb2986670e562e52035d40d00d618042a48754842f2c64433883713161c0418d8217066e0f6c3f793d70aa61364c1341e5920a219c48388c30e32136c62282c70e5e171c10b8ce507b61a5ca908605172a19f42e18b8d04f619ec269411f8b0e58441d689b504fe136c3a4851308ee1d8c1cb81e5285223fc8b9837d06361bc42e386670e562c8c08f8b2518ce01ac30085491d7907964da80870b8e0c6cc038847121650745d54089ae8a02240f28419090a4becbbb4485872e2e4220cc397171907962d39745068e02240f28419179215a45d544198b0e0ec44da827f2852241447f89091126492c8b987c906fa0c6c3788215163e04ec4828867120e0b1c1d4867b09a62f143a3841924fa53a477644198c0218843c08bc2842b152ca3088cf0b66101c22984a5307d07965c8856917190226ba2808914862f545c98bc117a23aa41d883970a9607943008605179e2e949f2867b280a2c820f2cebd0b162e92044c347058e5d140558b9317820e5c5ea871901121804310930f2e262f3a044c3470d020d1c2d39745058e02ac5c980890e8e49f4a748397288e0eb435689c90dba177c5e7419190ce34a2044c2c70e8e49f4a7485a701562f545e0854b072e511c1d693870d9a27243c18ba5280a57242c58b2112121cbc3e480888157169ca2393870e8e1d8c22e858103ca064424f89eb0da21b34355841924fa0854055411fa5c6241c46186770d2e181426986312b9e5c3a044c7470b4e1d8c25286d10d9a16e493e975703fe1064242848f0d5608542bd80890cda07d408f80aa883f60543b843478b4e3f6421d9745083e311c5f783212d122c442d382990f6a4e1c68689d114164f8468083470c024f9220fca43083e5d1421d8c2b1806611c60f89d50ad24bc4388871f02e230d220fc43b0b4e15cc20f8577148616442c589448b230e5c8ea884712165ad41d889b5283a2d2c0b88c7a8aef15cc1cb843b0b4e15dc5e985790b022ea42c18173283a4824b88457788760e5c3da92c3178e15a45d44573887661e458086ad072e2b842d3856915f21ed48e84511863e24c221dc7b50b4e03d2213c72f188215b220fd0310ed510262c38f8687ff53945eb43dd8ad22c0a1e2d3771ff10d9633a84b506ca572a1c4d1650e3a1cdc47788e113c20c7c5ce435d8396066c38742b394860aca1a3c39517050ace1a28347072a0aca1a3c18717020d1459e8c15068e290c62743478b1e05f461193111226219c8b28c4a868b0e6c1cb8a433146352ca7e8b2f05ae0cbe38c8086860f1a3c22a84a909010b5e33d86990eb2162c98b890711fe21e4441915f19524bb492087870e4a0b5c37688c68573628cc5242b5b1462e2a159cb8b1e762cf2157cd4b169d04e64be839712c5021e04380ed170e1e3445040ed81da2cec1cb813916da061c3bb8b4d283a23fc8af9173055e2e242cf97e6855f03b4c1a8b3a827303b459d8b4d02721b8c5b24139810e04e45c492c316b62d3433d80ed16765d045428aaa827303b40238b3a81db021c3c6897901da2aac2b98b8924b60f1490e857707260e8c3a48b6d02722e1a152c5830c8903b6ba28b890d360ee49388b8701da2db49498b4c81db49b44889257169a162c4bc941d0726163c6984087855e1e140768b3b010e2db44bc8b4d054a2e1c3d6921704462d6a157cb8901da) (ReplayFast.packedGroup 6 0x84c25586b3009600f40a88a01221e1fc43fb87e710da3a848e6944f097a444412e8fc10b1619ec00e910d1a821b142b8849a83f3053411d910500b644042168055038e037402c906100ae3e5c10984ab0d66012c0fc950508d23d4c01e81510a3612f47bf888904ba096c3ee801d207658c41548ec48a3701540e380dd221e146c3f5944f1f82162c949910d0ae2293c711896a8a37015cb0a8f9688d3053411d910500b644042168055038e12ac35982eb08d243fc27f850514690bae06e84bd110e22243f387dd289e58c47e0819f1d8907e601480791eae40ec0fc840521fd07e602c906104b6016c880842d00aa071c06e80571f2e0f7c1758f5308d207e425e446988d211ac88681b91d890bae21680dd05d5084e255814d0476520c02a805b14425ff4098851b135a016483080571f2e01d403b836f0425146e4ab83b51359140602a81c700b6015c6078f9c88b7441423c9100829b08ec22d814d0956520c510445187b6263411f892e858b01540e3805b00b2418c23c9066829b016c11d8055058a116c28d8a2322ea071c02b81dd03d24d740a6857b0a26166452f858708a2140423c8fa11f8a025c3a681090ffe1f744058179072e43bc0de8eea8a032a5438c805b224616c4280457b94922a5438c854b0a01146e521823b11b608ec22d851a8af315e44d2451b9a2a1a843b18759004600a4232851b147228341d48a27145a1c6422a867b30fa241cb84827b0d02170a28dcd150ed2015402d802d13fe27b44f889f70e6e45d4205912303ba0fac9ae85b11c4900b6011802908ca345402d802d1422293c20584a7224500b63508d150ec64bec9789235143a29dc373871f114a1a544e1802d14d5116e162823b00b601543b597fd08ba116c2d38a951412297c97d85a31491116e3b594830b4e2a72162c23b00aa0eb402d845b0ed65ff4229845d29060b1454888fb1222483c52d83eb119e168c52042c5875a015402d82c50c025ff422e86a3093623ec399871929c1126e52b89ff23e6476c3c5873110d5116e11d94830476126c22d451188f2179c83344ab8476126e02a81c700b61ad424d4225844a52444fc449ba18611e485e445b875a287447d891124ae288450e871908b64c544f6445b9442162c4f6445180aa071c02d805722563ea489d8fc9204611e4a34423b89361da43d784510b3e08ea204cee90e420c74204423b88a21e5c68a849b0ed2016402580570f6a1acc28886b50b4a116c48f8a7714ae28e44d28a1d0b0e1d04205870b256622d471284af095608ec45288a70a9a1f444618909115615d49ca861e88b7114424d85110b4a1e5c35a8d15248e15e4754845b06420f6c4e089bf0a3626e22bccea9132e264c4ce89990a37102c2a585871c49116e38c875900b2015c385845b137228442b08a0c88b7116c1d783db1382225c4df45118b4e1142280ca2326da282224dc451093645a43d78d1514f6167c52d85a50b4e2904510854b1102129c50243bf94be27041df894289a7016402a86a505f5127633a805b00aa21e446284732fe202c417e849c893745a4548445b80b6015485284791df9114602a805b093611448b48a2129f24c8450684d31372116c2688587132626a450e44d3804a01541e381850a35116e5218a1088a3015402d94f900ea01dca318f1306de42fc02a805b00ae24342d585b12252253c0d78ed52c6e145c85d4389869e021a050c6b300e601dc1638303014109b634797f28237116437586f713e9032e3a185ec80375034228921f04da1d2c354972709b65f340b1808f0196136cbe68163281a1d2c354972708a2487c136808f0982006ca0594c90cbe1cac22d845f0ada046c2138037065614020e6c39b072e021c6028c2113ba30b4978871f02e230da0c9c1932e8a169c01886ad0f3e1e9496192750e0e1c1439883ad29ca0e241c981cd09a6312c5898d11072a08fc043825720d9134e1c9839b072e021c1ed8ad504ae2f620e6c1cd072e0f6c24283970736134c2a583a9137e2cc40b8858b111e306a269c23f0d2e0e5c38c973f0bd623d447788c324ae4b949e486011206352a242cacb159a4bec56341cd839a2bf42a5914707bb0f1486841cd872615e41ca81cd28ca2dfc2a593f9078a451a0e6c3212da607349f0438987ba12141c485790a22134a2bcc3db047e5c521c4d2f715fa2c3458285bd09a20e24be890fa8a234754505884f199a294467444d3990e282c603448587ba1214423890b279250a41d485870a2a2ff2242c3dd0d6614448ea83db0e3212141d48bfd0a96161cbb44485890a4f2417e84d3120d144638c83432852241448588670f965cfcb528b4307ae0f542a5855304ca080c49d893d23690f76288857723aa2c4c57183dd15f515de6028c21189615a46164511909e229c2888573991e335498f8cf08a23211c485884f114e377c3b9941d0c7e0ea44678c7289a73bc4bdd448f8c425bfa242c3d5247a459a1ffc7190a96094a16dce271209094ebb3931683271ea42d392610df619fc38b40898e8e3aea018c19301121acc1a397410b4e5d7c3a386fb07921ab406893ff05121a1c1d593a306160bec8d28253058600c40d3851a8113169c0c9927501a25d0404487a905322f1c16d8bd3048e2ea216dc19329da5d7a044c5a703265d7c38280d12e8202245f98bcb175a)))) (q (q (ReplayFast.packedGroup 6 0x131468a81930059010e15e81bd19b5008e0118a5f264a2a742c38043003e129403a80a51492136c03480a10a924ef4afc90ce814b007c0118a5f264a2a74021858700b644ac02b8fa9094a145c050c9c5141101a602d80592cfa0c4c53e4043a64a2a74011801f141201a4538871f008501a60348985005a4c9454e802314be028438c8a948143282433d80190b0e007c25293170142044c4838a7d0c0221e454a96590e6a505c46c4069803e01cc03c84cd264a2a7439080690046297c0528113803e12947878a0907e21b0498b40a5a64a2a743908601152a282498b890510ce5a344d940a180b6016401680998c4217ea034c023264a007c5048043953a297c2c38a71272a23fc925890510ce01cc02c8079263e1314524921f152a29f439a93408047008c2ce8024805b40c400f4025a656008e00f807300f2131200fc05b00aa08ec016801f004600940218a2322ea12b4034859900b6448c280807500f2292428b855d226901a611d802d003e016c02a80250086288c8ba8023095a140405081c714be16a428987251d9628242c2913b037258dc7ae4043803e08ec0168023014200944ad828900aa071c02d89730c5a1a245048a5f0cea161439291710f3613445244025822608ec016801f004602840128069008612ac04c404385fa1a3402d805512e6010c1d697a3122a2314bf888a1140901a60898069047600b400f802301421da433983eb095602643588043075a350424d4099825627b2012c11300d208ec016801f0046016402a91b3026219cc012805500b20bc41d6805b1ab6071c05290672246026428889ee826308ec089828900b20154be386530262016c6ad84ab144104c6013807707561ca415e411380d208ec016801f00461a340508943126612ac25a858508ae044c49c822d12ae0eac24e4069847600b400f8023014204c4499823b005a007c0118131029a0b1402d805522ea11dc05081c7014a399c891847b00d207e62c789a280d31a3402a81c700b219842b797c72d260bf4502867300d21af20a6c0a100b6015449989ed08ba59c2098c23b005a007c01180a1095604ac2ce876a825719d4346805b00b224e425a90672246026417e86bd11a6457c91c899281331a3402c805523660bc450a83ad2442179ca6540698d1a1d6c46a88d306d6457c04c820d24725e8c8ed82490766207c143404b8c1240f2012c9f70226293a011c04b1512016c02a824500962a240128023004e00a45f6806914a627ec2538585267501a60c38de480972a340128023004e00a40258bed00d2294c9b589fa80d3011c1b689d507360614b5f897480971dac2d1876b151a0164518859d14a6011ca9789d50e4206142a389752d864f6a021c05b00aa04c4b38401f805a08ec021801f0096084c50c404b81ea169402585a50002016c02b81dd0b4e3e5c88092af2211012e000852d00d2015402b85a703e60f2402540698a5a1f1c03a805b00aa015c03b8079034e068c0f48d9705563fca021c23b005a5d1400f805b00aa071c22d805b00aa45d468a806914e627542d283c9008628c2034c05500b645d428082c5095a016c8918055038e01cc03b85a50792000418c801d255a44d2025c0a11271010e4a6877f1341007e00f8043076a2682021c01f075a345403b80790c6a0ed468a805900aa26940fc899c803f0eb400f804b12a20eb400f804b129a01a449c8d1500862522034c76b0b3616844a1893f1266050c4a8404b8262359c319401f9a2a016c02a807700f2012c0348769025618d400f894d1292181c0e3912f227e11e41a38938803f01dc68a8079025618d402a814d003e071c16c82c4829b0ec44ea412b809625441d889dc80d3012c034812b029901a6034804b1a2a00940118027005201dc03c863504b6007c1098bec803f345400f86070426285212dc05b00aa24e44ab824592e6228200fc3ad00b2015400f42138b4e1daa0fcc607003d01a60258069029b24bc05089d480d3012c034812b87622542034c04b00d23454095804380ee01e431a8042825745a453d406987622532021c05b00aa181c02181c680970eb43b181311ace1abc14485c2805b08ec02d8055029a12ac109802d009601a4b2b923f025607e409897fd141a28744c98515137107e62d3899312720eec4dc412ba5821c1c4244069a48e015402d80692ffa04c422e83bf025627a4497869b0f3609144df412b80aa016c03483b3152a1e6c97d8a4880d3288c1dc89390262359c095404b805a12ac0a6804b00d227b2095c655076626e2034c05b00aa5ff45048131077224ca025c4ab029a08ec91f85a713d900b611d814d0956084c025965703f200b4359807500b6016402a8057038e3e5c88290612202037421682eb097a3d4c445803d020205443fa80690256444419895f9216107e603a805b00aa01e44f58a0d03f22872016d65700ea01e40168a2714ae07e62ae854b221100b668a8059005a134c0fc871914ee25449e589a4805b595c02d80550cd65ff40168a0c83f3595c68a84d300b241849788997127e08fc516404b84261d64255814d0476016c02c80550096288cbfe8a0908a61174098867b14be256c54a871930fa071c71d906105aa241a025c14d047607e4025813b1ea5012e0fc8331029a08ec882805b220210b402a81c701ba016483080571f2e) (q (ReplayFast.packedGroup 6 0x2a8456a873308be2b34289867729be4ac448288ff10ce457c8ed8b732e2d124656a933723b62b24bbd83da88f7117c566847b02322b3a23dcad50e661c64289867729be4ac448288ff10ce457c8ed971708d318043a8445f95aa117c488925708cf4f24563445f95aa4cdc6d58ac888a315249b644458ce60e6ca7b442d89a21112213d319179d00be3549762805700bc01580b90141107612b91a505120af48dd8deb0fb51026147845f0b851016b1b836081d319d425a974d11aa483c181869108ae03a4917856704fa0a0426b84d919c50fae33a868d23fe12d445e8cf7232227bc453887b02b610f42ab82030ace60bc67e889887b346fc6bd82c280ab01547f4409b813609fc13e8ce280f31cbc192807930a50efe33983970762004c18183bf10ae23541ec85af2e990efe1cb8a8a8757196c15097b087134e4cbef43858f221bd21c0c39b2e264592125c69f0c4e092c9f1401b883a006a169c31f072a0b4a1aec401006d0c66190837c862b338c2b343138b0e1c643df4311a49647d217dd31f26724592175c15b11350b561d08138801b003421342c5801a2fea15fc00d06290aae006891c844700341114015801a0052108c00d04210a860068e20850f003480c425b801a3862124c00d057d04d6006813481df00340774245801a0c42120c00d0e7508ee0068eb4813f003404f406d801a01b2112c00d1c99084e006892a841b003427341cf801a263a0e3c00d128d05c60068e48829b003469a4139801a34c2098c00d1a5904ae006865c823300340b84113801a3392056c00d1801029600680ac814300345f24099801a2a62047c00d152501e60068a8e80ef003453c4075801a2342039c00d14e901a60068a6e80b700345364059801a29a201bc00d006d015e006808e80ab321485f402d9f4a3dcc2d88fa0805355ac2b384570751009e3a28408804712b443e401f8d1a182a006d169004e007c4be8023001a1e1403a805b00aa015c03b8367135a0edc3d78a910052071c7dd8f89217a1c741a78109012e27940bc83c3101a255c400869b2b8e3ffa00fc023004e007c1d98397005a01265f38388805b257c4d28721063e1ccca01401f801a008c00f805500ae01241d683b7077207cc275898d124e0a4c0164049801a009c02480690b06008c3c287af003e01cc03c858700b215f4262405980aa071c03b807506e201644e089992fbe232c82a83c3059e250a034c58b12cd012603b8075004e0dc401187850f5e016c02c8049010e257c3998719272e517482a90bd0ea225d430085e70bf625c2024c0230f0a1c841cd877111fe457c47d89dd134a00a491583c312a100b602c805500f20bec2698490804f009c01680490046007c039805900aa01e41d68f5505f6134c35884ca8093012400f807300f213143519030809300b402492f9003e01cc03c830f0999012601380230f0a0f2c024802913190126024873f064201a44ab88e3126501a6a39839712dd01264d6892708ce19ec4c8402d804e008c3c2801f00b201541d282891eaa0f2c4b7802d131a249c1cb90df20ae3c1c6db82cf20f900b6011802705121e141e58f55005301d402c805700ee1ebc1b79010804f0034b5f40259b42409a006c025001a160c00f80270052454481889b70cfe16144e095110e4e06847f14029804e0e8cc028022804f009400683eb031a27942c589b6804b00340b98023003e01cc02d805900f20ecc012802d013250844238919244200a401384cb0d5217fc398878a804f1e1402d8027009201a435f8c6f0be625dc515409982e6008c150897c80930a2418786a525f100a653d8587005100b60068583277d00a60c38a4e804b00342c193c1005200941f54029801a07441d285832782007c03a807902760724aab83eb0b2a57dca6a400d830a061c0068173004645a401489c10542296a014c02913ca22ccc1b898c80530ecc02488bd0482229c52085a300590036006819d0052073c8854029804606141db83b3131900360b9802300b6015caf58187030a0eb40069151138214fc12089be801b061c0b9800d0b26008c0508a5b0b7e2662006d5eb075a00a4006402db0b600b2014c8471232008c00f80992442293cbd1914b0052294a04cc8471232213c4538564801b57ac1d68023003e01cc02c805500ae01e404c80a1014a5a4c8348fa71e2e40840a9800d21261b5c26640a580461cfc1908384814301244b6409980460164a10896b27820e9452d83970be616fc1c09059149a08941199036805b0124510402980b6016436885fa804700a4a7c802280535d14011802d1a2a007c36b87a9005202840528113026204641e480991a2a26b4018857881330264095814d027229dc50589dc829b27945058a7a827301dc03a837100b21c6409c845120a104e66608587083d046604c807500b6016402a82f1023213ac1ae8a41137e265c51c8a67127d04c600f80a50226028403b807500520dc43d486d71a2a1e5c2d381310af226b2098c05500b20bc409583b50d9504ae4ab892f12a2145449f41138b4a2b72052c075022500a600f86d100ea0e949f280a50e2600a4089d5f70b4a518a014c02900f210149ea40a580ee01d41b793f88143007c039805b00aa01e44f584c4813304e404c839513c902661cd813880d3016c02c80988047007c03980790046) (ReplayFast.packedGroup 6 0xdac48388790cf6162c16384a7074e32a405884ab05ce0b948829067072e0ebc87782a7036a06a481e901b1f8a27e4a4d95a286d719ec20842ada2d2322c6468c5718060e5c1d98699248a244492b898125c62d2c08c8c7a80974d2c8b482fd055a012c48388ff118a457c8b9836b17f2301c339826c86d70dac339826d18ba0dd61cb983486d70c2c64983b32489012e156934b22d20c3c16382fd06d60dd41858c9318b60ecc7d19105248a44f417182e703ba245483384ab2036231415482010406012c2eb43758ce6590c0028d4b16822d443b7826d07661b94375978f11a50dae6038ee905d3001459642ada69645a41bc88d511a6495c3e182e9055a305477483fe855b21d425a8675269645a416382ad06d63c443928ca9305e162c617800505650ab625a82c721de0ab4255836b817a0c1a174d16926960de446a925708a612d47338e6b0cea0b1c174910509a611541b5837506f643bc7e282ad0352066c25581e70239134e33a83b3082232da229c6750d1a1a3c1858c170823162ca8f4379896a4d2c17e92552fe21a3460b82e9177e0ebc88242e9896a39b48b482c705fa0b9c1748f1109561c9415686d321de114c1bc88d52fe20e5c1854379896a399c33a875f10ea11cc2c1858b06160dac1bc8fc5033207a408e430b8d1a1a3c65b422f858e0de41bd90ef220a0ab417384aa80534d2c8b4830f09860c2c17e974107923f6c014841118ea301c6458c6918b60004256822f04da175c33793fb0c0204645a7839509a63ed464744d38b06272499182a7080605342b5422f99161a3c63a845911a61f0c23e840b045e321a208c411193a32c465181431969104616382fd094e10446688ced0b0a227c14c4411894e19d4347826d11aa234c43a87c3082236bcc174411997e18bc674822f8f6a490a014d1691fb65d049a580290822162c25a81cd09a61a3c1cb822e89a712d42c584d30dc60e5c574822f11fe19248b991e71765134e25a858b072e2ba411788ff0c9245cc8f38bb088235d049a583a9082231445fc858709a20e5c57488ff249645cc2b184cd8c9e479c5d044118ce609b446a9257000a352c5768a61168900a60148c0318ca315c63884d1072e11644fa94f70e4222fc08c8b4a805307340148c9f0dc63262014c67b00524c5ca6884cc80531154253867b0b160b1c48388ff121221e4441924b22e61f24654872500520e5c240864923ce2f4a014c58b0cf6544c6548455094e4fa446780290ff212042db847f2b461a543f28410899b1ba426681191c662daa266c71f0dd238cc66e44ab9d961c94788449d898e241a242d35f239647da165c4550d1e19d443c8883118a233423992ed059609b223dc7f7001e364215cc30f05125e4215ac2b9056910661d7973287fb1ef4ad343eb8ffe55e21c5c45707d5007e25a801e839b45a423d974107fa167c1c581cd18424f2448288670e322e44b528601120e21e42c5867b0ed20f2415b944718160f6c253964d26860fc47878c1a87fb073460c845718424f2448487c911fe492c4828867120e21e44de89bb0b1619ec964922f0ace133c26b84d90832302c25393e9195259342db85490aa6155404a83f1040605e49ea880d1662217c3e98b370c320ff21c5c7690f6a0e2a1ffc005165d07363b482b707fe144c52181cd0aed0ffe38c854b2792126c48288672e7e2e3a1f6d6f108ca0fb4283438b890a127493a83c90956167c1c583fe89970da4861438ba4860f6c2cf94830716372c6088b0f18550e2e1ed86b3096a181c261913f0716430a24ec49d097b45a462544ab8b4e49d224ec76914860ffa24dc7190a964db21ffc3ff189612146169235114e24242c48513039a50721ffc47b07fe4bec24243ff890a30bc1ff8b92890b12148b4847a890b1214ba08c20890b5d042424491899e5faa242c71917224f2448288672d4a18049e4890510ce241c43c858b0cf649d41e496550b4e490c37d8c0b07b63ee4a899343183e0fc42ed8c1a81db1c8438c8c6d01d911ee15b8a43185e312c23d9741184511ee68b8c1508cf161444f445f918218ba035c06b15962b542a5846715b211ec550871d08bd11ee0358acb08ce2b6456a854b08f62b5c38c845e88f7047c39784670b1a5aba233ca43023f2b540358acb159a119c550916511de483c92b811f073611a62c3866288cf01ac5668ad508ce121456b446780d62b2c56a8ac702861be4569445faa6e2ac2035c06b023f45a456b406b80d62b4c3398ad50e321da408f8acd0b0e1db448388ff118a457cbcf8ad908be0d1c564445f8b0e1c643e68fb91f5a19a208fcac715aa01ac56993c90b1612d448388ff070e457c1ed874b1b562b2499b8ad90d4e131a035c4db08ce2b3408f94df12121f2447f924b120a219c48388830b0e117c56c8ad50e3211a49a183db00d62b242db84a7158d11a656a892d12524d0c1ed806b159211648fa86ef0ace1d4c3a8895d0aa616c430086192eae101c23f89f301b24f32233c45f14862b6208fcad508be2b645678467120a219c563811f0a9219ec47f924b2542241c43c85870e32136c395847b1592544c8fa83f10dde11a4787447b8cce0c6c3a48ad52c2216841d68541027a2894558411f88be2b6456a871927d22b24b9f811e88cf119c56a445f88be2b3423d8acf092247cc563447b88f6))) (q (ReplayFast.packedGroup 6 0x3c6bb787470325039e2c2838a81bb037406d963281bb3bdc0708e8a8087196402140898d4e022203fc73f00fd01f63b1807c80eb1cac03a4063811a018a069c71d28d500d638d918e80570e94015402f806a00ba055c217015502d6359843a815f1c3437e401b8036546a052c681026901fe1de8eee80fb16840f0405b80b601f203ac40304b6176a031c72b08065864b3f404d82a602d201fc5e9059e20aa014c03f009a00a47fa404da1f601fc03890f501ce3e4c026851721ce00fc06e80db21de42042208075214500fe0738f93007e3d3408081510252428c0738f93009e00fc7a6803d02a201c487a80a521de10e43fb91cd009a145c873851320124c04031801d04ca097406940a5815e439c07880a51e12039c7c9803f1e9a04040a78ff52d421fdc80987e131c63b0a0a7c0f1015e439c22095ee81e30294073807121ea3e4c07890e70a2e11dc784803f1e9a103403890f5085e439c078c48b21f5029687d80a521ce02be03890f501ce3e4c28b804c814b125c03880a503b64c02052c0f105c502764bd95e280ff076c78440638366018a038c14f0a26013601f8f4d01ce58dc7c9403f813a0b340738f9302120294026803f21c1013602690ef00fe039c7c984ff21ea571c87d840f21cd00fe04e81ab1d8600ec0d790f9014a039c7c98109009a43bc07d8165009e02bc3ef90fb032e43d4226805700e200fc12c829f0fa5065e02690ef013a06ac76181af21f211bc07d807f02ca039c7c9804f02aa571c21a90e70882122c02b80710a4902be237809d2c620ac478440a5809a43bc04e87ff0fba029487a844d09fe13ec87090f903563b0c04a81972be502963ff80e71f2605540528f09015e438421a8807113a2184084804d21de0824227844121fa439c28b82a7126a18142ab420981ce3e4c0aa80a51e1202bc87084350082200c04e804d21de03ec0b2804f00ae082412c91cc8413027413c819780e243ea057c04d21de111cb2f90fa814b027405280d704f1029604b80e71f26055440187ed0ffe042404e804d21de03ec0b2804f2b7a0b1c0579081014a43f4ae2903904de015c223844121c2439c02083df054e3a843dc85e520ba082412840af81ce3e4c0aa87ed013a013487780fb02ca59b482e862b21fa10f413280af04f1034e87e91c520b9013604e81af21f643e41738f0901ba0b947df8097032e039c7c984ff21c201340698ec32be651d43cc404d813a0b9c784855f009a51fc13c404d813a065c1738f0900fe11dc23c85a921ce077402642e7813a0ac60ed90fa832f02740d784a5201101fe04e819721f6039c7c98fbf02120b9c15890e10a26027403f90e7060a06ac761809521f243d40738f9300ba1ffc80487dd088201c4af94305835e027203fcfbf01ce0b9c15890e107be3e4c08490f50a2602740d781ab21f23b0c237805d2aee01fa173c2b121c2027427d855921f243ec29390e7032e06ac7df8ec3012a11bc03880e381c657ca158c4ff21f6034c76190f50a26027415882cd088e02740738f9302aa042402e87ff0fba06bcb2f90f91e123844b5842e5832e0272166c1971f7d0ac604e81af2011034e0d5809da1f63fd406990f502d213fc27d90e121f216bc877809d086e10ac87e899f21cd027606990f502d20ac47fa84fb21f216bc87780f7089a015c12c84ff21c2010401480e71f26054c02787d30fd6034c87a8ff509f643e42d790ef089a00a4158809d033e555c78484871f7d034e15880d31fe90ac687d80e71f263fd476180df056213ec87a9301059a3efc08480952146059c17290e72b8e63ac3ff42e589161104c7284c485c7110426242cd83460ac67fa90f9056216b487a42b1a1f605a427f90e121f23b0c23781c503ce3c24b1887df10be58b439690e6853f13fc09d90e1086e43f4b1090a28053037c0148ec284f306ac7614225860a15fa0a7c3c52145039e87d81d71fea428c0f790df02c20f44b72908081c71f7c42f962c81a716b40dc90f8816b042402780e7298100fe0a7815100ae428c7a68271007d027604e80eb01a6038c05a86810985038e1448e2b092a038caa884c281c703acbd340299c56039c07280d921de4204784829f05621254014958a81a7034c05ac49321f501c607180d721de597c784403fa07209ac82e827921fa023403a801d007e09640cb81ab1f7e3b0c07098a90fbe2054b3b90e100e23e4c27f902921e901c60ea90df059a1c940e98f0880c743bc761816b01f2219403190fd14b2089403890e680c721948778ec301c601d413a806320720b8c87a95c528863e4a031cec321de01d405a886521de3b0c03a90e700c61124038d0e108d658b2031d0e704ea018c7a6834d26b1018e87a90ef1d86038c01d815900e20b9423690f900c606747df40638fc2018c76142e58fc243bc07196131f7e067480440b590ca1f840718443087e43d4870846b116e02d2171c4290886112487390e107be11ac1fd42ad8a62171a153d5c70942145c27c422f81ee015a03bc26900ed012e22c84d113e900a618784c322d24d2c01487b100960ab41178c491822311c90b83a70b1e30aa117d169061e0b1c1538d1919621a6425383b3227a441492282e305ce07740f4891120ce3c44255901b1f8a460c15489f3045e40f43f588f3102a50e2153c30f054e32cc4718bb8854f) (q (ReplayFast.packedGroup 6 0x176c4e494e92dea23a220bc41714862ff220bc4e3082e0ea42218bf9180a11e62c384d123ea228c449831328c224847d64443882e169c37c44178ec6138c28987490b4a301423c87190d42236c22183ad171a161c39c86fb17f200440898b2d1a9632043b88905106e4a842028622822716943a4876309b6171c0068113082e2cd425146fb89c6161c38c84db0f2a537ca148bff0232352a37cc479171a30142718719075213442c3932711de23b447b920f111a1f2410a91f517f111e62718c050e32300c0c88bf908f2266c1d4447989c61c64ba0847900d51bc60028d4a8ddb12341ed45438a861bae37596c116e11bae2a183a10aba0e6c3094623863a0cda309d4f90051113e10483b9068510ee30981072396188c746422facd60aecbe796812f76113c117442f9f5210ae8a2842b039607540e98fc9221a3c6404b843b1ec2056422483b3085d10ae0a48d1f03de10aa373c10325be5c6a371c1cd18051b4e1328e908d971a5c3a196d08d8b1d649ee4443a2d2110a1ffd16907fd0abe8b482ae826b45a409a430ba2d20c2a15bd169056d0ad68b482b48ae745a42b940b5a2d202d2159d16905651b0e8b487088d8345a46ab46bfa2d21f6235ed16912011ad68b48fda8d6345a47d146ada2d22c5a354d169253510ce8b48432868745a41a14209a2d20822352d16918a51a268b48dfc8d0f45a4b01467fa2d26142336d169303519a68b497c08ccf45a49834663a2d2516a32fd16925dd19768b492f68cb745a49524659a2d22a0a32bd1691a1119568b489548ca745a44d54645a2d2269a31dd169140518d68b48be88c6745a45ce4631a2d22f5a317d169179518ae8b48b048c4f45a4586461fa2d22ab230ad16915f9182e8b48a3e8c1345a451d45ffa2d230522fdd169193917e68b48b5c8bef45a468245f3a2d232d22f6d16919a917ae8b48c228bd345a459e45e7a2d2278a2f2d16913bd177e8b48cf08baf45a461745cda2d232fa2e4d16919d1170e8b48b828b7f45a456145bda2d22ef22ced16917ed166e8b48d108b2b45a45f94593a2d22c4a2c8d1691a3516368b48cac8b0345a4578457fa2d233322bed16919b115ee8b48d128af345a46684577a2d234022b8d169196115be8b48b108ad745a468c4565a2d2311a2b1d169194515768b48cf48aaf45a4676452fa2d22a1a293d169165114968b48b668a3f45a45b7451ba2d22dfa28bd16918b514468b48c8a8a0345a457244f9a2d231d2275d1691759139e8b48b4e89c745a460344d3a2d2321a255d16919c112868b48b08893f45a46534497a2d231fa24ad16916ed124e8b48cc688c745a461c4391a2d233ea14bc3b300d5092607092aa80e701cc14b824907221184231832d865a00da243c4bf093d1206397813b0b1e40940e144798b0e5edc48388c5110619cc256952b22f61bcc4d7445da2d24a743ec43478e5e04ec02c850e8317062c99f40f1a2d203c41a3445b876e2f22229cd9f181109362dd85cc824312b4240847d049a0482224c10325be04a20afc6af02bd1116029804f0a3d110e3d787490f4510ee09d843a88831dec806443b86d210ea217c1d7085e10fe2f090d0885f10ec21783688877075c868442f89b6074c0a483ad2a121cbc9de9393000a371c298852f0f6e31e40a682450bee28f2215d6dd2dca433a08fc3b30772047a213cef7079e3be2208c7411079103e1f897e0881b001404343ffb07a34621fdc13b27aa006428443df823203d21dec3970e321d7c31d91952b910e8e84f879721350d4e0e6806a8453060cb7e4219864e0864114835304d61f6a1c5c85d2dce0f3c1e8907086f70c94c304367a2d23582151c1110545030e39780c285470a8c7cf412780ae0d9c2148331024d0de63598ff686d71cbc19e856c849b09b47fd981283f703ec361845d2f4d0796057877881eb03d45ee81e517c20dec1bc41e583f609345e180f517ba1a843a485a52e821e9c5ef81e5157509361268be106d607ee0fd8be286d709345f08bdf07162f3cc3c836b17690e2e1268be117be4bec5d3424d81ea2f741268379aa162f8a126cbdf0a961e145ef80f517ba1be4c008b23074609345ca40f5a2d22f8407a837b17c616945e18031176a167c5e784d1088a0e2a07ac0f506f10e2e0028b2281eb0dec5f1885301e90dee0fd8379a2d22f821b8c7b3005107ee5d38371262e23fc8af924b05ae2ed40fd8bcf084e54bc2678bc323b6168c00d8bda86e31c645ef41fb85ae53f45da41e5878e2e541d681fb164626d40f28583178605f41bc41fb8e320eb40188bb5078e2e541cb87630e5e0e94014879306e207ec33d8ba686f3161c5e743718636046c2b68bcf09c62f0c1b5c49b174d05c602b8171206505460a88126860b04ec7b142ef9c863e5a175c37124f25c0a093c04f007a049a173cf53066640ea172c39b0051048e1a6812285c719ec6b542cd86d2433a160c2412da90ac633984590d1e19a4256826d116a120423e85b30b6e099406d843105d50a9e26d8666853f2414489937e852b47042e4415f852a057c17782f684f3194c69b425185120b0432b8816842f06140e24135873604d2104cc77311e324a0f0c6810585065e34086d88327116c785416584825eea0a7c7b71fad04d63d5802881970f6c20380ca82031cf4268937d11fe1dcc31c863f23fd) (ReplayFast.packedGroup 6 0x4645238c3684a7290c616854905ca0b24c3c825285cb165c129c71904a62e4a164ca43181a126c60c426d800a032e1cb839b165a032c15a839707360d1494983b71631032e1cb839b04da2cbc19780310b4e0adc0358417010e4c5c48389051186219cb9f96a5264e15243008b310e065034065426d872e0e6c136867b165909b61cb839b068a161c90a98a304da2ce419788fd0eda54ac59884cf0e921a8462a85a5075a2c643ca80868573161c9079257138e47d2136c39707360d142c397050ce6628c15c826d11aa483c92b91f50dd25eda15cc30306a6105a147c72b264613cc2b6423385ea1f7a052d3e5275208cca71862908020a3c052809e85630e5c38a93c881a714540694283930224441cc94552412461a105c005010e1acc966866707420b920c6d51706b5005e00b8cd7031a30842f6820b010e2f9c5e4420b802e335c051818d184217b41d28029259a082c57d82b10591082e0c68c21002e335c2f6854f198a286c5e440a3831a30841cb85ec802f005c5218cbc802f005c966818d184217b41cb87630abe161c1058c9b02360a0c45782b915f60ea433d93e9283a53dc2a48907120a133c37484d909ae21e441b88f12a2605dc1f893d50146021a15cc18d184217b454282b18cf60ea2105c18d184217b415b803115f6475479083a8802f063461085ed072e00a41d28017197a167c82f4017831a30842f683971ed2021c51b8a3301e2326c141858710fe22bc46a877111fe492c8b982b12b960a6457d86a1079249d400b8bc883cb086402c418d831a32f42f681852e8a5afc0f2418d89ca063410588ff22be335cc1b8bc88507495c2f698930751082e2f696bf1ed2082a0f2cf6903ca23fc105d3170751079666b858722be116c06040a3946e28cc19a833701460ff410081590b69028e10d821d198a1a042f882b90e56028c2f1410d91e60f5c141820107f9005e2d38c550d66064c1b48f69002e326c0438c210b0e116418e83af105e0ef44fa883f1e721bbc20240179ed2005c59880d3821a5dc200bc7390b0e0c741cd9429120e241447f864b110620dc95088672496136426b862301a65cfc3a8803d2c6e098c2a98555021a28941b18129137a302c1da820b0fe21f5422c83fd002e12bc2b3809708fd064eba28c550bda17ac1d7832103ca0da40c982b72ea218542bf89d10232124a0c9cc550bd60ebc0f28369010651e42fd813b05d20e149218f53084a58dc7cb84c503da064a174cc5506d20e143d241e5ae8a31540f285250bda17ac1ca82e9056e5d4430a8a0b0afd07962f697490bd604ec1908f392c6e28947c1884311760e9408c835127f20794249821b07521c4c0b1871b0cf25fac2ea4385810651e42fd83a9098a129c397876302763d3cb1b9103070a3e52174cc5505d218bc27582fb148618c2174c33106d2315433186fd05d2491c38285fb0c1617ac1d483af2d6e161425381052156429c2a98555036a06f40d486d70da23f9475c8fb320e642bc10186d28e0b1d7426882fb13c2138c1d78e0285d35d14a7585eb05f60ba237ec3310dfa1e942cf97450bae0ebcbef46fd86620da462a86fd0f4e491c2cf85630b9a13e42eb854b094e0ebc85397fb21511bf6ba287911486175c1d790ac877b5adc1d781bb2155043639c8719072e0ebc190882f077a20fc42b8a2506be0f5c1ea810d00ba080c2d6825d100a107c41846fba41e495c23444438c42110a37cc6f305951bc62c5858717491b161b4838a8cdf163c09c4345868a2cca22fc45f0f1d176e13594428a57180429544e3971a176c5ff84171812138c1db86770e3e0ba463594fd17f9176e2ed8c048c7f161c41345db8bb6138c38c841718124f943008ceb2876300c31083da8bb71a1459684171812138c38c872b0bb649bc48289130ede18e491b45cb8be201aa174c5cb17fe046420b8c0905d20f6c27191db1222495c59687210c7e160c6a587708c7f105c60482e907b6476c59685cb17fe19bc10d89130e5618fc602466f882e302417483db23b6244c43385cb17fe38bc300968d180918fe271871910ce20dc5968c810d8a3e14267924d0671172e2718677082e30245fc85cb0e7e1c7c6a58a068b971cbc27186770b960ba41ed8bf9082e302495891db17fa244492b93950b0604ec26e85c19b8e128e5bc850e85d32fe425184e30de22cb439086f918060ba420b8c090d321cfc2e083a9262254b4489866f0cee2ffc395926f180917062718721082e302434c873f140e1e1c31f8677122a2ffc44186212f3a170429546f9882e302439f84e30ce6281a378ca5509460ba420b8c0917f21a6427192371222495c971854f17fd128e174841718122fe434c84e30726128c60185db246e245448888bb24ae1a04144830f0a9e4e3401582bd17fe086c38f8677272a17542c183f1068d176e6a584e289471bc427142e9882e302403583c10946300ca9a891124ae0ba427186f118050ba62718a6105d1128e20b8c0900d60f0439f8bf90d32138c8ec891310ce128c2a485db08862ffc38f87531809176e27186011eb63012251c417181201ac1e0873f17f21a6427191d91222495c4898867094618043108bff180a537cb468bfd29aa2cb2251c417181201ac1e0873f17f21a6427191d91222495c2218bff29be4b8c5fe94d51a95110e34f867d0e56))))) (q (q (q (ReplayFast.packedGroup 6 0x494407c80530159016e007816d2bee077402d94f90c260824030c1b52295016e351876301e20da436684090225003e0ec816d07260da4397800f1bea020c96694f90d0e1a841b787630f26023413a827126ee1f8cb1d8115064e59bc9ef89230022016a007c00f268e02349d94053832e3fda007c36903ba075428993b304e204ec7b18fab20860ccc7214009855e0e5427140078d8a001c1e783d120fe04ec00383cf07a23acc0df8f3503ce109c0f183e51ef9001e1c58369000e00241c5800f2106007496694f90d4216c4842805198aa0f12007c38b28f2001c00e838b29f2421c3c8975d0017020c2624007866200241c583d301ca3b0401480071f16002c007903500a20d047a1813f08f62802028c0831536059c214817121ba10dc21e820e801f09c400792cd1ff21b440a8400f84e2436421c8ff921b5002e0a9804f07a600a47608e1d01ca1cbc198800b069a0cfc0078f4304ca097450090dd20ae1fdc2f787e1259a15b405b86d116f60f9c2ec400b9d8240d4130800a800f00241e98ec11c3a0394397838b00c2014404f80071e8604441a080e121b6056c005805321ae14d4bd440e186821cbc151400781ca0cc40ab80070015027e0b080e10682539c0df90dd030610c421b809f21ae0f8c86a40e18852058470e872f1536020c0b890dd05460382107d0d509fe436a028c38b00120f4c030872f067e0144107800e80c305841328060841f09c421480830089054686e80e1887a436a030d4e721b9003e1e9800e80a33874029805121ae415c29a820f2a8217d437a400f81ca0cc41a68f4302ae17f2005c03b066209243e8881b001e20647a18221069a40d2004c38b06d20afc7949005259a0e2c34080092d2a0dbc1988fdd1d460384030816100163dac7ea825d02a10afe2f0838a857b53e400a83a100510a7e76e98a8853719ec00a864d30a909de00a802884db0b9c014425f89b6006a12bc58f05a9094e310848f29d25992125c3d507ae098410185ad183a159a109d75923cd05fe00a9866821b0434311410f802a1bec02389112639042e00a86fb04ed03fe33d858b021d0306454890b08d102ae10184bb0b6d023e00a8568804b58dc3114015811e00941cd80c1002a160c1098688802b0e4c1cd8025011e092c06094f901fe021c5a28b510e321ccca97938522da0a7c31f83a90dee05cc9508b4b297a45ac00a83ad163602ac0bf8cc92f0a2d2411f8aa281ff5b0401240c1804a5b0412594f9011e0e6c065839b010e1c6498a88ff22be023c012839301821bac399942f071a2aa2060c39b010e1c6498a88ff24964c7c48388791aa2115c8af890510ce4a840128185248e4cfc1b483ad063603044c18b2b219e385439c96a52e7e0d841af80ff0ff2042c721825f21a23d04bb081dd03e206e41018d6c84975d14012421f864a1cbc09d8a450fc6136c7fc850a8197162c34440aba52610845a38b1b0cee31aa051c3171851023e01283930cdd0096065872f0276046401284dd0b1e1702012c025072e032c08c8c270e3e023c98b84e2811f0e5c0128d330145009605180cb000a0e5c271802525260edc5cc40258156087c34080a3072e138c0658119011e0e4c8f991db30660f6c03586252d2a0c3c12580bb036653e4801829b0049087e1cb84e30146023c8f9983300d60c3ca7c801d1e7e0f343c540ab811e53e42c383970146087c065808f000a0464055813b0e5e0e4c73f914b0b52004427181e523e6143c6e398332bda172a10fc3970196023c0028119014602ac09d872f07264ed4a7c8587219e5a047fc40ab986a537c47f915f0ec1028e1cb808f0196046461d800518920e4c129821f0156138c05187b684a7162c271421f872e138c1cb808f0196046461d9395120e21e460b871f0cee544c1f8845107f502ae047839701960e4c05594fd0a8502ae0028c49023230ec27180a300d6162c38f931511fe492c48388790d4619dc340813b263e309412980b101561294260965907e20fec2ad82bf29f20b1497040ab823230ec38f80051892138c98a890711761a8c340813b0e5e087c17e80ab0e3e19dc8c985d10436180454d82c3281a0c6c13d83db0d962e7a129c45702761cbcc178475094a02ae1f883fb1c16156ca7c82c08147162c38f9315120e21e433b868105125a54187862d01620af42a1982f04361294295882c811f09b406583970726023c0c884e30dc6372c26183530322304496682990936307c33f83db04ae2e6411f9066811f0e5c27180cb072e0e4c05180ab04a61c6452193c9120a219c1728c0d006235dc10c932718321d2404742e5a792241c43c858b0cf61cbc24d951318320fc409d92e684a702ac1cb8a43185902ae05183970d42032c05582530b4a0b946098d7702250b9622b83530cf60ae4253869d059321fca6d4253872e032c05180ab0592005a055c71930fa23fc925890510ce241c43c858908ae0e5c0e6867b01960e4c46780ab04a6302ca89849123e9094e6bb82190232016460d93d52686041c72040ab920a219c1a987490b4a094c0558d770432023a129c8ff2496241c4418457094e1a748fa855108f902ae3978b8f2d4a18049f2813b0e06041c97340a381960e5c2a4825301461c64c3e890510ce5cfc05593e9171d028e1cb80cb04a61a842a493e9182635dc08980a30593) (q (ReplayFast.packedGroup 6 0x5845dc8f850a9204fa0a8c15111fe457c4e691db1bb213a40b0c5a30035054605f93c91695049e07c80bf0b0e05840938c79017e043c07c412781f605440b0855b0ab20464121812701f202fc0238c7882d70a6439993e717e105460a88161873e02fc0adc0150c25054607d815118f1049e05f9407024d054626d80f9017e0054087804706da5f8c608413f81f202fc2c392b10eda23fc8af91db09d25f8cc1b8bb8826302fc094c3a106b209da093c0f9071e02fa08ac0d3053103ee08a974501f5045607d829903220454093854b01f202fc39b8719002a1bec4778752824f02fc0698bc6822b03e405f8c1f08f2304207dc0f9017e161c07d8cd302160edc5e340fb81f202fc04780f9017e161c6468015020103e607d80bf01f2137414c81270262045424d94e50251045614c8227022904a614c811519660d3c6084127948603e207dc0f909ba543c2728299017e5c8407d83a1026903e60948cbb053202fc38c811501f20b6c0934131853204a408a8c1f069e334a094d7db027e33bc0988115017e00540a88b012456244492b812925c61c8466e839d16d505469a58130827f5d14098c0bf002a5f6c098812711fe45ccba0866482635f6c1fc4115822a2f4a094c0bf0ede19ec6384127817e624c6384115948602fca7e858f06b22ee426183a7175103ee05f8b85169629945ac40f9802a02fe05f80fb01f206442d2857109861ac4966913c8223168412f40bf81f24e8408a85a50ad60d641db80bf23920f0cbef40bf81f24e8408a85a50ad660dc48992a10222155c1db88bd110a229c2d185710d321cfc0c283730cb214bc2b796bf0b86144464493f709924c64976823d0212135c05f8ce2822b0454ba28358822b0614b5f905e82235f6c07cd3a101f20444ba2856a822315e40888557022a15bc1e088210a21045607c8293078615e408887850e8a0d641db878b221e244c2d492a10a8e08dc96898530b85044612b80f981f203ee1ff829881f315e407c85c30aca0a645d192cd06d21c745218e1513ce155a07cc5650af20a645d18a430aae134477381190aed03ce399873d002d03860ac81290fe221a40b784351995037625684b31c7215d206dc0dd01b242c413a80e126b2036a070d0b12b060a2c06c90b104ea38fc079910f04aa03f40708057238219c427a40f381b2298c85840e1a1620a2c06c8e3f14c6443c12a80fd052a553206ec1d1221d036e1c980d901b609b4858826f046a1cac0c1818100b200dc20091df0a19036e1c482b3002a036c0d380dc81b70e247a98ec501b640140ab80df025e1fdc3f080b301263c2c0f3910e81bb024488640db833a443415980150121036606c90b1072629fc8028207221e3b1401d800f221205ac00e81d103b6075c7e0853b1e1637cc7cb872502aa0bfc0f582490852297206cd0b1072629fc802800f221205ac00e80f3035606647a98fc102b212e43f887e7221e076c0eb8f0b1f2e036cade82ff03d609ac09340b7872a01aa046c08d2e8a53e2056c015285102360c28373248e02340da81d9036607540d7837b06d23eec7a08df3103a1122046d6c106d2491cba2934b1fda02dc056808d0b1e150a046d34b2e8a5b041b48fed016e06147dd924706e6157c86881f103de3c147c48097021205e4406880f10021fb43a6944f0a2611dc04640ad86d23fb40c28fbb0b060dcc06c80ad21a103661b48fed030a3eec1b98117101e1fb486881f103de3c147c484ed289e5ac423b85130b1e023205bc0df01b23afc78282232b1502b60f881ef1e0a3e2406c8097021205e4406880f10021fb43a68ad1289d027e24585370b51024627385850a3d02362d490d0810b18bc2be83b7030a021430a972f07860da4a7c90b0810b15f4317873f030a0b1ca17891325425afc0428525145e15fa042c1850d3e4cfc1d082230b8a1c1c1958a132d5a093a03ec4b5095a145a03ccbb7178a2bb45e840738db2111cb304071802e16545ea8aed1775016e35184bf119214b2029c58b0b0a1af2028cddf0bbe1614641403f832a01ca007c03f089a003c8bf8051259a53e43638c5480a300fc226917f001e5424028805b00a60da202dc16d007e03ec2268a5d001e084402884f12ef2016c8bf4051807e11348bf80fb02da2974108800f07564974028805b835a0da4a84851306624e4c19e87b71c7e3d4c15682ee80a3015c138822e807f0da4103803f078a003ca848df5074a014c02886e080a7184c0079393000a0a6400a83fe80a31564056403f801e4b34a7c86a100a1003e1e2805b1dfe014c00781d902da020c1b493b328f25b940ee81d514ba0cc4397825904e2001409d803f2baa1c1c1d29860807f144c0b691cb27be3ccc0da81b301ba00fc7be8e431e6900fe03890471db63de47ba8f911f1a173c01f40719e8a3d1c7988f4b1d2611ac048405b9dfe05b43a5808306d251e452e80792dfe570a029c05300b63bfca064053801e07641d681ff00a61e14a7c861300b6019403880850d460774ab0813080e31e14bc184e880b7076417c937703ba04c2029c00f075a15240ff8053259a01c4078805b00ca0014661405b853213a42b587190e6a0f5cb71875280a71a8c02d807d00a653e40e791850dbd016e0b695f72f2e016a029c05300fb076407883690d0e01f421140538d4653e49d78ea503ba) (ReplayFast.packedGroup 6 0x4bc20c5c67301da23f20c4c6a70e8e02d409c9745185a06241cc840c831331cc650867300a212743b9416b95da005a09cc5df190602d42f984a90272166c46e894b002e1694066913c827302d42f98c830bbe1d1c35382af002e134426388a5263104de38e871b092904d600b85f7190625642ef40a783221dc201bc037233a029c173407980f218d2054c39304a1028ea7c910e813353e400790b0806f02a4244919c803f5b04ba282bd006e04d4399801f285e01669a58170803f00dc09a8733051a0e8400f80a3122620dc43380590a4e1c748b18b750a9218049a58185011a088c54b94bd0e020c6c383924f1bf2049409b843b06720ab410d8635058a181407a4059922600dc1db92a1026a1ccc00f8099051a0e840518243269606140468171152e0c6c1af8361047e04f402c80b904520c5ca37820500ea090202cd34b152e1c1c18d870107420614a5e822310ce1ccc3ad815f02720d1412785c90a361c748b1854900b2121432f985d010904e6334866107da0fa42a4953d12fe146a09ac037003e090c1d08087057a4d2c0c2822302e2165454b94bd24561c1c48992a1145e166c127835b2a7a0d14a3783e90172057a04cc3a1011a04e201bc3a129f200dc00f806d811a0b3201bc5830272082200fc3a12e8a007c09a801f2e8a0e84c2c825704160264104855d3052115c0a18675096a15f401b806d0af61674b4688f510f2231423986b90ba602c418582fd0d76063490f406d8c861cd46f888d6806f5d14c14855d028615f425a820903120e843b386010c22181c32b857b0d0a1d2ca0688dd22760a3c89e97e1065654fc0368505006e061420a40998742007c12b820b2e8a61640c4828d0ece1a34399816b031613e431d89cd1226244448b8867241e1f2459b86010c36181c30e829909a61a1439597e1296e100404c80370a2e237405c985b065a5f2c1868ecb0aaa12620b5d2470d1a0e8412b820b0e660eb48ec8915118a5fc448b87c9096a5d141a6934b06060f4c0b5420bae8a16442ef8c830d1a115c2c28675096a47fc116801710f22314c1794ef2fe202c430082fd0416545c734827904a21a9417693e2803f09dc043801f09cd09de1d080cd04ed007eba284d50e664d2c0b88303003d062e0c587190e3a139a0c5c3852dc2184430097450742062c14c8135168d062e0c4872b07125f84a5b818b06b90e263958685070a1a340c4828d0ece1c1c195838909f25b84300860709a602649b889cd0a2e101c48a8459065a53ea1c4c0912e8a0e8409a4385ae8a0e845a88135305109e6a0082bb2f3209e21bdc79d032d0dc627183bf15b507ee144833503f60a921b6c0b105450d8e392982e8243080409042878022049a141c1032926568a099c3b3050502fe38c8d2880b30a1c02c813306ba141a02dc05b017d01ce03980be84a7094c05f4085810a02fa046c08d017d0d6e22180be845f08bc05f4359acca02fa051c0a3017d064e0c980be814b029405f43518d66114a0fdc1fb017d0d36359837083c3078405f416582ca02fa09ac6b302690b0616080be80eb01d405f4223844602fa076c6b301d90d162e280be842b085405f4341891e02fa085c10b017d0cfe35986c2867b3c3c05f43359d4e02fa008c011017d0cbe35986b4865b1acc35843258d663f7a18bd78b017d0c56b2080be861f3a9405f425b84b602fa17ac6b31d0d0bce3598b3e85df248c05f42e9986202fa173c6ab017d091612280be8483090405f42e598de02fa171c8e5017d0b6e1f080be85ab5f1405f42c5ac7602fa161c625017d0afe3598cce855f1acc33f42adb08a02fa152d551017d0a8eb4a80be85331acc336412b825602fa14ac2f3017d0a4e2f880be85231acca3b428b8d664c22140c8db017d09f693e80be84e3499c05f426d8c4202fa135c6d5017d099636880be84c31b3c05f425f8d9202fa12ec6a3017d095635080be849f1a7c05f42438d0202fa11ec67d017d08d618780be844f130405f4221897e02fa10fc6dd017d083e36d80be83cb1b6405f41978dc202fa0cac4b107ee11c20c8c721065d060638e87190c3d05c6ba282bd0253491c2df8593078e0d5c1d6828d025206141119853267e0e8404686690c3e1c0418d8707027225fc91b871d1fde18ac2a48913027a4a845148c890c0208dc93e8627090a10b430a416f8b5a433a0b6c39f043d04a692383a1030a02fc094868d2e8a0eb41ac802904ee16fca9a933f122a245c2808713118a1f2425a97f107a605aca878139054a16020b5c3430b6d04a6ba2812906ad057e195832c804719cc2c38022827f162c171401f8cea007a098c015244502460658090824f0e940f241158ec6057a021c66b0085042e1488486811700542194075811601d207dc395083100f601e83fc81f3161c08540bf81f6049cba080bf01f25d1455f811500d503e609381310726064407c80bf2e8a04fc5cc8bb90237046c0a8c4e1108e030209fc12702620e4c0c880bf027e274c4e78c1102a219ec20b4151817e03e422c858729ee1dcc26c84d7120e23fcc41924b04fa0a0418a413f872609fc8f38847121602fc1da80f90b0e26d4a0e83a5169504c605f92cd04ed049e07d8299024e05ac09f813118f104fe05f84db01f2054409f8587015904fe48288ff10ce457cbc680bf0e3227348ed863909d2))) (q (ReplayFast.packedGroup 6 0x4e00a86730026161c3b98907118a011c013869106065fc40044047a696005433985870ee623fc8af8013008e1a344e692391735011e0659859002a0b1c33985870ee623fc8af924b120e21e400980ab182e03440048351057e5c8c61287250b463c6a013c17100d5004e00280cd06e6032c00a86730b0e011c3b988ff22e61a2c270806501122b14009802715fd022606580d10012005433985870ee623fc8b9804706e61a2c270890710f2616425a97230e4a3c4417a8f0480cb0054339877311fe45cc06583730d161384c2c834d00ca168c06a80d1011214b468f81bd1da20bd43928f04811306d404440d586e6053a009c013155d033600280cb019a011c5af40cd802a298447f9173063e032c0669421002a298448587cb120a20dc48388790e420cdc1ea83d702ae002414f84b52e4503361d983af177d032e0048267096a19cc00a858b0ee6241c462974d110621e405a80ab0b4a035406680dd070e152c0658ae730ee325a065cca90e4a0c1a055c0ab096a0022055ca4330b2061c055858f2c160bcc89d40ab8b160022052c4b50df247d2044c009096a10bc89d813d11ba59cc2d183251a3d013647c8f8480371afc000ca43009a006c2e68009096a18c42eb80010cea02d446e80490ac6022431586af0c6204e42a5891b000a44d489885c90a3e1e440b588f51f0902261dd8e451cce38c43cb8e60809b006c004804d0bd6397400d804d0bd618bc32e86150012161425a860b0c120ebc05a83c911ba17ec71880050596149441c884d10b622941ca9421263205dc0ba86e909ae0432026c009009a050c2ca404d801201341a984d108ae19d43a284b5263e161417088a5114622a4925917110f2220c44988470f9622b406f8471088a16cc21a854d016a1c9418383af00760014045970d044a0f52026c0090cea12d42a2931e8093115422b856280471614074401b8b4a099a004c049004660a405583a90e921d8cba085012e8a138c0658255190613ac004813b0b8e0ca4193801b0726090c05284d305860c8c0c180b9005606fc10282408037002439780ab0752008c02498290b4a13acba284e31906136c1908739148613e4ba0850107621384505884d109645cc26988832542215400d808906be3dbc28b8407059e0b44c3d400980460124c1480ab075213ac64197410a025d1427183b109ce0024ae58a0b0099032e0248023305202ac1d4974509c65d0409040ab80460124c1480cb2e8a138c3af80b500fa23740ad859f09f2001427384eb0156320a0adc023009260a413380ca82430014280969d09cd032e01180493052032cba284e28197008c0249829148613e426880cb00620adc2808c830a96029409084d2814b008c13f83af06420dcc50586cb13a20e4c00482fd014a125a065c023009260a452184f909a20954289851708b2032c641854b02b6134c31e89210816220420886951c6a125c44a8891094a160c2d78601047a220c907821f0e560d6499184832a7209bc31b8403017a05cc0a697652c02402a0adc023009260a4289815b092e08f4136975726de4c8a0adc049004660a4641854b148613e426885bb0e36516427540cb8046145c6418023009260a42758a4309f213442a580cb09a61d1cb2a812184a63b9c24b40cb8046152c0249829148613e426882550c7a220471a8497094a180411e81e481571c74289854b09a234a40008e5b2a4623b2026c84b091a134a011c04d09c60e84011815a809b008c0248c9100062eba011c0150046290c026801f09c6034c6398051019631f408c8191083e02aa065c01f09c6008c521804d01a631cc38f96b5015715841278ae2809b00c40118255002a013439580ab0b0e032c1d4976b2e820a9c2718ab317560c6c5b4920909c1032e2c380150196316445a88a71212046405340cb802a1bec47780be8157290c5d2404d94862e9407a80310046095402683a92ed65d0405584e2809b005497189090f9223fc9258905112619dc45c8587031a55ac39b854b009a0822055c03101562e82026d3810c2e186406a804d24d102ae33b8a851565008eba284e30ce6005405a802306e25d0419783a918a2161ca8f80c111fe211c92584cd119d008e521825104ae05fc48487c911fe45cc9258905106e241c46288832e8a138c002868f0ce60054065833b2b960c7c56f8343004611641c180ab0241095eba284e30e420014065caa30196004a128c673002a0cbc12886e90e420014a7b8b4484a305fc48288672e820ea4197974509c6012c0028b4522ca0372127d7410751012600f804882670ee40b8404984a2138c127804904a2138c58d8133049d09461278785074a056a127c785003e1b02114ce992c6e3a6a111c1db03ba0bda105cef5052908262a58ebc83170e0407a4189810e147c292824709cd05ae256868f110623149bd413f809a16ca06ec139016a06240b58ce71942062c00b80dd0c02180c66f8c73081e04fa0c5c18902d6339cba28c2d02725d04581801505ba2f520b5c189016a04e4ba2816b2e8208242c3818a841308242a486730b0e0ae425698168413116405a974115d6169433982b9095a0b220b5c1392e8a005c05a867302d6304c00a807101da15820b5c673002a05aa0c5cc1300262bba0c4c0b502720abc0c58188831b2bb42b48c588317005c0c58c5901da) (q (ReplayFast.packedGroup 6 0xadc01780dc8037002c000825514861d8c01885a7056e0c841d7824300220094089828702320e9410c801b006604ac13d8049006e004e2c9862b0c2a004c25040498b3617241c880130afd00de0048743047e1a5c1af8843107e21148e9920f11f20b7c2b99343017a12ac1238492804b002c000824300620ebc19082b706d2009401b861f0a3609fc36583d3141500de00582b700620e5401b859b1416164a01bc00b00620ebc19080090e721c7401b81292b96596c17d884b2c6e210201bc71d001600c439c839501e20ebc1908009056e169c1b9800104aa290c315865508ae0bec0c9807d0f26136c0248361107e4a84422920f106a216447c92d70c4600dc7c240498e3a04f4b1b8541066e152441d804c804b0ebc1908049072a0f5c42c8857106e4a84433918323aa164c0c08a2522ca0092024c0870c3e146c9f089d1047e180424a872b296e018c90d8231029a3f4a00dc13b0e5e08eca3c83c52ac5002e00d8595003616f40058a43003618c40158008806f154c125400b8016006c317402b894e119a00dc00b0002290c0048049003600ac2e68563006e0f2405085c908be08dc14a40a180360004521800b005617340048563094e012401b83c90a960ebc19087632486022c45885b30b06090c11a82932986045423296f107d20d1cbab836904ca429a045c7392542219c77240378ebe0004521862b04fe1a743bf85c904a612ac2dd871b0cf25c2c993402b8036000400483af00160dcc12a8037005614941ca819307921854065807c8057002400d803700161ce42fd81050a921614521804906421d7c08c84930b761c6c33c802b0c2a09fc34e80e909222092015c0010486290c3b18235052600acb78812727a900de39c8321049a0bec2a581050bf2046424f401b80120ebc190800100161d7c521801700a2177c2b985f30e8a134445288a31296129c950859b0036021c1af8a0f046e0d042fb401b8002290c2ef83a5023217dc2dd8679143e45c41b68592802713442a58ee68017000412a8c55075a5d042d280090262161400585bf016e09fc34e8013003623cc293401b894e136c3af811901ea16ec33c8651231a1f241f894150b65004e25384db109a213c44187c92a2a603c2d9400b80120004ba0825518aa0eb40988585050216941b9876300160da400985810036129c86583a3217e06ec0da81a9006e3cf47db8fe9013a3c02009c00104aa002c1b483212e8231541d6813100120a042d284db0e920dcc13f808b002617ccc038a0b109a166c7078a1f06b619e42fb408b86420eb439c808b0a92150409e81d506c2015441f83672306479c1c98dc481171ce41b981050bf2022c38e821280170004ba0825518aa0eb4098800909b61d243af87630b8e0ca4193800b05860d6c1728323080e106c08393d50a92156c076827f014217cc2fb869d0ca22214a8a40a18e72041424f871b04260e4c12180b904820282005c13b0e5e0004ba0825518aa0eb409880090b4a3f9c2a4800b01db164c07685808017169409d872f1fce15642a487490ec6171c00082552e8220a462a83ad0262002409985f30b36129c11f905100164192099c3210e7204142c68f1d13a218049f2849e82631d7c52185df0c6218ac190827f0252147c09885c913a2046425541318e921d8c2e383270002290c31887390ac618ac00484db06b60b9425581070b761c6c33c93d5118e1524a98412994860e54ae58a0b109612342e441218b1616142e6411f8b1630f49e4410d8e7208fc96840ed8e720412074c4a70eba544c8c688730de60c42073c67b0b16236206ec0010ec60044143800c81ab09b416d936f062903362a58737112223bca30874f080e180418a40cb9e4e572a05bc0310b7902d627f8064815704ec052c3691fda02260b790c880fb17ac2bf862f14161852032ce730011011e26c84d12929008e88d8ed108d644f200dc0b70c3d004e04383950979001630a82d30a49000600080b5000a004cc2c801b00460d5c181801d06f20a2c0048291096a49e48614023801253f400d80b50026001402385bf0c62149c322865306ca008a023c4b50cea48e448a88c52e9a04a4356401b816a616402394fd000a004c16380d126960a2400d80090d1a01f4044851f072a18c403292828113004c05a98592696006ca7e8047058e0344004807d076602242d180e71042000c317408980264d2c00d83b30012034416380b530b219d425a88bd1e3621ec1b1407d8cea175c2c284b5139608b42f588790b4660bc3928f1a808f53f400280470c8e193c009800908ae147c9a580b50026150c2eb839510a218c2023c64f016a53f400280130012115c315851f0a86011c16985d6808f35dca7e80130c560cfc54b86310e0e057c7b6802f0b91000600080050026616403e88dd09950006ba280010027002400980ed05ae03b400980cb0156150c00a986711fe492c48387590b0e02940044013819602ac00a80130a861a341a680470dca1c8400283a1166602446b440478196005405580130a86011c03586b6808f02ac06580130a86022402380cb0156004c2a1934b0ef5011e00a986711fe457c91c91ed0e7a011c1068bc0811302ac06580130a860054044986711fe457c91c8bb281131c840028b5480d704cc08f406585fa5ffc03f4047802a19ccb4c813117a1) (ReplayFast.packedGroup 6 0x1d243b180250dee0c6c18e85c700662cca012c00b000209540088c55075a006c00a8009148600dca0e890b0f960f5c100835307aa0bfc180890510ce4a8448388790b4a136c3a48513004a30b44eb89db00564fa4609816107b61d0c9f7402b8ff2226a012c7190e72547200dc00100221694005800906a60734319801b08c61cac12982a707b620a411f811906d2414200dc00b0022000412a8633004a006c45188770012290c2eb84570bca179c25e8c55075a00dc1a9865d0b7619e44e883db022217fc34e951323ea317c3eb83f509b2026a012c7490ec60c6c18e85c70bd1006e950800b097a000412a80110c661ce462a83ad0b4a136c3a4800906a628941af813d047e15041ed85490115004600580091486004400d84bd0bae17ac015854b263e17fc451802510ce04641ed803508c5006e0088a430016002401b8353002a19eca0e8907120a21e4433801b011e35444de80170e32010c605803d29ed010e005800906a6000401885a7004a090c1d2841d20b60f6a00dcc2d017e3062008ca430016002401b8043002a0644a0e890510ce006c0088c2c803700240058a43008600dc00a941d120a4a841a9808f1662005c00d8031076a0434376401b8036010e02185d6803700dc00a8191283a241447f88672496006c98f8d291859006e01b941d120e19ec4dd8b31183226f46058f0d003600ca021c4bd0bd20bec2f5403d91e2006e26c84d7003500de2c585850bad006e04d9882802334a460c400b802204ec00580150002290c3b1801b01a60ebc00480510cf6507448388ff10f245cc8ea831904f6193c01b808f002e1d242e385a52e820ca4193824302320e940958b0715de06549f494f7008e3d2201bc01b075e002c00a800101a6290c0288009283a23fc8b98319050a4754b86801102760cc45818119074a0f2415b8cdf1e8632846d98c3e806750748eb922e8037002c017800b0066161c00d803100220054521951f00e22414433803700f24d0c1ef4037801600cc2c3951f120e21e401880150002290c00d80710e32495c0088747019a2ec4a7b84cf00124fa4a0b95128067006c018800b002a290c0178bc100e22ecc24d8008805f19ec004401b8062002c521974100362ae45d98bd50562002200dc00104aa31541d687490ec600442e3831b2e8200c4005801500360544560401b8016161c3a487630022171c18d80150e3250a43ba890711fe21fc43c917309c20df40048ab50c82192432784a71c9632a2008c00b002a000452180110036021c06980312e822c7454f811b1641006e008800b00020954521801b2e82315401e83ad01a62ae437889b48037002c390831f0022005400082550b0e1dc448288ff1216315441b924b22e61f2c1d68a17066e0dfcae583d706120f52008c00b002a0644008801b005e0c7c0198037007a161c2b0804b09a2029c32580310e8232aa01eca4316060ec402889b4806f002c521916511de460c92b95cb068602b2019c0010016290c00b80d3006200cc64a8ab50b0e1d5a019c00b148600dc0198af2806f000400b800b002a11644fa86fb01821bbc477883b108e2cdc96b95cb0c02086c57b83592ca62bd2017c01b001600040c8808701a600c40178aa716a600ce14d8008805f0004005808701a600c400d8011002a290c39b854b005e2a944b48b5516ae161c37d84d1062635e444888af0a3a1834307813f270100be000800b010e034c521819100962c8200dc00b00020644521801b010e034c0188b1d1642012c58f401b856e002c0c8801100360c7c00a875f005e161c2b0804b09a2029c5db9789177500be15b800b0322004400d8a43005e14542a58bb326da0022017c00107920da415b80110036290c3b18ce719422f5420583af214a454c149401b8002002c00a8a43002e034c018801b0cee594c03c401b8002002c00b80d3079200c400a8a430ec62f0407a8ea90df6030411e872b11de20ec8b192d7046a0a4c2a4821b022a010c1f64011802200c401780f5006e002c00a80110e8e00ccba1801b0b0e2da447f924b0182211c37d80010322033458f831f070605dc41d83370206049496b83c90062095410e8369176226548fa8235051209c426b822303da04b401e4037803600445218b21006200bc005818b14862f02019c011006200bc0058a43006600dc5798b6119720ec4c4c40378066006c0088031005e002c0c880150b0e2da448288ff106e219c9259173006e0c7c96b95cb066e0e0c55a893d15ea040c0bb91f5043a1bbc26b91630aaa00f201bcb53154e0fcc5b1403380361d1c00580010322005401986fb019900ce0088031005e006c0198a43164100ce0c5800a8037004400d8016805f1d1c000872b01a9006e5218bd50016004e04780088023002c00081911486034c19083af105e005c41f85610e8a0d7c11b834119be5ad458183c90529002e0008a430016006c017865b022200c415b82530066004c2a48010802700bc000800b0036044415b82531486196c0188033026e004c13f83af0012022c10988a3072a147c98f85248067021c2fb872302690046005802f003604440788001148600c415b825300261d8c00883af2ea2169c32d83690e8e1ce4019805504ca0c5413e8081046e06241af928d2b9500ce2d38a4303fe07648008188805f006c00580258e8e)))) (q (q (ReplayFast.packedGroup 6 0x13c2d68fc9223241048a6874d086a01ec401402d8016006c01094f9038a0d2c0168513007a0222016c00b29f2006c01081c506960224005802d0036001ca7c800109fe05a4032844d048200746818ee31d1e1d3494898a8805b002c00d8007004253e401683732d820da405290cf1f763afc01e81090096144c1f5402d8016006c0108007027a02f40f994f9005a144c2d4855f007a011c7e485ad1f8d011e00587990796203c16387ed13e500f694a80b4805b002ca7c8007003600f4010813d017a00b40f9403d82a63b3c74e85ad0e9a5ac476687ff0b0a3ab427f88611d9258b4763402d80163fc4392401b8016001c01094f9030a061c0f481e70342067c2d4861311ce144c1e7801b1d8a04ec049800b02a60ad439280b30fbe20040a283c101b5001e005802129f2011c00381e300ba3dcc791819f03463a6c7d480930079001e0058047004253e40038f731e4600b40dc804c805b002c02394f9000e3c8c7b380211ee63a6c04a803d1f5206ec30984fb005a1a0c09d83d3003a49e47c4403d81be16b47d28ead09fe3e747cc846f01c5001e005802129f200040f681ef00ce015401e80070382071402b85a9011207140e080011a9e41d416a959a80af10ac02b85ad1ced001e005803d00aa53e40f7800703763d4c1e8801d0b1e16a40a4803fadca3d02003c00b29f2008430981bf02ba07bc1e780072dca42c201ec00b00aa0004a7c802103de4014797803f0376184c046803c807f002ca7c8001004207b40f78067200a36f40e2902300ae16a401f80090b1609c435440578a7214cc06180a480ab002c00094f9004207b40f7806700aa3cbc0db81b900ad0156005800129f200840f681ef00ce015402b81b71b7d015e00594f90156070a02ac00b29f207bc0dc81bd00ae3d4a023c00b29f2011c02e8055001653e40f680211de600040f780671e2a16b478c801b00c605241e8801d2dca3c1202ac00b29f2011c77081f11f2e00847b9807300aa015a039c00b29f2011c0108f7300ba3d9c74d82330016011ca7c80211ee60174ad18f6680bb078c0f38ee0808f002c01094f9008e07a40f18f731f2e0f4400e805d1f5206a402b405d801653e40108f730b5e16b47d08fa504223e2202bc3cf0c25011e00580bd024a0084a7c8001008e184c02b805d037a019c28c87c680e333e416a4067801607cc4b081630b52586cafb830f03f1017600580bd024a00840e0806712c20172033c00b024a00840e094f90002019c7d790051d56407c0818159011a1edc163852331cd019e00581250042070405e81f329f2019c7e083d1003a163c2d481492dca3eea033c00b29f2008400081032f863b147668e6f07a200746ba8ed30b1e16a404f851302923b2404687b701c209142238ec680af002c0238613024a0084a7c81ef1ee63d9c02a80570381018e005805d8b1e16a202bc00b000202740468ff080ab06f4026cfa90b5e16b47d080391f49011e0058125004253e41c981bf008e07bc7b98f670456025c1e9801d009a5c6c37387f106e61f9c7f889f2809b0ccc1548f76808f002c01080bd29f207cc0238faf079e3f02023c00b29f2011c85898df01b1011e00580bd004253e41bb8047079e3fb2023c00b29f2176cc6f82f103d6009a010c00b29f207740ed81d103ae00840da81af0366184c0238f971dc23c8c7b38e9b012e0ddc08180d700be36444074047801600840da8613036606bc0e881db03ba53e40238ed71ea63c9474c83770212035c02f880f0fc2638a023c0210b1e002c021d6170b5100ee757915b1d7d008600581d703b60774a7c80430b52144c010804700765a1c7cb40479dc258dc76b403b801653e40e881d70a2600ec0238fa91e4601347d2800f1f1101360058103012e53e40ac84b90fe21fdc22488090fc20ddc0bd8e110c2606c474d4047801653e40e881d70a2600ec04b8109009a184c0d8804700aa2a0402e87ff0fba015c76780d70165015e4758e111d310156b1b8f5e808f144c00796371e8100ee7b396371e49008600580430b52144ca7c81db03ae07440ee8207040a06b40d58047004200ec02a8fc7001e3eea02ac00b035a184c0d594f9012e0ddc0268fa51f523a6c27f804b01ae357c03287e92bc2007422680771ef5013604b8c630212203440788010fda391c0a38067076a56f201dcf15001e3c12010c00b0c26144ca7c853b00423b8c7708df300910086005861329f200040108fc91d3a3d9c2d5803b0126035c6af81551f8a007412f82611aea3f3421e804d0fba57cc0398fc2809b1f3c12c836f1f7500862a485130002025c1bb8049085e3a6c2d580d71abe3e8400e826100961fa4af095bd1ef60b1c010826905860f62025c7dd1016384408b404998c6055440688011c8d011e00581ab0a2653e400d8fc11f2e443476280970212011c8848ca51501011e00580988087002c0ee803f0eca53e4000804306d207ec3db90b0808705f40e883a5090100f600a845c806b14b427b8022806301d402b402bac0245fc0fa4025af4e0cd200dc00b29f23c2a008c13b0e5e111c705400b803e0024005800104aa290c1a98037002231541d6801b002a19eca0e8907121621e43e583d507ae0bfc1008025173600c45c98b8f1316261c38c93e9195223c43fc8095049100960058011003600540048a43006e) (q (ReplayFast.packedGroup 6 0x96c19e40238002001c12e803d09ee140c011823d04b600c42ee826f041d008e00081070a7e074c08582ee801f003c2d18006801f06d40d980010546008c23b81d703b600cc0d7819d036a06cc0208043002a06bc0eb80330012160c0ff80570082185400786090b9a17ac317860b0d360d3c3e29191053a08e425884b71b92226a02bc04d0082208402540439e0e3d0c7608f8b1f7a035ca2784ef09f900ce000808c805b010c035801500aa03040198569108e1bdc01a84e10059002e10280010442097401e816500ae0a840054057807a0764031843f000208840a68205044e09ac12d827305de14240da81b30575002e000803d2fce07f400580d100ae433c046804080c7000401e8205044209740b2404780020234023400b8016028a02fc00b01090176005861280af002c22740558016150a029c00b08b901460058440809f002c1fd404d80161afa025c00b0d790126005818e808f002c6cc404380161aa2020c00b0f6d006600580188007002c001403f8016519a01ec00b29f100ee0058bf48073002c5f54037801626c201ac00b184900b60058afe804f002c58a402580163132011c00b0b5100460058bcc801f002c2be4007801600440038ffd001e53e4004802322960484028846d257e5fec89e4023800202340058023000e53e400d402380164d2c00480071ffa53e482f802300a6452a011c00b0012004400780b1000e53e401282f909ee4f7c011402580160064a7c800702763d8c19882c70012004400780b1228e4f540ac936f025e44b43f887e70ffa639c4a08f1b1f56074c06496a300690046005800f0162001ca7c80010a26417c198813b1ec658dc7d58025011a002400d82c7004e451c0ac812f0fe21f9cc738f1b03a6032401a80110989009e00594f9000e003c01280090162156427b8023098a020c86840258016417c7fe914b02da014c004401b8016053a007c00b000e53e4768800b29f2006c00381b322960094868800f228e16ac89e887107f50096005801b0362184c0cc81b303fe001ca7c802c8037002c00d800729f23b4401280270a5a555cac190d0804f002c00d851329f2001c768802519864342012c00b0a26001ca7c8037001653e4003801907ba14b443893d48037002ca7c801b004a009c755800b000e53e401bcd1f00720472013c00b004a006c00394f9004e3b44005800729f2066401b402d8082007c016914a804f002c013800729f20cc47688fab0356390c7b14027800e009c0ea81d3039600ec198800b29f23b447e5910f1e3606ac0d880971ec6184c1bb86e702b2434400791468077002c01381cb004a006c00394f91da200de8a581b1006d009e005801b000e53e481340258016006c00394f9004206cc8134021801653e47558205036a06740d786131d3a3a640108e9b1c860cc4199803a8043040c10281d503a63b147478df306ee05e440687f51d7e003c2ed8ecd1d62370c16c833105d6009a00dc00b000e53e4010802500363b4400581a7000e53e47d58f631f96040c01e9557202621c407b97a7089a44b488d914f01c2451a01ec00b001253e40d38fcb03fe14b489e902b094e13dc896911b13fa354caf14025801607fc00394f9023a347c22695571da10086005800729f20084012819f1da1009600594f9000e0084012803d034e3b4201ec00b03fe001ca7c811d1a3e00e40e44025834a3b42010c00b027a07fc00394f903ea0084309803d004a06f411440258016001c0fa94f9004900f60db8ed08043002c0ff800729f200041c980210036009608e8d031a3d00860df80eb2b160094152401b83723b42003c00b003600f40dd861329f206e427d81a30b06001c010858f0276141400485a90a2600fc80f8faf1d56401c0aa8109012a391c235804928fa1ffc2db880b1886017c1b982b4807f002c00d858f0b52144c01e813b29f213ec0d18007004200fc0a08fbb288a560c2628de0807f002c00d803d027653e40dc84fb004239bc01f84c5288a3afa01fd5831d7d00f6005801b000e04f401094f9007a163c2d485132c6e3cbc26f803f1d32555c809887112ca382a01fc00b003600f4a7c8021000e163c2d485132c6e3cbc26f868300863c940f48f5307a200fc00e40438a26050201ec00b0036163c2d48513000e53e42ad96371e8237d4b72808327be0dea00dc00b000e0084a7c801b007a010c2d480470a5214842ac855b208e35c47b085af1eba012c3978f3310e207241b58f408097002c82394f906d23d02023c00b008616a4289803d0036001ca7c96371b7d010e005801b004253e40008599030e13740fc846100e233e422582e32ff20ba201ec00b00360084a7c80011e5e00f40c3859909ba07e42308071089658747f6403d8016010c003401b8042006c09d800b29f2408c01e804706963fb2023c00b29f2000430981c5042e061c0f481e7056a09c40359004807b002c0cf81b7006f184c020801f005b002c15a800900a202441a48036803700f400d802d00160084a7c80bb27be600a020c069056500f600d802d007a04ecb10403d8016048c0b481b729f2000401e8211045d00f600096e5032d006e005802d036e006c003802129f21f1c077887101ee144c04481670246071c01e80e52dca007201ec153009e00f47e39117207e4524084804104c610dcbb0403d82a6) (ReplayFast.packedGroup 5 0xb402a858722960004003805b000a002c01680550b0e0054a1488ff249624243e4890511260854433890710f2017412e8719035206f402380190a9220cc81596010a625cfc06784f707de058401b8009001e0034024803901ce25741018d431b3a18343078e908033001429684a5001200acb2c400b800a0054005400f800a1c64004931712121f242c580210b72407c23584f7200d002e002802f00ba001c23b80052f26002c0ff81ad0362066c0da80090b1603fc8a58f611d9e3f242aa94a10fe21f9c06281db1e31002e0058005000e003c38c876f120a219c300930f11fe457c8b997932d4a0dd486885a300b22e42007c0052f26016400380090e321dbc47f915f11f60eb48928693001e00641ed940d2db601442b483b71721006600287190ede23fc8af9838801f0014bc987190ede23fc8af88fb00b20a5a005c0050e321dbc482886700ba34a40058005000e00242c58477035a06c40da914b03b6075c49b400b800a1c643b7890510ce21bc2aa85490016180447f915f11f6017400383b3076e0004004858b075a003c00e8197094a0f4408f400f800241d413a800f01fa08840228d83035207da007d0750f8e06a40de8de11cde02542248dda80171c641aa8a2911de18e4a8c4005800a002c82f40058002002c007800704ba168c00080190a4a18bc02f85eb000a0e5403f8237000208d4105400f801200b400c800f1042002c28f873d0f16244c43391650bbd003e0168007003200041d6806b01a209c2005d6c100a600b400c800b01e61e2c488920f2d82012c0048573104217ac001862e8017001c00596c1005a168c02996c10032012c45e910f204e006c453803f058e3c6c0048c5f013a0c12005c007005a002c00c8477001200c4019800f221a07748a5403380320eb41d993930bad00c62c2914b03b607440eb81dd1e323f247d4910d012e0ecc1dc8d492a66031a016d4fd000d00ae1f8804e804703e4087934b00d5006600f804c801f002400785850b16007c025400f8b0604ec39784dd1b8e0464251400b801e07640ea81dd033a0004102803d000e042c12e8019004600ac00582c0801f00cc0ce81b50366160c0008205001e002400c8023007a001c02e847700625824110800b029a074c020802d048a02a405787e280833b140ef8f0a8063001c01e8033001e000488780310216034402040318002097410282c0804706bc0da81b30002081c102803d000e0974011803100863d9429e841302c9010e000825d040a15640b24031840a081c0008031000e0fbc0b08043039e55c413982ba8087000410382050a1a3d9437f853d029632bc15581e08063))) (q (ReplayFast.packedGroup 2 0x107c4178905037a009c42b8837051203ea001c001000a002c00a805d005a01542c38003073e01b2001c005000e002c01680550026161c00a805d0006168c03080070016001401680550026000c2d180150b0e01740068369059a06a40dd81bd1fda3afc7a08fbb00de0a0a001c03500060042006c0050016) (q (ReplayFast.packedGroup 1 0x1c0058c2d17aa238c004400b802a03e42c38101004601ac10680168003001402a8587003e000c00080150052009401d8243074a064404380a7059a) (ReplayFast.packedGroup 0 0x1e800729fa000400f8003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38857 : (runProg 6 (evenMask 217) (s38857,get4 s38857 0) p38857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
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
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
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
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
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
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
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
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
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
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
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
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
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
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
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
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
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
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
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
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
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
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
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
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h28 h32 h47 h48 h64 h78 h79 h86 h91 h96 h102 h106 h112 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38857 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3425,(R Z7458 u47 47),(R u1 Z4 1)⟩,⟨(R u48 (R u32 Z777 32) 48),(R Z4506 u102 102),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u106 Z1746 106),(R Z5527 u102 102),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2666,(R Z6494 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u68 Z167 68),Z3683,(R Z7651 u64 64),(R u68 Z167 68)⟩,⟨(R u53 Z1039 53),(R Z4712 u124 124),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z2001 u47 47),(R Z5697 u102 102),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z6702 u47 47),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3874,(R Z7781 u64 64),(R u1 Z389 1)⟩,⟨(R u32 Z1190 32),Z5288,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u106 Z2178 106),Z5858,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2934 121),(R (R Z6989 u28 28) u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4310,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1471,(R Z5412 u124 124),Z1471,Z1471⟩,⟨Z2347,Z6210,Z2347,Z2347⟩,⟨Z3208,(R Z7237 u64 64),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3503,(R Z7483 u47 47),(R u65 Z23 65)⟩,⟨(R Z885 u22 22),Z4548,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1814,(R Z5556 u124 124),Z1814,Z1814⟩,⟨Z2693,Z6546,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z207 65),Z3735,(R Z7695 u28 28),(R u65 Z207 65)⟩,⟨(R u86 Z1107 86),Z5194,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2028,(R Z5729 u124 124),Z2028,Z2028⟩,⟨(R u117 Z2834 117),(R Z6782 u28 28),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4190,Z7819,(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R Z5319 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2216,Z5958,Z2216,Z2216⟩,⟨(R u57 Z2953 57),Z7044,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4356 u91 91),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R (R Z5443 u91 91) u102 102),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2444,Z6298,Z2444,Z2444⟩,⟨Z3259,(R Z7282 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3575,(R Z7563 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z938,Z4616,Z938,Z938⟩,⟨(R u68 Z1851 68),Z5579,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2725 53),Z6602,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3787,(R Z7721 u28 28),(R Z302 u15 15)⟩,⟨(R u86 Z1126 86),(R (R Z5219 u91 91) u124 124),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2066,Z5795,Z2066,Z2066⟩,⟨(R Z2885 u64 64),Z6839,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z515 u15 15),Z4222,(R Z7843 u47 47),(R Z515 u15 15)⟩,⟨Z1317,(R Z5352 u102 102),Z1317,Z1317⟩,⟨Z2238,(R Z6026 u64 64),Z2238,Z2238⟩,⟨(R u57 Z3013 57),(R (R Z7127 u28 28) u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z700 78),Z4392,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1571,(R Z5473 u91 91),Z1571,Z1571⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6358 u28 28),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3327,(R Z7369 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3633,(R Z7604 u64 64),(R u4 Z147 4)⟩,⟨(R u4 Z982 4),Z4674,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1914 117),(R Z5674 u102 102),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2744 117),(R Z6661 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3835,(R Z7747 u64 64),(R u4 Z346 4)⟩,⟨Z1158,(R Z5254 u102 102),Z1158,Z1158⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5826,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2910,(R Z6916 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u68 Z580 68),Z4258,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1364 u28 28),Z5382,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2302,Z6138,Z2302,Z2302⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7169 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z743 79),Z4414,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u1 Z1672 1),(R Z5497 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2610,Z6430,Z2610,Z2610⟩,⟨Z3376,(R Z7433 u64 64),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3441,Z7468,(R u1 Z10 1)⟩,⟨Z811,(R Z4512 u102 102),Z811,Z811⟩,⟨Z1770,(R Z5531 u102 102),Z1770,Z1770⟩,⟨Z2672,(R Z6510 u28 28),Z2672,Z2672⟩⟩,⟨⟨(R u68 Z171 68),Z3690,(R Z7659 u64 64),(R u68 Z171 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z4716,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2007,(R (R Z5702 u102 102) u124 124),Z2007,Z2007⟩,⟨Z2806,Z6719,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z398 1),Z3878,(R Z7790 u64 64),(R u1 Z398 1)⟩,⟨(R Z1205 u22 22),Z5301,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u106 Z2184 106),Z5862,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2939 121),(R Z7000 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4314 u91 91),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1495,(R Z5416 u124 124),Z1495,Z1495⟩,⟨Z2356,Z6226,Z2356,Z2356⟩,⟨(R Z3233 u64 64),(R (R Z7247 u28 28) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3540,(R Z7488 u64 64),(R u65 Z27 65)⟩,⟨(R u86 Z895 86),Z4598,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1818,Z5561,Z1818,Z1818⟩,⟨Z2704,(R Z6566 u64 64),Z2704,Z2704⟩⟩,⟨⟨(R u65 Z214 65),Z3741,(R Z7700 u28 28),(R u65 Z214 65)⟩,⟨(R u86 Z1114 86),Z5200,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2033,Z5743,Z2033,Z2033⟩,⟨(R u117 Z2844 117),Z6791,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4197,(R Z7827 u47 47),(R (R Z462 u14 14) u42 42)⟩,⟨(R u121 Z1271 121),(R Z5325 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2221,Z5974,Z2221,Z2221⟩,⟨(R u121 Z2979 121),Z7073,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4362 u91 91),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u78 Z1545 78),(R (R Z5450 u91 91) u102 102),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2448 u112 112),Z6314,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3292,(R Z7289 u64 64),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3591,(R Z7577 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z943,Z4620,Z943,Z943⟩,⟨(R u68 Z1859 68),Z5583,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2729 53),(R Z6618 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u79 Z315 79),Z3803,(R (R Z7726 u28 28) u64 64),(R u79 Z315 79)⟩,⟨Z1131,Z5224,Z1131,Z1131⟩,⟨(R (R Z2080 u102 102) u112 112),Z5806,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z2895,(R Z6868 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u79 Z526 79),Z4236,(R Z7848 u64 64),(R u79 Z526 79)⟩,⟨Z1325,(R Z5358 u102 102),Z1325,Z1325⟩,⟨Z2242,Z6054,Z2242,Z2242⟩,⟨(R u121 Z3037 121),(R Z7134 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z704 78),Z4402,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u79 Z1599 79),(R (R Z5478 u91 91) u124 124),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6374,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3337,(R Z7394 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3642,(R Z7627 u47 47),(R u4 Z153 4)⟩,⟨(R u68 Z1002 68),(R Z4682 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1935,(R Z5678 u102 102),Z1935,Z1935⟩,⟨(R u117 Z2749 117),(R Z6670 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3841,Z7754,(R u4 Z353 4)⟩,⟨Z1164,Z5262,Z1164,Z1164⟩,⟨(R u121 Z2126 121),Z5830,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2917 57),Z6937,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4269,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z5389,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2320,Z6150,Z2320,Z2320⟩,⟨Z3158,(R Z7191 u28 28),Z3158,Z3158⟩⟩,⟨⟨(R u79 Z747 79),Z4420,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u65 Z1698 65),(R Z5501 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,(R Z6446 u64 64),Z2634,Z2634⟩,⟨Z3384,(R (R Z7441 u28 28) u47 47),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3488,Z7472,(R u1 Z14 1)⟩,⟨(R u65 Z843 65),Z4524,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1789,Z5538,Z1789,Z1789⟩,⟨Z2677,(R (R Z6522 u28 28) u47 47),Z2677,Z2677⟩⟩,⟨⟨Z175,Z3718,(R Z7681 u64 64),Z175⟩,⟨(R u117 Z1062 117),(R Z4724 u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2011,(R (R Z5706 u102 102) u124 124),Z2011,Z2011⟩,⟨(R u53 Z2810 53),Z6733,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3882,(R Z7796 u64 64),(R u65 Z415 65)⟩,⟨Z1215,Z5308,Z1215,Z1215⟩,⟨(R u106 Z2188 106),(R Z5866 u124 124),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z2943 121),(R Z7026 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4324 u91 91) u102 102),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1499,(R Z5422 u91 91),Z1499,Z1499⟩,⟨(R u78 Z2384 78),Z6262,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3243,Z7255,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3550,(R Z7518 u28 28),(R u65 Z31 65)⟩,⟨(R u86 Z903 86),Z4608,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u4 Z1828 4),Z5565,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2715,Z6577,Z2715,Z2715⟩⟩,⟨⟨Z228,Z3760,(R (R Z7704 u28 28) u64 64),Z228⟩,⟨(R u86 Z1118 86),(R Z5208 u91 91),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u48 Z2041 48),Z5748,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u117 Z2848 117),(R Z6817 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4206 u102 102),(R Z7834 u47 47),(R u78 Z472 78)⟩,⟨Z1288,Z5331,Z1288,Z1288⟩,⟨Z2225,Z5990,Z2225,Z2225⟩,⟨Z2999,Z7085,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z692 78),(R Z4367 u91 91),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1555 32),(R Z5455 u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u48 Z2472 48),Z6326,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7342 u64 64),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3596,(R (R Z7585 u28 28) u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨Z966,Z4634,Z966,Z966⟩,⟨(R u68 Z1864 68),(R Z5655 u102 102),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2736 53),Z6634,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u79 Z327 79),Z3823,(R (R (R Z7731 u28 28) u47 47) u64 64),(R u79 Z327 79)⟩,⟨Z1136,Z5230,Z1136,Z1136⟩,⟨(R u57 Z2095 57),Z5812,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2902,(R (R Z6882 u47 47) u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u4 Z548 4),(R Z4244 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1335,(R Z5362 u102 102),Z1335,Z1335⟩,⟨Z2252,Z6078,Z2252,Z2252⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7142 u47 47),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u79 Z735 79),Z4406,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u32 Z1614 32),(R Z5483 u91 91),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2581,(R Z6398 u64 64),Z2581,Z2581⟩,⟨Z3352,(R Z7410 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3651,(R Z7633 u28 28),(R u4 Z158 4)⟩,⟨(R u68 Z1010 68),Z4692,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1945,(R Z5683 u102 102),Z1945,Z1945⟩,⟨(R u53 Z2754 53),(R Z6678 u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3860,Z7759,(R u68 Z367 68)⟩,⟨Z1176,Z5266,Z1176,Z1176⟩,⟨(R u106 Z2166 106),(R Z5835 u124 124),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2922 57),Z6944,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z595,Z4296,Z595,Z595⟩,⟨(R (R Z1446 u96 96) u124 124),Z5396,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2325,(R Z6168 u64 64),Z2325,Z2325⟩,⟨(R Z3181 u64 64),Z7200,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4484 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1712,(R Z5505 u91 91),Z1712,Z1712⟩,⟨Z2649,Z6462,Z2649,Z2649⟩,⟨Z3412,Z7448,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,Z7477,(R u1 Z18 1)⟩,⟨Z859,Z4540,Z859,Z859⟩,⟨Z1803,Z5551,Z1803,Z1803⟩,⟨Z2681,(R (R Z6532 u28 28) u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z187 1),Z3726,(R Z7687 u64 64),(R u1 Z187 1)⟩,⟨(R u117 Z1069 117),Z4730,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2024,Z5721,Z2024,Z2024⟩,⟨(R u53 Z2820 53),(R Z6747 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3886,(R Z7814 u64 64),(R u65 Z424 65)⟩,⟨(R Z1233 u96 96),(R Z5313 u91 91),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2204,Z5871,Z2204,Z2204⟩,⟨(R u57 Z2947 57),(R Z7033 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4340 u91 91),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1507,(R Z5427 u91 91),Z1507,Z1507⟩,⟨(R u79 Z2440 79),(R Z6282 u47 47),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3254,(R Z7271 u64 64),Z3254,Z3254⟩⟩⟩,⟨⟨⟨Z35,Z3568,(R Z7530 u64 64),Z35⟩,⟨Z922,(R Z4612 u124 124),Z922,Z922⟩,⟨(R u4 Z1836 4),Z5575,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2721 53),Z6594,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3778,(R Z7713 u28 28),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u86 Z1122 86),(R Z5214 u91 91),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u48 Z2047 48),Z5790,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2880 u64 64),(R Z6830 u28 28),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u106 Z482 106),Z4212,Z7838,(R u106 Z482 106)⟩,⟨(R Z1312 u28 28),Z5336,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2234,Z6010,Z2234,Z2234⟩,⟨(R u57 Z3003 57),(R Z7119 u28 28),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4380,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u32 Z1562 32),(R Z5460 u91 91),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R u48 Z2480 48) u64 64),Z6342,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,⟨Z3319,(R Z7351 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3616,Z7593,(R u68 (R u65 Z117 65) 68)⟩,⟨Z970,Z4642,Z970,Z970⟩,⟨(R u53 Z1885 53),(R (R Z5660 u102 102) u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2740 117),(R Z6650 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3829,Z7735,(R u4 Z339 4)⟩,⟨Z1146,Z5234,Z1146,Z1146⟩,⟨(R u57 Z2102 57),Z5816,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2906,Z6902,Z2906,Z2906⟩⟩,⟨⟨(R u4 Z561 4),Z4250,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1339,Z5369,Z1339,Z1339⟩,⟨(R u106 Z2270 106),Z6110,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7157 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z739 79),(R Z4410 u124 124),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5487 u91 91),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2602,Z6414,Z2602,Z2602⟩,⟨Z3359,(R Z7422 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3675,(R Z7641 u28 28),(R u68 Z163 68)⟩,⟨(R u68 Z1016 68),Z4702,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1984,(R Z5693 u102 102),Z1984,Z1984⟩,⟨(R u53 Z2759 53),(R Z6690 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3864,(R Z7765 u64 64),(R u68 Z377 68)⟩,⟨Z1180,Z5281,Z1180,Z1180⟩,⟨(R u106 Z2174 106),(R Z5854 u124 124),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2929 57),Z6973,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4304 u124 124),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1455,Z5407,Z1455,Z1455⟩,⟨Z2342,Z6182,Z2342,Z2342⟩,⟨Z3200,Z7217,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z755 79),(R Z4498 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1734 u42 42),(R Z5521 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2661,(R Z6482 u47 47),Z2661,Z2661⟩,⟨Z3418,Z7454,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3427,Z7459,(R u1 Z5 1)⟩,⟨(R u48 (R u32 Z778 32) 48),(R Z4507 u102 102),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u106 Z1752 106),(R Z5528 u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2667,(R Z6497 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u68 Z168 68),Z3684,Z7654,(R u68 Z168 68)⟩,⟨(R u53 Z1041 53),Z4713,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2003 u47 47),(R Z5698 u102 102),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2784 117),(R (R Z6706 u47 47) u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3875,(R Z7784 u47 47),(R u1 Z392 1)⟩,⟨(R u32 Z1191 32),(R Z5289 u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u106 Z2179 106),Z5859,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2936 121),(R Z6990 u28 28),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4311,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1472,Z5413,Z1472,Z1472⟩,⟨Z2348,Z6214,Z2348,Z2348⟩,⟨Z3209,(R Z7239 u28 28),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3505,(R Z7485 u64 64),(R u65 Z24 65)⟩,⟨(R Z887 u22 22),Z4552,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1815,Z5557,Z1815,Z1815⟩,⟨Z2696,(R Z6558 u47 47),Z2696,Z2696⟩⟩,⟨⟨(R u65 Z208 65),Z3737,(R (R Z7696 u28 28) u64 64),(R u65 Z208 65)⟩,⟨(R u86 Z1108 86),(R Z5196 u102 102),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2029,Z5730,Z2029,Z2029⟩,⟨(R u117 Z2835 117),Z6784,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z436,(R Z4194 u91 91),(R Z7822 u64 64),Z436⟩,⟨(R u57 Z1250 57),(R Z5321 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2217,Z5962,Z2217,Z2217⟩,⟨(R u57 Z2955 57),(R Z7052 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4358 u91 91) u124 124),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u78 Z1536 78),(R (R Z5445 u91 91) u102 102),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u79 Z2445 79),Z6302,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3260,Z7285,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3577,(R (R Z7565 u47 47) u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z940,Z4617,Z940,Z940⟩,⟨(R u68 Z1853 68),Z5580,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2726 53),Z6606,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3789,(R (R Z7722 u28 28) u64 64),(R Z303 u15 15)⟩,⟨(R u86 Z1127 86),(R Z5220 u91 91),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R (R Z2077 u102 102) u112 112),Z5802,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨Z2891,(R Z6847 u64 64),Z2891,Z2891⟩⟩,⟨⟨Z517,Z4224,Z7844,Z517⟩,⟨Z1319,(R Z5354 u102 102),Z1319,Z1319⟩,⟨Z2239,(R Z6028 u64 64),Z2239,Z2239⟩,⟨(R u57 Z3014 57),Z7128,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z701 78),Z4398,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u79 Z1593 79),(R Z5475 u91 91),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6362,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3331,(R Z7376 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3635,(R Z7617 u64 64),(R u4 Z150 4)⟩,⟨(R u4 Z986 4),Z4676,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1917 117),(R Z5675 u102 102),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2745 117),(R Z6662 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3837,(R Z7751 u47 47),(R u4 Z347 4)⟩,⟨Z1160,(R (R Z5255 u102 102) u124 124),Z1160,Z1160⟩,⟨(R u121 Z2121 121),Z5827,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2911,(R Z6931 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u68 Z581 68),Z4260,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1365 u28 28),Z5384,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2316 u47 47),Z6142,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7171 u47 47) u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z744 79),Z4415,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u65 Z1689 65),(R Z5498 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,Z6434,Z2611,Z2611⟩,⟨Z3378,(R Z7434 u28 28),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3443,Z7469,(R u1 Z11 1)⟩,⟨(R u1 Z814 1),Z4518,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1782,Z5533,Z1782,Z1782⟩,⟨Z2673,(R Z6514 u28 28),Z2673,Z2673⟩⟩,⟨⟨(R u68 Z172 68),Z3691,(R Z7666 u64 64),(R u68 Z172 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4718,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2008,(R Z5703 u102 102),Z2008,Z2008⟩,⟨(R u53 Z2807 53),Z6721,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z401 1),Z3879,(R Z7791 u47 47),(R u1 Z401 1)⟩,⟨(R u86 Z1209 86),Z5303,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u106 Z2185 106),(R Z5863 u124 124),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z2940 121),(R Z7008 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4315 u91 91),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1496,Z5417,Z1496,Z1496⟩,⟨(R u48 Z2362 48),(R Z6230 u64 64),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7248,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3546,Z7495,(R u65 Z28 65)⟩,⟨(R u86 Z897 86),Z4600,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1822 4),Z5562,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2705,(R Z6568 u64 64),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z218 65),Z3756,(R Z7701 u28 28),(R u65 Z218 65)⟩,⟨(R u86 Z1115 86),(R Z5205 u124 124),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u48 Z2035 48),(R Z5744 u124 124),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u117 Z2845 117),(R Z6792 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z464 u42 42),Z4198,(R Z7829 u64 64),(R Z464 u42 42)⟩,⟨(R u121 Z1279 121),(R Z5326 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2222,Z5978,Z2222,Z2222⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7076,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4363 u91 91),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R (R (R Z5451 u91 91) u102 102) u124 124),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u48 Z2465 48),Z6316,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R (R Z3311 u112 112) u124 124),(R (R Z7291 u47 47) u64 64),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3593,(R Z7579 u28 28),Z88⟩,⟨Z950,Z4626,Z950,Z950⟩,⟨(R u68 Z1860 68),(R Z5584 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2731 53),Z6622,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u79 Z316 79),Z3805,(R (R Z7727 u28 28) u47 47),(R u79 Z316 79)⟩,⟨Z1132,Z5226,Z1132,Z1132⟩,⟨(R Z2081 u112 112),Z5807,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z2897,(R Z6873 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R u79 Z532 79),Z4238,(R (R Z7850 u47 47) u64 64),(R u79 Z532 79)⟩,⟨Z1326,(R Z5359 u102 102),Z1326,Z1326⟩,⟨(R u48 Z2248 48),(R Z6058 u28 28),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u121 Z3039 121),Z7135,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 Z732 79),Z4403,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5479 u91 91),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2560,Z6378,Z2560,Z2560⟩,⟨Z3339,(R (R Z7396 u47 47) u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3644,(R Z7629 u64 64),(R u4 Z154 4)⟩,⟨(R u68 Z1004 68),(R Z4684 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1937,(R Z5679 u102 102),Z1937,Z1937⟩,⟨(R u117 Z2751 117),(R Z6671 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3854,Z7755,(R u68 Z361 68)⟩,⟨Z1165,Z5263,Z1165,Z1165⟩,⟨(R u121 Z2128 121),(R Z5832 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2918 57),Z6940,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4284,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5393,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R Z2321 u47 47),(R Z6158 u47 47),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3175,Z7193,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z748 79),(R Z4470 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u65 Z1700 65),(R Z5502 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,(R Z6450 u28 28),Z2635,Z2635⟩,⟨Z3385,(R Z7442 u28 28),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3489,(R Z7473 u64 64),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),Z4530,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1796,(R Z5539 u124 124),Z1796,Z1796⟩,⟨Z2678,(R Z6526 u28 28),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z176 1),Z3719,(R Z7682 u47 47),(R u1 Z176 1)⟩,⟨(R u117 Z1064 117),(R Z4726 u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2012,(R Z5707 u102 102),Z2012,Z2012⟩,⟨(R u53 Z2817 53),Z6738,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3883,(R Z7802 u64 64),(R u65 Z418 65)⟩,⟨Z1218,(R Z5310 u124 124),Z1218,Z1218⟩,⟨Z2189,Z5868,Z2189,Z2189⟩,⟨(R u121 Z2944 121),(R Z7028 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4328 u91 91),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1500,(R Z5423 u91 91),Z1500,Z1500⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6266,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3244,(R Z7256 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3563,(R Z7520 u28 28),(R u65 Z32 65)⟩,⟨(R u86 Z908 86),(R Z4609 u124 124),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u4 Z1831 4),Z5572,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2716 u124 124),Z6578,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3762,(R Z7706 u28 28),(R (R Z249 u14 14) u22 22)⟩,⟨(R u86 Z1119 86),(R (R Z5210 u91 91) u102 102),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2042,Z5749,Z2042,Z2042⟩,⟨Z2859,Z6819,Z2859,Z2859⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4208 u102 102),Z7835,(R u106 (R u78 Z473 78) 106)⟩,⟨Z1305,Z5332,Z1305,Z1305⟩,⟨Z2228,Z5998,Z2228,Z2228⟩,⟨(R u57 Z3000 57),(R Z7107 u28 28),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4368 u91 91),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 Z1557 32),(R Z5456 u91 91),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R u48 (R Z2475 u47 47) 48) u64 64),Z6330,(R (R u48 (R Z2475 u47 47) 48) u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7344 u28 28),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3613,(R Z7586 u28 28),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z967 u91 91),Z4636,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1871,(R Z5657 u102 102),Z1871,Z1871⟩,⟨(R u117 Z2737 117),Z6638,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z330,Z3826,(R (R Z7732 u28 28) u64 64),Z330⟩,⟨Z1137,Z5231,Z1137,Z1137⟩,⟨(R u57 Z2097 57),Z5813,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2903,(R Z6883 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u4 Z551 4),Z4246,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1336,Z5364,Z1336,Z1336⟩,⟨(R u48 Z2259 48),(R Z6090 u47 47),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7144 u64 64),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u79 Z736 79),Z4407,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u32 Z1620 32),(R Z5484 u91 91),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2582,Z6402,Z2582,Z2582⟩,⟨Z3353,(R Z7412 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3671,(R Z7634 u28 28),(R u68 Z160 68)⟩,⟨(R u68 Z1012 68),Z4696,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1948,(R (R Z5684 u102 102) u124 124),Z1948,Z1948⟩,⟨(R u53 Z2755 53),Z6682,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3861,(R Z7760 u47 47),(R u68 Z371 68)⟩,⟨Z1177,Z5277,Z1177,Z1177⟩,⟨(R u106 Z2167 106),(R Z5836 u124 124),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2926 57),(R Z6945 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z599,Z4298,Z599,Z599⟩,⟨Z1447,Z5403,Z1447,Z1447⟩,⟨Z2330,Z6170,Z2330,Z2330⟩,⟨(R Z3182 u64 64),(R Z7201 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4490 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1715,(R (R Z5506 u91 91) u124 124),Z1715,Z1715⟩,⟨Z2658,Z6469,Z2658,Z2658⟩,⟨Z3413,Z7449,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,(R Z7478 u64 64),(R u65 Z20 65)⟩,⟨Z864,(R Z4542 u124 124),Z864,Z864⟩,⟨Z1805,Z5553,Z1805,Z1805⟩,⟨Z2683,Z6534,Z2683,Z2683⟩⟩,⟨⟨(R u1 Z192 1),Z3729,(R Z7688 u28 28),(R u1 Z192 1)⟩,⟨(R u86 Z1103 86),Z4731,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2025,(R Z5722 u124 124),Z2025,Z2025⟩,⟨(R u53 Z2821 53),(R Z6763 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3939,(R (R Z7816 u47 47) u64 64),(R u65 Z427 65)⟩,⟨Z1235,(R (R Z5315 u91 91) u102 102),Z1235,Z1235⟩,⟨(R Z2210 u47 47),(R Z5872 u124 124),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2948 57),(R (R Z7035 u47 47) u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4346 u91 91),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1513 32),(R (R Z5428 u91 91) u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2441,(R Z6290 u64 64),Z2441,Z2441⟩,⟨Z3256,(R Z7275 u47 47),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3570,(R Z7538 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z926,Z4613,Z926,Z926⟩,⟨(R u4 Z1837 4),Z5576,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2722 53),(R Z6597 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3780,(R (R Z7715 u28 28) u47 47),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u86 Z1123 86),(R Z5216 u91 91),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u48 Z2050 48),Z5792,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2881 u64 64),(R Z6833 u28 28),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4217,(R Z7839 u64 64),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1313,(R Z5337 u124 124),Z1313,Z1313⟩,⟨Z2235,Z6014,Z2235,Z2235⟩,⟨(R u57 Z3010 57),(R Z7122 u28 28),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z697 78),Z4385,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1564,(R (R Z5461 u91 91) u124 124),Z1564,Z1564⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6346 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3321,(R (R Z7352 u28 28) u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3617,(R Z7594 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z973 4),Z4644,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1909 117),(R Z5661 u102 102),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2741 117),Z6653,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3830,Z7736,(R u4 Z340 4)⟩,⟨Z1148,(R Z5247 u102 102),Z1148,Z1148⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5823,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2907,Z6907,Z2907,Z2907⟩⟩,⟨⟨(R u4 Z564 4),Z4252,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1340,(R Z5370 u124 124),Z1340,Z1340⟩,⟨(R u106 Z2272 106),Z6122,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7160 u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z740 79),(R Z4411 u124 124),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z5494 u91 91),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨Z2607,Z6418,Z2607,Z2607⟩,⟨Z3372,(R Z7423 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3677,(R (R Z7642 u28 28) u64 64),(R u68 Z164 68)⟩,⟨Z1023,Z4704,Z1023,Z1023⟩,⟨Z1990,(R Z5694 u102 102),Z1990,Z1990⟩,⟨(R u53 Z2761 53),Z6694,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3866,(R (R Z7767 u47 47) u64 64),(R u68 Z378 68)⟩,⟨Z1181,(R Z5282 u124 124),Z1181,Z1181⟩,⟨(R u106 Z2175 106),Z5855,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2930 121),(R Z6981 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4306,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1461,Z5408,Z1461,Z1461⟩,⟨Z2344,Z6186,Z2344,Z2344⟩,⟨Z3205,(R Z7226 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u79 Z756 79),(R Z4500 u102 102),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1735,(R Z5523 u102 102),Z1735,Z1735⟩,⟨Z2662,Z6486,Z2662,Z2662⟩,⟨Z3420,Z7455,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3428,(R Z7460 u64 64),(R u1 Z8 1)⟩,⟨(R u79 (R u78 Z785 78) 79),(R Z4508 u102 102),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R Z1761 u102 102),(R (R Z5529 u102 102) u124 124),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2668,(R Z6498 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u68 Z169 68),Z3686,Z7655,(R u68 Z169 68)⟩,⟨(R u53 Z1043 53),Z4714,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2004,(R (R Z5699 u102 102) u124 124),Z2004,Z2004⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z6710 u64 64),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3876,(R Z7786 u64 64),(R u1 Z395 1)⟩,⟨(R u32 Z1200 32),Z5290,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u106 Z2180 106),(R Z5860 u124 124),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2937 121),(R (R Z6991 u28 28) u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4312,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1473,Z5414,Z1473,Z1473⟩,⟨(R u48 Z2350 48),Z6218,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3211,(R Z7242 u28 28),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3521,(R Z7486 u47 47),(R u65 Z25 65)⟩,⟨Z888,Z4590,Z888,Z888⟩,⟨Z1816,Z5558,Z1816,Z1816⟩,⟨Z2698,Z6562,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z212 65),Z3738,(R Z7698 u28 28),(R u65 Z212 65)⟩,⟨(R u86 Z1110 86),Z5197,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2030,Z5738,Z2030,Z2030⟩,⟨(R u117 Z2836 117),Z6787,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z440,(R Z4195 u91 91),(R Z7824 u47 47),Z440⟩,⟨(R u121 Z1268 121),(R Z5322 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2219,Z5966,Z2219,Z2219⟩,⟨(R u121 Z2977 121),(R Z7067 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4360 u91 91) u124 124),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R (R Z5446 u91 91) u102 102),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R u79 Z2446 79),(R Z6306 u28 28),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3261,(R Z7286 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3579,(R Z7566 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z941,Z4618,Z941,Z941⟩,⟨(R u68 Z1854 68),(R Z5581 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2727 53),Z6610,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z304,Z3799,(R (R Z7724 u28 28) u47 47),Z304⟩,⟨(R u86 Z1128 86),(R Z5221 u91 91),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z5804 u124 124),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z2892,(R Z6855 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R Z518 u15 15),Z4230,(R Z7845 u64 64),(R Z518 u15 15)⟩,⟨Z1320,(R Z5355 u102 102),Z1320,Z1320⟩,⟨Z2240,Z6034,Z2240,Z2240⟩,⟨(R u57 Z3015 57),Z7129,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z702 78),Z4400,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1594,(R Z5476 u91 91),Z1594,Z1594⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6366,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3333,(R Z7387 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3637,(R Z7620 u47 47),(R u4 Z151 4)⟩,⟨(R u4 Z989 4),Z4678,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1919 u102 102),(R Z5676 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u117 Z2747 117),Z6666,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3839,Z7752,(R u4 Z351 4)⟩,⟨Z1161,(R Z5256 u102 102),Z1161,Z1161⟩,⟨(R u121 Z2123 121),Z5828,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2914 57),Z6934,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4266 u102 102),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1367,(R Z5387 u124 124),Z1367,Z1367⟩,⟨(R Z2318 u47 47),Z6146,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7172 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z745 79),Z4416,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u65 Z1692 65),(R Z5499 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,(R Z6438 u47 47),Z2613,Z2613⟩,⟨Z3380,(R Z7435 u28 28),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3445,Z7470,(R u1 Z12 1)⟩,⟨(R u1 Z823 1),Z4520,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1787,Z5534,Z1787,Z1787⟩,⟨Z2674,(R Z6518 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u68 Z173 68),Z3692,(R Z7672 u64 64),(R u68 Z173 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4720,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2009,(R Z5704 u102 102),Z2009,Z2009⟩,⟨(R u53 Z2808 53),Z6725,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z402 1),Z3880,(R Z7793 u64 64),(R u1 Z402 1)⟩,⟨(R u86 Z1211 86),Z5305,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u106 Z2186 106),Z5864,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2941 121),(R Z7015 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4316 u91 91),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1497,(R (R Z5419 u91 91) u102 102),Z1497,Z1497⟩,⟨(R u106 Z2380 106),Z6234,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7249,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3547,(R Z7501 u28 28),(R u65 Z29 65)⟩,⟨Z899,Z4604,Z899,Z899⟩,⟨(R u4 Z1825 4),(R Z5563 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2713 u124 124),Z6570,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u65 Z219 65),Z3758,(R (R Z7702 u28 28) u47 47),(R u65 Z219 65)⟩,⟨(R u86 Z1116 86),Z5206,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u48 Z2038 48),Z5745,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u117 Z2846 117),Z6800,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4199,(R (R Z7831 u47 47) u64 64),(R (R Z465 u14 14) u42 42)⟩,⟨(R u121 Z1280 121),(R Z5328 u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2223,Z5982,Z2223,Z2223⟩,⟨(R u121 Z2981 121),Z7080,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4364 u91 91),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1553,(R (R Z5452 u91 91) u102 102),Z1553,Z1553⟩,⟨(R u48 Z2467 48),Z6318,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7292 u64 64),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3594,(R Z7582 u28 28),(R u4 (R u1 Z89 1) 4)⟩,⟨Z956,Z4628,Z956,Z956⟩,⟨(R u68 Z1862 68),(R Z5585 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2732 53),(R Z6626 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u79 Z321 79),Z3806,(R Z7728 u28 28),(R u79 Z321 79)⟩,⟨Z1134,Z5227,Z1134,Z1134⟩,⟨(R (R Z2082 u102 102) u112 112),Z5809,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨Z2899,(R Z6877 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R Z543 u91 91),Z4240,(R Z7851 u64 64),(R Z543 u91 91)⟩,⟨Z1328,(R (R Z5360 u102 102) u124 124),Z1328,Z1328⟩,⟨(R u48 Z2249 48),Z6070,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7136 u64 64),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u79 Z733 79),Z4404,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u32 Z1608 32),(R Z5480 u91 91),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2572,(R Z6390 u47 47),Z2572,Z2572⟩,⟨Z3341,(R Z7397 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3647,(R (R Z7631 u47 47) u64 64),(R u4 Z156 4)⟩,⟨(R u68 Z1006 68),Z4686,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1939,(R Z5681 u102 102),Z1939,Z1939⟩,⟨(R u117 Z2752 117),(R Z6672 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3858,Z7757,(R u68 Z365 68)⟩,⟨Z1172,Z5264,Z1172,Z1172⟩,⟨(R u106 Z2163 106),Z5833,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2920 57),Z6941,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4290,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5394 u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2322,Z6162,Z2322,Z2322⟩,⟨(R Z3179 u64 64),Z7196,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4472 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u65 Z1703 65),(R (R Z5503 u91 91) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2639,Z6454,Z2639,Z2639⟩,⟨Z3386,(R (R Z7443 u28 28) u64 64),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3491,Z7474,(R u1 Z16 1)⟩,⟨(R u65 Z849 65),Z4536,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1799,Z5540,Z1799,Z1799⟩,⟨Z2679,(R (R Z6529 u28 28) u64 64),Z2679,Z2679⟩⟩,⟨⟨(R u1 Z180 1),Z3721,(R Z7684 u64 64),(R u1 Z180 1)⟩,⟨(R u117 Z1065 117),(R Z4728 u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2013,Z5717,Z2013,Z2013⟩,⟨(R u53 Z2818 53),Z6740,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3884,(R Z7807 u64 64),(R u65 Z421 65)⟩,⟨(R u86 Z1221 86),(R Z5311 u124 124),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2193,(R Z5869 u124 124),Z2193,Z2193⟩,⟨(R u121 Z2945 121),(R Z7030 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4335 u91 91),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u32 Z1501 32),(R Z5425 u91 91),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2438,Z6270,Z2438,Z2438⟩,⟨Z3245,Z7259,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3564,Z7522,(R u65 Z33 65)⟩,⟨Z914,(R Z4610 u124 124),Z914,Z914⟩,⟨(R u4 Z1833 4),Z5573,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2717 u124 124),Z6582,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R Z250 u14 14),Z3763,(R Z7710 u28 28),(R Z250 u14 14)⟩,⟨(R u86 Z1120 86),(R Z5211 u91 91),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u48 Z2044 48),(R Z5750 u124 124),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2875,Z6823,Z2875,Z2875⟩⟩,⟨⟨(R u106 Z476 106),Z4210,(R Z7836 u64 64),(R u106 Z476 106)⟩,⟨(R Z1310 u28 28),Z5334,(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2230,Z6002,Z2230,Z2230⟩,⟨(R u57 Z3001 57),Z7108,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z694 78),(R Z4374 u102 102),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u32 Z1558 32),(R Z5458 u91 91),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R (R u48 (R Z2477 u47 47) 48) u64 64),Z6334,(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7347 u28 28),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3614,(R (R Z7587 u28 28) u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z968 u91 91),(R Z4638 u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1874 53),(R Z5658 u102 102),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2738 117),(R Z6642 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z334,Z3827,Z7733,Z334⟩,⟨Z1141,(R Z5232 u124 124),Z1141,Z1141⟩,⟨(R u57 Z2099 57),(R Z5814 u124 124),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2904,(R Z6898 u47 47),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z555 4),Z4247,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1337,Z5365,Z1337,Z1337⟩,⟨(R u48 Z2261 48),(R Z6098 u64 64),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7151 u64 64),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u79 Z737 79),Z4408,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R Z5485 u91 91) u124 124),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨Z2585,(R Z6406 u28 28),Z2585,Z2585⟩,⟨Z3355,Z7414,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3672,(R Z7637 u28 28),(R u68 Z161 68)⟩,⟨(R u68 Z1013 68),(R Z4698 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1949,(R Z5685 u102 102),Z1949,Z1949⟩,⟨(R u53 Z2756 53),(R Z6686 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3862,(R Z7762 u64 64),(R u68 Z372 68)⟩,⟨Z1178,Z5279,Z1178,Z1178⟩,⟨(R u106 Z2169 106),Z5837,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2927 57),(R Z6970 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z618,Z4300,Z618,Z618⟩,⟨Z1449,(R Z5405 u124 124),Z1449,Z1449⟩,⟨Z2334,Z6174,Z2334,Z2334⟩,⟨Z3183,Z7205,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z753 79),(R Z4492 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1718,(R (R Z5507 u91 91) u124 124),Z1718,Z1718⟩,⟨Z2659,Z6470,Z2659,Z2659⟩,⟨Z3415,(R Z7452 u64 64),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,Z7481,(R u65 Z21 65)⟩,⟨Z873,(R Z4544 u124 124),Z873,Z873⟩,⟨Z1808,Z5554,Z1808,Z1808⟩,⟨Z2684,Z6536,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z202 65),Z3732,(R Z7691 u28 28),(R u65 Z202 65)⟩,⟨(R u86 Z1104 86),Z4732,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2026,Z5723,Z2026,Z2026⟩,⟨(R u53 Z2822 53),(R Z6778 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3954,(R Z7817 u64 64),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R Z5316 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2212 u47 47),Z5895,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2950 57),(R Z7036 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4352 u91 91),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u86 Z1531 86),(R Z5429 u91 91),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u79 Z2442 79),(R Z6292 u64 64),(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3257,(R Z7277 u64 64),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3572,(R Z7556 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z928,Z4614,Z928,Z928⟩,⟨(R u4 Z1838 4),Z5577,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2723 53),(R Z6598 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z281,Z3784,(R (R Z7717 u28 28) u64 64),Z281⟩,⟨(R u86 Z1124 86),(R Z5217 u91 91),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2053,(R Z5793 u124 124),Z2053,Z2053⟩,⟨(R Z2883 u64 64),(R Z6837 u28 28),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z493,Z4219,(R (R Z7841 u47 47) u64 64),Z493⟩,⟨Z1315,Z5338,Z1315,Z1315⟩,⟨Z2236,(R Z6018 u47 47),Z2236,Z2236⟩,⟨(R u57 Z3011 57),(R (R Z7125 u28 28) u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z698 78),Z4387,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1566,(R Z5462 u91 91),Z1566,Z1566⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6348 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3323,Z7353,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3619,(R Z7596 u64 64),(R u4 Z144 4)⟩,⟨(R u4 Z976 4),Z4646,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1911 117),(R Z5662 u102 102),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2742 117),Z6654,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3832,Z7739,(R u4 Z341 4)⟩,⟨Z1151,(R Z5249 u102 102),Z1151,Z1151⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5824,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2908,Z6910,Z2908,Z2908⟩⟩,⟨⟨(R u68 Z574 68),(R Z4254 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1358,Z5371,Z1358,Z1358⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6126 u28 28),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7162 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z741 79),(R Z4412 u124 124),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1659,(R Z5495 u91 91),Z1659,Z1659⟩,⟨Z2608,Z6422,Z2608,Z2608⟩,⟨Z3373,Z7425,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3680,Z7643,(R u68 Z165 68)⟩,⟨(R u53 Z1036 53),Z4708,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z1998 u47 47),(R (R Z5695 u102 102) u124 124),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2780 117),(R Z6698 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3868,(R Z7768 u64 64),(R u68 Z379 68)⟩,⟨Z1182,Z5283,Z1182,Z1182⟩,⟨(R u106 Z2176 106),Z5856,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2932 121),(R Z6983 u28 28),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4308,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1469,(R Z5409 u124 124),Z1469,Z1469⟩,⟨Z2345,Z6202,Z2345,Z2345⟩,⟨Z3206,Z7228,Z3206,Z3206⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4502 u102 102) u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1736 u42 42),(R Z5524 u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2663,(R Z6490 u64 64),Z2663,Z2663⟩,⟨Z3422,Z7456,Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3430,(R Z7467 u64 64),(R u1 Z9 1)⟩,⟨(R u79 (R u78 Z786 78) 79),(R Z4510 u102 102),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1765,(R Z5530 u102 102),Z1765,Z1765⟩,⟨Z2671,(R Z6502 u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u68 Z170 68),Z3689,(R Z7657 u47 47),(R u68 Z170 68)⟩,⟨(R Z1044 u22 22),Z4715,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2005,(R Z5700 u102 102),Z2005,Z2005⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6716,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3877,(R Z7788 u47 47),(R u1 Z396 1)⟩,⟨(R u32 Z1202 32),(R Z5300 u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u106 Z2183 106),(R Z5861 u124 124),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2938 121),Z6992,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z4313 u91 91),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1474,(R Z5415 u124 124),Z1474,Z1474⟩,⟨(R u48 Z2351 48),(R Z6222 u47 47),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7246 u28 28),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3538,(R (R Z7487 u47 47) u64 64),(R u65 Z26 65)⟩,⟨(R Z890 u22 22),Z4592,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1817,Z5560,Z1817,Z1817⟩,⟨Z2699,(R Z6565 u64 64),Z2699,Z2699⟩⟩,⟨⟨(R u65 Z213 65),Z3739,(R Z7699 u28 28),(R u65 Z213 65)⟩,⟨(R u86 Z1113 86),Z5199,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u48 Z2032 48),Z5741,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u117 Z2843 117),Z6788,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4196 u91 91),(R Z7826 u64 64),(R Z461 u14 14)⟩,⟨(R u121 Z1270 121),(R (R Z5324 u91 91) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2220,Z5970,Z2220,Z2220⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7071 u28 28),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4361 u91 91),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u86 Z1544 86),(R (R Z5448 u91 91) u102 102),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u79 Z2447 79),Z6310,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3263,(R Z7287 u47 47),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3589,(R Z7567 u28 28),(R u68 (R u65 Z64 65) 68)⟩,⟨Z942,Z4619,Z942,Z942⟩,⟨(R u68 Z1857 68),Z5582,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2728 53),Z6614,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z307 u15 15),Z3801,(R Z7725 u28 28),(R Z307 u15 15)⟩,⟨Z1129,(R Z5223 u102 102),Z1129,Z1129⟩,⟨(R Z2079 u102 102),Z5805,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z2893,(R Z6862 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R Z519 u15 15),Z4234,(R (R Z7847 u47 47) u64 64),(R Z519 u15 15)⟩,⟨Z1322,(R Z5357 u102 102),Z1322,Z1322⟩,⟨Z2241,Z6042,Z2241,Z2241⟩,⟨(R u121 Z3036 121),Z7131,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z703 78),Z4401,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u79 Z1595 79),(R Z5477 u91 91),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6370,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3335,(R Z7391 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3641,(R Z7622 u64 64),(R u4 Z152 4)⟩,⟨(R u68 Z999 68),Z4680,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1931,(R (R Z5677 u102 102) u124 124),Z1931,Z1931⟩,⟨(R u117 Z2748 117),(R Z6669 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3840,(R Z7753 u64 64),(R u4 Z352 4)⟩,⟨Z1163,Z5259,Z1163,Z1163⟩,⟨(R u121 Z2125 121),(R Z5829 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2916 57),(R Z6935 u28 28),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4268 u102 102),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5388,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2319 u47 47),Z6149,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7187 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z746 79),Z4418,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u65 Z1694 65),(R (R Z5500 u91 91) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,Z6442,Z2623,Z2623⟩,⟨Z3382,(R Z7438 u28 28),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3446,(R Z7471 u47 47),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),Z4522,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,Z5537,Z1788,Z1788⟩,⟨Z2675,(R (R Z6521 u28 28) u47 47),Z2675,Z2675⟩⟩,⟨⟨(R u68 Z174 68),Z3716,(R Z7677 u64 64),(R u68 Z174 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4722 u124 124),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2010,(R (R Z5705 u102 102) u124 124),Z2010,Z2010⟩,⟨(R u53 Z2809 53),(R Z6730 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z405 1),Z3881,(R (R Z7795 u47 47) u64 64),(R u1 Z405 1)⟩,⟨(R u86 Z1212 86),(R Z5307 u124 124),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u106 Z2187 106),Z5865,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z2942 121),(R Z7021 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4322 u91 91) u102 102),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1498,(R Z5420 u91 91),Z1498,Z1498⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z6250 u28 28),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R Z3237 u47 47),(R Z7254 u47 47),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3548,(R Z7511 u64 64),(R u65 Z30 65)⟩,⟨(R u86 Z901 86),Z4606,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u4 Z1827 4),Z5564,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2714 u124 124),Z6574,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨Z225,Z3759,(R Z7703 u28 28),Z225⟩,⟨(R u86 Z1117 86),Z5207,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u48 Z2039 48),(R Z5747 u124 124),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u117 Z2847 117),(R Z6805 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4200,(R Z7832 u64 64),(R (R Z466 u14 14) u42 42)⟩,⟨(R Z1282 u91 91),Z5329,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2224,(R Z5986 u28 28),Z2224,Z2224⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7081 u64 64),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4366 u91 91),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u32 Z1554 32),(R (R Z5453 u91 91) u102 102),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u48 Z2469 48),Z6322,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7306 u64 64),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3595,(R Z7583 u28 28),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z964 u91 91),Z4632,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1863 68),Z5586,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2735 53),Z6630,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u79 Z322 79),Z3808,(R (R Z7729 u28 28) u64 64),(R u79 Z322 79)⟩,⟨Z1135,Z5229,Z1135,Z1135⟩,⟨Z2083,(R Z5811 u124 124),Z2083,Z2083⟩,⟨Z2901,(R Z6880 u64 64),Z2901,Z2901⟩⟩,⟨⟨Z546,(R Z4242 u124 124),(R (R Z7852 u47 47) u64 64),Z546⟩,⟨Z1329,(R Z5361 u102 102),Z1329,Z1329⟩,⟨Z2250,Z6074,Z2250,Z2250⟩,⟨(R Z3073 u64 64),Z7139,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u79 Z734 79),Z4405,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u32 Z1609 32),(R Z5482 u91 91),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2576,Z6394,Z2576,Z2576⟩,⟨Z3351,Z7402,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3649,(R Z7632 u64 64),(R u4 Z157 4)⟩,⟨(R u68 Z1008 68),Z4690,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1942,(R Z5682 u102 102),Z1942,Z1942⟩,⟨Z2753,Z6674,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z366 68),Z3859,(R Z7758 u64 64),(R u68 Z366 68)⟩,⟨Z1174,(R Z5265 u124 124),Z1174,Z1174⟩,⟨(R u106 Z2164 106),Z5834,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2921 57),(R Z6943 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4294,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5395,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2323,(R Z6166 u64 64),Z2323,Z2323⟩,⟨(R Z3180 u64 64),Z7197,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4482 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1706,(R Z5504 u91 91),Z1706,Z1706⟩,⟨Z2648,Z6458,Z2648,Z2648⟩,⟨Z3390,Z7447,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3493,(R Z7476 u47 47),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),Z4538,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1802,Z5541,Z1802,Z1802⟩,⟨Z2680,(R (R Z6530 u28 28) u64 64),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z186 1),Z3722,(R (R Z7686 u47 47) u64 64),(R u1 Z186 1)⟩,⟨(R u117 Z1067 117),Z4729,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2021,Z5720,Z2021,Z2021⟩,⟨(R u53 Z2819 53),Z6742,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3885,(R Z7811 u64 64),(R u65 Z422 65)⟩,⟨(R u86 Z1224 86),Z5312,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2198,(R Z5870 u124 124),Z2198,Z2198⟩,⟨Z2946,(R Z7031 u47 47),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z679 78),(R Z4336 u91 91),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1504 32),(R Z5426 u91 91),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2439,Z6274,Z2439,Z2439⟩,⟨Z3247,(R Z7264 u64 64),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3566,Z7527,(R u65 Z34 65)⟩,⟨Z917,(R Z4611 u124 124),Z917,Z917⟩,⟨(R u4 Z1834 4),(R Z5574 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2718 u124 124),(R Z6590 u47 47),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3776,(R (R Z7711 u28 28) u64 64),(R (R Z254 u14 14) u22 22)⟩,⟨(R u86 Z1121 86),(R Z5213 u91 91),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u48 Z2045 48),Z5752,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2878,(R Z6828 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4211,(R Z7837 u47 47),(R u106 (R u78 Z479 78) 106)⟩,⟨(R Z1311 u28 28),Z5335,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2233,Z6006,Z2233,Z2233⟩,⟨(R u57 Z3002 57),(R Z7117 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4376 u102 102),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1560 32),(R Z5459 u91 91),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R u48 (R Z2478 u47 47) 48) u64 64),(R Z6338 u47 47),(R (R u48 (R Z2478 u47 47) 48) u64 64),(R (R u48 (R Z2478 u47 47) 48) u64 64)⟩,⟨Z3317,(R (R Z7350 u28 28) u47 47),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3615,Z7588,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z969 u91 91),(R Z4640 u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1879 53),(R Z5659 u102 102),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2739 117),Z6646,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3828,Z7734,(R u4 Z335 4)⟩,⟨Z1143,Z5233,Z1143,Z1143⟩,⟨(R u57 Z2100 57),(R Z5815 u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2905,(R Z6900 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u4 Z557 4),Z4248,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1338,Z5368,Z1338,Z1338⟩,⟨(R Z2266 u42 42),(R Z6100 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7155 u47 47),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u79 Z738 79),(R Z4409 u124 124),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z5486 u91 91),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨Z2599,Z6410,Z2599,Z2599⟩,⟨Z3357,Z7421,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3674,(R (R Z7640 u28 28) u47 47),(R u68 Z162 68)⟩,⟨(R u68 Z1015 68),(R Z4700 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1977,(R Z5686 u102 102),Z1977,Z1977⟩,⟨(R u53 Z2758 53),(R Z6688 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3863,(R Z7763 u47 47),(R u68 Z373 68)⟩,⟨Z1179,Z5280,Z1179,Z1179⟩,⟨(R u106 Z2173 106),Z5853,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2928 57),Z6972,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z619,(R Z4302 u124 124),Z619,Z619⟩,⟨Z1450,Z5406,Z1450,Z1450⟩,⟨Z2336,Z6178,Z2336,Z2336⟩,⟨Z3199,(R Z7214 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z754 79),(R Z4496 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1724,(R Z5508 u91 91),Z1724,Z1724⟩,⟨Z2660,Z6478,Z2660,Z2660⟩,⟨Z3417,Z7453,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,(R Z7482 u64 64),(R u65 Z22 65)⟩,⟨Z879,Z4546,Z879,Z879⟩,⟨Z1813,Z5555,Z1813,Z1813⟩,⟨Z2692,Z6538,Z2692,Z2692⟩⟩,⟨⟨(R u65 Z206 65),Z3733,(R (R Z7694 u28 28) u47 47),(R u65 Z206 65)⟩,⟨(R u86 Z1105 86),(R Z5193 u91 91),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2027,Z5728,Z2027,Z2027⟩,⟨(R u117 Z2833 117),Z6781,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z3962 u124 124),Z7818,(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R Z5318 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2215 u47 47),Z5954,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2951 57),(R Z7042 u28 28),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4354 u91 91),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u78 Z1532 78),(R Z5430 u91 91),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u79 Z2443 79),Z6294,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3258,(R Z7280 u47 47),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3574,(R Z7560 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z935,Z4615,Z935,Z935⟩,⟨(R u68 Z1848 68),(R Z5578 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2724 53),(R Z6600 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z297,Z3786,(R (R Z7720 u28 28) u47 47),Z297⟩,⟨(R u86 Z1125 86),(R Z5218 u91 91),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2062,Z5794,Z2062,Z2062⟩,⟨(R Z2884 u64 64),(R (R Z6838 u28 28) u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R Z514 u15 15),Z4220,(R Z7842 u64 64),(R Z514 u15 15)⟩,⟨Z1316,Z5339,Z1316,Z1316⟩,⟨Z2237,Z6022,Z2237,Z2237⟩,⟨(R u57 Z3012 57),(R Z7126 u28 28),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z699 78),Z4388,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1568,(R Z5463 u91 91),Z1568,Z1568⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6350,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3325,(R Z7361 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3620,(R Z7602 u47 47),(R u4 Z145 4)⟩,⟨(R u4 Z980 4),Z4648,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1913 117),(R Z5672 u102 102),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2743 117),Z6658,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3833,(R Z7740 u64 64),(R u4 Z345 4)⟩,⟨Z1155,(R Z5250 u102 102),Z1155,Z1155⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5825 u124 124),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2909,(R Z6914 u47 47),Z2909,Z2909⟩⟩,⟨⟨(R u68 Z577 68),(R Z4256 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1363 u28 28),Z5372,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,Z6137,Z2295,Z2295⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7166 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z742 79),Z4413,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u1 Z1663 1),(R (R Z5496 u91 91) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2609,Z6426,Z2609,Z2609⟩,⟨Z3375,Z7428,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3682,(R Z7649 u47 47),(R u68 Z166 68)⟩,⟨(R u53 Z1038 53),(R Z4710 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1999 u47 47),(R Z5696 u102 102),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u117 Z2781 117),(R Z6700 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z387,Z3873,(R Z7775 u64 64),Z387⟩,⟨(R u32 Z1187 32),Z5284,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u106 Z2177 106),(R Z5857 u124 124),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2933 121),(R Z6986 u28 28),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4309,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1470,Z5410,Z1470,Z1470⟩,⟨Z2346,Z6206,Z2346,Z2346⟩,⟨Z3207,Z7233,Z3207,Z3207⟩⟩,⟨⟨Z758,(R (R Z4504 u102 102) u124 124),Z758,Z758⟩,⟨(R Z1738 u42 42),(R Z5526 u102 102),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2665,(R Z6492 u64 64),Z2665,Z2665⟩,⟨Z3424,Z7457,Z3424,Z3424⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38857 ok38857)
