import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s33654 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3424613) (lf 155655) (lf 155655)) (node (lf 10846928731713944436742) (lf 1080958476085723180) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1663171) (lf 9371972927815693402198) (lf 1663171) (lf 1663171)) (node (lf 8389500973) (lf 7231862348601457147924) (lf 8389500973) (lf 8389500973))) (node (node (lf 1138699) (lf 1144008872278605868) (lf 1138699) (lf 1138699)) (node (lf 12752126122) (lf 981883680853753908) (lf 12752126122) (lf 12752126122)) (node (lf 103367511432038939215151126) (lf 124806381305870) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007221) (lf 1153018272770555942) (lf 2007221) (lf 2007221))) (node (node (lf 10268876947) (lf 1144016568389681159) (lf 10268876947) (lf 10268876947)) (node (lf 105015777091735) (lf 9371927874227233570870) (lf 105015777091735) (lf 105015777091735)) (node (lf 17114603743) (lf 140754333990944) (lf 17114603743) (lf 17114603743)) (lf 14093884496544365527102)) (node (node (lf 14832279693) (lf 1026943869403299936) (lf 14832279693) (lf 14832279693)) (node (lf 4228259873) (lf 138546787287116) (lf 4228259873) (lf 4228259873)) (node (lf 9003056068993060733092) (lf 1022439174492110918) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3309861))) (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 3288670245) (lf 8265123224305089069100) (lf 3288670245) (lf 3288670245)) (node (lf 13960298694) (lf 9371981937213971415130) (lf 13960298694) (lf 13960298694)) (node (lf 111225344864161882050265136) (lf 1153025968278323222) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 9887797121270128132100) (lf 1026919680147488820) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1466419) (lf 8412724202890844700724) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 1022413882368851988) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783959) (lf 1153035865627951152) (lf 17114783959) (lf 17114783959))) (node (node (lf 7896026202252887867526) (lf 139646433067013) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107974297) (lf 1008908577555447866) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287299617) (lf 1022424878693253158) (lf 53332287299617) (lf 53332287299617)) (lf 141304224686305)) (node (node (lf 14966841495) (lf 1135033558861054054) (lf 14966841495) (lf 14966841495)) (node (lf 46734412161093) (lf 1080987063388209228) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129454227529) (lf 127558584336488) (lf 62129454227529) (lf 62129454227529)) (lf 3375425))) (node (node (node (lf 1613957) (lf 3359103) (lf 1613957) (lf 1613957)) (node (lf 3959791659) (lf 9298194935630231552044) (lf 3959791659) (lf 3959791659)) (node (lf 16175079633) (lf 9372026978707803340900) (lf 16175079633) (lf 16175079633)) (node (lf 1153054011328954544) (lf 1153018272367902752) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 3288473613) (lf 100064618446902) (lf 3288473613) (lf 3288473613)) (node (lf 6863008549520194945170) (lf 8043618185729653817398) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1008925627905540248) (lf 1022424877619511318) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16443449529) (lf 990900782423916606) (lf 16443449529) (lf 16443449529))) (node (node (lf 12416393365) (lf 138547391594580) (lf 12416393365) (lf 12416393365)) (node (lf 1126002723126591642) (lf 8412679170193105797178) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 141302345474265) (lf 140749300326448) (lf 141302345474265) (lf 141302345474265)) (lf 3244301)) (node (node (lf 15100813465) (lf 8264952087519248678956) (lf 15100813465) (lf 15100813465)) (node (lf 15503794375) (lf 1144031961552699476) (lf 15503794375) (lf 15503794375)) (node (lf 16175145129) (lf 1153011673955860492) (lf 16175145129) (lf 16175145129)) (lf 3457357))) (node (node (node (lf 79791760605869320014184452) (lf 94563100622855) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3020201997) (lf 8043618184630142189620) (lf 3020201997) (lf 3020201997)) (node (lf 981902380672499858) (lf 1022424876948422668) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023603) (lf 1153040262600785952) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 981886982408585274) (lf 10134659219) (lf 10134659219)) (node (lf 828761849185206420) (lf 1026920777310175286) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9224371956382669815962) (lf 1044959918455324698) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072827) (lf 140752254009424) (lf 2072827) (lf 2072827))) (node (node (lf 14698111115) (lf 1144031962022789206) (lf 14698111115) (lf 14698111115)) (node (lf 8523341879) (lf 8486529196882861523002) (lf 8523341879) (lf 8523341879)) (node (lf 827491) (lf 124809335259198) (lf 827491) (lf 827491)) (lf 3211543)) (node (node (lf 88255274414891845003001860) (lf 837764093791649836) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047094345) (lf 1135039055815114836) (lf 7047094345) (lf 7047094345)) (node (lf 1941675) (lf 140749299908622) (lf 1941675) (lf 1941675)) (lf 3342681)))) (node (node (node (node (lf 286731) (lf 3424615) (lf 286731) (lf 286731)) (node (lf 12282306727) (lf 981879282807242796) (lf 12282306727) (lf 12282306727)) (node (lf 14698504331) (lf 9298239994716249522262) (lf 14698504331) (lf 14698504331)) (node (lf 16175177901) (lf 7674674278363839266836) (lf 16175177901) (lf 16175177901))) (node (node (lf 1812062219) (lf 98964972601396) (lf 1812062219) (lf 1812062219)) (node (lf 62125695672361) (lf 1135006070466052148) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610110881991) (lf 124808529051662) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023543) (lf 1153043561538371622) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 117656804573260) (lf 1237015) (lf 1237015)) (node (lf 135802505322647) (lf 8486529194683838267446) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967070935) (lf 1022424878559035428) (lf 14967070935) (lf 14967070935)) (lf 1153061709118619838)) (node (node (lf 120957017735308) (lf 1144037459580928096) (lf 120957017735308) (lf 120957017735308)) (node (lf 3825606689) (lf 1026938369496236108) (lf 3825606689) (lf 3825606689)) (node (lf 61029808136231) (lf 1022435876628267088) (lf 61029808136231) (lf 61029808136231)) (lf 3309863))) (node (node (node (lf 1335443) (lf 3473779) (lf 1335443) (lf 1335443)) (node (lf 7046897705) (lf 9298140892434703007788) (lf 7046897705) (lf 7046897705)) (node (lf 1712209) (lf 8855464099248444571744) (lf 1712209) (lf 1712209)) (node (lf 132507057856689) (lf 140752253534230) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11610988683) (lf 1080962874132037639) (lf 11610988683) (lf 11610988683)) (node (lf 3557187603) (lf 9371954894725486215220) (lf 3557187603) (lf 3557187603)) (node (lf 1777753) (lf 1130511268542185492) (lf 1777753) (lf 1777753)) (node (lf 16577650871) (lf 1153043562209460272) (lf 16577650871) (lf 16577650871))) (node (node (lf 3825410071) (lf 117656670355540) (lf 3825410071) (lf 3825410071)) (node (lf 12416622761) (lf 1135009369000869946) (lf 12416622761) (lf 12416622761)) (node (lf 1585320401054597152) (lf 124809335062566) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3416479)) (node (node (lf 122058542678170) (lf 1135039056419192944) (lf 122058542678170) (lf 122058542678170)) (node (lf 97926681115941660810297348) (lf 1135032458745249868) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282160193960348811304) (lf 1044959923018727518) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3490115))) (node (node (node (lf 319495) (lf 3473791) (lf 319495) (lf 319495)) (node (lf 11611234443) (lf 9372080991117006307372) (lf 11611234443) (lf 11611234443)) (node (lf 132506252353681) (lf 9372081023002843512934) (lf 132506252353681) (lf 132506252353681)) (node (lf 974947) (lf 8191183119025716002848) (lf 974947) (lf 974947))) (node (node (lf 5436219409) (lf 1035927978779656246) (lf 5436219409) (lf 5436219409)) (node (lf 29140480991253) (lf 8855274924974350483510) (lf 29140480991253) (lf 29140480991253)) (node (lf 12765696389844702937114) (lf 1022439171270885398) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 15638143161) (lf 1153040264614051902) (lf 15638143161) (lf 15638143161))) (node (node (lf 14564139161) (lf 981902375437156438) (lf 14564139161) (lf 14564139161)) (node (lf 1024059) (lf 9371909862027747311674) (lf 1024059) (lf 1024059)) (node (lf 141302345474209) (lf 1022424879901212728) (lf 141302345474209) (lf 141302345474209)) (lf 3162383)) (node (node (lf 3422904355) (lf 9371756731943835041836) (lf 3422904355) (lf 3422904355)) (node (lf 127008023044291) (lf 1135026961187029076) (lf 127008023044291) (lf 127008023044291)) (node (lf 892971) (lf 1153025967607234572) (lf 892971) (lf 892971)) (lf 3244369))) (node (node (node (lf 1646727) (lf 981879285692973100) (lf 1646727) (lf 1646727)) (node (lf 130304007577765) (lf 8855274923874838855732) (lf 130304007577765) (lf 130304007577765)) (node (lf 12544182333624451366932) (lf 1022435872064864268) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1859795) (lf 7231916400593078714404) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 1035930175722176517) (lf 10403111059) (lf 10403111059)) (node (lf 1098977826827436180) (lf 8043744286519220420662) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 138553499295962) (lf 1022413883174158368) (lf 138553499295962) (lf 138553499295962)) (node (lf 2072701) (lf 1153043564893814872) (lf 2072701) (lf 2072701))) (node (node (lf 12550627467) (lf 1026940570734198874) (lf 12550627467) (lf 12550627467)) (node (lf 1564859) (lf 8855473085556978401338) (lf 1564859) (lf 1564859)) (node (lf 1876195) (lf 140754334236734) (lf 1876195) (lf 1876195)) (lf 3162395)) (node (node (lf 125905692565667) (lf 8264979109117012951084) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564270279) (lf 8412697199984778100822) (lf 14564270279) (lf 14564270279)) (node (lf 2056363) (lf 140750642249742) (lf 2056363) (lf 2056363)) (lf 3473755)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 1135001672419541036) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827885064449117683724) (lf 8855446081551400173658) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584211047) (lf 1153025968144105492) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624254603) (lf 98965106884660) (lf 13624254603) (lf 13624254603)) (node (lf 11879686313) (lf 8855401024664405458996) (lf 11879686313) (lf 11879686313)) (node (lf 135804250415255) (lf 127558583386126) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798679) (lf 8191183127821809025072) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256777044238889312262) (lf 123154362794060) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9076653869361651925142) (lf 8855473083357955145782) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17114587351) (lf 1022435873675477028) (lf 17114587351) (lf 17114587351)) (lf 17249067261)) (node (node (lf 12819112091) (lf 1035953267681312868) (lf 12819112091) (lf 12819112091)) (node (lf 13356277955) (lf 1144031961552699468) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 140752723771472) (lf 128108608413863) (lf 128108608413863)) (lf 3178809))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 15637749927) (lf 8855446056262632734764) (lf 15637749927) (lf 15637749927)) (node (lf 62128917192777) (lf 9298194964217533874272) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419314385) (lf 990910675612794906) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 148435143614470) (lf 1144013269854748677) (lf 148435143614470) (lf 148435143614470)) (node (lf 12550840499) (lf 9298194940028278063156) (lf 12550840499) (lf 12550840499)) (node (lf 12691792317210438467608) (lf 124809334915092) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577798361) (lf 990899682509619256) (lf 16577798361) (lf 16577798361))) (node (node (lf 5972893717) (lf 119852807913479) (lf 5972893717) (lf 5972893717)) (node (lf 4228341787) (lf 1008908577555513402) (lf 4228341787) (lf 4228341787)) (node (lf 123710025212065) (lf 1022418282294476848) (lf 123710025212065) (lf 123710025212065)) (lf 3178761)) (node (node (lf 6509830169) (lf 1144052852273938437) (lf 6509830169) (lf 6509830169)) (node (lf 1026930679425286276) (lf 1144040757645852748) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175145191) (lf 720652908340822028) (lf 16175145191) (lf 16175145191)) (lf 3162439))) (node (node (node (lf 1630343) (lf 100064618266629) (lf 1630343) (lf 1630343)) (node (lf 12550758563) (lf 8264961099116549947444) (lf 12550758563) (lf 12550758563)) (node (lf 6107603027) (lf 1022399588180606988) (lf 6107603027) (lf 6107603027)) (node (lf 2023669) (lf 7305793446681575456800) (lf 2023669) (lf 2023669))) (node (node (lf 11879587985) (lf 102263507484730) (lf 11879587985) (lf 11879587985)) (node (lf 3557072917) (lf 963870381587398710) (lf 3557072917) (lf 3557072917)) (node (lf 121510733439179) (lf 1022407285701640218) (lf 121510733439179) (lf 121510733439179)) (node (lf 1108019664322756792) (lf 1153030369411907652) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1270064574753816586) (lf 1026938371710943318) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 434221) (lf 8855419042361449857082) (lf 434221) (lf 434221)) (node (lf 141302345375905) (lf 124809335210040) (lf 141302345375905) (lf 141302345375905)) (lf 3326223)) (node (node (lf 12013854883) (lf 7896026213243641315372) (lf 12013854883) (lf 12013854883)) (node (lf 4899528773) (lf 1135030259721961556) (lf 4899528773) (lf 4899528773)) (node (lf 811083) (lf 140752253452300) (lf 811083) (lf 811083)) (lf 3473749))) (node (node (node (lf 1646725) (lf 1026915282100977708) (lf 1646725) (lf 1646725)) (node (lf 8707655931444491223180) (lf 963869282075770932) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12544308436063486509076) (lf 140752723214348) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8389566565) (lf 7231952429390097743908) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161240211) (lf 1080966174076698682) (lf 14161240211) (lf 14161240211)) (node (lf 34638441930775) (lf 8855401025763917086774) (lf 34638441930775) (lf 34638441930775)) (node (lf 69825498701911) (lf 1022425977802244128) (lf 69825498701911) (lf 69825498701911)) (lf 1153060609606975708)) (node (node (lf 10805797005) (lf 1080983766262743130) (lf 10805797005) (lf 10805797005)) (node (lf 17114325175) (lf 9372026955618059157562) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 972885279906660420) (lf 1876069) (lf 1876069)) (lf 3178785)) (node (node (lf 125906229502117) (lf 9297996777246626889772) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638012101) (lf 9371927891819419615318) (lf 15638012101) (lf 15638012101)) (node (lf 7584194661) (lf 120960775290894) (lf 7584194661) (lf 7584194661)) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 2751782949) (lf 8412679162496524402732) (lf 2751782949) (lf 2751782949)) (node (lf 14027415751) (lf 9298185953719744233562) (lf 14027415751) (lf 14027415751)) (node (lf 62129856913489) (lf 1153043560330412052) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1155085) (lf 1008905281503756340) (lf 1155085) (lf 1155085)) (node (lf 16174686353) (lf 8412697181293080428596) (lf 16174686353) (lf 16174686353)) (node (lf 135804653068439) (lf 1022401787740766228) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023655) (lf 7674728336952530599984) (lf 2023655) (lf 2023655))) (node (node (lf 118209782161559) (lf 131950321729612) (lf 118209782161559) (lf 118209782161559)) (node (lf 1515577) (lf 9372080996614564446262) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 140752723410980) (lf 1843297) (lf 1843297)) (lf 17249067233)) (node (node (lf 14966841505) (lf 1144039658604183652) (lf 14966841505) (lf 14966841505)) (node (lf 14161633475) (lf 1135026961187029068) (lf 14161633475) (lf 14161633475)) (node (lf 9076843046387410583718) (lf 1044959922616074328) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506491))) (node (node (node (lf 565253) (lf 3416479) (lf 565253) (lf 565253)) (node (lf 12416589993) (lf 8855464070661142249516) (lf 12416589993) (lf 12416589993)) (node (lf 12396716473473078722576) (lf 9372081019704308629600) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1153054011597586640) (lf 7010555469509138186272) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 2214731791) (lf 837769595174993974) (lf 2214731791) (lf 2214731791)) (node (lf 12282388643) (lf 9372080995515052818484) (lf 12282388643) (lf 12282388643)) (node (lf 14564384969) (lf 1022405086409916438) (lf 14564384969) (lf 14564384969)) (node (lf 17248985305) (lf 140752253812792) (lf 17248985305) (lf 17248985305))) (node (node (lf 10268893333) (lf 125351037140999) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124557991190806554) (lf 1135009369000935482) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 141302345490641) (lf 1022435874480783408) (lf 141302345490641) (lf 141302345490641)) (lf 3293449)) (node (node (lf 1319057) (lf 6862999537914772619308) (lf 1319057) (lf 1319057)) (node (lf 12027664485213765386246) (lf 1008923970718318676) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16175145189) (lf 7674512144379207122956) (lf 16175145189) (lf 16175145189)) (lf 3293511))) (node (node (node (lf 335889) (lf 837764097616855084) (lf 335889) (lf 335889)) (node (lf 3020251149) (lf 9371765743541136310324) (lf 3020251149) (lf 3020251149)) (node (lf 14430134467) (lf 1022408384273760268) (lf 14430134467) (lf 14430134467)) (node (lf 2007219) (lf 8560181050895361425440) (lf 2007219) (lf 2007219))) (node (node (lf 1543675923) (lf 102263641767994) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 1135007169977614390) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956933029675210) (lf 1022424877887946778) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1024123) (lf 1153043563551637572) (lf 1024123) (lf 1024123))) (node (node (lf 1794203) (lf 1080981567239487574) (lf 1794203) (lf 1794203)) (node (lf 1423205655862738988) (lf 8486511182484352008250) (lf 1423205655862738988) (lf 1423205655862738988)) (node (lf 9445746397716005126304) (lf 140754334187576) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3277077)) (node (node (lf 55528357437477) (lf 8486322023603420708908) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436416069) (lf 1144039658134208596) (lf 5436416069) (lf 5436416069)) (node (lf 109412288176133264657432618) (lf 936836688792256526) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3178841))) (node (node (node (lf 1384601) (lf 1135001672419213317) (lf 1384601) (lf 1384601)) (node (lf 12819243179) (lf 1080962874132234292) (lf 12819243179) (lf 12819243179)) (node (lf 52232775720983) (lf 124804904730638) (lf 52232775720983) (lf 52232775720983)) (node (lf 7852564533) (lf 990899681167441956) (lf 7852564533) (lf 7852564533))) (node (node (lf 10182836929063844724740) (lf 1135009369000722439) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93696104730989123407855638) (lf 8412697182392592056374) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101321435) (lf 124809335013408) (lf 15101321435) (lf 15101321435)) (lf 69826438225983)) (node (node (lf 14832328845) (lf 1144034161046044762) (lf 14832328845) (lf 14832328845)) (node (lf 516145) (lf 123151745450060) (lf 516145) (lf 516145)) (node (lf 107598678076771388835266596) (lf 140752723673156) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178789)) (node (node (lf 8412526040113556504708) (lf 981879282807177260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 9371954913417183887446) (lf 1663051) (lf 1663051)) (node (lf 8389501029) (lf 140753058463758) (lf 8389501029) (lf 8389501029)) (lf 3490145))))) (node (node (node (node (node (lf 286727) (lf 3457381) (lf 286727) (lf 286727)) (node (lf 10847144904496058220550) (lf 1135001672419475500) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1794251) (lf 8855473100950141190230) (lf 1794251) (lf 1794251)) (node (lf 7315497005) (lf 7674584206371291693076) (lf 7315497005) (lf 7315497005))) (node (node (lf 1006739467) (lf 1144008872412823596) (lf 1006739467) (lf 1006739467)) (node (lf 12752126118) (lf 1008905279020630068) (lf 12752126118) (lf 12752126118)) (node (lf 103367511405016791359471638) (lf 124806918242318) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16980549861) (lf 1153029267886997542) (lf 16980549861) (lf 16980549861))) (node (node (lf 12147925139) (lf 1144016568994218042) (lf 12147925139) (lf 12147925139)) (node (lf 101717107859607) (lf 8412724203990356328502) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843423) (lf 1022408385884373028) (lf 1843423) (lf 1843423)) (lf 115457101795695841518534718)) (node (node (lf 87971266199692) (lf 1080987064931844192) (lf 87971266199692) (lf 87971266199692)) (node (lf 466993) (lf 139646433132620) (lf 466993) (lf 466993)) (node (lf 9003074083391570215076) (lf 1044959921408114758) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162407))) (node (node (node (lf 1204363) (lf 3359091) (lf 1204363) (lf 1204363)) (node (lf 3825541157) (lf 8412697176895033917484) (lf 3825541157) (lf 3825541157)) (node (lf 14899871946) (lf 9298239996915272777818) (lf 14899871946) (lf 14899871946)) (node (lf 13577312605488510795824) (lf 990900779739562006) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9887797121270329483268) (lf 1035926877187244039) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3691421747) (lf 8486511179185817124916) (lf 3691421747) (lf 3691421747)) (node (lf 9076770979996205891734) (lf 1022418280415428628) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783927) (lf 990910677089189936) (lf 17114783927) (lf 17114783927))) (node (node (lf 1253401) (lf 139646903238732) (lf 1253401) (lf 1253401)) (node (lf 12416639157) (lf 1026922976333365306) (lf 12416639157) (lf 12416639157)) (node (lf 1585320401457315920) (lf 1022425978204897318) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 17248952545)) (node (node (lf 104464343318678) (lf 1135033558995271782) (lf 104464343318678) (lf 104464343318678)) (node (lf 55531042086981) (lf 1135030259721961548) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454227497) (lf 17181671523) (lf 62129454227497) (lf 62129454227497)) (lf 3522881))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 1417387) (lf 9371981911925203976236) (lf 1417387) (lf 1417387)) (node (lf 15101206673) (lf 9372081021903331885156) (lf 15101206673) (lf 15101206673)) (node (lf 974965) (lf 7010591498306157215776) (lf 974965) (lf 974965))) (node (node (lf 5435957261) (lf 963870384741597238) (lf 5435957261) (lf 5435957261)) (node (lf 1482805) (lf 8264979114614571089974) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 1022425977131155478) (lf 1794139) (lf 1794139)) (node (lf 17248887001) (lf 990906279982137406) (lf 17248887001) (lf 17248887001))) (node (node (lf 14563877013) (lf 138547525812308) (lf 14563877013) (lf 14563877013)) (node (lf 9224227823600260169882) (lf 8486466146488078221370) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890961569) (lf 140752723509296) (lf 123709890961569) (lf 123709890961569)) (lf 3260685)) (node (node (lf 15100813457) (lf 8412526040109193527340) (lf 15100813457) (lf 15100813457)) (node (lf 127008023060679) (lf 1008926169741606996) (lf 127008023060679) (lf 127008023060679)) (node (lf 8855486620552901755048) (lf 1153018271025725452) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3490125))) (node (node (node (lf 1187975) (lf 94566926155820) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 8264979113515059462196) (lf 97318390292645) (lf 97318390292645)) (node (lf 46734814781461) (lf 1130511268005314572) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056419) (lf 1044956070567280672) (lf 2056419) (lf 2056419))) (node (node (lf 10403094675) (lf 1008908580172857402) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296319140) (lf 1080963973643927606) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101305051) (lf 140752723329050) (lf 15101305051) (lf 15101305051)) (node (lf 2089211) (lf 1153043564356943952) (lf 2089211) (lf 2089211))) (node (node (lf 14698373275) (lf 1144031962157006934) (lf 14698373275) (lf 14698373275)) (node (lf 69823216705591) (lf 8855464078357723643962) (lf 69823216705591) (lf 69823216705591)) (node (lf 843875) (lf 1022439173955239998) (lf 843875) (lf 843875)) (lf 3227927)) (node (node (lf 88255274414894044026257412) (lf 837764094328520748) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7047159881) (lf 1144046255204073556) (lf 7047159881) (lf 7047159881)) (node (lf 1859787) (lf 140749836845070) (lf 1859787) (lf 1859787)) (lf 3359067)))) (node (node (node (node (lf 548875) (lf 3457383) (lf 548875) (lf 548875)) (node (lf 15503532199) (lf 1008900880974118956) (lf 15503532199) (lf 15503532199)) (node (lf 44535388872717) (lf 9372026971011221946454) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484325) (lf 7969822183543728963604) (lf 16980484325) (lf 16980484325))) (node (node (lf 2885902347) (lf 98965106819124) (lf 2885902347) (lf 2885902347)) (node (lf 7583703085) (lf 1144013269855010868) (lf 7583703085) (lf 7583703085)) (node (lf 135804653084887) (lf 124809065988110) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523800679) (lf 7010591507102250238000) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256632912558071889926) (lf 119855693643852) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 135801968320663) (lf 8855464076158700388406) (lf 135801968320663) (lf 135801968320663)) (node (lf 17114587355) (lf 1130511269615927332) (lf 17114587355) (lf 17114587355)) (lf 9445881521099733975230)) (node (node (lf 120956615032972) (lf 1144037459110920199) (lf 120956615032972) (lf 120956615032972)) (node (lf 1441185969377509408) (lf 1035945568885194828) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 108203214782563847118798918) (lf 124809335406672) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424565))) (node (node (node (lf 1597587) (lf 3506547) (lf 1597587) (lf 1597587)) (node (lf 11342766245) (lf 9371927868729675431980) (lf 11342766245) (lf 11342766245)) (node (lf 62128917192781) (lf 9298185957018279116896) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419347153) (lf 1153043560464629782) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 11611021453) (lf 1080962875676033076) (lf 11611021453) (lf 11611021453)) (node (lf 3959873587) (lf 9298185932829023305780) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348821) (lf 1022425976996937748) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249001705) (lf 1153049059767681072) (lf 17249001705) (lf 17249001705))) (node (node (lf 5972893719) (lf 117656804573268) (lf 5972893719) (lf 5972893719)) (node (lf 12416622745) (lf 1144016568389828666) (lf 12416622745) (lf 12416622745)) (node (lf 123710025212121) (lf 1044959919260631078) (lf 123710025212121) (lf 123710025212121)) (lf 3514795)) (node (node (lf 122058542678166) (lf 1135039056553410672) (lf 122058542678166) (lf 122058542678166)) (node (lf 125907571876035) (lf 1144039658134208588) (lf 125907571876035) (lf 125907571876035)) (node (lf 13282160193960214593576) (lf 140752723886174) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3195205))) (node (node (node (lf 581639) (lf 3506559) (lf 581639) (lf 581639)) (node (lf 1400995) (lf 6863008549512073887796) (lf 1400995) (lf 1400995)) (node (lf 1080987069898621072) (lf 9372081028500401651824) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 974931) (lf 1153022670414479392) (lf 974931) (lf 974931))) (node (node (lf 10805715085) (lf 1080963975187660854) (lf 10805715085) (lf 10805715085)) (node (lf 3825639461) (lf 9297996782744185028662) (lf 3825639461) (lf 3825639461)) (node (lf 12765696388194831515674) (lf 1044959918186889238) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1153056760913527000) (lf 999920076306759742) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 7969822190145161576596) (lf 981902375571374166) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959857197) (lf 8265123232001670463546) (lf 3959857197) (lf 3959857197)) (node (lf 141302345441489) (lf 1022425979412856888) (lf 141302345441489) (lf 141302345441489)) (lf 3211535)) (node (node (lf 11208532131) (lf 6863008545114027376684) (lf 11208532131) (lf 11208532131)) (node (lf 15503909063) (lf 1144034160575987796) (lf 15503909063) (lf 15503909063)) (node (lf 909411) (lf 990899679556829196) (lf 909411) (lf 909411)) (lf 3260753))) (node (node (node (lf 1187973) (lf 981879285827190828) (lf 1187973) (lf 1187973)) (node (lf 130303739076749) (lf 9297996781644673400884) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308436063486623764) (lf 124809334849548) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1859763) (lf 990888686051000356) (lf 1859763) (lf 1859763))) (node (node (lf 12013723795) (lf 1035930177802911802) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296204436) (lf 8265105215404137693238) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1826911) (lf 1022418281220735008) (lf 1826911) (lf 1826911)) (node (lf 1711436586065756268) (lf 140752388325470) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14698111115) (lf 1026940570868416602) (lf 14698111115) (lf 14698111115)) (node (lf 17114325179) (lf 9298194943326812946490) (lf 17114325179) (lf 17114325179)) (node (lf 1892579) (lf 1022425980218163268) (lf 1892579) (lf 1892579)) (lf 3195163)) (node (node (lf 125906229436579) (lf 8412553061706957799468) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638012103) (lf 8486484176279750525014) (lf 15638012103) (lf 15638012103)) (node (lf 1663147) (lf 140750776483854) (lf 1663147) (lf 1663147)) (lf 3490139)))) (node (node (node (node (lf 1138821) (lf 3359083) (lf 1138821) (lf 1138821)) (node (lf 15503646887) (lf 1144008871808499756) (lf 15503646887) (lf 15503646887)) (node (lf 12249124497688531386380) (lf 9298167939321234718810) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523751535) (lf 990899680093700116) (lf 8523751535) (lf 8523751535))) (node (node (lf 11476885643) (lf 963869285364187188) (lf 11476885643) (lf 11476885643)) (node (lf 11879686289) (lf 9298122882434240004148) (lf 11879686289) (lf 11879686289)) (node (lf 122609976631447) (lf 17181728782) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986798647) (lf 1153022671488221232) (lf 7986798647) (lf 7986798647))) (node (node (lf 10268893331) (lf 125353251864652) (lf 10268893331) (lf 10268893331)) (node (lf 9076626847213796245654) (lf 9298194941127789690934) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827031) (lf 124809335046180) (lf 1827031) (lf 1827031)) (lf 141304359002353)) (node (node (lf 14966595739) (lf 1080989263955099748) (lf 14966595739) (lf 14966595739)) (node (lf 13624713411) (lf 1008926169741606988) (lf 13624713411) (lf 13624713411)) (node (lf 135805189808295) (lf 140754334384208) (lf 135805189808295) (lf 135805189808295)) (lf 3277113))) (node (node (node (lf 106501) (lf 3219847) (lf 106501) (lf 106501)) (node (lf 11879653541) (lf 9298167914032467279916) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192721) (lf 9371981940512506298464) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419314353) (lf 140752253567002) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 148435076464646) (lf 1144013270325116980) (lf 148435076464646) (lf 148435076464646)) (node (lf 12148170915) (lf 9371981916323250487348) (lf 12148170915) (lf 12148170915)) (node (lf 12691792317210304249880) (lf 1044959918052671508) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16577798329) (lf 990906279579484216) (lf 16577798329) (lf 16577798329))) (node (node (lf 3825475609) (lf 119855827861588) (lf 3825475609) (lf 3825475609)) (node (lf 3959840795) (lf 1026922976333430842) (lf 3959840795) (lf 3959840795)) (node (lf 123710025179345) (lf 1022424879364341808) (lf 123710025179345) (lf 123710025179345)) (lf 3211529)) (node (node (lf 6509830161) (lf 1144052852743716988) (lf 6509830161) (lf 6509830161)) (node (lf 125357547602052) (lf 1135039055815114828) (lf 125357547602052) (lf 125357547602052)) (node (lf 132506789404873) (lf 936825693675831308) (lf 132506789404873) (lf 132506789404873)) (lf 3211591))) (node (node (node (lf 204807) (lf 8926167047) (lf 204807) (lf 204807)) (node (lf 12550758539) (lf 8412535051706494795828) (lf 12550758539) (lf 12550758539)) (node (lf 6107619411) (lf 1022401787203895308) (lf 6107619411) (lf 6107619411)) (node (lf 2056437) (lf 990899680899006496) (lf 2056437) (lf 2056437))) (node (node (lf 14027071633) (lf 102259682131975) (lf 14027071633) (lf 14027071633)) (node (lf 93091568007182266614972436) (lf 1026920777310109750) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 121510733439131) (lf 1022408385213284378) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153056760108089528) (lf 1153040265016705092) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 1269907) (lf 1026938371845161046) (lf 1269907) (lf 1269907)) (node (lf 1024053) (lf 9298140900131284402234) (lf 1024053) (lf 1024053)) (node (lf 9445746397716005191888) (lf 1022439173552586808) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3178773)) (node (node (lf 8338730055520019054755) (lf 8043600165833586163756) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416071) (lf 1144037459110920276) (lf 5436416071) (lf 5436416071)) (node (lf 811051) (lf 140747420631054) (lf 811051) (lf 811051)) (lf 3490133))) (node (node (node (lf 1253521) (lf 1035922481221517356) (lf 1253521) (lf 1253521)) (node (lf 1062946280693907596) (lf 981883680853688372) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1761367) (lf 140754333827084) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 7674674287159932289060) (lf 8389566549) (lf 8389566549))) (node (node (lf 7748434236364146507923) (lf 1080966174210916410) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 9298122883533751631926) (lf 31339772698647) (lf 31339772698647)) (node (lf 69825364451415) (lf 1022431475360464928) (lf 69825364451415) (lf 69825364451415)) (lf 1153060609606910172)) (node (node (lf 14832378011) (lf 1080983766396960858) (lf 14832378011) (lf 14832378011)) (node (lf 17114325175) (lf 9372080998813587701818) (lf 17114325175) (lf 17114325175)) (node (lf 57731139018789) (lf 124809335308356) (lf 57731139018789) (lf 57731139018789)) (lf 3211553)) (node (node (lf 6641602578041397330052) (lf 9371783753541599313964) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14564335817) (lf 8412724221582542372950) (lf 14564335817) (lf 14564335817)) (node (lf 8389533805) (lf 140751984590862) (lf 8389533805) (lf 8389533805)) (lf 3375457)))) (node (node (node (node (lf 1138823) (lf 3375473) (lf 1138823) (lf 1138823)) (node (lf 3288670247) (lf 8855401020266358947884) (lf 3288670247) (lf 3288670247)) (node (lf 14966989003) (lf 9371972930014716657754) (lf 14966989003) (lf 14966989003)) (node (lf 62129454063665) (lf 1153012774138593302) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 42334217707533) (lf 1008905281637974068) (lf 42334217707533) (lf 42334217707533)) (node (lf 132503030833321) (lf 8855419039062914973748) (lf 132503030833321) (lf 132503030833321)) (node (lf 135804116066455) (lf 1022405086275698708) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023639) (lf 990899681972748336) (lf 2023639) (lf 2023639))) (node (node (lf 12282159251) (lf 131950455947340) (lf 12282159251) (lf 12282159251)) (node (lf 3825655861) (lf 102260219150394) (lf 3825655861) (lf 3825655861)) (node (lf 53332690018385) (lf 140754334023716) (lf 53332690018385) (lf 53332690018385)) (lf 141304358904033)) (node (node (lf 12819062935) (lf 1144039658738401380) (lf 12819062935) (lf 12819062935)) (node (lf 8338874188302428700867) (lf 1144034160575987788) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108012517094375590) (lf 140752723837016) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3522875))) (node (node (node (lf 1155205) (lf 3441021) (lf 1155205) (lf 1155205)) (node (lf 15637815465) (lf 9298185928430976794668) (lf 15637815465) (lf 15637815465)) (node (lf 101553901350691461164236816) (lf 8855473108646722584676) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1153054011597586608) (lf 7674638256163890004000) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 3288473615) (lf 837769590141796359) (lf 3288473615) (lf 3288473615)) (node (lf 12282388627) (lf 837769591349788726) (lf 12282388627) (lf 12282388627)) (node (lf 14564384921) (lf 1022407285433204758) (lf 14564384921) (lf 14564384921)) (node (lf 17248985273) (lf 1153043562746331192) (lf 17248985273) (lf 17248985273))) (node (node (lf 10805780631) (lf 125353386082388) (lf 10805780631) (lf 10805780631)) (node (lf 1126004372998078634) (lf 1144016568389894202) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123710025113761) (lf 124809335144496) (lf 123710025113761) (lf 123710025113761)) (lf 3326217)) (node (node (lf 1843361) (lf 810742496027377708) (lf 1843361) (lf 1843361)) (node (lf 12027736542807803314182) (lf 1026938369496236116) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638241481) (lf 6051252709085342334988) (lf 15638241481) (lf 15638241481)) (lf 3342663))) (node (node (node (lf 598033) (lf 837764097751072812) (lf 598033) (lf 598033)) (node (lf 3288703013) (lf 837768491838160948) (lf 3288703013) (lf 3288703013)) (node (lf 14430134419) (lf 1022413881831981068) (lf 14430134419) (lf 14430134419)) (node (lf 2056439) (lf 990906277968871456) (lf 2056439) (lf 2056439))) (node (node (lf 1812111379) (lf 963872583764852794) (lf 1812111379) (lf 1812111379)) (node (lf 101716973625493) (lf 1144014369366573110) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956933029675162) (lf 1022431474957811738) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1040507) (lf 1153049061109858372) (lf 1040507) (lf 1040507))) (node (node (lf 12550627475) (lf 1080981565829988359) (lf 12550627475) (lf 12550627475)) (node (lf 1564735) (lf 8855446063959214129210) (lf 1564735) (lf 1564735)) (node (lf 9445746397715736690848) (lf 1022424880303865918) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3293461)) (node (node (lf 55528894341157) (lf 8855256905078282829868) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286981) (lf 1080990361923141716) (lf 5973286981) (lf 5973286981)) (node (lf 1941731) (lf 140748226035726) (lf 1941731) (lf 1941731)) (lf 3211609))) (node (node (node (lf 1646745) (lf 1135001673023848492) (lf 1646745) (lf 1646745)) (node (lf 12819243175) (lf 1135006070465986612) (lf 12819243175) (lf 12819243175)) (node (lf 48934106488855) (lf 124805307432974) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852433461) (lf 1153029267752779812) (lf 7852433461) (lf 7852433461))) (node (node (lf 10182981044251920580612) (lf 1135009369739460666) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93696104730988573316399126) (lf 8486484158687564480566) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101321435) (lf 1022439171941974048) (lf 15101321435) (lf 15101321435)) (lf 14093884496544902529118)) (node (node (lf 10805747853) (lf 1144034161180262490) (lf 10805747853) (lf 10805747853)) (node (lf 516129) (lf 125351037141068) (lf 516129) (lf 516129)) (node (lf 128108474179749) (lf 140754334285892) (lf 128108474179749) (lf 128108474179749)) (lf 3195173)) (node (node (lf 8412526040113757855876) (lf 1008900880974053420) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6107537483) (lf 8486529212276024311894) (lf 6107537483) (lf 6107537483)) (node (lf 7315693645) (lf 1153003977911222292) (lf 7315693645) (lf 7315693645)) (lf 3514795))))) (node (node (node (node (node (lf 548871) (lf 3506533) (lf 548871) (lf 548871)) (node (lf 88859811120682653817520134) (lf 1144008871808434220) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663115) (lf 9298194958719975735382) (lf 1663115) (lf 1663115)) (node (lf 16175177957) (lf 1153018271562596372) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812045835) (lf 819754097153851444) (lf 1812045835) (lf 1812045835)) (node (lf 12752076966) (lf 1026919677798547508) (lf 12752076966) (lf 12752076966)) (node (lf 122610110882003) (lf 124807723646990) (lf 122610110882003) (lf 122610110882003)) (node (lf 16980549813) (lf 8560262118987189125158) (lf 16980549813) (lf 16980549813))) (node (node (lf 12147957909) (lf 9060384844) (lf 12147957909) (lf 12147957909)) (node (lf 100617327796375) (lf 9298167919530025418806) (lf 100617327796375) (lf 100617327796375)) (node (lf 17114603743) (lf 1022413883442593828) (lf 17114603743) (lf 17114603743)) (lf 141304358756543)) (node (node (lf 990879889287708812) (lf 1135030260326170720) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 466977) (lf 981902372551442508) (lf 466977) (lf 466977)) (node (lf 1892455) (lf 140752723689542) (lf 1892455) (lf 1892455)) (lf 3211559))) (node (node (node (lf 1335435) (lf 3391859) (lf 1335435) (lf 1335435)) (node (lf 7046766629) (lf 8486484153190006341676) (lf 7046766629) (lf 7046766629)) (node (lf 14899871942) (lf 9372026973210245202010) (lf 14899871942) (lf 14899871942)) (node (lf 13577312605488242360368) (lf 990910675344359446) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 9731940491) (lf 1035926879402246196) (lf 9731940491) (lf 9731940491)) (node (lf 3959857203) (lf 8855446060660679245876) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061472918) (lf 1022421578950361108) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 1153040263674527792) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677910037) (lf 139646433067015) (lf 1677910037) (lf 1677910037)) (node (lf 12416639145) (lf 1035930175722324026) (lf 12416639145) (lf 12416639145)) (node (lf 1585320401457315872) (lf 1022431475763118118) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 1157564759124345056)) (node (node (lf 122056529363094) (lf 1144040758115811430) (lf 122056529363094) (lf 122056529363094)) (node (lf 97926090784102505085681668) (lf 1144037459110920268) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108807456308923179341512744) (lf 17181728988) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3547567))) (node (node (node (lf 122887) (lf 3408255) (lf 122887) (lf 122887)) (node (lf 11611234467) (lf 9298239971626505338924) (lf 11611234467) (lf 11611234467)) (node (lf 16174948497) (lf 9298240003512342544486) (lf 16174948497) (lf 16174948497)) (node (lf 958547) (lf 7674674284960909033504) (lf 958547) (lf 958547))) (node (node (lf 3288604689) (lf 1008906381149601846) (lf 3288604689) (lf 3288604689)) (node (lf 3825639475) (lf 8412553067204515938358) (lf 3825639475) (lf 3825639475)) (node (lf 12765696389844703002698) (lf 1022435872735952918) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17248886969) (lf 1153035866567475262) (lf 17248886969) (lf 17248886969))) (node (node (lf 12416458905) (lf 139646903238740) (lf 12416458905) (lf 12416458905)) (node (lf 483381) (lf 8855401027962940342330) (lf 483381) (lf 483381)) (node (lf 141302345474257) (lf 140749300523056) (lf 141302345474257) (lf 141302345474257)) (lf 3293453)) (node (node (lf 2617548835) (lf 8855247897879028072492) (lf 2617548835) (lf 2617548835)) (node (lf 14430036163) (lf 1026940568519524436) (lf 14430036163) (lf 14430036163)) (node (lf 909421) (lf 990893082486964236) (lf 909421) (lf 909421)) (lf 3178833))) (node (node (node (lf 1253511) (lf 963864887183458348) (lf 1253511) (lf 1253511)) (node (lf 95119232770189) (lf 8412553066105004310580) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972254741) (lf 1022425976460066828) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056403) (lf 140752253616160) (lf 2056403) (lf 2056403))) (node (node (lf 12013707411) (lf 1026922978548154426) (lf 12013707411) (lf 12013707411)) (node (lf 1098979476296319124) (lf 1135007169977679926) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16980353243) (lf 1022407286104293408) (lf 16980353243) (lf 16980353243)) (node (lf 2056411) (lf 999920078051590232) (lf 2056411) (lf 2056411))) (node (node (lf 12550627475) (lf 1008926172224684122) (lf 12550627475) (lf 12550627475)) (node (lf 12819325111) (lf 9298185936127558189114) (lf 12819325111) (lf 12819325111)) (node (lf 811075) (lf 1044959920871243838) (lf 811075) (lf 811075)) (lf 3277079)) (node (node (lf 88255274414894044227608580) (lf 7896044227642150830124) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13490512069) (lf 1144052852273938516) (lf 13490512069) (lf 13490512069)) (node (lf 1859755) (lf 120959030247438) (lf 1859755) (lf 1859755)) (lf 3391835)))) (node (node (node (node (lf 286739) (lf 3228009) (lf 286739) (lf 286739)) (node (lf 12282290339) (lf 1026915279752036396) (lf 12282290339) (lf 12282290339)) (node (lf 12249124497688531386436) (lf 9372081014206750490710) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906676909) (lf 990893083023835156) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403029131) (lf 98964972666932) (lf 10403029131) (lf 10403029131)) (node (lf 7583703081) (lf 8043744285419708792884) (lf 7583703081) (lf 7583703081)) (node (lf 122610110881943) (lf 15235514382) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800663) (lf 7674674293757002055728) (lf 8523800663) (lf 8523800663))) (node (node (lf 10256777027746147745798) (lf 119855827861580) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 7010591510958326464662) (lf 9298185933928534933558) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827035) (lf 1022425978070679588) (lf 1827035) (lf 1827035)) (lf 1153061709118423230)) (node (node (lf 120957017686156) (lf 1144037459715145824) (lf 120957017686156) (lf 120957017686156)) (node (lf 4765294659) (lf 1080981565829988428) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 1022439175163199568) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408183))) (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (node (lf 11879653543) (lf 8412724198492798189612) (lf 11879653543) (lf 11879653543)) (node (lf 53331750395921) (lf 9371972933313251541088) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419347121) (lf 1153018271965249562) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 774698310208405636) (lf 1135006071070359604) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3691405347) (lf 9371972909123995729972) (lf 3691405347) (lf 3691405347)) (node (lf 103971162662587912732344344) (lf 1022431474555158548) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17249001689) (lf 990896383974686776) (lf 17249001689) (lf 17249001689))) (node (node (lf 2214797333) (lf 119852807913477) (lf 2214797333) (lf 2214797333)) (node (lf 833265998702641304) (lf 963872580610719802) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123710025212113) (lf 140752723427366) (lf 123710025212113) (lf 123710025212113)) (lf 3547567)) (node (node (lf 122058542629014) (lf 1144046255673950320) (lf 122058542629014) (lf 122058542629014)) (node (lf 109964384813188) (lf 1080990361923141708) (lf 109964384813188) (lf 109964384813188)) (node (lf 132506789404901) (lf 140753059471464) (lf 132506789404901) (lf 132506789404901)) (lf 3260741))) (node (node (node (lf 1237127) (lf 3539327) (lf 1237127) (lf 1237127)) (node (lf 1532075) (lf 819754093328646196) (lf 1532075) (lf 1532075)) (node (lf 1728595) (lf 124803965108236) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 990896382364074016) (lf 811091) (lf 811091))) (node (node (lf 11879456909) (lf 1135007170581987382) (lf 11879456909) (lf 11879456909)) (node (lf 3825639445) (lf 9371783759039157452854) (lf 3825639445) (lf 3825639445)) (node (lf 104576584825607806998102042) (lf 140754333909014) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153056760913526968) (lf 140752253861950) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1269787) (lf 1008923973201428566) (lf 1269787) (lf 1269787)) (node (lf 8389091381) (lf 8412697184591615311930) (lf 8389091381) (lf 8389091381)) (node (lf 123709622460577) (lf 1022431476971077688) (lf 123709622460577) (lf 123709622460577)) (lf 3244303)) (node (node (lf 11476967587) (lf 819749695282135084) (lf 11476967587) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 1026943867054456916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909387) (lf 1153029266142167052) (lf 909387) (lf 909387)) (lf 3375445))) (node (node (node (lf 1253509) (lf 1008900883457245228) (lf 1253509) (lf 1253509)) (node (lf 792728653582860428) (lf 9371783757939645825076) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 102762974708232082422267924) (lf 1022439170599796748) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1728691) (lf 8560081973902582349860) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 1035930175722176519) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 8412679167994082541622) (lf 1499191) (lf 1499191)) (node (lf 53332690034775) (lf 1022421579755667488) (lf 53332690034775) (lf 53332690034775)) (node (lf 9445872513900345131228) (lf 140753059414120) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698373275) (lf 1035947769988956250) (lf 14698373275) (lf 14698373275)) (node (lf 17114325179) (lf 9371981919621785370682) (lf 17114325179) (lf 17114325179)) (node (lf 1859779) (lf 1022431477776384068) (lf 1859779) (lf 1859779)) (lf 3244315)) (node (node (lf 99517413531813) (lf 8486340038001930223660) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399365) (lf 8855419057754612645974) (lf 14027399365) (lf 14027399365)) (node (lf 1126029664382959786) (lf 120960238354446) (lf 1126029664382959786) (lf 1126029664382959786)) (lf 3539291)))) (node (node (node (node (lf 1204357) (lf 3391851) (lf 1204357) (lf 1204357)) (node (lf 8486322021408760414342) (lf 8043744281021662281772) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12249124496039062568972) (lf 9371954915616207143002) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523735143) (lf 8560262109091584475156) (lf 8523735143) (lf 8523735143))) (node (node (lf 13624369291) (lf 981883683739484212) (lf 13624369291) (lf 13624369291)) (node (lf 16174686381) (lf 9371909858729212428340) (lf 16174686381) (lf 16174686381)) (node (lf 118211661586583) (lf 17181925390) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 990896383437815856) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282175639) (lf 126452763508812) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651826838) (lf 9298239977124063477814) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17114587351) (lf 1022439172210409508) (lf 17114587351) (lf 17114587351)) (lf 141304359002337)) (node (node (lf 12819112087) (lf 1135032459349426276) (lf 12819112087) (lf 12819112087)) (node (lf 14161584323) (lf 1026940568519524428) (lf 14161584323) (lf 14161584323)) (node (lf 1108013067185963206) (lf 124809335472216) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3309881))) (node (node (node (lf 172037) (lf 3375485) (lf 172037) (lf 172037)) (node (lf 12416524453) (lf 9371954890327439704108) (lf 12416524453) (lf 12416524453)) (node (lf 12396644407632368042000) (lf 9298240000213807661152) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 132506789224625) (lf 990882088712699936) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1187857) (lf 1144013269854748679) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 9298239976024551850036) (lf 12148170899) (lf 12148170899)) (node (lf 15101272279) (lf 140752723279892) (lf 15101272279) (lf 15101272279)) (node (lf 16577667257) (lf 990910677626060856) (lf 16577667257) (lf 16577667257))) (node (node (lf 5972959257) (lf 123154228576340) (lf 5972959257) (lf 5972959257)) (node (lf 3959775259) (lf 1035930175722389562) (lf 3959775259) (lf 3959775259)) (node (lf 141302345490649) (lf 1022425978875985968) (lf 141302345490649) (lf 141302345490649)) (lf 3227913)) (node (node (lf 1297089471455625232) (lf 1144052852273938439) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 125357748953220) (lf 1144046255204073548) (lf 125357748953220) (lf 125357748953220)) (node (lf 15638257865) (lf 140746883710988) (lf 15638257865) (lf 15638257865)) (lf 3227975))) (node (node (node (lf 598023) (lf 810742499852582956) (lf 598023) (lf 598023)) (node (lf 1417261) (lf 8855256909476329340980) (lf 1417261) (lf 1417261)) (node (lf 6107586579) (lf 1022405085738827788) (lf 6107586579) (lf 6107586579)) (node (lf 2007267) (lf 8560172043696106668064) (lf 2007267) (lf 2007267))) (node (node (lf 14027202705) (lf 102263641702458) (lf 14027202705) (lf 14027202705)) (node (lf 101716973740197) (lf 1035927976699068470) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610245066955) (lf 1022413882771505178) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153055660596461752) (lf 999920076709412932) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 1269899) (lf 1035945570965700694) (lf 1269899) (lf 1269899)) (node (lf 1024045) (lf 9371927876426256826426) (lf 1024045) (lf 1024045)) (node (lf 8302034753247350751392) (lf 1044959920468590648) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3195157)) (node (node (lf 1351717) (lf 8264961094718503436332) (lf 1351717) (lf 1351717)) (node (lf 5973286983) (lf 1080989262411497556) (lf 5973286983) (lf 5973286983)) (node (lf 1007659) (lf 140747554865166) (lf 1007659) (lf 1007659)) (lf 3424599))) (node (node (node (lf 1384593) (lf 1080958477495304236) (lf 1384593) (lf 1384593)) (node (lf 1062944631225090188) (lf 1008905279020564532) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232775721031) (lf 124804502028302) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389566517) (lf 1153025969217847332) (lf 8389566517) (lf 8389566517))) (node (node (lf 1220629) (lf 1135009369000722437) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 9371909859828724056118) (lf 34638307581975) (lf 34638307581975)) (node (lf 1576329145255452758) (lf 1022435873407041568) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 1139548161054703836)) (node (node (lf 10403094669) (lf 1135026961791287386) (lf 10403094669) (lf 10403094669)) (node (lf 2089151) (lf 117653516222540) (lf 2089151) (lf 2089151)) (node (lf 107598678076773038304280644) (lf 1022439174357893188) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244321)) (node (node (lf 8412490009117514285188) (lf 94563637755948) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638077641) (lf 8855446079352376918102) (lf 15638077641) (lf 15638077641)) (node (lf 7584194637) (lf 17181671438) (lf 7584194637) (lf 7584194637)) (lf 3408225)))) (node (node (node (node (lf 1204359) (lf 3408241) (lf 1204359) (lf 1204359)) (node (lf 3825541159) (lf 9298122878036193493036) (lf 3825541159) (lf 3825541159)) (node (lf 14966988999) (lf 8855473103149164445786) (lf 14966988999) (lf 14966988999)) (node (lf 13577312605488510992464) (lf 1153018271696814102) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9887652990688889487364) (lf 1026919680013271092) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 132503030833297) (lf 9298140896832749518900) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798002144061571270) (lf 1022407285298987028) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023607) (lf 1153029268558086192) (lf 2023607) (lf 2023607))) (node (node (lf 14429642899) (lf 138547391594572) (lf 14429642899) (lf 14429642899)) (node (lf 3825655849) (lf 963872580610654266) (lf 3825655849) (lf 3825655849)) (node (lf 53332690018337) (lf 1022413883576811558) (lf 53332690018337) (lf 53332690018337)) (lf 17249050865)) (node (node (lf 14966546583) (lf 1080990363332509798) (lf 14966546583) (lf 14966546583)) (node (lf 1613893) (lf 1026943867054456908) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 140754334449752) (lf 1908841) (lf 1908841)) (lf 3309885))) (node (node (node (lf 1220741) (lf 3473789) (lf 1220741) (lf 1220741)) (node (lf 15637881001) (lf 9371972904725949218860) (lf 15637881001) (lf 15637881001)) (node (lf 15101206729) (lf 9371981942711529554020) (lf 15101206729) (lf 15101206729)) (node (lf 1085497268139327664) (lf 990888685782564896) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5435957263) (lf 837769595309211702) (lf 5435957263) (lf 5435957263)) (node (lf 12550824099) (lf 837769591886659638) (lf 12550824099) (lf 12550824099)) (node (lf 15101272265) (lf 1022408384944848918) (lf 15101272265) (lf 15101272265)) (node (lf 16443580633) (lf 990899682912272446) (lf 16443580633) (lf 16443580633))) (node (node (lf 12416393367) (lf 126452897726548) (lf 12416393367) (lf 12416393367)) (node (lf 1126004372998078618) (lf 8043744288718243676218) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 141302345490593) (lf 1022439173015715888) (lf 141302345490593) (lf 141302345490593)) (lf 3178765)) (node (node (lf 15100813465) (lf 810742496564248620) (lf 15100813465) (lf 15100813465)) (node (lf 12027736550504451858438) (lf 1080981565829988436) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15638241449) (lf 7674566187574735667212) (lf 15638241449) (lf 15638241449)) (lf 3375437))) (node (node (node (lf 598041) (lf 94563100622853) (lf 598041) (lf 598041)) (node (lf 26941055082509) (lf 837768492375031860) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 1022418279878557708) (lf 14698569923) (lf 14698569923)) (node (lf 2023651) (lf 1153035864554209312) (lf 2023651) (lf 2023651))) (node (node (lf 1812127763) (lf 963872583899070522) (lf 1812127763) (lf 1812127763)) (node (lf 134702591025317) (lf 963870381587464246) (lf 134702591025317) (lf 134702591025317)) (node (lf 9224371956933029609626) (lf 1022435873004388378) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007707) (lf 140752253927494) (lf 1007707) (lf 1007707))) (node (node (lf 14698111123) (lf 1080981567373705302) (lf 14698111123) (lf 14698111123)) (node (lf 4228341815) (lf 9298167921729048674362) (lf 4228341815) (lf 4228341815)) (node (lf 9445746396616225063072) (lf 1022431477373730878) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3326229)) (node (node (lf 88253503491431971867082756) (lf 9297978762848117375020) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028805) (lf 1135033558256894036) (lf 7047028805) (lf 7047028805)) (node (lf 2056429) (lf 140748494503950) (lf 2056429) (lf 2056429)) (lf 3227993))) (node (node (node (lf 1646761) (lf 1135001672419213319) (lf 1646761) (lf 1646761)) (node (lf 104465417191590) (lf 1144013269854945332) (lf 104465417191590) (lf 104465417191590)) (node (lf 52232641372183) (lf 124805575901198) (lf 52232641372183) (lf 52232641372183)) (node (lf 2072821) (lf 140752253648932) (lf 2072821) (lf 2072821))) (node (node (lf 83418980840614172431630340) (lf 1144016568389681157) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107957927) (lf 8855419040162426601526) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101321431) (lf 1044959918857977888) (lf 15101321431) (lf 15101321431)) (lf 14093884496544902529086)) (node (node (lf 14832378005) (lf 1026943869269082208) (lf 14832378005) (lf 14832378005)) (node (lf 4228325425) (lf 126450682986572) (lf 4228325425) (lf 4228325425)) (node (lf 9003074085041039229124) (lf 1022435875957178438) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3227941)) (node (node (lf 1368103) (lf 1026915279751970860) (lf 1368103) (lf 1368103)) (node (lf 6107521091) (lf 8855464093750886432854) (lf 6107521091) (lf 6107521091)) (node (lf 7315693613) (lf 7674566191972782178324) (lf 7315693613) (lf 7315693613)) (lf 3375461))))) (node (node (node (node (node (lf 155659) (lf 3359079) (lf 155659) (lf 155659)) (node (lf 11342766243) (lf 963864884029325356) (lf 11342766243) (lf 11342766243)) (node (lf 14698504387) (lf 9371981935014948159574) (lf 14698504387) (lf 14698504387)) (node (lf 16980517101) (lf 7231952420594004721684) (lf 16980517101) (lf 16980517101))) (node (node (lf 2885787659) (lf 837768495797583924) (lf 2885787659) (lf 2885787659)) (node (lf 1450033) (lf 1080962874132299828) (lf 1450033) (lf 1450033)) (node (lf 119311441748119) (lf 124807857881102) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443547829) (lf 140752253665318) (lf 16443547829) (lf 16443547829))) (node (node (lf 810731505810817156) (lf 117656670355532) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015642742935) (lf 9371954895824997842998) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967070935) (lf 1022418281489170468) (lf 14967070935) (lf 14967070935)) (lf 1153061709118619870)) (node (node (lf 120957017735316) (lf 1135030260460388448) (lf 120957017735316) (lf 120957017735316)) (node (lf 401441) (lf 1008923970718318668) (lf 401441) (lf 401441)) (node (lf 57731273252903) (lf 140754334302278) (lf 57731273252903) (lf 57731273252903)) (lf 3227943))) (node (node (node (lf 1597579) (lf 3424627) (lf 1597579) (lf 1597579)) (node (lf 7046832169) (lf 8855419034664868462636) (lf 7046832169) (lf 7046832169)) (node (lf 14899822790) (lf 9372081016405773746266) (lf 14899822790) (lf 14899822790)) (node (lf 13577312604388730732592) (lf 8560262110191096102934) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 95117487743115) (lf 1080962875541815348) (lf 95117487743115) (lf 95117487743115)) (node (lf 3557187619) (lf 9298167918430513791028) (lf 3557187619) (lf 3557187619)) (node (lf 9076798001593970114710) (lf 1022424877485293588) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 140752253747248) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214797335) (lf 139647037456460) (lf 2214797335) (lf 2214797335)) (node (lf 12416639129) (lf 1080966172667117626) (lf 12416639129) (lf 12416639129)) (node (lf 1585320401457250336) (lf 1022435873809694758) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3260675)) (node (node (lf 999903581619568790) (lf 1144040758250029158) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 97926681079912863791333380) (lf 1080989262411497548) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282128667113555558440) (lf 17181925596) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3457347))) (node (node (node (lf 188423) (lf 3441023) (lf 188423) (lf 188423)) (node (lf 12550774955) (lf 9372026947921477763116) (lf 12550774955) (lf 12550774955)) (node (lf 132506252353737) (lf 9372026979807314968678) (lf 132506252353737) (lf 132506252353737)) (node (lf 958515) (lf 990893083829141536) (lf 958515) (lf 958515))) (node (node (lf 5436088337) (lf 1026920779524898870) (lf 5436088337) (lf 5436088337)) (node (lf 3557187605) (lf 8486340043499488362550) (lf 3557187605) (lf 3557187605)) (node (lf 12765696389844703002650) (lf 124809334931478) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17248755897) (lf 990910678028714046) (lf 17248755897) (lf 17248755897))) (node (node (lf 14563942553) (lf 139647037456468) (lf 14563942553) (lf 14563942553)) (node (lf 483373) (lf 9298122885732774887482) (lf 483373) (lf 483373)) (node (lf 123709890896033) (lf 140754334122032) (lf 123709890896033) (lf 123709890896033)) (lf 3326221)) (node (node (lf 2885984291) (lf 9297969755648862617644) (lf 2885984291) (lf 2885984291)) (node (lf 15503777987) (lf 1080983764853276756) (lf 15503777987) (lf 15503777987)) (node (lf 893003) (lf 990896381021896716) (lf 893003) (lf 893003)) (lf 3211601))) (node (node (node (lf 1384583) (lf 963864887317676076) (lf 1384583) (lf 1384583)) (node (lf 97318390243469) (lf 8486340042399976734772) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308436063486623812) (lf 1022431474018287628) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056371) (lf 1153043561135718432) (lf 2056371) (lf 2056371))) (node (node (lf 14161191059) (lf 1026922978682372154) (lf 14161191059) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 1144014369366638646) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16980386013) (lf 1022408385615937568) (lf 16980386013) (lf 16980386013)) (node (lf 2056379) (lf 140752254074968) (lf 2056379) (lf 2056379))) (node (node (lf 14698111123) (lf 1008926172358901850) (lf 14698111123) (lf 14698111123)) (node (lf 12819325111) (lf 9371972912422530613306) (lf 12819325111) (lf 12819325111)) (node (lf 811043) (lf 140750239850558) (lf 811043) (lf 811043)) (lf 3326231)) (node (node (lf 99517413499043) (lf 8043618180232095678508) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027399367) (lf 8265123247394833252438) (lf 14027399367) (lf 14027399367)) (node (lf 2056395) (lf 140750239547406) (lf 2056395) (lf 2056395)) (lf 3440987)))) (node (node (node (node (lf 548883) (lf 3260777) (lf 548883) (lf 548883)) (node (lf 15503515811) (lf 1080958476085788716) (lf 15503515811) (lf 15503515811)) (node (lf 12248998395249496195084) (lf 8412724223781565628506) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16980484269) (lf 990896381558767636) (lf 16980484269) (lf 16980484269))) (node (node (lf 11476770955) (lf 98961684070407) (lf 11476770955) (lf 11476770955)) (node (lf 7583703057) (lf 8265105214304626065460) (lf 7583703057) (lf 7583703057)) (node (lf 119311441649815) (lf 124809468690446) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800631) (lf 990893084902883376) (lf 8523800631) (lf 8523800631))) (node (node (lf 84023517546404981246148614) (lf 123154228576332) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925158) (lf 9371972910223507357750) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17114587355) (lf 1022431475628900388) (lf 17114587355) (lf 17114587355)) (lf 1148555360443547838)) (node (node (lf 10805797015) (lf 1035953267547095140) (lf 10805797015) (lf 10805797015)) (node (lf 97322144410151951708749891) (lf 1135024762163740748) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 108203214782563297027211302) (lf 1044959922079203408) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3424567))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 8486511174787770613804) (lf 12416524455) (lf 12416524455)) (node (lf 62127843418129) (lf 8855473106447699329120) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057660081) (lf 990906277566218266) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1215980696489771014) (lf 1135006071204577332) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 12282405043) (lf 8855473082258443518004) (lf 12282405043) (lf 12282405043)) (node (lf 12691760790363645214744) (lf 1022435872601735188) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17249001657) (lf 1153025970560024632) (lf 17249001657) (lf 17249001657))) (node (node (lf 3825410069) (lf 119855693643860) (lf 3825410069) (lf 3825410069)) (node (lf 1531963) (lf 981886979388637242) (lf 1531963) (lf 1531963)) (node (lf 141302345490653) (lf 140754334040102) (lf 141302345490653) (lf 141302345490653)) (lf 3383707)) (node (node (lf 1318945) (lf 1144046255808168048) (lf 1318945) (lf 1318945)) (node (lf 1026930679425286276) (lf 1135033558256894028) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257893) (lf 140754334580840) (lf 15638257893) (lf 15638257893)) (lf 3342661))) (node (node (node (lf 1368199) (lf 98965106622469) (lf 1368199) (lf 1368199)) (node (lf 1400971) (lf 819754093865517108) (lf 1400971) (lf 1400971)) (node (lf 5839167571) (lf 1022398488668962828) (lf 5839167571) (lf 5839167571)) (node (lf 111830139851395718072385586) (lf 1153025968949411872) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14026940557) (lf 102259682131973) (lf 14026940557) (lf 14026940557)) (node (lf 31339638464533) (lf 100061195894838) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610379350171) (lf 1022405086678351898) (lf 122610379350171) (lf 122610379350171)) (node (lf 1153056760913395896) (lf 1153043563148984382) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1270046982567772170) (lf 1008923973335646294) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 8389091373) (lf 8486484160886587736122) (lf 8389091373) (lf 8389091373)) (node (lf 141302345441441) (lf 1022435875017654328) (lf 141302345441441) (lf 141302345441441)) (lf 3260687)) (node (node (lf 12013838499) (lf 819749695819005996) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 1080987063388209236) (lf 1646665) (lf 1646665)) (node (lf 909355) (lf 1153035863212032012) (lf 909355) (lf 909355)) (lf 3424597))) (node (node (node (lf 1384581) (lf 1026915281966759980) (lf 1384581) (lf 1384581)) (node (lf 1062946280693907620) (lf 98961684267060) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12544308434414017740820) (lf 1044959917515800588) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9224480056518695862450) (lf 1153018272636338212) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013756563) (lf 1035930177937129530) (lf 12013756563) (lf 12013756563)) (node (lf 34638441930791) (lf 8486466144289054965814) (lf 34638441930791) (lf 34638441930791)) (node (lf 69825498701915) (lf 1022424878290599968) (lf 69825498701915) (lf 69825498701915)) (lf 1153060609606975724)) (node (node (lf 10805797013) (lf 1035947770123173978) (lf 10805797013) (lf 10805797013)) (node (lf 1564855) (lf 9298239979323086733370) (lf 1564855) (lf 1564855)) (node (lf 1859747) (lf 1022435875822960708) (lf 1859747) (lf 1859747)) (lf 3277083)) (node (node (lf 125905692598437) (lf 8855274919476792344620) (lf 125905692598437) (lf 125905692598437)) (node (lf 14564270277) (lf 9298140915524447191126) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 140751447654414) (lf 1941613) (lf 1941613)) (lf 3162463)))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 8265105209906579554348) (lf 1384489) (lf 1384489)) (node (lf 12249124497688531337228) (lf 8855464095949909688410) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1974385) (lf 140752253517844) (lf 1974385) (lf 1974385))) (node (node (lf 909820593553113227) (lf 981883683873701940) (lf 909820593553113227) (lf 909820593553113227)) (node (lf 16174686377) (lf 8265123228703135580212) (lf 16174686377) (lf 16174686377)) (node (lf 122609976533143) (lf 1022399588717477908) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089207) (lf 1153025970023153712) (lf 2089207) (lf 2089207))) (node (node (lf 14429659287) (lf 126452897726540) (lf 14429659287) (lf 14429659287)) (node (lf 9076653868811560468630) (lf 9372026953419035902006) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2089183) (lf 1044959919126413348) (lf 2089183) (lf 2089183)) (lf 17249067249)) (node (node (lf 14966595735) (lf 1135032459483644004) (lf 14966595735) (lf 14966595735)) (node (lf 14161600707) (lf 1080983764853276748) (lf 14161600707) (lf 14161600707)) (node (lf 1108013067185963174) (lf 1022439175700070488) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3391803))) (node (node (node (lf 303109) (lf 3391869) (lf 303109) (lf 303109)) (node (lf 15637749925) (lf 8486529189186280128556) (lf 15637749925) (lf 15637749925)) (node (lf 12396716465226405969936) (lf 9372026976508780085344) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303419117745) (lf 6789194540624220913696) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1140973581) (lf 1144013270459334708) (lf 1140973581) (lf 1140973581)) (node (lf 12550856883) (lf 9372026952319524274228) (lf 12550856883) (lf 12550856883)) (node (lf 123709622509721) (lf 140754333892628) (lf 123709622509721) (lf 123709622509721)) (node (lf 17248985321) (lf 1044956072177893432) (lf 17248985321) (lf 17248985321))) (node (node (lf 5973155865) (lf 123154362794068) (lf 5973155865) (lf 5973155865)) (node (lf 32439015923739) (lf 1080966172667183162) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025179297) (lf 1022431476434206768) (lf 123710025179297) (lf 123710025179297)) (lf 3260681)) (node (node (lf 1319065) (lf 1144052852877934716) (lf 1319065) (lf 1319065)) (node (lf 1630279) (lf 1144052852273938508) (lf 1630279) (lf 1630279)) (node (lf 15638257833) (lf 5903624713299868942348) (lf 15638257833) (lf 15638257833)) (lf 3260743))) (node (node (node (lf 204817) (lf 819749699107340332) (lf 204817) (lf 204817)) (node (lf 24741897609229) (lf 9297978767246163886132) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698602707) (lf 1022407284762116108) (lf 14698602707) (lf 14698602707)) (node (lf 2007251) (lf 1153029267484344352) (lf 2007251) (lf 2007251))) (node (node (lf 1204243) (lf 102263507550266) (lf 1204243) (lf 1204243)) (node (lf 101716973740181) (lf 1080963973643862070) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610245066907) (lf 1022421579353014298) (lf 122610245066907) (lf 122610245066907)) (node (lf 2056315) (lf 140752253911108) (lf 2056315) (lf 2056315))) (node (node (lf 1532059) (lf 1035945571099918422) (lf 1532059) (lf 1532059)) (node (lf 8389042221) (lf 8412724206189379584058) (lf 8389042221) (lf 8389042221)) (node (lf 9445746397716005191840) (lf 140752723574840) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3227925)) (node (node (lf 55528894275619) (lf 8412535047308448284716) (lf 55528894275619) (lf 55528894275619)) (node (lf 7047028807) (lf 1135032458745249876) (lf 7047028807) (lf 7047028807)) (node (lf 614443) (lf 140747823333390) (lf 614443) (lf 614443)) (lf 3490135))) (node (node (node (lf 1646737) (lf 1080958477629521964) (lf 1646737) (lf 1646737)) (node (lf 1062946280693858444) (lf 1026919677798481972) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 65427317923927) (lf 124804636262414) (lf 65427317923927) (lf 65427317923927)) (node (lf 7852564565) (lf 7674728330355460833316) (lf 7852564565) (lf 7852564565))) (node (node (lf 46732801122323) (lf 1135009369605242938) (lf 46732801122323) (lf 46732801122323)) (node (lf 93696104730989123407855654) (lf 8265123229802647207990) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123710025195735) (lf 120957017284640) (lf 123710025195735) (lf 123710025195735)) (lf 2089087)) (node (node (lf 14832328853) (lf 1135026961925505114) (lf 14832328853) (lf 14832328853)) (node (lf 516153) (lf 119852807913548) (lf 516153) (lf 516153)) (node (lf 107598678076773038304280612) (lf 1044959921273897028) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3277089)) (node (node (lf 8412526037914533249156) (lf 963864884029259820) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638143177) (lf 9298167937122211463254) (lf 15638143177) (lf 15638143177)) (node (lf 7584194605) (lf 140752387293198) (lf 7584194605) (lf 7584194605)) (lf 3473761)))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (node (lf 7046766631) (lf 9371909854331165917228) (lf 7046766631) (lf 7046766631)) (node (lf 122059750981830) (lf 9298194960918998990938) (lf 122059750981830) (lf 122059750981830)) (node (lf 13577312605488510992432) (lf 990896381692985366) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9887797105876965343236) (lf 1026919677798285319) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1080961228892078224) (lf 9371927873127721943092) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8191327264458147414166) (lf 1022408384810631188) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783975) (lf 1153030368069730352) (lf 17114783975) (lf 17114783975))) (node (node (lf 14429905047) (lf 138547525812300) (lf 14429905047) (lf 14429905047)) (node (lf 11511025036863824265240) (lf 981886979388571706) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332689952801) (lf 1022418281623388198) (lf 53332689952801) (lf 53332689952801)) (lf 17249050849)) (node (node (lf 14966841499) (lf 1080990363466727526) (lf 14966841499) (lf 14966841499)) (node (lf 46734412128323) (lf 1035951066443415628) (lf 46734412128323) (lf 46734412128323)) (node (lf 62129454243941) (lf 124809469722718) (lf 62129454243941) (lf 62129454243941)) (lf 3350935))) (node (node (node (lf 1351813) (lf 3506557) (lf 1351813) (lf 1351813)) (node (lf 1400875) (lf 8855473077860397006892) (lf 1400875) (lf 1400875)) (node (lf 16174948553) (lf 9298240002412830916708) (lf 16174948553) (lf 16174948553)) (node (lf 1153054011597390000) (lf 8191147090228696973344) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 2214731789) (lf 100064484229174) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 7896044233139708969014) (lf 12550824083) (lf 12550824083)) (node (lf 15101272217) (lf 1022413882503069718) (lf 15101272217) (lf 15101272217)) (node (lf 16443580601) (lf 1153029269497610302) (lf 16443580601) (lf 16443580601))) (node (node (lf 14563877015) (lf 131950455947348) (lf 14563877015) (lf 14563877015)) (node (lf 1126004372998013082) (lf 8265105217603160948794) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123709890961617) (lf 1044959919931719728) (lf 123709890961617) (lf 123709890961617)) (lf 3195149)) (node (node (lf 15100813457) (lf 8043591158634331406380) (lf 15100813457) (lf 15100813457)) (node (lf 14430052551) (lf 1135024762163740756) (lf 14430052551) (lf 14430052551)) (node (lf 16175145161) (lf 990879888347234316) (lf 16175145161) (lf 16175145161)) (lf 3391821))) (node (node (node (lf 598057) (lf 94566926090284) (lf 598057) (lf 598057)) (node (lf 3288702989) (lf 7896044232040197341236) (lf 3288702989) (lf 3288702989)) (node (lf 14698569875) (lf 1022421578413490188) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 990910676015448096) (lf 2023635) (lf 2023635))) (node (node (lf 3422773267) (lf 981886982274367546) (lf 3422773267) (lf 3422773267)) (node (lf 134702591025301) (lf 981884780365381686) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224362949183415074970) (lf 124809334964250) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1007675) (lf 1153040265822011472) (lf 1007675) (lf 1007675))) (node (node (lf 12550627467) (lf 1135024762902249558) (lf 12550627467) (lf 12550627467)) (node (lf 8523341883) (lf 9371954898024021098554) (lf 8523341883) (lf 8523341883)) (node (lf 1859683) (lf 1022435875420307518) (lf 1859683) (lf 1859683)) (lf 3162391)) (node (node (lf 88255274378863047984037892) (lf 9371765739143089799212) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973352521) (lf 1144040757645852756) (lf 5973352521) (lf 5973352521)) (node (lf 1941707) (lf 140748628738062) (lf 1941707) (lf 1941707)) (lf 3277145))) (node (node (node (lf 7379454317793767374980) (lf 1135001673158066220) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11812552870) (lf 963869282075836468) (lf 11812552870) (lf 11812552870)) (node (lf 103367511432038939215151174) (lf 124805710135310) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007269) (lf 1153043561404153892) (lf 2007269) (lf 2007269))) (node (node (lf 10182981059645284720644) (lf 1144016568860000314) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 105015777091751) (lf 9298140897932261146678) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101321431) (lf 140752723378208) (lf 15101321431) (lf 15101321431)) (lf 14093884496544902398014)) (node (node (lf 14832377997) (lf 1026943867054456839) (lf 14832377997) (lf 14832377997)) (node (lf 4228325409) (lf 131948912214092) (lf 4228325409) (lf 4228325409)) (node (lf 9003074085041039229092) (lf 124809335324742) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3260709)) (node (node (lf 56628540153895) (lf 1035922479140929580) (lf 56628540153895) (lf 56628540153895)) (node (lf 6107521035) (lf 9298185951520720978006) (lf 6107521035) (lf 6107521035)) (node (lf 8389501005) (lf 6789140490831622602772) (lf 8389501005) (lf 8389501005)) (lf 3391845))))))
set_option maxRecDepth 524288 in
private def p33654 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cde39b80fb10321d627eccfd90e6910ee1ef81350a4212cc21d87dd1fb320b43e44fd7853a01fa489cd93008200ec6bd8c730816244a3bec82d0ef93f564cc899b00fd3f4e14c807e9fa3052403f4fcf852a0a027e6cf090ce6171c3754fcb82ae3c427cac6e31f293f2636f83630fc91c0636e84ef0e011f5641787d48f4b035403f479b8f4a1e6a405c82110151c061af87009f8f0f2c2ca4fc58c3e0a1c13e4fc388a613b42624fc190721fd27dfc68b0c2a1bea7dec5e30cd2137a7ddc3f100fd0d063738ef706823be415e82bf1f111da641887689ea33d440304ef78dce17ac12882531ded1e563f887949f73114c2404fb78c261bea7dac8170bb13ece3048fb1880617b27d7c6a10e0d3e1e373866d057a0afc7c384e08e531ca441b4f798dba0fec2ff8f789f5b09342f6436b82ae3e9219dc6e7049a0dac19d86610e1d3eae42187e29e571b6c38048418796122a3fcc6e71e551f9634786fe8e5f1b6442088450e5e1ca441a87e51f551cae39587f89f57132426385c70c8a1baa7d4c6130d1e1bea7b1c6e7056e3d8a7d3c4ab09013e9637382b706ce0cf27d1c6e706d20d0a7d0c6e702da3dfa7cfc6a9023e0c5a7cec5ff1f3112961038284893f129432f849e9f371014200802e9f331b6c3758f550dfb1b6c34586150df9163e2b1858e9f2f15ac1e586a50b353e561b587089f270dc438448138e5e204c2ec4f9189fe156a7c7c6091f1b0a5413747eb8e561faa7c5c8390fc93e262048f87880e00ba7c2c6fb175b2eb43f24f838516187a404c809108d3e062b6856f005d3dfe22b850909c11f0641087c09efb187c41b883910393dee781881a9ef3211439487e510821cbc41a86eb0c8a13127bbc6131eeb1b6c37e4f738516188a780c6e706d23c027b8c5690d06182c2bf4f598dce3d627b7c24d06d20a027b6c24d05013dae2b4860d1e813da6354811f06213d567aa88409ecf19b42534809905e202240ac8150bb13d962ec87e91042205a7b1c36706753d86227847e8df71b6c37d4f5f885218727aec4c508263d6e3f188430f793d660ab83429eaf1f8c7aac84310693d4e07081069ea3206439b4f4f857619bc07683109e9b00fc11581cb03ed3d2e180832c85d700e4098846501fd0b86170865905d53d263aa8f4790661dca073c45709b5039607380e50cdd3bce158833a9c170abc188448b8d4e3bca162c2c7058a382a242c485091619ba7a2c03d028201fa79dc59107d63cea7a1c1cb03e9396634082e4875f15a42b683ae9cab08b4115826e9ca3394472c83d11ca939461eb83dd1ca13d0637382470bd93cfe121827e9e77013c79d4f3d809e08bc03f4f3b842a00b41e64f398c62112a79bc05107d601fa79ac32d1e3f1a041744f1782f60ba23bdc8330ef5005e02780169e2b08ac02781cb0429005e10a801700fd1ec641887b09e1b1b8430586830ddd3bfe1fa807e9dfb01cc2604ef5889e12ac23f4c4782ce05ac0174c3b8db60aac34783391e2e1bf260ecf230a452eb63948844955f047c0d64a3f9dea13824cfc3c5005d17f62b086790bfa3c523d1c11f094104066238101106a1cbc3f1884117b62eb4786899f1e121e8a4cfc3fb0f4730740ac8efe820304046228c470db63c7c37585ff1759044e15882e8820319f451f860f0dc2311c78686db0dea1e8c3f28729108a04042e2870106b60d7c77e8b688203183c37086ef0dea1e8c12187e30e5e1ff43e687bd09ca30745d683fb17b611444cf899d1e6a30ec2b48aaf073a160c2be81e903de1b1436185bb0bda1004202802f020202ac0c0817f00fe044c0a5410182a6090c3078273052601fc0db810103052abe2b48243133e267420a809904ea07c40f48aaf0bda19ec200840508ce00bc25484ab18061a6c289811d08b6128279ac561074619dc20a85791e6702640ea82749df71b84307867d0ddd28fe51f8355188a3bec7988c1c9e1b13ac7864f3189ca0564370850d08061372797c4ab0a453bee51f8355188a311c36d84ef1df61e8c3f28729108a3cbc1ad86ff0d1e0dbc5884f2f8f461f9439488450dc23bf41a38b689e5b15a42be4f2b867a0cfc32c85e10de93ca63b1882d0e993c9e354866e9dfb1b6c77e8f0182ae0cf277fceff1e1a267c7938c030d1a3c0460e86e508061384211842708ba0f9c1e64f279dfe3c9c7908c1c9e4f3bfc78686db1e02192c34784c51622173408f870106b606b2786c4ef09e2307460186e502b23c32780c6db0df617347804eff8db613ac2868c1d0a26300c34684531dfd3c863728f0c9dff1bec2e684c48f471b6c2728c1d09de3bfc790472d8e5a1e8a792c3ef0d953c8e78187f29e43139460e8bad07f6131277dcefb147d3c7e3398bda9e3b07b403f4f1b8dca115c283840309b13c6637284570a0e100c2704f17908a1e5e41c87969e2b076c2bc4f138db61f8c3f2872f0e5220d442286eb0b8a1bea788c247067d3c3e3a488310f893c36201845709c13c2e2ec8845102b20e440a4f098dba3c1e22884c49e0b0e441f2867f07613c0e42188409e03131477fc45117b53bf615b8b110d1e0af44cf86ff06b609341428281045a085277dc34706a20d545b48aaf188a1b9c15886850dea17840ab83409df3137c33683409def137c77ac45d08be00ba779c56b0426166a778c6a30e1d3bbe0398079053d) (ReplayFast.packedGroup 6 0xfc0fb41f9807e07e21d6c04107590ece02083b2876301041d8433d8dce0cf219fc6e7067d160e2b485828deb1b8437a46f38dc21bca377c6e10ddd1bb637086eca06f1b6481b5023807e408a2ecc6050bb132a63048ca89f7b1b947de43af80820eba782c0411e09370612f825b1b81414629b84c0a09f018407c87550e6541361e6856d072e19ba825c66f01e64112824c5e504a60944337904788b2116c01750458bca4112685c1310072342a822c5e3012e3e02821c18d030e023405650418c2a163281fc243019e09fc78a8270a07b195432e86ca9b3b15ac1098d9ca07719fc2b4857f0d9a08d481650398cfe16e436550378dba1b6c6134fc78d3615ac2d88fc6a06b014424f5001853a400275dcebb0712399a819c68b0d1a30123d1c4ff0f45409e19390268afb19fc792857c9c6b1a6c25086570d9d1b5672985731c691b4e36986510da940c620280969b5f12f46d7502f827e04f4367502d8d961b340a4832ca05712fc2ad50298976127a813c32500fd409634e85c1064a1b32811c067003e07da810c04d009e0c5a80fc69d064e045418850198b7e10fc31c4fc19e061ff241bcfc1106d3fce32b84870d9d3f6e2b58d9c9fb31a5c3844ccd995233347ec8fda9fd70d841af88b89fb70d541a488589fb333347ed824d1fb13e5634b8f949fb70d4c6664fd9807600fc1aa8f5b04ea21527adc03d007e1a040894f078882109273dc769029d369e27581a49b3b16c434c85969b27110431f4d878b6218ea6bdc45309e6131a6acc4f30df5342e232901e9a030b043374c638d02318a666cca910f600fc0918d0b1ab223341a888ad199a340447b835d1ce93566654887b1af6318c6ac4d7b8d0235661a888ac9a1701042ec8995195221ec0918d0a999b32a4666887a9a17076c4568ccd196e34061268ef2999b0da465bc34711ed32a601d803f052a090c1384c7385460c6c17b4c63807a00fc157832305cd245610c8d2a9227406403048e780c240640514825888218e23f1c3a31cf51f763f188430fe6148a36bcf5b081917662b4867f0b7215f2091c5e911ce244c091803f00761b5c2ec803b00821f7448e46d7824600ec02089130b62239c37186e70bf219c436b88170fba2454468835f1f31205e1a488fe8daf239c091803b007e244c2f485d98c6a09c42d885610dca1b8c36b86e718e617ec4128975136623dc4d0887b07f6090430a85d9102e20843f4844107f626142778f0712812096373882518c5200e410880298e7234448e834f10bd318e46b834f10c5209601e803b007e010433386530746318c6548d0b04c20b4417488548fbb364c6bd840b18e51f26281855a81630114058458b8c2a162a39ac82d0e6a018239fc4391fb20182091c6530cb63fac48985c1024618fc47388251fe616c430b8d010e7e1b241c28d588f8b01847ed81dc8e932004417883a8e7f364c329865b1fe6340406386cf1b3a0f7c09a852108721f243e287c7105a20c441987dd0e921cfc25984b108e633341e683911af600e41d18465196e369c0c08c73192a020c04f4ccd9b0e012c23d8ccd027a01fc0668c73192a020c0575017827a01fa80acff509613fce79b8d1b0d9d3f863ec875f90621d7a6d7c4bf00fd346e0a28dae904b179c697422190722094327412391ce244c7f58fe10cb6194c80b86cf0c6a16c42e085711a8e367480a807f1e8a048c1958145027a0c9c65b8d01199a00d406c80c5008e3fcc10a8f4d005a346c1d882211af60f6c23287378e6e01823bac1b50eea1d8a80fd01b01f640763ed875590661d527f0c4491fc1406e1ed84b2a0333f9c39950178c6a1b2480c80d31ab2405c6a350198d9218d42e08d591a8e405403f8147202f0e2468050158bd24032809c0d90219404661c8c1309e62fda7a3cf470e7d403e224807ea01b013c13f500b86ba2c62804c68b0d262c62803c2a50556295a802c2f9108e1e3e417878ea00713a40c65001888a18fa7ffcf3d04fd3ff633c8827905e209c3274ffb905a1f727fcc7711fef20c43a44ff58fba1dd641687749fe717a413f4ff186be0d845654fef868e29227f3c8330e7d3cde0a38daf81a201fa697c0510841244e4738feb0cc6196c329863b0c721b3479b823901aa34bc6d7807f1e7a01442cb8913134534be6978daf807e01046d78d1b0ae635ea697c0d50ca6196c36682391e6e01fc79e86630cb6165c02886e712260d2447749139b5e34bc2c38d8691cf3fac331865b0ca63f9c47385b90c7618e42be86cd0afe08e406a804100fe244c373835506a60d2442d81f1110d244e37388fb068e0d1443f81f1115d239e7f5891311ce08e42e0863a9fd7196c32985bf0c723f5e1f986ca91cf3f9c2f486e71fae18fc4738b65132a265c03f80cf04e63faa473c6e71a8e0d241c388e711ca34047f6c0d300fd3f5e7f386e71fda0d541a489eb11ce23947eb4fed9fce1b9c5b28995132e01fc14e8feb868e28ea489cfe70cb6194c36685c11ab20e141c18d011a8e18d44894fe9815609ca7f3c65b0dce194c79b8fe70d9e35640a383851a013f9e2dc832b1fce2d941a28aaa9fcf0cac2dc8fe586a60d245324f378cb6194c36581490d99244e2f3863f1226034479b84209fc713bc5f44fe19b4e1b942744fdf92d625a403f4fdd92fa260403f4fdb8ef61cca1dac0410769)) (q (ReplayFast.packedGroup 6 0x12828a7c68b0dfa20242c54d1b87ca346a8a6c1c503b9452e13381f4a2930b446878d1119ca34242908d0aa28f32cc1688d169fc730047f18bf2a28b19c47cc49b986aa0d241a989b8a2873cac791cf230a4d450642387d51f4d44fe227846aa27b03e489dc7550ec144e615190e2a26f093477951358bf643ea899c5610cee209a898c3fb082944be095912b9ea244aa896caa51852076c518512b8fbe12ba894d0491eb1442634e9108a24f414c61f51258d1a1bfa891c213062d448632585cd0989447e18d82a305f14476191910ca237212c41f91199e561bfc2e291178c861baa88ac60f0ddd427e254909ea2131a0488451138d4a0f2c2ca511183b619e42bb510f8bae0ce2886c2af1cb1208e34286ee8d471a8c411510b8cfa1b3a884c3230d9d441e157832305c544161218272a207090c14051018d0e19ba87fc2430bd943f622884c6a1f70e8c2bc50f983e20ba287bc2b1217943d615890491de543ce7cd85eca0d71a1c83550f18dd63d5437f50efa0923e8a876c6871e5943ae2e884c4a1d31a642cd50e785623e8a872c1f10afd438e2b18693104d4386158833ca1bf094c19f50dd8e6a1d3286dc10500fd3e9e2278fa6a1b317ac13950d788a611445de50d580e6112a869c2b105c943463aa8730a19f07c4866c60d0b05432e33990411eae28fa864c5c70dd50d060b18340a18f183c37a50c5889e119a861c68d09561bfc7918524a183091c7ac50bf856219ba85ec24d1f4542ee3f5884b0dfd42e642287290dd542de2fc86710dd542d61238ef2a167079c13750a188a24282858c14500fd427634c909ca15f0f2c20f50ad8ce61a3425590a70a4942ae1ca83ac8d3f1a7c3834f139e2613142e385cd0dd63d5437d50a98cf6209a850c67310663c4c26288452141429e3fa87f30e523c0c852c6eb0b8a1bea851cf03098a42862e686faa13f1674365509d8b5e165284dc7eb098d42660e781f2a12f1f4c41f50958bf612ac33b844f21270e8c233840d21231f043e8508f87d20fdc2ca508d89ce1bb2845c141065942263f5884b1f7d421e7c584c4a10b139c2a950838d961a0419650818ce6410283fc60b0d061bb22bec5bb0af941f61108844a0f7093414250638c16418a83cc3a31f8541de221855aa0eb08f42e15073848e3e8a838c239065941be3998789040141b614082830496085275dcebb1d513be62fd8ef89f873f0c51f506b83e20b8a834c8451f1628fa419cf8b0e5220ca833c3a30956113c33b8466a0cb1d7c39350638d063cb2830c4e70de1417e2ef86eca0bb0fec408505b8aea416623390578fa6201282ac4e50dd941062ff86eaa07f17fc81f8f570dd540fe229901387f61312280c5010e0d3fce33e86cc9f9b08ec2e14fc388ce3ed63e787e69f2713dc7aec45709b13d2e2fc8f989df30e8c2ba4d7b8d2e1c1a68dc391079930ee3f584c4947f0fec78448e78066239a421c6dd1eb920e6149903e90671b647e648318dca28fa2bec5690af910ee063843a905f1b9c77c482d86c630ea415c56320811e8e35487a29053197c7f948238dc63e4a410c0472025162e2b1858a903f08e468d48198db635ea408c6dd1f85203e09e8f4a894b092c25247e58db61f922bac5610ae903e601a80f883c700dc0f141df806e077a0f0c03703c1077601b81dc874f00e41d343a580720e921d4c0390751028601980a0813b00cc04e409f8066027a051c0330145043e023810e821b011c0864111808e0442085c047021503f601a80fc815f011405740b3808a02ca101c0490405081602482048403012410040ff806a03fa0f2c03703c903ee01a80fa8777012c1dd43b980960ee21dec04b07791bfe36d86fe8b1b158c2c647bf90721efa3ffc8390ffd1cee421873a900f210c4034011903200423d6c8190f591dfe40c877e8e8720643a1480d9032203a3a7c8190e9d1f2e40c87ca8f6f20643db47fb905a20323c3c82d0f0d1d8e41687628eaf20b43ab47b5905a1ed239cc7fb0e711f5e3fd87d68fa71fec3e947c38ff61f0a400c8211f690e3e410838e8fe3208440f478b905e1e2a3e7c82f0f9d1ebe41788008f3f1e7c3d747e18f3e1f823ddc79f0f751fbe3f888108f3b1fc43ce47898fe21e223c0c7f10f011eae41987aa8ed720cc3b547a990621fba3c1c8310f05193e415864e8f4f20a4327473b9046193a1c7c7a7071d1ce63d4838e80c31cec03047338e720182398c73300c11c9e398806080231c9c0085053874617ec33b8415013209d40ea857886731b7c19c46eb8db21baa381c6db0e05132636e84c8899b1b7426644c58dba1312263c6dd098d132e36e84ca8aef15842bb45798ac215e2800c60920013f663718fd882471b840914f118dce3c427e5c6e71f953f3e1218fce9f5f1b8c7d74f53807a3d4a7bfc6e51efd039e37280e69de71b9c7794f4384563d0a79dc2311e7508560278214879b01441e6470b8dc61c2a384c6e30e111c36371870c8e0f1b8c383470f8dc61c3a778c6e31de107d601f81f489bb1b9426e44db8dca136a1a1c6e70685138637284e089b31b9426c44df8dca137a378c6e10de1074e2b781d2873715b41cd459b8ad6166a090c04d024102b601d80ac820f00f4083457f8ad215fa2c0c5690b0116662b585988b2f15ac2cb45958ad616520f9c03f03e507ee01f81fa83ef) (q (ReplayFast.packedGroup 6 0x48ee677846519e948e614e863ea46f1fbc39952358ad615b424483cca4673f9c04e52319b3636442908cfea45f0fb41d8522d853608f431d4c95807a3252915cd1719660b3c6aa522987da486a913c5690ad62f645f1859f17bd488e2b4856b00d2019c2e152219aaa0e2469f521f9a0e15cc6a4521b819e112a90bc14900fe08e411a82709faf16fc31c416b8cba19541fa8fd682cf05ac0b38f80a1cb08d40fb4d8199fe355c1c48d42999336046cb847b19913d3e14a863a9e4308f41964c9581c602347c0488f8ad215ac03d80790b85214e34186f48b27145c77845918d0e4392182c4f309de2cfa07ecb3d09e22d2a000c04700023752075c5e1050101560e882c080a718347964005827e123c090400181d61a040248ddf00020c0c6f180eb009637ac7a98dd3000a37cc782867f0d7a37a47a683051bf100167a98dd30092377c00083031bc603ac0298465000a37a2029c0491bbe223c1678ddd0cfe3d32002c0eb00963c146f5400181d6012c6f580011e0a37a2000cc951ba6164c0258deb0b22123c6f984971bee11cc07580491bbe11944298001111e014c00285711e9a37742b982cf1bf21afc6f14053809a147428d8ddb1bde04ec069807f1e7a08ac6f182cf1bb900062328df708e60004029805505861a1407e875d0fc212b428c851d1bea376c27481731e41325607589398d023d4a44fc3910761164e0258deb0b22123c6f984971bee11cc07580491bbe0f0c1f583e707ca3c546fc8def1bd2377428d8573000a11946e98df51ea605f4343855b12fd0016002805300aa12b41d487ad0fbd164607580491bbe012c6f58f3b1bf216446f9889f00f601f4090802901c2164c10a489f8b2237cc0258deb0092377c79d8df9113e488c090489f81d6012c6f5802b005203841e685939ba6012c6f586510d023c1433f92171bd237742328573127116460258deb0092377c79d8df901d604fc09080e10d023c14360867f1ba637a46f18f4d060b37741678573113d03ae0248ddf009637ac64a8c9301d604fc24783e9060a048401591b90b260f32182c04d06160c1418186cd0b224132075d21f1bb601246ef804b1bd63d3c90d80491bbe012c6f58c9519264884015802901d6085424a807d0799488609d80491bbe012c6f58c951926048424a819503a2379c10a822d045e37841be8de29e9f487c6ed80491bbe012c6f5804d192a324c183830b060a0c0c7a7866f092a0e5c2308197244241341f392258806108a910c0490426377a90fc04b1bd632546499221092a487c0258deb0092486c6ef4495892a126c33752218092377c910804b1bd60c140e8921b04294886116822f1bc20e246f1521f8092377c0258deb24423cec90f9223827a1b4a910c30b06061b3a90fc1211e7600a4369921d845e085290dc5910b261b2a7a9c1391ea548660e581f2a42f07dc7a682370b2d094615e82511eb148562c182371e59484e35786bb0cdd484631785eca41f01340d6520d82da482e7c3816d04a60d0a7c3c66d1f0d094e2f5825104a620c2904c3a323c1481e3478f74a40b00a40fb52038b6218e2900c74f0edd47fe3038822a3fb1a342298f12a3f70a8c34a873aa3f30a2c6a14f8789c210247c351f787961a9424e4d598d1a35628fac60d04e547ce214859d0c393e867d0816d0bd60d0a073c4f701cd47c61b08f74a3df167c3088f82a3db144c08f849ea3d71a942ca51e9856e3d627c1c5f71f050cde2e983370441479e0de84b70ab541de0df9076a3cb42ac1d683910939478e40187e8a3c315d420691df8f862012792c3b507e23c928eec3f10769476e157866ea3b3184c2fa842b0c39475e2ce82870c3d475633082e2a3a707c4306826e8fff1ffc40e51d1856a040c17251cf84ee09cc0f38249005d47362cf8574a3971a741918e0aa3933dec37d51c78b0e3bb28e2c1430981439630690e4a1eb1b9c87a51c38ce61baa8e0c101185d46fe1b98120a37b03ac07686b18d7a1ac433751bb824246e607680eb0cdd1d463dd8750a36f119406c80fca36b0acc15c832ca3670af41288fa2874b0f441c680fb23420e928d8c587040546be05f8033008e036439b51ad85b6041a8d5c6870b0546a62908ee8a34f0e943cfc79f0e8d420e1fa83f300fa01ec84151a581aa112a8d1c07d00f21302006c10b001a0802473c12911cd46863cf875ca33f3a9c0be8e04a33b060413a4f7d8be63df28b9c2af22e53d9e354811f1ece3e7a8cdc6a70426165a8ccc5df0bd609ba8cbc60f062b1a1437a430d862a1984186519580420eb2077c0ef0cdd464e0e781f6a32314fc260518f81f2001c04e518d8cfe15fa3c0c7810e89462e3be8741013946262bd83b0a30f036c07d51858ec2460e3aa80faa3031e043ad420585e60714102517f9fce1d2a89dc0f9227604328bec0dd02a204343b1876ca2f719ac32e8312a2f3100c28684e0933f411c8a8849d023a267a8bbc23303ed3df67be86eaa2eb08d40fa51738d3a0c3a8b8c12722df456406e916d8e9a1d8c0864fbb80823eea8b5c57b076945a65358347138d459e1a8834513e145965a183491809458e230866ea2c3114c2278bc8a2bf0d544f2515d89e213cc607515b81ba042a8acc089015d380601a8039006e38028abcd7d1a4e161c6cc51558e661fbc2d5515388a6113c5e55151a08e) (ReplayFast.packedGroup 6 0x33861f683ac99b711ec6654cd39caa09ec188821499a3319c2908c6899330e141c38d30949f02e48b8475b99ba148466d455f8bca1d6a1acc32321c90bae175860f0caa1bbc388871d0e3e179494086f50ad215b427283b306b2157c13a9177149e05dc0818c98995b0134027917a994715a42b683b300d2018c4a38927135e266c4c6844b247d32662f185e5012e226c7c04c798bc634ba527c1af0306226c450c1530ef1226e2f1806900a2018c225842091230134074877982aa3e022afc5690ada0ecc1ac85e5250219a4335865504aa05e4054818104ce41cc174877911223e04079855f047204f463c48918ad215b41d9806911222284455889b111649d491f455fa51604b42b4856d076601347c080d701f21d643bf8ca30abe0e1464c8d068abf195433582e90abe15a42b58fcd0d860fd45278cad14c62a845548aa315062a5c36f836305561bf4347867708a241f2656c385195735342908d4e949f15a42b683b314a6293c52a8a4d247e2942651c04d02363e0264ccd55243e08940f2477984ce179494086690cd615ac2b78c5304721b143bc804f042a0c0c9394c53a4ee341c1688ca28ef31e54133927724d217949408255122a314c6598ca7193e328c64e85730092071436381df250e1de43bd87830e6246c40638cab242e32b2629c6550cd60ba432e866918a649d4034807b00fa0fcc7c086d101e631e608d832c98a749dc0d782d119a2341c06d86c722910d662f292810cba19a433585690ade1954139826f02f202a40c0928306b2439492081f720461b4403e80791f02130408e80f28f4302e464443598cd6195416182e50d8a1b1c6cb92870f2a4a141ac8d3319b2348406280db0092413a3cac3cf24ea49ba1acd28724d24a141ac8cdd19a633542328049018a49aa1acc0db070e347469c804924b606cc82742eb8c1e195437a85e506b205fc13983590c1e195437a86ef0e3a1e5416187110bca19ac2b5825502e605fc0be827505ca447436286c71e2a0c642b4856d07660a1c72882eb18de33846598d99010a4a5c06d83db026211943a9875d1a161da43f08151029e12bc19884ed1aca06646d442eb8ad215b41d9926907ba0bac64c8c5319ba334c09884650092087c07f87591ea202dc63c42eba53e0bac62792a31fee1e840578c74a5471cf404e87a1816e31d2175c0db0f421d4c39e82eb01f231a402b809ca53f02240428c4c8f431da47fb80db02a2053c19887a118d2322c94ec0b7015d1e8606d83dd026211941758d0b244e1d7427787e1095e0e2c34687a125333c0c37f4e51a4d2318466c8ca71aee35bc69080db02620f8c024821f01f21d647a8879d816e32123cac5e502fe1d6e13a917704e51d1664d813119e90d6630786550dde1c742f292810dea15a42b682550dd20ecc67780390f2a1d043a28fe70f3a1d6c0bb8181199e09d41398c5522ee0b0c16d810306b233ac1988ced04f6339c024821d1ca21b0c67e83dd253a1cc40948cb9009a4112728cceb007219742b4856b0caa33d436883db026e3f3439a83f5018633ca3adc7950e821d5c2b4856d07661794335865519361d6c0bc827504e645dc16182e50d8e33d491d813101fd1e562b4856d076633bc2f2866b0ad6195412a929f19361d6c0bc827504e631548bb929b058644741728cf31e2a1b14363921719ce33f467a923b1ca233c409880ff071a161c3a987b107751d6e64d85690ada0ecc677866b0caa333c0c180db01524a8c67282e905a21d6c67586c50d8e33f491d92988eb70b442f2856b0ade0954097822301f21d643ad877f0f2a4a2418f8ce705da395410a52a384ce4a0c6748ce70092086c95190e5070633aa951cc9b199e036c2b4856d076633bc335865505860b9436286c719fa33d41ee8131209e4a8605d8c7aa53f09540bb8181199e3154042809d253b02dc63d529b8816030c05152998ae62a1294bcd7719660bac6cc5295859a04bc07c5293824a4a4606c810aa51f197433583172042046c822528d8fe21fa2945c385194549ce0798f809f1f17947c7526fa4de35dc1ec8d8e922b49cc48a8d16a5130b448a65287826a04b46575285870e3282941c5e5250219a433585690ad615bc32a804f1caa08547a68f8105ca0c0c0795281807e00ec13a527f817e49f6042809ca2ef15a42b79176a4f7032405d8c88a4f30b445425277859a0b2c64e52758a8a486a939c225043e340a938c039006e3422937c3e107ba35b23e2c1c50f8949ae9358730a4db1cd43988741231f1d548c7526b8eaa03fa934c0350072329a827c035209d499e2f1841ea4cb0b6c87252639b1e14846cc521780a217942b5856d0a8a0f9c1e6921b04ea09cc01f823501aa485c925807ea46b01240228c7e9b2f365c69f821b1a55365e113821f1a3936361f4923499f7363467a8cfb0a3633ca6c6cd971b1214746c64d978a42147c6cb5261995e1484656525f8eca043292ec63520e9325e655847b192d496e06d8d0aa4b3362c92bc61b1a75495665284651ab5494e05f8085013a3d1e7a381b4a1cb15a42b790e498bb35346a4840b18b949462b98ceea49f049c086524d8096011c661524b827a492632e866909461074250524799f249166c585211b29490e2eb84caa48315a42b7823703ed416e2fd83a320b548fe21583a31ad948f66bc84651b35)))) (q (q (ReplayFast.packedGroup 6 0x11bc34a85a307c210bc09892aaa6cf02a40c44f6587f63d92988c24526214d36121929f8ad218342ee934d26c9440601f803b04d90dc61b88ef08aff46ac94f857e872b17742c89101072a4a7a9b2c5dd253e16429b1c5f50be22ea287cc34714513ace34390f89b8b3acc2058dc4a6c303340564f659eca4d529afc1e704e94d0638c9340a6bb05d416d826c84a7094c7c38fa2a6b7136c26e866d0bd63e8a9a0c15726814d3e33b83a3269e4d562289354a6834d04123935986d20cfa9abc8030f82414a9aac3fb099545fe04e8e8ba2fe487a721ce8b070e390a9a9c7ff0c3d4d4639d87fca69f478c2bc53418e3e4d029a6c3930bd94d2e1c983b2a56f4adc7d153498b5e4d1e34c8596a68b06340669042a68707ac017534194920d4499e8ab8a64f485499383aca67f0e4c1d6533d86d244da2c0c67f0b5e42749458580a677139c37a53398286041a1e4c051079200ba99bc59f189144462f8859f23de1ffc8885335842609f2987c23b053d448e353912289b34c3c26c4e0d9d6a38342328eb0a66711442655331809a06aa997c0d5053d4cb61cc8460a657139c4295329809e0a12993d21500fa0fc40f9857ea64b055c19f53238dba1144110520b82da13ec90553218a0606a290ac583242a07ca1a1c2b706ce0d0a98fc361240d421e6ac845309e6421c422531d8c1218fa8eac65123a942ce12290b283a70abc0f381d2a6374c6c1af835d15cd4c6e59d83611579074e125820d03a54c662fc86710aed3e2633682b51f12138298bc4fb09c64c569898c4709b6137422f8409005d4c4e22e840709b14c460f381d2a61f19a42f6530d82ae4c2e1589072a6134c2433684d8a613137426c865708ba0b8c0f38c46a6071a949814fd98e323f627e2d19b042616747e2530784864c1630485eca6070f2c8fb859b084e116c1078f9a8683138c1a053018bf617c45bf52ff82b2138297ec6d30a9a1902807c447201d485e2ed9216933f144c4cf50ef8dce43ba894c6e722513c2e36d8f0aa17317cc85c52a382624a8a050c21901410b7e0a082dea18713c486150498dce4122826c0512099210e1fd8842a18b19cc862477581ba1dd28d7c127036903f618280fc8bab049c8d743378baa0cda7e1c4511f8541e633b9078a40f184c90352ef827e4bba96ec12f25b94b6e1f692da8277013409d4eff825e3bfa978c0bd22b14a2605e80ae87770f741dd51018ad244027fac12b1fe948b610c9288a3cf182491651b7825646da83bc4ff23cd15962819076871f15941c747398aca1ce2970c0cd25e1124609f8490a35b08dc9705189846a4622246c5330919453610c914c8abf176c2af5173828246b28a5c32322e5433e119914a90571a2c4154821824a20822c5c68b0b1500060228000913f0f9444f459386e6164a1d7c3ef075d177634390ce824717740914f43807e3d0a785c5631e161bf285cd0b9240d4b4615a92d09dfb04c477e52fb852a4412966c69725994be60dc81b700fd4bde5d68702a5eb1a9c2cd4fd184723f42979c3b1004e02b2978c23304ce0a7a248c49102411e36110878d05ed4bbe181848702414bb61ef80c90e4d4bae03e807704ce452c01280aca5d31a942cc50ed808e04ac39a479f83e643b40fa41df843e15cc0e281de874f144c24f40a38d32165202fc05f00b2028c3cf83a680170ee400580aea5cf18f4972c5df08454b8e25a849ea2d70fc48b552e18af607da787c6090c7910d605b80830a3e02bc7878434a5bf17ac21352dd859e03fa96dc041019e01fc01083b0a5b31a6c25352d78286051c0c652d5819e02b2683c23b1a0d025604a80930bd94b4e069844aa5a30acc01752cf805a07d27f6c5ff07f6103209dc13b1fd94b3638b8706a17f1b9c85f52cb86ea1c22964c2b3056a3e6a963d0731e824b160af92c382b63e02960c6570cbe1b3a414c49f0d3620a424e52bf86ce438295ec5630c22204a95dc5af23354ae633e86f090a7182c42952b78bc21bd295ac83d100615e28e6c5f12399461612480969ebb14247ae475d81b24612259c3ad25160e4c20f40f18eba1f8425940ef81e203ba04fc083016e027a132c2650bd94ace0e28200a56300e41ec8f50a55f0fa403f52ad8d6a1b040724f479e8e027a955cf510fbe12c23bbcf510eee06d2954c6b90d5a46e2828c3e9028e122482852a787de0eb2952c74d22b109de121826e84db09b42f082768197051c06552a3895e460c3ed529f87e20eb294ec3f107614a5e1f583cca5230604139405383e6014c0fb5101855e4402945c39107ca0eb2942c3ef09814a0e061840b013d49de042809e8eeb049c3ba810ca4eb08f403f5185824a46149485273860648fe117832ca473177c213521f81064a7290cc6050c7546c638b8fd89ec7091c7b14015802a007403f40138026006c03f42dd85ba0b54337518f9fce463a79cc3f50a8a3ce28c4c2d503ed0b7e08382d705be19ba8c3c12d230d024604780910bd912361f9813f091a13028b8c3f12311452611592188e6f00d439b43bb871a161c1dd504f8c1248e2065c03b019601fa7d7c3f30a96112a288c5111f5d40761ca83b29feb11ec0864781819e024405640a181421e048a64eff81b60b3c07c44ad836a3fd42564efd81f640742564e5180ee3bf2697c219038a078268ec23d046a15fa683c0d51dfd) (ReplayFast.packedGroup 6 0x3cb29f3c60904e5163e30a858ea1933e2c39490c926654e36152938ca7cb08fc7e253e3820a0b829f0c5f110010aee3548457023e142425042b985720aea9efc0b903694f7621f841ea7b713948cb53d98806143426e4e0d808200f4706457fa68615fa9ebc3ed083d4f5601f803d05d14f4e30a8f0aa7a341a437f53cf907e41029e6c14d26a94f2e0b981aa9f0b3e1451f45ad8c1a16b2557c36f155d4f261d18aa0a78f1fac51f53b9a772298c1a98b5ca78b385c77384651dad43ae4138f8b21d54f0e2fb8f72a78313cc85053bf89e642ec40c53b19f7a4ec426f53bd82c63e92705c36f1c154eee9918844a7730d241a28aa6a76f3fdc05852bf82ae4afa9dac3eb093d132e250849f0cca19a422d845900a2132a9d9c34714651c2e0b190e08a2b14543854ef782c63bda9d8c45d08be132e26585ec9de30dcc28a8ef0a0af03640929056a0cb419408653af86ea4eb628b870e86430abc082832105c943fe30782eb21fd4eae1f783b4a75310a421253a78d06182c2c153a58fa2119a2bac4510ae94d0e020803f0b05057e2b4815e8aff4d0c2bf53a386da44da0afd0bf05621164877857f02be07ac82353a18d4214549cfc3750e1d41e6228907881cf1c8c073536b80c600ba961c141020d46ae0b190f68b5b07c48d5936b1d650d0e2d685908683197415b8367068605a481092c282c30314113877681cf039c0b0871906824e629cdc5e30cdd0d069cd871902c20d029cec3e325550d064d689af06814e6e0b08719176a039c0b0871927360d4c55b539b82c21c640738673184a17fc37588351f564d540a690f727330d245b853978d361a04158904921cd3e261598f8882c3039c1a48160a72b056427184fb0376069c7a98186a72716bc8895391a5a219ba9c7c13524a54e3633986d90d23113c348538b8d3a1a0419186d0a7133a54747535d897e12d409050538cfe48520b0c5030e32414c0b08b550806138c9a9c15909b905869a9816120a61c645cd416182c2039c38c933d1de70d4c1aa89c882c3414c07386730be61bac41e88030e324d4c0b08353153d05864bc897b048e1a041588ef302c24c2c60d8ef90b3e43ec2ce8c2103aa1a642cb82e3022609ec9ae5255a4aa357a9c3c3db25554e1651e859f1485414e82980e70e320d4c5958157217a0ac453e538386d24c829bfc24d26b1414e07386730be61bac41a8fab26aa053441e871906a60d5482987c12705414e073871906aa0d4c1fd86730be61bac41e87c1100610a49bf89f3270a090c9729052a6ff19cc2f986eb106a3eac9aa814d06d24dfa9c1cfed07464e0c9c2c8ff120629b44f9816116cd4e0e8d990bd05620afc45989c9116e2ab47cd8f6a89b30e8c26c53818cb21984368537fa1c23c444e453798aaa061c2549378a6f74cf454f536f809e01442cd536d87f6104a9adc16326153a569b68e94a6a7138c0b1935aa68300e40198416a60702bc7fccff903693d1e04280bf1e8d436e1be83891c99415e89e810a9fdf036c07c4f499e9206d27c9c035007211ba073c7230e32039c7c946918ac61a427c9c71f1895039e38f80e726821c649bd8f65868a2ae2680c40309f213724d8c02b005a340227bc4290819132e127824b005d039e9a0871926f6039c29785410a92138c2738c271fde1c645db85f508a226dc4d9934126f6058462183a3099619dc88e910701ea075423790570af1132e5db8c43136226d436f851916320aac265833509ed14f633b85f526a63be227bcb190cee158422889b71366074c27b87a70c221a546249303181913de2fa83fb08a2158433b83a303a63d9440987d1029a1ef426cc46f226203d404c818281cf1c7c07344d7841a452a073c0e70e324d047f7937a83a70e8c33b856107f617d440187c110023be430c840c81cf1c645db89b713664d049bd853d184e058462180e706ba074a0b0c24321b5039e34089b71366039c18c91d126fa13e498440e7936e26cc26b8291052636bc0738c0d02c2074e58c81d3262d058636f82ab09b1039e37286810d36115c07384f71f2612840b09313093a178c968849489b319dc2b089b71366113c9b744d789ae13629bec409080e4b4401781e705c5441e34091068a7b09544db89b30586090c29e8c4321b716440f891d30d8a16ec2de829321b60b8229ec3fb08a217d44d889b50cee0e8c9be93550fd21f9c40187c10f9e3be4898840d08de119c2d185a1085e04c493644d98dca26dc4d984d889af1b9412191d3188619dc34089b71366176c2ef8f93181a113c9bf869d06460abc98482e30cde14f413584d703114dfe12191d3188615844db89b30dbe2c64155936f8d2a4dbc3c6537d88a205340dd8189030e026407a9131212211ba9bdc71f16e5448e1b79122a6f303d4235537786de3da29b6c37f1c79477e1b7936c8f53477c89844f58f5213d29bac4670c9f1f4c327537382b213ec26d537188ae19ba68ec6870bba16440f88eb320d634741f8826d01563d129b7c1fd0fda4c5a9b6c4ff023e069a15dc2bb005d136620184f9262a092c26c45998d4e16629b5c39d01ea11ba9b4c36f264115d62ba93548d231a4441353118212129a3f6c2b32621174e07181068aeb1b7c3f387ed104e1e6c2e9833889970e8c2f886770ac211441fd84cb0fd21f9c40187c10f9e209c2ba840d08ce)) (q (ReplayFast.packedGroup 6 0x1a3459a86730956429c2918429217220d48208b24a1732dac22a8b590e1e2db41038b430d1a13c47d58f030df617344089445169d41de32f8fd382b245e27b3c51725991c3e28b83750e1d11567b384551ece14145b64f9f88fa3b727b3c20716861a3459a8f6727822d3a7b3c4e3040e100c27d93130846109c21e83cc91d313cc81f4207840e500c5a7462f89de428215dc2a30cf60882103cb25166a081c5ac841916d217d415d44198a2606ec47442078c5e2b1c10384190d1e39ee2778f8494cf13bc4f6cf2b10662112474c4410e4612d42ad462f91de23ac049c11f0d52144c1b78aaf035618bc474820d041223b48a891ed0942024c1df866d0502207c18848ed828e01fc1f483f3084923a61b785131ece3e7c14283c5049e0ae2317c0d301a24fc2265c59d1df1126e34791f085770aec27f84e70d361c7c33e84b520fe154c36586cf07ea41d215dc2bb16d24e845b68b6b040e0dbc563931f109221143f8872906a6299c1aa90b713da2d84121910e85772dac25a82bb0ce62cd215dd3a116da2da415d8ac7040e126a252c3bf0849126e1b090b8857713fc08f82bb166a2d3c33986eb106a3eac0d693cd164911560738b34840f081c5b4861308334e845b6420788aa081c0ac8b4e840f11540a693a116da144c2e688eb11de10641258207041a2b1c265836109362d6422081bb084a06ac1df81170949132e56385cd06b609ec24d8b590882108c2ef87230c7d081e20c824b040e11540a693a116da144c2e688eb11de09fc142829906b60dbc563849b16b2110421283bf00fe1c8c83b449b89de13245d687e48833081c22a814d27422db42e68419158e085434784cb08822d6424d84ef050a13241ad90ba8997115428988eb11de108c0a98f9a8833081c28988eb11de1aa41b7811f035623a41df8419084617ac20282811e6e454220cc8ef11d6081c08f851306de06ac47483bf0d521154222841900fe126c0a382810c5e132a103c455029a4e845b685130b9a23ac477829711da11045ac849b04fe0a04103835b1cf62d3c27784c91f16082442287e5158d39ee2898403188e0f14213449b8a2623ac477824f04964b7c1e2905e88ab144c5578ac70936085c4768429088211545ac48ed852e108c97385eb046209fa24dc51311de23ac592849b034a23a41df88ed037201fa476c513034a4e845b68aaf158e1a3c1b08f19169e06f45ac84ef27a22cd2474c513074e10941f98147088a01fa24dc51311d623bc08b849b084a11149f6449b823a045c28988ef11d60efc24d807f08460a642ef85e70bd6178c7cd92e70c7e09fc0e886b7092912962528fd30501126e24783bf0936047c563811711d623bc2148441088a2d6403f8217052e11540cd84a50502093c4cf4455a7422db43478b250b9a171447688e91e322d3c27783610dfe2124422884b0f823e2c395936d081a404c26485270a4602fc04283db08aa04d473d87268e1f1a5c38747c584321f12006c7630f0e0032a30d2ad020d517e36084870cdd51767528e0508ca3a72a2dc3811d5d5166066829ea8af3be41d187a89def20bc2728ef6a8ab041c0c1401180221dbc0a75359849a055c9ac53cf8fd64f3a98cd3190e9242daa29c3db07be3fb28e9c243052a474aa28c3fb10014dce7b891490b2d3eb63738faca1f719dc87d4fb18dca3ec28fec4ef23f944d627193728d4319dc89a458f8d16163a28ac6a10a290d062f283409df319dc77c53638be64d8aa22c50d24494bbe07692eea313073c8c4482f89ca058c7d18659288a20baa27c3451515136e273815909f6136aa26c60f0de5512e2738684a123424420a544988a2113c5f854478c164d0aa22c5df0de9510e308861ca2fb02248be5441873a1674831543f824a44eaa1ec15903490d0e2b0856318320d0c60f513b81b244ea282c5051af5159e0a6856689bb1a9426e543b852a09faa1cc4e70de550de5e384ef179d50d62728f1aa86730d42778c22a8630a5478746f18f2e3e2c378542f83320a127a7c6091e9d50b621585f50c4550ae309861ca85317d450151d78092011c17d510f8b22475c8e946f1a21e1332342c6850de1509e36f82410bee2002512d11314494eee15586df09de11449dd50ff8dc243faa12c4410a061562834d0690e05508e02681a48f37183c411473587c61cd213ec243052a09f23ccc79b109a1e643f5845309e61c0c2e684cca84317ac13f541f89de404a82fc153005d13761e584a689b7136c26e865720bd507622084f90ab116ce3528596878716cc35283c30b294dd62b083a326e9502e2718f1aa6f305540d451f582a604740d34567a6f20624214940a855b159c156873a8d0f091c8fa4139827204822bfc6870afd506e352940ca8270074a0954198c1218eaa0bc18104d950562f986eaa82701940835411878a0e6aa07c04d03455036796928b0b29502e04c841297cf11442278be6a8130a0c118906ca80f05649ec54058c2642e2a01c1591e31500612191d2a487490c19c53bb9f9243ac42385cb104d3e866b393ba9f0f05b42848f871f414ffe19a8800a7fb20649fdcbad1ab143d634290f4a7f3184c6ac50eb8dba1bec42390eb10894fde7a18312a7eb1a9c2ca53f3904e1f9c262446b88d63ed426253f188464fbe2f58280a7db10fc03f53eb9e3605cc78c53e98c0a) (q (ReplayFast.packedGroup 6 0x48aea61922b19fa52dca64c65d0cd6034414f836f04120c3a915cd55294e345c11182ed0cba19ac099922106fe359413d83131a56071410087830f220c7c1618f532455531e2158baaa98b13b460d45358cba178c33586630ad6195429a54c38cba178c33586630ad6195417585358d9a1b44a618725097a152c29a904d083d52fe2cf853ca94f15bc2b494bf03ee45dca5354c38cba1954a60c6cd0da212d439254bf807e32b433585690ade195417294c10466433c0fa94bf01c23e040aa9044a97f19742f2866b0bb615ac2b794bea98319ac32a82e50bca15a42ed856f298207d4139817b29795306335865d04560c3c1898195297b3264675838319d152ee11981f4a96f1794a57c36f0501496692c8da0a1a752cc5b894c1156e52dca6194af0bca19ac2ed865529763e8c86981770de952be32e85690ad61954a5e8237295d530ea5b94c1156e19ac32a82e2a96f52dca60d4c1135a52cc5b889af0bc619ac2ed92c6a9830d4452354bf99a645eaa5ec65d0caa1b32a5dc7252973039c5f154b786462adaa5acd130ae635ca1d9c5690ada0ecaa59c3470692291c1758c4aa96347440548f80a95f1b3ca56c3f70b8552ae39294a981ce489aa53c5e5041209faa52c0e70e49528e2f0863aa93f399477385211dc1525ea4b8ea697bf2a2c5ef8a1317c644445ec54979d9a0e0473244858d821212966c60d0b5e46327cfc3f109653c9e15c8f2691b316fc2e0807e8ddb236496688e3292e014438f867d084a14fc91c86ec91b323ec96688e3292e014446a949f120610942a5853f1dd64b34471949700a210942a6853f0a9601347cf88e109e637d47148e65149e3d5c46c4f9f80a2013478d88dd1f3e38a2a4fd2cd11c6525c02884250a9635ea966d497293e240c96685192943018c028806908961092a4fc51900ca01a426088d5292e0134254949f11c213bca5087f50fe63e2c78190131f7e113426e8206a94301449d48522a93f525c96cc051009a115c96c549d80a223baa4dcfbf040d526603480650981525e281806500d2144c26054958bbe106c31c549387d20fcc20f549188464e6c213548f8b62028aa46d48d09e213cc608548d97ea13bc5f64c738d1e0d846395375809a0144253530382b23dfa957c1631a03138c68051df81064c0a785c051255d1e6633b93748f1b0a8c33d831b0f191bc60a691de8b9f185412086031e150ce627984530f321bc419c88450b9e1c0a404c6fd101220aaa38d47110914e6e1f383cca7231a0437285e308124e42270c6e527361382a45c68b0e05522610892f4a8f3117422f85df28f142a622890a880ab15ac35283cb09ba19bc2cd811f237201529f0c405084d3ce62b093e0882f033c79c440f882e171c20754878bfe4db2a42c0ab04d91d2684087490d412db62138b6d0509520e1b19206a90308dc0fa4f1388a613cc3468f12a8ff023401751458bf245129b8c6e526e151f6340803f007a0b9aa3dc15721cd51e6204857e9a3b183468e400380060772a3bc0490f894bee30492faa8e751cc77c547586922cea862ce9d0ae639ba84bc3a32102425c86254738e924202851cfab214551c64018ef8a8df1bfc1ad9136a8db466c579546b86c21f9289fc109034d175e255913e84af175c12b546986c21bf41034f099e12446e3f5911aa8cf06ec99054658bd60a12a31c50f273d4fb685b883b0f9e20f43e084510746432c7f6851b08cd1c6e38d8500a783113c9e053dd88a20e8c237513d81b2049489e53cd8a0610929e0c4ab08cd4eee220944496b30fec22885fb07461b6c2b08b4f147e41e43f487e710061f0440087cf1df21054206861508de08941f080c302622d623d4c3a30f521a82995c349040d4c4e2f883a307f628fc21586d6a5ef1a3c9dd52e78d1a4f0293ac6131e5520de41b8f2ea46f167c77c51358b3e510a26cc45109b142ee32b9134a0ab100c2704fe98be6470a7abd3551eae4202314c6290bd9163e02580490b1d346e1e284a696db0edc0fe858e903313cc97b881896d30aac1104b6180f601e42e186d284af095c20a4b59a46e16a25a7ca3f23c61a825a1c3e907992cd634d86d0964b3de488d86ff0fd6192ca0f48eb8c123fa2383c0d1053d136e12f8dd088ab0fd493a4207966a2c944758b5908aa081c5a1871f09b62d3c1fd905521762d841d1870716da13cc8438ed90c26346c1da934b27ba2da2383c70708a942ee22a88eb26562d6282ac8eb0a062d62563c613210d23be201842689b723ac5ac84db08a923ae22a8207168623ac4778b2525ce181c82a84eb0a2e14345b68b4f0d1a114c82e87e70fd63eac3ea884b0fe61bfc1ad90bb08fe3ee429183b7021210a421085eb08021014140829906c22b1c38e8fd70d3a0ae48138310a177081c85d8b42a0ab1154592820716861c1c5b684f10d1a41545a7845320ba1f9c7d587d50fe642ec23f8523076e4ea282ac45525ce181c38e867d20a94b9e5928455040e2d0c5b492e70fea1fcc7c58f0320ba42e45a78b6d0a1a1c1a973cb2516d210ac22a820716864b9c5a7850d166a12ac29184f10e0e2db2973cb2508aa081c5a1905d0fd6212c85c8b6d23e3145c383c6970e221c1a8f6c5171af542ee2558b34a17313c4853c68d1f6d2dae06f82a707fb0ff41ff801088ab081c5a18b6b08aa2d643878b6d09e2) (ReplayFast.packedGroup 6 0xa7c8fc4c33847a01dc053856b186630dc3088569185a15bc10a859d0bca0bac61c94d929b70a1c13f54d98ce23df2a6bca3506a22aa292ec5690ad64972053c56b00ee15bc11e8215014e535a92ec3f524b9535e2f28284814f15ac03b856f047a08542f280a729ae18d413f54d78d8a1b242f192310332108a053c6c50d9215ac03b856f047a085432e85e30bca15a483a9083246250bc2114077814e01dc32a871d0bb61bbaa6aca0529a30d1c59554b7947a4dae1a38b66a58f15a42b794baa58b0984630524b9a1e315c2058d088683176c31e83411a7d363e12d8ce8868315a42b78075019e07d46c740a7814e0d0291ec353069229b264ac1811b4109c601d85e50cd632547d191e90152040c7c040a784e200ec053835306920d5419192218bc619ac2ed8a6d116e4b1c4e451e986920d544f9511198de345c1308a49069227ca2e0d23d196909c61b580a70646170403b80a706d60d642f285db04e2029c19189b91491170612a83550b81413e6548880a05f3154674825d19c93bce2b7856d00d64daa6abc2751106220496240a7814e52f40538ef31aae01da78ec0a904e9355e6ab8cfd0c6633fa6abc3851aaa18cc6ab40a780ee52dc78e829504f6029c2f2866b0caa0b8c8f48d808b8329242e08ab89e3b19aca5b865d061e06541884d81937232b6524834716e517061a58b72814f197432a85c10da2490405386550641029e03b865d0caa170436786d10c6615a42b794810b7e490401f8cad0cd60b9408180a68b83360401f8cad00ee176c2e0863d222245da2e0c03f195a19742b485db0ade19542df85c129021b0c827863f00fe40bc1884d8180ee423478e8d80a11b197432a86d10c621b3a6c0c0771de6423432e86551b021b3431b9220a11b33f46c0c6350c62360278ec03f07e632b432e866b01a6051c03f822b211a0c3a779c0770cba19542ce8ef30d9a3c7431b94b69e3b01dc32e86550b3a3bcc36885db0c7a0c4478e94c7239f15ac2b6848f07993c7632e859d1de6195436883e9298d340e68185731a41029e7c085db0ada473c0538f1c9de73bcc1918359068217942ed835506a609bc4e44fd58ad2266c4cc80d50472197433586630ad619541f38fd51fa2492c82654cf8ad2266c4cc85e30cd6176c1a492c716cd3bce191807706820a54779533786a62ab28bdd2c51f450d0603b89b3136e0d048888ab886231974335831104f645ea928d25119c9444619186550cd615a42b782e3222208cc14a81f4a22319ac32a82e5297a4744869c17b02de41121a0c9b30682534a846c195062509c614a82709f7b4cdc6214d8f9a2e09746374bdf8ad215ac5ef4c998ade15b47de4bdf955a167c5594077a1a615a42b58c991b1e167483a86c90d8a0c8c1ac83f1299e01dc6cd8d79222217942ed947308ca369465a818117be09d45024077a1a6326403b856b0ad2363c11e94c30d8a0c8c83a94cf00e20d64911908d0bc619ac2ed8ab929a24b1ca69c34516e55346a6a8a48a99f363c64c83230d8a01dc2b48aad29a242362ed86552119417e50983a31409363e64c832300ee197432a8d8f20be1b2c38f80e724af2f94888c3531515417e36394cf1b59363e192865d0bc619ac33185690ad619544cc899b17b2039c81e84bd096a36bc826844308410c9e152873a80ef3264a6983230e4a0bac86985690ad601dc6168c331552444451a40779932534c36283230e4a434c2f2856f0ada0c9c035806300ee0dbc14283030346055482f407780c601ac03b82eb103e034c6c7842b140a2f7e2b4856b17622eac8888a7c864f434c64c94d30e4a0bac3628325053e0c9c19185690ad615bc2b6836b17be3f5400a801329b24a3c01794dd0b3e269a5efd0d329a61c941758c990d8e1b14a6b832706b20c8c19285690ad6495ca6e93850516536c67485211a7634dc0c092db17be537e65084651a65537669f8cfd07020dbc6b254db851634141308c5aa4af434ca69872505d6326436386c529ae536c92b54d79b32535c69c54db8bb619540bf86f4a9b315a42b58fd5251e4be445b88832222269a947c8ff068e220292bcc9929a61b143638323064a1c94869807124ae0c0c407818f251d495e175865d0cd215a42b592571b1e0f9c2518bdf0956287c6038c0122222a526c7cd8f1a6e535e1459384a4af535c92b8da0a9af01c4034865d0cd219ac331865502fa05cc82554d399321974334866b0cc615a42b5865529a6488c83a86c900e20fd4a6b92311b36364428d8dab1b4a05cc0cb817f02fa412aa6bcc990ad615a419190d3185a30cc5549111146a0bac1a98c38a9ab0a7c14581db1a09534e64c90d30ad236b4191903d299e2ab4a6983512709534e2b494cf06462ab417594d186a6310aa67c3591a3215cc1d78d78a99b34646a1825d18e1532e32e86690cd6198c32a81950322412aa64c36b13e60d144e44c99993215ac2b4865d0cd653242e1823106de0c3aa64cc9907d60fd4a63c5e30841530e2b4856b294f01dc03a85c2a45710ac51a4f6981ce2f9264cc65d0caa1b34a6185350cba1954368871f24563da464c4fbd988e3ef27b4c65d0cd60dbc7b4830f1ca208b414f522ba1a6530c32e86550da2529c29a871f24560ebc3358569296e53246728cef0ae630b41b7830f045a0a7c06a94c719e54e162b4856b2709))))) (q (q (q (ReplayFast.packedGroup 6 0x3c424b803d043a01242f185e50ad215bc17982ef1982356c02680e11f0247e40cd809719de321466c90cf026644448ac927121b903c610e8d7901e2330417980f11982017402d8c85001b02c4006874c892f47a4677831905ca1e441798cc1194e342416781c50caa04bc934821d009219748698d7901e21c9c3e2878304aa080c3bc8d770b0e35ac24b83e90da1125e2b5856d079a473c23984971ade35d428e92aa81e315a42b583cf01e2417c6bb40f1879e03c41eb91cf1ad547a618c82e523f21e42172c66b0caa0b948bb4791994e04bc10e8d09038a0b3c10087830f220c7a869c21d21a634240e2911123d233bc3c191f9040147a63c891e8a3f30bcc1778cc1032a356a8f4d11119de434c6848057043a0b2c1bb831f1ab60bcc0ca8cc0a22302e464250d3a1a60e0c69950d38ad215bc867879d18c1417e11d86330b853eee0538c6f1a920e246994f8fa09a35aa78ec26122993bce2ed86552675361605c80c51901345e2f285db1e39333601e90d2999717949944ca386a62dca3bcc6330ef132763088f7c992b0d245664c6f8ad615bc11682148ef3530c98740778302411200ac0150ad201dc3bc801d00ca408c45b810718a51de603b877905d631bc45989c9068e3e345364c6f86a20d144408f8d13e51de63bc89b315720d147c68b728ef30d4c64a4535997a332c2c38cc284e319aca3e8655296101de03b856b0caa005433582e31e2a17942b4856f04e201a403381f504fe0bac14a8fcd0a6909c600a866b0caa0b94a3e877918de09c48e8904498df19ac2f287791f4601dc2b58655002a0b8c78a8c6f16e60bac963827e98df1de400a866b0caa0b9417185db068e31bc17586f5258e05f4a5e4c6f802a19aca3e865523a23e042f185e5149202a404b4779802a19aca3e865505ca038c3bc4bd980f601f419645c1833e0a1200ac3b300290d062fc8671256a42da078c3dd07c635ba053c56b0ade4872052cd6b0ae6343200ac0a70cba195400a86cb17b2499464e8bd901e21c741a08015014a17942ed8c6f194618dc13785c11a2e333412f82611a09345e2f2866b0ad205d47d18181296a52da651c569194633340c0817b296a33e49228c2c999b17942b485db04ea315c2e0857306aa310a651c5e50bb6026413a85c104c2492c1aa8bb6993b2f64078871d0bca176c6848c6f193a09d463082610b8132760c08d7298df050401e80770bca176c083832d003a08e47c6826f1b012f66078871d002a029433585690caa2f64174925718de2f7c6848ca705a22ae464ac8b306aa0d249104bdf8ae62f7a637d33718852f7e688846519392f6607885690ade08d40fa829500ee15ac78a88398bca09fa1a0c0f10e460054053903c802b1b1c0a480a501e2029c03b865d0bb615ac2b7856d0caa18e431d86ef210608e406a8215002a004c666802f1e16269c69685871b0902960538dad0d8e0d0403b80a500f60cb403880691072029c6cc8d7701e22f7c7c782db17b12f7e05380770682029403d832d107219ac2b4856f03ea345c79a85c104c2325463745c18b8229221a0c5e5047208bc13f40a581e202942b580770ade08541a04bd9996611945f28f8d28e90d062f2943a814b20e4053807706820504196803d0ade15a40fa80a500fe17044db40a5807a018c7c681031de602948884341814e15bc2b481f51a2e36646bb80f1196611945ec8947128a284c0ed8a8b065601fc14c83409073029c6d6871d01e315bc2b48839046a07d417590e505860b6c0538bdf1aee32cc6d687250d8e14646cc83db0262119407880fe97bf15bc2b48839046a07d4175803f0ad62f7c6518349299e167c4d38f8d040d328e2b4856b1f792f7e41c856f0ad208d40fa82eb17be489c62083a317692f7ea558d789073176c32a88391f76417c91394a90e4a0bac37a938519462f7c0c091e9258a34225efc66b0caa0ba41a88bdea3d315a401e8f8d29aa0e8ca5b505f9072029c2b485db0caa345c6bb91f905d61bd43638d9923d20604637826120be28f28fcc0a71aee20e42f2866b0bb61b1c6d08d9923d206040bb82751f4644428f4c66b0caa0ba48a38cb308ca2a2a7ffc239265d3f5691d8c9a9f7726bc4d68f8d29662dc26abcdad1af215cc68c4839907215ac03b856f0472085405385e30ad236b46bc8d191a5a15cc81e8c3d0b0e36147ea8d8d084531e69288cfc9073029c03b865d0bca15a42ed856b1b5a35e468c8d430ae62664620861b051640f46c88a3d0292420c41c8ffe8b8317942ed83550692170448191e904e209d22e0c5e50cd6176c7d181751aad029e03b85690ad608f436486c5014e31e4911888f20ea530c7dd83f5065a170416d91f90cd619540c08f170ab947e62f285db04ea0a7c6c88d7918e253342058a048b83195436285db0dde08f403b8c79111e15a491194c31f761b242ce866b1e6a07542e08bd926322f928bdd4df1a71338e65a925b19c53e362f2866b22f531e67c6925d18f253642b4856f1f1a0a542b58077047a085436291f90d9215b494e85c1128a284c46c835106562a2aa6ccf8d0b7e08f414c8f449f1b08f42f2856b00ee15bc619c21504fd029e2b580770ade08f410a85e50bb6029c4c4898d186647e446c832b24822aa41a88f8d146947e62f2829904fd30ce05394c3047a30dc3628c33146a) (ReplayFast.packedGroup 6 0x1eac63f83a918de08b4232831100fe050463a4205817231dc03b85731b0a016405a85690ad6366463f83bb0b0e1ee44c887891fa208146414d99809e31bc7e883109aeb015c02d8d74979b361405c865d0cd204bc1f3841d191a2f34250853f243618dc6494bcd8172361403b8ca7192215bc2b490cf18fa15cc1f3841d191a323c8e78c8b0a3a322c03b8bcd08ca060463a4bcd8ad22f342a2903c9af30b4489d4d0380ee0e7405285871a05329e1fa8ca69aeb35d40864d77871a0ee26bac7650f6e0ee26b9c3d31ea135be1eb8f509adb15a42b78d97219e24526adcd21014e49326a7c5690ad642342e14d4b8bca15ac2b7822f042a3cf417f80d505011e0e02687829a9304d40938cc49a670dbc0d14d21809601246914d098266353a677c3851a95336e7fc91588f43031c3d04cd99b32336c6c14ccb8ad215ac82f4cc9847a3d12661c5e50501330632e86550da1329e2b4856b0c6a3f32053c303014d0ece227846e80ef0ecc03b4c619992318423a8479198531866be847d19891e1602680e901e11d9e1f491ce816304343b387e1096101de6b980770162329c0be8cef0f0a04d46b785411af11e160588ca702fa33bc0c08c6102ee33643c2927f1fce1dcc05f80770eeb14640da4769817e1dd239ec65d0cd2013402884a280ef01dc39e8197034233bc1bd8d5a8e7b33043b4873d19b11da603b80b1194e00f40718155033e332c7c0473d8162329c39e817d1ae51cf66778d73024e03740588ca703023184042878524fe1d0439e87630efa1da4085814f05da0d141c28fbb1a923484932914d1a1133361f984c08f2318dc8d2478381c23e0203bcd730162329c03b817d19de35e4363878280ef01dc6ba80b1194e35bc28e8d3280ef02c465380771ade05dc0be818119b233bc63081350f2104be2b5856d273501de03b80b1194e197433483f3028613049ba8d330162329c0c08c6102860fcc260847302ee336401e80bf0eea3304070904480ef35d46b68d771f1e33bc063812f19b201dc6608ccd0ee901de0588ca701c200f4026812f00ed3e3e058817d194d35de6b68d750162329c28f8d3382fa33ba642cfe724f91e46929878584aa098412f8d09258e34ca097c0b102ee329a078c56f0ada00eca3f40b1990a03c4677878519b2036c0588d49025e1e4407c87531fee35ae05c915881e302c46a485e30ad615b46b580f11a4231bc1888197023e52426b5cd3301620e0c6a4479d810a030404e479181620b346a447858f0a35ac677478581621e0e6a4837f0712356c699827b01e2348209dc5fb23c102c6058813b19de0e1c69944978106027209dcd6b027502c609d84970eaa15a42b780b118c200ec04690cf1a120b440b88cef025a03e406b80d91f02013466040b18162125c7f3879d190a020c04e82551f1d04ee05884971fce336409d8c610f0a34cc3c8925d0f0635da3c8c49719b2036c05887550bc603e409881251ade330424683f3239e109a3c1c4971fce336409d8c610f0a34cc11c904d19de05142f282c30f060cb40928cc106060c04142478581821e4493e47838586439468487850162336409d8c610f06125c7f380350f3a089493e825503b63ffc30b91548f0b02c48268cef01a6336409d8c61092e3f9c02d927d04aa1e4469982390f09413666c813b18c202c424b8fe724fe09543c88d331f1f08e406a8785853e18dc6bc413b99b204ec826478380921e0c0538d2082771e14699813b01b6125c3aa8f8e8277051405880cf0076125c3bd8131024a35bc66083f31e7a04ec69082351a12096c9164785816200ec06d84970eaa08e43c280f9026204946b78cc107e604ea3c2c56f0ad2433c3c2504d99b2036c24b875519de04b47c7c0f9058643943c2c2d11a1102c60588d330f0a0e1c6774785816234cc24b87851fce3e3c630817f1ae53e3e3c8927d19b235ae0b98d728f2315a42b7825504ba45d468440b1892e1dec0588d210f0a3f9c6428d6b18c2020c04e8255258e1e446844d6b8ade15a48678d09047202c469084970ef61d5407a85e50cd6195417482d1245a09549b0808d19b2036c07c81251982203c142479184c248b23c2c7851ad902c66b680b10f0b02f464240b18f0a1d943a780b11909125e3b084970f0b1e4405344978ec203d401a8d2100921e148698cc1024a125c7c787311ad635b4061911118c135ae8698cc101b241343b083f307ce35ac6b751118cd615a42b780c9018e34cc6778239219e051479a504da1a633043b080d90cba19ac331856b0caa44446b79249209a35ae7fa8d6aa223434c6608761029220842398ccd1aea41be29984c09f1f33042b5856d079e41bc7c786c91aee0f5c6b583cd21bb11cc4104f8f879e197433586630ad619546b783d524923e3a837d06f1ad9434e8698c6121ba3212869d0d31a6608e409e878501ea19ac2b4856f219e3cd286ec74b243d434e2f294daa0df0f7c93786c91add1e166908785092f087c24b8d768f0b0bb43c2835925663422666c4730ad615b423c847d1ade2d0c6b5479186060bb49498cc08f0701240238d210606330224bc6c51af103c624b80f1026604a46778cc105df01340708ccc81e3434c17780f1043a01242b4856f0f224b1c867825518c200cc39887271fce1e0c10087c5801202723c8c0491a1249c40e2906e85df)) (q (ReplayFast.packedGroup 6 0x22347ad88d6928b0d84a024935932221d2497c3fb210d22ce65488b29247093447fc213050922ce4c889a89103192c7db47e38ac23ff2089c70f11fe2f344cc8113116625144c8888103b61f8c440806b007e01bc38e829f135a248c494c28b1cd51f8e5e689991166076c3f14923935a2f344cc806b007e010403884e71246112c4c483a3085639da3f1cbcd133200fc02087e3124520be126882e91ff044c45983531365205e33f90cc8227251440b80e702261c9447f904e8dab1b5473141138d0200f401f811313224a3a40bc06b00de01c440b89b30f362204a2588231312181c49189ad053e112c145842b1d41205e7ad881691ff0d1c7ad88fe921f4b7c142490791ca2f3447b48c787f243fa188c083016e45fa00cc4eb06e2231c03f8311128a0c44463807f120e006449784f31251242e1b78281050617ac109949080330dbc00c84eb288a23bc1e6919b04263144142490786220dbc463807f09d6047c55781ab02b206ec49784ef1269225633b905a86230c4408f836f09d606ac0dd831109d62abc0a6836f023e06ac463807f06d601041b88c63120e32a42ec8949129a25447ae88951216243c4be886d12ca17ec0ed934e921f0104277896911be0e8c1af8ebc9217243c277890a92a313ac557836f023e4f2a4a6c03f0082248c4cc904f11660e8c0ed81731cf12526654814d0bbe100c0b986f31292248c4bc8f57136525264a488df12ea0d3c434494989de243c7ab8984912b22cc44c84ef11291bce38e86f2920f112c21185df0bd60a04940829e8623231c03f8311120e0dbc00c84eb06e2248c279890b11de0f34109828518c6090c126888910be0d2c4684311918e01fc18884eb25760064a4885df0cfe4d0a188c36f118e01fc00c84eb06e231941e6831112c2109c96f828107f20a1c4a484f109e625944b4896d1e0e1854a5f8970929313ac2128429129225444aa84ef074617ec33b91e1129a167c783895892c313ac463807f18ca00641e688ee862300641e684eb12c226944cc831111de25e2188c6770bf60e8c27583fb09da2624212844108520c444d64c6586de13ac8cd821328ca0a142118c518506090c31a829e989f1aa434082af26e117f61d185fc989b17cc7cc4bcd8d06511a4c8c2430c1e4a024c7c04f28c9231e028804f09d64b7c1b782848f43059415f90bc891b02f495843a5a226081a188c59f23c108162fd92088077077c102803b197205fc66340a59a7602ec646403b840a077c01d817b030233e201dc0a5040a00ec0ef8057016a01dc1ce85690ade0c4464d8c7b01b202f405d8cf319d20fcc8678ca71b32339463c8ce705a203e48c08d2e8623029410280570ad215bc0a3817f062202f405d8d8b0a9a0fcc26084731a76433c6588d791a250c460bf8c8c814b0814246817f191a19ac10283a5091a05fc32a856f0ad2433c78b80bd1b1636542b782050ad2433c924812f194e32c403b839d0ad211941888d831a1a029493c431181b20c42246c1df00ae01dc67a8c9b18f6119406c80bd01f633cc3a99249025e1d7c7fa8cf0874b077c1d292a119d10c4623d8310874b08140bf83a50f42322c23d848c8f4311cc05e80bb1a6e34e4097847b1a6912366408c870f4249ea1d2cd3b017631d406c8c8b0623016c03b8465254508160ef805700ee0e742f285db040a030418888c7249204bc2468d3519d232fc69c847b1a7605f4650917b04e603641d2809b140d12364638311091a081405b81df131e2f341768c6f132231ea5e6c311040a02dc0ef807718f631dc6458c4d179a31d2626c4650eb92646653903d0cba179431b8fff05d650bc9cf8724931f231c65383111981231e10280b701863222188c205016e030c6448205018202dc6408205016e02d42468991131e329c64883f300a204bc6c68c8f18ee31341888c8318de31fc17988c70cba19a433586630caa22848258bcd82fa3232463c0770ad200fc5e688c6989b11cc0a38057016a01dc2b482391fa23d1401f8c7527d631f489d857305863f747ef832d09de3bc400a498f87e6263c11c8c4d009e31bc6cc8f4505da31dc01f8c7518fa0b4482b498f931e329c1888c6f1922321c2c38c7e931f329c1f98c4d00ee15a42b58d99192200fc4c74c4d8bc61794a178426931f263c5e6c57318f9264610280b703be31ea246c205091a02dc0ef8c7b0aa2151c6d2448d840a030c0ef81bb19e508161028c65091a363462680bd18ce1e86924812e891b081463280b50cba178c334848d0942313421180bb0f42316a3dcc08901651e8663886371f5d12362f1812f084508166288205189e0364246847d00ee0e346ba448d989a0814628848d0176316c627805722760b0c168917718ad123605e8c6718da077c62a853b08e611ec6348147199908160ef8c5502fa31aa0efc0bf017231343d080b9179a36142b78569219e31f401d85e3084e0814246803b0ade36142b490cf017231f45e682050f0a321c03b8ca7192215cc2f2866b0ad61ee40538c7f1f460eec2c387b3040e1dec697834b03bd1ee66c28ca71981081605c8c8700ee36146538c910ae606bc32e86690ad215ac63b820500d20fcc64584a308f62fec2c38c7f04f622840d14205817231dc03b838d1b0a329c648857300b602d42b4856b040a322c924847b07722fec4a987b30b0e) (q (ReplayFast.packedGroup 6 0x5c1fb823b1e6d230e944851f1ff122fe06c80f88f03031c6b9408f819e4d843c0829f011e48422c0c40b0b0122e609280d908fa002c92f424d8a360932459c403084122b633e86f4914f432c4a3489d8bbe1082251c6510cae128a44ccdbf1cb6102c72948898c160c52442ca3f23c63be243dcfe91eaa42e2173c68105cd21d635d86af237121ce03b8c5f0816357222ac01708a921be05c8cda80171d3c3db800a90db15cc2328a8487530e341e883a890d308bc0a082d70659219611a82db240a45ca431c14307de130435a92ad05be11641d6485f8d3a1b4242cc0170cbe1b2c960823d2161215e00b8d070c6a3bba42ac36920f5205e00b86a50796166c21393e1041e3e6c823811d094d1e4635786bb01dd19161f98790814309840504581817e49da280c5011c9e0df472545018712516a174c0170cc219b49ba9411005d0ad634082b505d111c6095810c812f093c04b446988e2191423444cb802e01fc7e8823b0d99123e00b80d51a0e3f443664463a69245242c042c98c0a16e48c6424d826211e42588fe11041044e00b804d202d01be247800500560f32036cec31b8e102c75e406b8d2e1c6428040419b860984737403f8cfa255201ed015036900c615187e2803321243f8942a802f218c089803d006200fc02080170586318c00c8255195217747ad806b1fd601b446689a9132a23dc347931f0c2617c41558849108e213440187f10f1e1cb488082e1123a0a1c18c90fb1df2188c1c582f705f21684217812728ed01b600b80191eb632a4036834911e101b600b811318c63d6c431806d106a3c0c98f8349117101b6840834911a101ae4c880198032005c431806b0cee19cc1a38f5b120d01ae00c801718c6044c03682b100de0d1c45c806b263e0932035c863179a005c15888e50ac2044c63188b90d1e0a84423884500d64c8ca1a88de849b0ac447880718d022272037c355196d01b600b868127a901ae43181130db60a841588827089e236a00cc017003221ec1a48f5b10b10066089801718c6215c34788630db61ba45e68f5b10de21642b08677055600644b08875263e211c42288272646113c4348f1b10c9006600b8f5b10b2318c42b806b10c62f34437867702264bdc273886c802f218c08986db102e158433b88990996005c00c885510f601b442b868f06c20a8c272886908a24c8c3c6884503fa4c7c37e894c80db226400c885506d60d1442c406b89ca21a200cc017003226444a04019802e205c036806f065a22cc0358849108a1fc400c88ad02261a3c43185610db600fc020831b057601c423182d11ce101c62f8803d007e01046ff8e070ae624d4143910080d7044c98f80199322233200bc89910c6205c33b811300da01ac0378071216e20d4781885f049a090c00c88a7263e221416488c9002e31341ad8284859322fc85b883b0f9e218c33b856102261b6c1d1874928e6167488988c30d1a113c1d982c9104d006612188351e0620f43f885f910c6044c036806b00de01c400c8fbf10e626748cd859d28e62462439c11300de01b4035807100323efc309927506b60d7c7e2836b040d093640b8899216e20d4781885f022601b4035806f00e20a7c43a931f10ae00647df927510e60d7c126885890bf32a446b44cb9132218c40b811300da01ac01e804100de01c426588891952217c42a83a30e9242047098835059e3c0c758832d003236747df887291af0d4c42a48898996222426586e9102e218c08986f700820e8c76b872511ae229e1a988a691af218c2659081106a3c0c01e8041102e0e8c7098749113217e4089806d00de4c7c46b832d110a0b3c75848d780da01ac020806f00e2006446b84fd1da9217e654885e91130d4c44449358c26187a265c89912d224d444c8961102e218c089806d00d601bc038896d1352184c26588cd0032466c2ce896510923cac1af836b11ed2596401896489971a6443181130d1e0d847bb8849108e200c3c78c7303fa165c265891c92db26444b6859d126a22644b08863102e044c036806b00de01c414f887512e20064126885906be49d4a38885e92e32264431806d00de0cb442b831b1c1a1b0c75c496d8cfa24d434c806d00de01c48cd832d205a1b4438f9113098124d644c8961102e15c403780710b8624d44398991134124d644c893512d32154456c991115924d644c8935068a21644c888f6926b22644b0881700da01bc1b5832d12da264449a896910ad25b64d488cd12d3167c18d8eb692cb3be448e4961995221ec379c6070de522661a88898849b09341b293349133095440b806b00de0d544568961053e229c1458889114e218c035804100e20e8c74e871f1132112c2158e9892c30d5445689598cfa227638e86070ddd205e4ac889d179a205c456835510a925661a8895910de0d4c4c8899492b32f3440b835310f5255638f906092a3184c7c14817807e010440b49498cee2d624a0cc63115a0dac1a288f691af01bc036806b00e20064089883d106a1fc47818fbf11ae250430990a724ea21941ad82431f8925066ce806f00da01ac03880190226256434686ff06b60d7c49188f091af044c43989551952429c4ce488d8ce24102431c94110c622344a888d692830d1c1a88948911b26447ad894106a622324a8c34710c60d244c88940929b21d47ed88729293) (ReplayFast.packedGroup 6 0x405451e89d70d1e0d847bb88471092184c4fe85f513fa405451e83610e3e359c438901d13d6319c5118e0d047e4c9280ed015147a0d8438f8d67289628341559015147a1a3c4e18965272a288a50cc9d7203a283451689eb069228ec80a8a3d0d1e0d8480a8a3d1eee21243f8861313fa17d42158e7b0c46288ca1a8a19070e430a80eca2d202a28f44eb868f06c23ddc4228729203a28ec7f48a0ca03b405451e861310e228346418a231cf627f280ad1ed0e2240544f58a3b2746405e1a989c2a02b47b4388900f869228ea3c6c4510f193ff634083230d99323e2038c8e9ff31a5ca31433d80e60cb20b2c2bf02ca0cf27f5c6a118353f8658b8adb08562c1a7eeca47245628127e8c927135e10ac4c64fcd88a20fec1d186a1169e3eec402851b0f8610327ddc3a320b21a827cdc07b21a93e3e2228299113a18fa7c6cb2b16ce19c481f4f898bea10aca214f738c063dca7c3d49106de17ac7c1c97d041a0a127c0c2a50fc53d7627884ef17dd3d6e39286ca9e8b13c42798c129e7b304c8098ba28573084c15c4f37810a053a794c0b724f93c9e01980c11ea13c6e09583d508f612c2058c12b01613c5e7d191b30cd60afc6404f0b89ca431a783c7110a21172e2e685cb27e53bde941840b234d054606e81509de315a433f866e9d870d94277909a9d7b0d9427793c69d6f13bc1b286ff1e561fac8904c05910a427c83c4bbd8c1a4632548c2af05c5003610d800c94cf050c9424703816e477a15cd2f5078e0dbc142824f04960ae4017811b2245174634783650fd613bc36d8451098a17342e88703057621121b2c4ef10960d9437f46f38d3216bc33f86cc86cb1464277884b1d2a49d437b8a670de6470434c936f0d1a1a3c75b84ef0a32212c74a92750dee299c37991c10d1a1a3c1b28a911d85299e425883f09de4462379ca670de6212c27786ff0fca1a3475e4a6794ce1bcc277884b1d2a1f945894a6794ce0bb4379884b09de2ef42d8912528d92ef653386f309de212c81986fe94cf1bcc277884b1d2a3f1c77846f38de6299c4ac8c04891f19f42d88d8724064dbc7f986cb07e605242474a6794ce13bc4258bbc95230d145484bbd8a323a5493a86f723821bfc3f2868d15c621045de4c0589de212c93a883f180a3c1c78586ff1e56190c2e286eb1d7a3bda785c4ef10964492783c4ef10961f92602c4ef10961f94277884b224a13bc4258f2b109620fc27785c5180a445c37f4c0589de212c74a8c0509de212c74a8b131de3268c0494a678a32130c53384e89d7b16c47e3946c94cf2564425883f14ce3c1c27792750a323a5437b91c10d321bfc3f2868d26de3af477883451d6e2a46109884115220dbc8a54f078a3213bc74a92750dee470437f87e50d1a3bde58a88411811299e53385c523853bc64ac8ec3959221045a24ebda6de146426184e906d6256475bc81715e13a664ac84e89d2b1854a454e778ac20b4416393510af1122e44f901d275612721b8c4eb06e2122a738c17d034939ae794921e9cb70244056490b849202a40aa903090af0fd4225448b89de13b42758e5b0d4e4dbc8cd848b042621041e3836f12160a14a3284230486215a72dcc07134e024a709c6050b7218f2706c6dd28a1381e3568d4e9bff18546ac4dbf846a0cb26d7c03300720fec2fa90911a0d366638f94389b0b139c3794d8388920a7432048258c121c8c80088d9104935e633b91cc9aef0d8437e42d3806e00d418d82a30cf60b4a6bac1bd037e01fa6b9d4210841353e07293389a97183c4564d358e221a8a686c345040d341e2288f9299d319cc2288f930fa21f0401980390bfe44c2666c3530692296a65fc0dd029d244e060821b12261e7265bd22d05a21dfc3ac88be802f005c6a548a1802e22823c1c0170f0532a600b94ca9933005c7c64c91802e326246cc01711b1323e00b93909917005c97c4c89802e3c2a643c0171e4d024e00b809291db005c4764c83802e3bda640c01721e531fe00b920c84a7005c12942b9802e0ae263ec0171f0d31ee00b90f498ef005c9d8415f802e057a63ac017272d31be00b937c8793005c1e44c67802e482a632c0172689318e00b931498bf005c7c44c51802e4c5a623c017201d2f7e00b9308979b005c9644b59802e4b42592c0171fa12abe00b8c46950b005c6834891802e22420b3c01702cd267e00b899e9367005c87749ad802e45424d4c0172251269600b90469343005c824499d802e410a4ccc0172095265600b90449323005c8134989802e36ba4c2c0171e6d207e00b881e92fb005c7cd4979802e3e02418c017106125d600b8f3c805f005c017407f802e01fa4b8c1bd20551e9600b83f30f49042e094810a92db19dc9f649698d36517a3c0c04b0f0109361ef824c92cb1b74854496197be01da19cc68d0671172601b947684af172412b48198d1a2062431c4ef16490ebe1d78862902f144c40b448d808a12324aac3f51a9d253633b93dc928317eca2b47a98bf61ea2491c673219124762fd934e923313c485648bf824a22fa483c0db252923de1e88d7691e3101404b406f87d201ba1b2c365124523be10c92b291cb1434477445988b25042190c6810641237e34090be91b71a048e842e38d020b8a329c6530caa195c32882de91af1a0478b41d38dba074a468d0db1d29233639192fc9193)))) (q (q (ReplayFast.packedGroup 6 0x293e6fa8e291c66293c73251a1809a04744ca441f92fa107a005c82100161d92827c0dd249d230e06388c294b304b438149c394b2270a247c607091d36366c691a0821f04940874645846e413a2dec54b0c8907be2de81ee88b3100422c44d98bf6136202ac51300a946fe03d946098ef1b9463b4c6f8d0231ba8d4c68b1f09388e30b92d28097012c71151a78bce109a580c1251601129e855928b094d39ae6e88e171bea38a47358820a34b178413f50d59d2e38741788e928a03140486a51a18bc6108a8c6c513084905460448150a3030df4766517f9eba309a8aed3ef0841407680e8dfd14693f8e7f1915d298a30b28bacf771ef624d28b3c293052201fa6ddc25b04be36ea5dec405230907be0f78bbc9f5f034c7d75163a392188a8a8c3f7098144ee33e86ee8b0707a42c140bd817a03246f05129a57a081a4d8c3ef21564eac953867f136137ee09681271bf54496324859f14810b6616c8237232544860a484c0a23302e405f8db4a1a7434c75549998caa19ac3348998a1a73a042c38e9e801b02ec00650c5870a3ae27fed0d31ff9132e06684caa13f431475546e38d2e1b8c965476787e6112a371c3750dc644642c98ead0a2e06aa371c6170e221b8c2a591208dc7446428b86e3034a427c21287672551448e20184e8a2430dd46ec51198a9e145c8248e511c05023604680aca203133c274509f834a44040d44e23808e388a0b2c25102ca427a079c66b0cd203ca88bc245106104e60708138a2230d2452e5101827e46fa87dca5b0856298a132ce5905c219ac13250f58326062a879c3ef267d43be1f790aa9d5b04fc0744e45a71223441c08eac9b1b3634a634e3b9c8a38ea86cc22d03a140be2ed85e504e93a362ed85e504e539ce2ef90d884d726e48b3426584d60992701c07d00d223b269fcd3f059a0b2c7014e098be617dca144d3f9ce60b44704405380a6464c8774cc385fa330c3374d0598f240bc324459b80ee09b462d8d3f159a3412244c4890b3503ce0798978936315b44d84e45870a0e1c7464e3b9c760e0c72243cd8846109420083cca1df15bc33750e584b619225cfcb9f17393b7e027822d00fd28e651c8edea1bf178412582430f3d437606180b71bdd373e01a926a892f373c24b8deea1b74a6c04e80831bd1004e00980aca17f013c03f4ffd9c820e147494dd98e4a1a5c9d6431f85e60c7a6dec23304720b826d9c97d084d36c66d98dbd018602f46d84dbd9b7a02dc6ec4db3817e031c05c8db28c4f1a747fe462587da42fa2e2c6270b8a189286ace931c820dfc74b50bf819e42fa1cdc3c90735434e1c383831c953e267c490cda51a4172864c1d11e2a3c7a181c13d0605414e02790c886070c0c0904f498b42414a087c0d9021d03fe0968f4901fd43265ac802f03963c7a85fc01325a935be0258d6e81d303a40904fb58c1a392633f8f2c951b2a347da4b01808e00d4393875f21ba1302248c331040d0d765aa835d16010c2618484908ea34bc43a888f69c7f39241c18e3ea17b1a0416c866ea163099c9b050ada3420ea2854c13f1911427e86f802ea13711447614ef7805a4852007cd0b08ca001c0078ef691730f4c45c50919dc237442058ed69b831c4434b90910e1101066e08040a1231c440cc8d7a8b97172c8754f91896a3e4283dc9f5095627da830c5f50fe21f0420694410c39361e3918d86891f1a64247505f8cea3e722a9c5570aa61f160a280d308a9079612181e38ad218342f64059917e1d643a1877f03ca078c02c87c4a0b707340f950598bce1082829c03524d9413e2bd92cf22e112b609a84ac8f7714849c747478f761d1a826c0d9249d412e23d80d9254541260a384c0a08f0d7c86141cf8ad2160c8298029039e458a822c4ab217213c460e5043880623948bc8397292140fe2798a3e83a3074410a501d8dee37f480e4a59854a0aac52c501da03a28826fecdfd09de13c450a4dfd945613b450f4aef8d1e1a2c3468aee94330a9450c4db9969213b45aa4db79bfa36e40638db69bfb030c05f8dfca05b1fcc2924b9f8b3e2e7a50cc2a315850b061609327075a2862327c89f27ae0ed21d9c44f0c9e0eca771cee31c6940ae60e9274a04f184c3469068a03b13cc50b5017888610f403f50158bbe403e0288426951b403c27784f11519403e54b84f3151d3ed65548a9f09da2a52791c6770cf62ab2771c69b093e28dc36583cb20e93b7e8d48ee28aef19dc2bb4e0d94d20d8c52a4c679f6a28fa566c2610ae6192251ec613125d28ee5458a1306962cea51bc69b146d28e628f851d1dbd28de9da86ca90db0b444364a2d88562dc2511c68f05ed28660e78582941b1a644f549fd873a11a24f5c5af26e5228e451858f11690b06015802d0581275e2b983dd22a9270e56682a314d9248e34082b1256d1c2e2158f228c931c2c4f583690c911c2e3858a2d202a28f48078a0d0c920d6c4fe8ebd1e62288a438c3650fd6507a385c03f201d1926324870b13d51926324900e8e170dac385464993fa28343859015147a256401f8a39145a184c2fa8f31144613bc73d8a3f0c921a2c3f48e0d146e1fc49f2470b8e1628e44918a3b10e2405a491c70b12b228e2438d13713d62564807470b93ae21c451d9015147a1a3c1b08f77108a0d4c4e1834913d61c2c8708a23029a248c50648719432) (ReplayFast.packedGroup 6 0x4d2c327527998fa1b3a93bc13d237549c61b08ac085731a9c15c526d9ff612c2935c1fd22950ae69b782b8a4d31674724525f83e24b3292bc6730ce22cca929c19d062d48be33086cea41f0d445104c7f89d60d6c0b6920f18fd48ae33b82049f0f0ae47c34f8386de090c7c190fe9eb71a747ad5055955e415290cc6950556209a8edc295263938fe0d4880f0349215e42b8e3e82cf19a432e866b02ce13828e4c12f084d45262ef8638a25b198436651178cae197c366507ba92a108282dd119016e376a77bce8d217a09b2730c66b258e3c7a72ed32f1ffe08ec3684a39947239820e7cef7039d28e651c8e5c9cc328e47304fb9868e49f27c0c1cd29753dee1f6933e8faf45243eb4e91a43248ba37ac69d0de9136e26d8ea690af0e1c1c28e908d7f22b4392463581aa18d442b46b38d7e1acc3374e5d9cce146c72e4f3d870e0dec74b4eb58c6e1c9272fc3871d5132460a8920122b10bc63728403222e4c12085c2f1021528f662f8e588b0718342c149e587ea486a248c4911c65248e7738e2908f63b723fcc0fd1b711ade35b86ab0cdd006600c92748faf416c13f46f58d02476a300c0cf011917be30091c88667083c13f42df85be326419987d705be19542ed86f51e790cce64882df86661f5ca0389e51a96256416f8853182a30dc5e98c2d174a28d41d194d7124605349aa891d0fd21f0412b81d285bf27946a58959115a17bc2f0947b1cbe214c3708a3d0516055c3fc8fa3030e0d6c330866d056e0afc16f93810b3a45d4346868f15d528f66088ba118522f3ca46912d169d27966a58959147a27945af4a3d9cbe0d1c5a58b3f164248ac5ad8a3d16613a8e3098f849cbf28c45108a17141640744fd8a3d8c261a347c244cd8c264fec26649e5868e28d24deca6306a227a23ebd3590666214ca0387d7137a2d546dc8b4916ce2cec2559079165526f63eb885301fa26f44f2919712b228f45a08b2d168a4c4c58e4a3d947a12ac72f8387070a0dec7518eb521360ca40a69459031128f659b8a3d163527963eb8d4b12b227924dec9bd232e25647bd49bd94c2352c1a889e68faf214c3eb89bd1f02465c7dc8347143d3ee62768fb909560d1c324907914093ee61a38a129f031f5c7c0834515293e063eb8f810956397c1a28347070a2724a268eb50d76431a7c0cd4b147526f61a28347153e465c51547d786be214c6a589bd1f0213bc1b287eb0fae3ee451f8347140d3ee61a389f68faf0d7c1b287d70fa61fac161905d068e1a34277864920f627d47dc867725ee494682b85d69f030d7c92892530d1a13c437f88470f9e3e04833924f868e28227c0c34713f126f61af8853137a13bc1b287eb1f02495c51f8a07069629fa7c0c35f06ca1fac277868d08a6417437f8847249e3e041a389ba937b494c4ac8345068e26f2808c34514e5279692f901113c9497e7bd80fd24ba0fec82e90870fd6184c30a884b040e51ac15c8ac8a4bb27841a88a5a9ef72d4459e8b1f13ce184c85c842b1ef63dca92bc34514e1494e1a38a14a4a30d1c3244f818dbe3e02927ca7706961922925c4ab20f1271630993fc937b27144de89bb248b10ac822523ba94e215a875c2af0646441c34e93f6a0230d441a38a5e9f6728441a38b388667501c1994c7d865631f27c6d38105c5275e11289d69ebb09140174e399cca3b9c28e8eea9c6f38e41bc83771c6d38e672183831c71293e3728fb286674d641994343a0ba1fac1b243339f1a0ccc5a98b471e7a2dcc5278725165241741fd87eb210e0d9430a8ff11b3a081a199cf3d1f1a0ccc7ae901118190cce81b90eb17de309c1a2834706be1a3454e8a29149e1bfc3928847179245841a191d3095630647728ec70cee067c41383331c6145fe34e9038a1d743ac606835f177e3af45c750eb949e1c941a290eb195a2ae48e98be5188612ac83c8bb6a1d7114c1a3834506be1a341b28ec30fd60ccc408905d0b9a43ac53d8b81140619dc8e98ba8a02313b48bf4f8d9e7a0d241aa8353149e1c947c68b3d16aa279c53084f10d1a474c5a686710bf243c41bd837706c2391c1918ac09f1b0d24527872506a60d548088b491b7229b44f991d31f1940461a9835501fa404452f89e523a62d0485b88351e063efca3591651b3a2afa808c35306aa47f4973867120222ccc8e989e2a0234b9c52e4a4f9cca3b9c1bd85210a3a3b347708eeb083a3b740cf81a11c5211ec5274f3da0223cf459f8b5f16ba2d2c9738b309e7b0d245fb8c131872114c346835f0dfe21147c58f3ca02348ac1a49010a45703f45af4e45a7be4edc3b848d191a2391472345cb89de11442e5522796b60d7c61b52218c5617b231dd4090c7548561fb83f30c79382e3548e0a9e5730a41d18ba0930324dc4c083a31221133e26792d89e133c2441985cd108a3caa906c05108490846108802ea4170fe4262446b88a211aa904c37f1d99471e76e91c71d0d3e563888f9485330fec2e74297852e0a6403f52059f8e081a901c29b053a01fa8fccecf1c9e147c762451586da14528f4c6930f3140ee2dc903aa0fb1b6c345907d1f7d46a630a91a8a3c73a6c1c48eb0a3c32cac4b68b6698fb0ca403f45098a124b6463e51df8b5e3ed28e7c11f239d47461b085d0a39f0dbc8e551cd93ce0d5c53051c98bf21922745cb6f06c62c5204fce8b013d)) (q (ReplayFast.packedGroup 6 0x180419e818c8c03008c32e86550d9605ac2b4856b20ea112465385db0b021794300826f2482403463e433d804619742b485db0ad6195419e478380ee15a4484892b0746254a2c0c0230cba19542c086cf1982255438f8ca7046e179433585db04de0b8c65d4581911e008c29c87230e3e16049328c571ffe345c3c181a498af179493285db0ad615bc1378cbb13730c8c692488f8046160432e85690ad61954365816b047a41d42248113111e06942968188911f197432a86cb047a329c93281410bca176c137888e8b03008c2c08cc112aa08c44b0cca71071223e067816b00250cf62a2833c8b03008c2c08545030d1606011865d0ad2176c2b58655067b1b2c0b58ca71b2641d2138cd7d00ed008e01186550cba0cf4367872304e114d68178779297909c666092231141008e32a865d067a1b3c6608723244619ac2b4856f00460b8ca40827111b62652011c33d1982195432e86cf0e3e490462c833d1982490429a85e50cd6195432e86cf0e46530c447813718d214642ed856b0ade06047a981070076008c06b80ad297a332c66983eb1a42327c4dc8ca519de06d43b8875f195e3fd410c8d108a6b17943358fa30caa197419e86cf19821c7c72c92411b12332c1f581870a5e499a19ecc690a3215ac2b785350282499419e858101c605dc6d885550aba041c3628323243a325c48a923518ad160629a9265067a40bc77985190ad615bc0c489610d8a14bc65d83230206487465e8cdd0b0132f68d081388b03245401d92cd0b0231840288994997717943358fa304d5258619e8ef30a6a499428c856b0ade156c6598323243a325c66e92cd12c200ec32e86550d9631a403b80390ad615b47a885810fbe11cc94b877719ea32e478d8cf09967499462c4caf9a463fd46934ca59976086465e4c598bca19ac7d1902f04d50cf629a8c690a3215ac2b7818102ea15542ae86c5067a0c8c90e8d6d246a316464bc4ff0271316601d8c5799ba327a19ed265028217942ed8f53020e008c62b833d20e209bc0564c5798ae0bfc0d14c5799ba00ec6b68cf29373339410c8ce692c3346410c8d2c8a6b31a428c8077073a197433486630ad215ac2b786550e8a315c4778c97207a1c7c4b0823500a60d64161921d18b206340c1852f1122055c29a8051114114d6334865d0942012403b80390ad631848b291570a6a4e1c10f81ff20ae32ca4b0d03d0e3e19ac2b48f1f205e060c0ab89b922d23ecc8a3835112c2192264bc51918ae1b146764c578e8a31a428c856b0ade338c65287850076315c1ac921d1ada4b340bc8c9e98af3294671903d0e461c7c3a2851902f2342411c80cd053e095462b87851ada325c02880f101ae35246888caf198a32dc6934d4980ee342e6858cb0992f365464b8da09a1317942ed826f011a018c64c8d88994b338c81e87230e3e01dc63485190bca19ac7d18d491b12329467a8c9b24b6333a652c74503be34241bd8ca49a13033411c829f04aa09ec6b692351a1136263358f1f0bca176c6afc26f04d726e413591689a9317942b4856b0ade0d648678d25a43a09fa671c6c50aba05e428c86c500ee338c6cd4d0980ee00e439887770ef6326c673922d19c9330e17f8cc28b0331a403b80390b0133ce9668c9e99bb35249674c9f80ee00e43bb8cf8826f04dc6848cf48f1331a403b8cf519e61e2464d4581a70e160467a4c6980ee0f641ed8d8898af013c450400980ee0e749378915001231623a2d2870e8923be03b81df1b6e33d46798789801e3152004c04900ee00e439887331fce1e2410088ef0012343c9418c5698b301dc62c8d271a4a003c64f458180ee00e439893871fce362466e858118d1357603b8d951b1632c40078c6a99db01dc6cd83db00ee366c6c88cb5001e31c266bc077073a3f5221dc077073a357c92a8d5d10e610ec6764ca580ee357c652925b19ad4b4611b94aca03708dc1714ceb99ca31545668cfc992f01dc01c924d07b600ec7a887df2036325c9ce45538aa21b2c2a986ce826f04dc09a8ceaa59f33d40958cb8a59b01240238cbc992f119464b4c8180d2018c225463b83ce098c64040eb81d618ea965c75f08e14b2676285211d914b163028f42a56f1a0433082af2375126624c8138a56b09b47398f6b03ed4ace012801b004609246404d7d87a20f6c6be52b1846e4fa40fc48599ce610820b4c69b093e19442508051146e21620b2c16502d200ba6b7c21f1add4ab67508e9f1bc23a743a88e2c8c7f178431f4d1b805e269468d49ad893e01444d646518ca2195c25052ab80ee32c466f925b1b294aa608f811706594a86113939ca53b12ec25c807ea53716bc72449bf9392270427789bea00b0d84347900509354a560738a8aa51f0bac947529387be12c2947c2470c1e39cc2f6433d80ea0cf26ecc3e725a51c3628b8dd90e194a367df8100a05b428c816470b89e21c2c85c448f8e3a123a944c67f0b763ed41f786d0a50b065c21144cd88a61332353c0e71795094e80b842280631a5401842118d4e4fd42cb83c70421073e33f81ce82db05b41294ea38d1a13cc75152818c2641a226bc36f09ad49ee34c85af281941f62b1907c8e431c84a5c527995021e6c50450698d1a13cc834433384960cca805cff1201516de340927887830f042da80a281d306ac07481a88417082c2db93468c9f) (q (ReplayFast.packedGroup 6 0x1b249328181205e04ba004c0430cd615a42b780f91e3e433c0c68003001214fc0404009801202062ed865500061b1c37780430ad215bc33580f91e3e433c04080e32241020603480808013000c36380430ad215bc33580f91e3e433c2958008825f01dc2b48dad18e22b3468c40f98086000c0a4907122ee1b1c364836b0bb619543778077073a15a465a8d191aae3f941688aaa81e317942ed826f00ee0e742b48d3b1b42344ca5a90e48087000c02186c72979038e2748081099e060a053c0770ad22a0c9e48a74814301dc2b48da11a262b346354043808633fa040c56f0ada13a4557818280472f3c03b85691e55005e6a68d310c363552004c07719fe36446d58c9318e20f6420584348007002400b802302ee000a011c0091982008c0409247194e52f2040c009198219ac72c92410006195432e86cf02f214d2011c003004601dc2b489811141000e0018009002f33e41c28d50801f423491d4003801e002466086550cba1b3c3bc80090006003c0c08cc10caa19743678633244604bc2af400f801252f2001c0091982195432e86cf0006105c0c14003801252f40048cc10caa197436787790caa197400486cf198218cc143866b1cb2490462985e51f46167409b802304aa0bac007800319ae4444544400398d201dc01c81df24c21d6c05380db01f21d643aa877f0006088c655400380061cc2007c5690ad62a845518a83154a2a9c33b8c9c801315a400492650102003c0ba902f002e038c81e4017810200240a0800f0ba60c8c2b5856f243a2582007c0170312005c040800924ca008c03b839d0ad2176c456800f0d8a03c4050816b19ca31e46c7864882d7005c004800f004602042ed88ad01e202841c38d3a81e31794932865d0bb616a41374017801202040c09265205e005c362856901c5005e00480810302499481785e50cd63e8c0a0865d0bb61954365816b0dde329c00b8d431a5a03c44ca810304d503c60248077007201340288cdd04e20e1c6678c551b76244a071c5730876028611c8637265d020600492650282008c03b85690ad615bc2b680f101c6174c1618323243a13849238175130200bc0408d8b1a2631ac694840b01411386004817701e303c4004926500ee15a428586c509c2223c817857324c62b3405344e18a161b1407880090046138438e889b025e15a4932857302823d4c1c3859b1a6641c22b9d02f00ee15a467544e1804603c4270450b804603c491885db0caa1bbc270c00900ee15a44c08cb3025f040c4ca40f1825e03c467c412f98d20024932802300ee00e42b481df001e1b1407892471b2a344c6d08135044a15cc4bf877681e3060400440a79a221484687400f801206046d24009814e33e4053818d014e1d14004800f01e2077c362807700720e7432e86690cc615a42b5856f0caa1e14924812f1ab609c4285823500a60d6486782c3243a365c270450b8046002405380f10bb622b432e850b0b534ebc75a450b801e029c0ab85db115a3622270c7310eaa01dc6ca8cb1236e331a078cda5014f138405380f100ee33d41ed8cd71936003c004865d0caa18dc72e921719e222448258cb889c303c436280a7001e05e403b839d0bca15a42ed8273067a3412078ccff014f003c00481790ad2029c36280f105d61c7419e8fff08770e1c2cd40f18046003c2f1856f0ada13a4880900f155d029e32e86550d9600246538043870e350a007c18700ee19ac2b485db0caa003c17586ef0d8a0cf478f804319ea326c67e886d19c9010e00782eb0bb6195437786c5067a198c004865d12b2397433481830046486c03e8f9b0cd63cd4661891507ce356c03b839d0f2a1d1401c81df0e621d541c38ca122f6461c66a400f8012008c32e86690cd6195427484e1001e329c81e850b1d69003e2f2866b1f4615ac2b78d8906b21802004c02318d20024923800f1aba01dc2b4898101e2035c6858d94801f4aac004c0430046002467d92310d8a003c11c910105d61c7414f80631141003e03b839d0bca15a42ed817904e60cf42cd83871a0900260218c690e8a008c03b85690ad615bc2b6800f02f223bc3c4898106f62abc67684e90d8a0bac38e833d1cc23bbc83882ed00120bfc21d8d6510e62e7a007cc6900ee05e43c48387194234e469b800f18b5010e05382390ad215bc3cf92310306433c41c866b1e3e060c2f28fa324621b14634826b1a2e010c026813d12f2046c79a40438cd61d1401180770072197432a803b01e6010c027805100ca1cf43c18d6d19b23cd4399902106e61fbc7ad86170b52340c8aa488f99a231523cfc0a70472008c2f2866b0ad215bc3cf8fa30306433c78f93b910730bac38e94588f3f029c01185e50cd615a42ed856f1f4644ec9dc8f1f219e060a053c0a70ad615bc0d1836f0c03487441c458181b6119439b40a78bca029c13f433d80ee0e742ed856f046a1e7a011c66b0046160419e8cc112aa01e411b860105c6174a300c33d0046195432e86cf0a8a160430087850319180619e8cc10046255432a865d0d9e151411882170a3200ec92492cd025e09c4447433d8b02008c32e8655067a49943008175194e40bc81e87231cb9180619e85810bca15ac2b781411372174a19ec5810bca0cf40cd80a705090cf619e80230b0214e4300488f8e8a327a300d249025e31843c188a0867b) (ReplayFast.packedGroup 6 0x3012231d1df08c51c862d7941a8e2b1fac42592748deb11043e446b78ed2370a359c50308023e1a358c1db001d073e370860b039d19be2fa85fb17a919ae63e86d28007000c9594629800618a231dc0030c7519a600192b68cc7000c93b42f180060bc232ec0030d65195600190bc8c87000c37a460180061ada2f6c003244117960018a4e8bc7000c98245db8006484a2dec003237516a60018e5a8b37000c6a745818006381a2b9c0030f2115be0018874811f000c047456d8006313a242c003090915ae0018c868ad3000c9b8455f800646fa2a9c00312d114ee0018fac812b000c04a453580063ec2285c003260d138600188de8123000c04840ef800603ba16ec00305b913660019210892b000c24a44cf800646e2266c0032379128600186b081cb000c072443b80063d0221ac0030bd9107e001866e882f1a6c2db440794024c7c4e643d986320e2a1becff10dfa2c4a1acc6fd10560d6c935433d9eaa49d218fc6130c2a311217ec5e10c710bbe2c881f10d8a0b82175c027005a101c41842e5869251a20b2c25102c9014e304824700a50b2e1a48b508583414c3f64271a5321f32131c5f522e908b632c922e84532bbc7ba422389e613320fcd07b0849077e286905482d73a443204167a41a107a011c36f0045057e38a8720826f026482d412f823e382a00bc129002d005625c801481f30bf443440f384c63e02078cf791f6e190c1fd864b279e1312071c67709b1029e32c82c0814b1a040af40a18ca23b8a040c6791ced00f609a803c80ef00dc4eb40538dce3c5a01dc6771f99008e12188fe802f087418f40158ca228da007c6771f75002606a83f31649000e00a8003004605bc004800f002e1534026803b00a202043da8cdf254a3232011c5e300120054001802321ea403a011c00f0006005c2a6801500120134034856902f641242398cc7196250fc16182d12046344a00bc00301c6008c029816f002a003c004805100d2000c00b807680a70054007800900d2000c32e8669031641240c993748047005403b800f00120144034800302e2005e8248cdf1afe32346c584730ea100562f28003001e00242a1804f00d219743349049285e4dd2007c00900a20134001873d0f0631842f2804f285d0026001865d0bb6002400a88ad001e153401185a9001e008c3618015002e000c0a3800901a60fcc03f854d0bb601dc1ce85e50ade1954029816f02f6112c139903112f2236c95880f080a7003c01186c3002a005c00480030a9a19ac72c805301e1008e00a8da4802f000c00781470012034c1f9807f0bb6005445685e518fa207c00b400f801215a42b580230142003c66040a18142008c2ed8015115a002432e85a90012000c450814501a6115400a80770ad615bc0789265046a0d64645921d079e365c91a8d9519be32c405281310b01028600480030cba195436587c50d9d008e00a80090006197432a853b0aa50056011800302fa19ac72c817f0abe326400a8009014209ac4ac8fae8143008c001817d0cd639640bf855f1932176c05340238006002406985e50bb619540a2801507e61b1c03f8c7d103e1bbc00bc2351932357a00ac003001205cc0be817f026d00260018077073a19742f2866b0ad2176c2b5856f002a051c00b80a101a22324937802301e60b948678233258e0bbc64482550076493466980091b1635446358cc70816239a079c003002a02844648023002e176c4568c990cd60b8c03b839d0ad235446d08d13296a0b2c7f28aaa8143005c01180a080a701dc1ce865d0cd2198c2b4856f0caa07e40298e8d015205ec0b8897901e604748d14023802e00543638da4802f326400180150bca19ac32a817302fa05fc00b80231cb2157c65480f902ce04bc4ac8707045a0a12097c0030a8613a2011c0030a86176c32a86c70dde088a00bc00302fe05f403b839d0bca19ac2b485db0ade09cc0118e5903f2314c09786c30c7a166c1c1801718ba29e2097c00302fa05fc01185e50bb609cc3358e59014f1954377826a804717942ed82730d8e1b2419e812e802b19742ed865500461b3c6608015014218cc07193af0d7d02866a883831a7500560118cc10caa197436780030cd605f40bf8e590abe1de43358023000605f472c817f0caa197436785491982490462980a70abe32640b9826b1b82139400a80f9195205ac4df84ef068e2982011c00303be08a436280231b2a368445082710316499481780a084e301dc33585690ade433c0bd88d71a2621b465840238d8a176c31e80e30d7e36546c592591a76008c1bc851b1ac21c146cf42299b4a077e001865503be15240b9817d02fe08a411c80f902ce13a417589590e0d08a600181df02fe3264334817d02e61524362865d0bc6179433585db04e60cf478f826b1b82139400a80f9045209c494284a084e32a3480e834b01f908a603b85691b5231b45668d1483bf000c2ed86550dde077c0b9817d02fe088e07c816709d1077e001851902fa05fc676416b9a7a354c1be8d6281f3197433180f8826f19742f185e50ade40c4079899f032e472207cc1971331038e0dd800280870d144574009801208a410f8d1e8013355410e8d2a8007000c00480430b7a038a004c0430cba195400486cd194e038e6c68002810301dca4c847311ee35fa004c0030d8e369400480030d8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41e47e1834d069e2c2c1ce8a550bba276a1cbc253097a0e5c25f8296872f1c8c129853f0c821b247fe437da1563bc20d3c15706d2069a19bc35322210c7e304843a85f71a5c38d416788b6083c0b3429186aa279a129c0df0e461bd20e4c35f24e1037e03584e309ce40dc06f93590392309c6118bc917322d4c30985f505220d7c1a38a2906de1d6c1218bef089e1a347bb8849108e200c3f887cf068a3f141298a9d183e191c15085ad246e3062148c4e309ce2e642fa8c270c262d4c5e4903715fe1a3c1558363263e0d1c424884714521fc43c7824304a62fbc34784e309ce2e642fa8613102e307c1488545279a0edc945914f0b3a167c7da8c188523163c7c8831908520bdc378862284a7113c1a28a9d221e44cc60c41c9a6b2037c27381c918962ecc5f08b6f04a60d7c148875b18110a4683482b9063d094e27380df03922f845d983fb26b22dbc6258b151d16140c1298c09102e311418f8345156a15942a2849b0532108c9728849148a179c2f588030f824a7c89342538d1e13cc9e841c9a6b2037c27381c90522184c1b7875b072e094c5948b8f06be1e2440c42538eb60dbc7518b47068e0d7c50e8715048613ac1429321035608241068153022a25f412942bb83ce0b8a148c1c926b2037c2738b731ed244247b241c989ce4d6406f84e3206e156c7f884ad08a20aec56c8b290d1e0aac98f8847108a1e3c7c58797068a140c1a3924314f6280c0a681a50392042417c82fb063207f446d8f3f0fda0a444be8db3005e108c94583c70a8a405c2ee8b60857712b427384e3206e037c9ac855b09ce16342fa83fb08a2184c7f8881705760d1c1df8b1313ba0df434593d30486212442287f11f160d149aa8a57066e19dc8878b0c877f0aec1a384e70b1a205c28185f50c263fc434782ab263e212442388450fe21e3c7c59355029a0694084811705f20bec18c81fd0b1e151421193cd25ca17ac94583bf04fe0a1c8b3917524d244922c7cf9123e61b4a15dc4e70b1a205c281845109c640dc56582070d1e4c7c2b1884505763e2c53593550d0205340d285650a8a108c9e685e7179a12522b2cf910aca163a2c6cff1250217d43098af3168e4c7c1a38849108e211450e87c10fe21f3c7c5834504864d54549814d01c6443c5ff44ad89ce138c81b80df26b2156c3098ff117022b941cb8b3907f64c7c843834710921f043f884e714222e04309881717ba12b42a293cd076e4a2c8a7859d0b3e3ed45eb44ad8bea14647c884290826103430e8311026e0f746f984ad1bb5156e58c8f690a0615942ad8429087a163480486951892205c606458d96e62c645db83fb17ca11447b282ab176e17d45f285b718fa196c34c86d3189216742b1858d0f4e0d1c33b8a49269a310a2c6c6110ac6202c3f894270b1a188452486f183fa0a1c79f4397970224bc5df40df89c6037c1cb82cb0cd7055c9c1439781be138c33586f10e8a0e5c3adc4ff0f4619b4354811f06de4de43b643978692184c3ad9415106a3c0c41e880b167a1a348538f7509d60d6c0d582b90236081c3598f8716da109c1cb85e90486190c8e6474596aa2e6c5e586a70e8a024c5f847458ce6505441d91090e8a2a7c9c68c208de30dac335c0df09c64d641d086130eb6505441a8f030b8a0d7ca418c4d1eea1a3457d881715d1171698f8ac087430d245aa40df81be0e842e293990cd6118c3c186f11ead1e0e84092e7106a2d14781835f0dfa0ae460145c58742037c2e287830f0a4b9c1b7879509fe1e8c08f86a926f219b418b820d13591e561a48b1c8f0717141d080df0f2a03c42758613125e0dbc9bc87830f3b0d2459645c5874217141d080df28ea1e561b78f570f13053499047838f46047c354866d0edb2694106831687430dac06fc3a126b2037c3b694b881bf139c27183a10a5e15149ac90370a321e243c187910692037a2d7c67f0b5e1834a0640df8ce6505441e87c1106a20ec9738abf157622ec40b8f5701be081a3c8c67312891e0e3c183490c262c6c497842326362cb497284050802501434d899f0cea495c014857f14b91e261d0935901ce51d21d0c3a126b24e643b6c4630ce6169c56b8ac90bfe4b9c1af8f9915e2205c58845a78b4e19ae1a48b268b4f19cc2ff834925ce0d847cc876d1689163e21e841688c70d2459b43a189c6139c81b935908c619ac33992e7282a20d478183a1263e2aec568835f102e313456a43a18ce6505441e87f110161f0441a883b25ce184c2f9851901e23d5c275855b0852521c7f6942b0c460e841d1822706aa1e743a087fb0b4e163c06f466b8cd61e161a48b1a8cd7184c078892f09d6156c98d8565087a19ac3c1c349157919ae1a49405165a19d420b8a5c88c7139c2719359206e51d423185c586922caa231c67308a2432ca0a84eb107a156c3e084291fda0e8c64a8429282a20f43e08fed073a20ec2e289c321c60d245b38463040d1716a0a883d0fe20d242148b670bba27cc14585c50b3a159421e866a8ef304e472c476d902e081a3b4c34906a629a218ec31d043e288a3adc6730ea30d245974745a576466c60d859d28e507260548bbc81bf1f3c67485ff07f619cc22885630d164af441383490116072406f814f00221db41cf8ffb08ce11bca29813109611cf685791f70796522422d897c8e2b1c5451f47338d32) (ReplayFast.packedGroup 6 0x49c28c87b51b8606d43b88ff7243e37823dac1bb1c823a9c28c87b502f238b23dac0c7235e1dc43d1cff71bc202f48ac479f82de38123cec2db00811e5e205916b1d3916a61f6933f1a8e033c1f6850b0b52181497947958c12000a24bd0dd092e437486d429b81aa1e9414d87668f230b3482b415b857e056c83947898d0231ec4d9858d86b616323c2c6070e26208a3c1c0692329156e30282c90b72176433f8723024640e481d92a70ab6409401089891b0642623b6c96b12de24cca388e948eb7265c4a18977110a247a051c0a31e291d161988cbe89133ee479b423b8d2e3c347f9823b295a09ec244469f9bbe0bcc6ea448989121a7a38dc2530aad1bd612985548db3013481a46bf87f6074c342c23f26ad196e94584a70972127a310c39d251610341fc84268b5b1afca2641cb83964d6459841cb86922f443878bd30b5a2f3c1a38a0b0c2643fc1fc81cb1772421c2018bc283971a6c1a38a0b0c1e0d1454191970dc2090c3408937179a1014200841f134a116c3f681cb233a414a30ed1970c1e4a422efc627223a44242df91c48b5b0d241a28a8300e22f422d3c69b0ad1163e5988451169515961a28aa8898f3c3488a864889070a2c17c8a0506ea0a1c2418f6d13c1120e241828b05f247c450244838516159217cc28b26b2278417c83451375101e25a81bb0eb50be62638499239e0a2c30b840710961cac423878f26b227844e682ab0d1e27d41af84c709322174430828d070e0e0c1a482f9140650d401f89f913f613bc84d84830a4e037409592cb25d9115e22b8c8f1efd15961a48a02898f0a2c26389fb13ea11cc1108a0325ce27e41a492af13c1131e239828b21722114394822114063fa44fa443786d62b3a108d3f500a20842110d35904410ffe110856509322564197891b19062e5c01f8ba10d1a13cc37f884b0e5621147c588470faa114c26384c516fe0ffc25590c31f4e3bd429181b301ba0f4c0a784370f961dba110c5ad0c4208842ef89590c42163c8cb85a68b1f159424c868d172e13cc37f884b0e5621147c588470faa114c27384c516fe2e841fc84ab1dea148c1db858e8bbf4f6c27283150c0e169e1a38a00844316b431084990c261874110834713ea4f6c2ef8b76844318842b284990b4e196c9ed82208cb7196c38f944a8cb70d1c4fd42218d1a3ddc8cb84e70441169e24c868d0aca3ddc42387d50c4214642788ef5076e0d1c32d822109321a342788f77108e1f5477a83b7108a3e2c2d3465b8b3a4f6c27288890c92028c2cf89fe8c3b126434685651eee21147c588470faa21243f885ad0c421b6c4a8861d13ea113c01f89fb09e23e9c77a8109076e196c272888921d619244e685610cee2da232dc95113f612642d3c9f91022169c822461d8d1a3ddc4228f8b232e4f6c273822116f218745bb4221908a3e2c2278221172613cc323c8c7098908864228f8b05861b84110861d04864a7c5ca4221908e1f54278868d1f4e113c3e788450db6158433b822105564942310c345093215944ac8a790cfa1a347bb88451f160d1c4dd8f0b007e29cc53a861d918e20422efc8c7210d16b62d684e70cfa1c7c863868524b916b62b284990d1a2c8427886ff108e212c3ea872b163612ac7b083b712b22c9c30988e5163e421c29185a787f2163e21484208b1b053484d456589320d7c9ac856502b22c7c0a689c512b22c9a2b2c35f06c24d6455d835b0932159401f8b210b1a4ae22b2c03f06be0d849ac8abb06b6126459085650b1b13c434684e516362c7c2558483035e0ae40d18207021245046ff456586be0d849ac8abb06b612642b2871d164d15964298b2316421bdc30b90b90c2617c435f88490bc2183c3f88fc513c247bc103449989322e3c0f2871f26b212645c781e50aca0d1458e4565a89629c22adc69d0e46176477890ef207112669ac8794887706748e541e588762e1c2ad8b910aca2e3c99e8499163a07941b78959223a452c5c681fd04262e2c404859d0b3e4e2c5c48a6720c515961a4933d1639156e2ad8b1d23e20d245c7455ba74610ee538843b06a62e3a256c429288910ee5388b8726b22c748f88b9103ca12b421d8b84895b4d6458e84ad069627da256d359163a0a9433e911516ea1c4433d845117220794277802320fa2e2a24cc36106be2b441b58b1c89071144277902c83cb2b445ba834713ee0d245c7867d03ca3c2c5c241e586922e3c4ac8b8d263e21147c586e109de4bdc2288677098a2e241fc81e488c70564680443b8a1a24240ac917905d6117c7c343bf89da2e6a1cfcfbf23810d3e15791090c4e407c8a8430b8616126215dc2b3057501de0938076859709247ae42ad8c7e09fa06bc3f72292524a045c39701be14ac29f808b097a12d415c83cc81170e5c06f852b0116069c3d0935c811701ac271839701be12d429f852b05960d3c1df9475096a0efc1d085f309521b643399449069224045958b4911fa0fec34a94151eae425c41d8835029a2d9c0d287cf0faa0ab4084935d08ce120c06b839f076e004484e808b22510efe30987910ea21e14497879c869f12f425a84a9069e2b9c56d8af5212e2c3c21185df267e4a6c1e6434f896a184c1a7834915824b9c55f434f959e2b7c4978adc859712d42549399069e118c2d382ca869f2c5c5648ae315e22b5c57e867309e6)) (q (ReplayFast.packedGroup 6 0x1be0288deb009a375423d8df300d20194239847d20de37da02ed13d021d010623d8058800f0fd410b83d5000e086c10c8de3000a377406a81131baa11ec020846522d637a2020c3f501aa044c6ea80d91bb6010477e400787aa376c09681370066000410e87310ef6001c2328de922d637741678d2f0ae24772003c001026e376c09680330e621eac7f38f510eb24b7439b8dcf1bba001c1618237013a095432281fb1bd215c41d4405b88ca01663648df2808b0b4445f40418a32148431a8dee801709841688058800b37840058e41000a38b402e819b1c3a049c0cf8ea9008202e402d8ea702ee05e47028dc30106230c75083f3008a4484239904d287e1d841a8923280bb002c79e8e4080830014716800b1c820104754819f1e7901060058e411d4a04d428e80051c5a3a9c0bc87031b8500160a6800b1c8235146a08d6b0e9a1d2c3ab87630ed601e40fe80051c3a068c093904f00ba0d6c34a80411c0a461c7f7878d02a10106020804580ea3a4a020c00b1c8235ac3a68763000a387402e82ed01ba049c0a681a51fee1d2c3b58fe701720114037886f05b639bc01b848900fa1b246e18eab00820894393407d801639047528ff51d3e148420e8ea0800b01e40058e411ad63fdc3b88d47000a01f40d08ea900ea3a4c07c80bd1d4a04d405840bd81c2194c9778309083d02c628e93de80fb001403c800b029a06a4280830b01c2351c07c8303092624e420f400580f2002c7208d6b0e9a1d5c702812d1fde0b0c0028501027a49ca002c00b1c8235ac702812d0e9a1d5c7f782c300f20014183880f1d263bfc7378f4d0de63c5203cc00b1c8235ac3a5876b0e9a1d5c04480791c0a04b406d8fef068a053a03cc28306de3a040058e411ad61d2c3b5874d0efa022405c80751d2601bc16b82c30d020b6c737914d00f2387406e8347029d01e60058e411a8e04e40d08473092a154c7548e9f1d4a14741ea803c80eb002c03a406f82820014196405d824e456a005c0791d520664141804f000a322c00581b51c3a01e475481931c5a37840cc8005079e0174752847b1d3e0f9c1f583e51d423aac74e80bd007245643a690ed044a39bc86f828080bb01e4754819907e60fa48ae400b836a387403c8ea9032638b406e800b1d4a11c43b2874f1bc2487c03e400b80f23aa40c98199000a051c086800b01a60172005c0791d52064c086800500160144645400b80f23aa475080bd036a38740c98e2d01ba066474b8de100b6351c74f92ad07a601bc00587651c0a042c1d78e9280f3378403c8ea5036a387400280b108fa3a7c02883e9191502c605880791d4a032c086c3f307de0fa495640cb800a322c05881b51c3a38b40288e9f00de1d94410919e80df1d3c3db921f25e223dc6e18ea100de3a72058c79f1bc202c475080bd00f23a940a381b51c3a001402d812501b222e474f805107d232240658dc3243e1d343b1810d08e63942058c19100f23a940a3800501a60fcc02e4079816238b40b781b700f102c60da8e1d08f2037423887611fce1dac3af8dc3010a053c6f083471e5101e60c881b51c3a001470280d9049a3a8406986b700bb42fc141400580f206d470e805d1c5a001418c819102de43543c88e0480bb001402e807580ea390202ecde1000a1d7c6e18ea702fa3814483805d0ea501f63af8dc280eb06bc03a4079800a01d618c8ffc800b3a4c0998e41000a02c4750823d008208d4737807500fa01e44ba8e811d4e085c0bc8e2d02d604b40c08e0482d7031c01b80490f461c9a058ce93000a01bc0998e4100ea01f402d844b046a08f484f804100ea3aac10b861723ce02340588e2d1bc245643a687fb0b5501be02d85a924510106755805b07c20f741eb8ea11d3a3a7c914839102d5001674981331c8208d4737803700ea01f403c89751d02012411e8eab1b8601bc00280411d52378410083e107ae3a8420e8e9e840302fc10b872700bb3fdc90f40419d2608f4755804107ba0f5c74e8e9f072201f41d64041842e3a4c11e8eab00ea01f403c89751d02012411a8e6f006e04cc7208dc3017e0804752806f000a016c3988fe71d4e0104716819b02ee38745808e04800b390402e8127026a04b470e8ea51c0a066c18080e11c5a04e400284731d3e434c02087470779080609a83e30a3a1dda037c21700ea01f403c8975047a08d47378e81038a00dc0998e411b863a5c0378de08083370c020927e80df02fc74080491d56020c057874d0f0e080410182ed05ea16148698e1d00de3a9409a8734826706d470e82351cde01d403e807912ea3a040998e05196e01043afc17f1d4d1ade70283cf07e60fb41f38ea51d3a517474f8131071a11d41dc91830f650cc634d86cf1e0a20a20dac1951bc204cc7028e97031e38b406d80890662053c3b7874f0f7104ce0be8ea680b73a9c02d81bb1c8102c605c8de080b706bc02d8e1d009a37840588e2d036a04cc750853f04a504ce0c08dc300b638747a980890d6e14ac75488c302660c443ce8e928d6f10a46e181af00b6387402685191d4a037c09a87bb0c823d1c3cb8040836b37840588e2d01721464702812d19b502c602d8e1d03363cf202dc1bb1d4e1ed4750853f1d4a14b475484791c82049c28c86b71c0a0364826875f0ee206d402d80b08d6f05dc0c086b71c591ed60dd8e41018e) (q (ReplayFast.packedGroup 6 0xd841af88cb06d623ca101d20d03e61c44101898d0c2614344b3891107f6421c289894e84071c4410e82028437206ca16420384364834286805103c625ec308918d12c6249c8668051009e080ca16421b8cfa48340318051009e019c10d821f853e35ca10dcf0b0436144c10f83fb126641144a5421f8c26087c42480412172252a10fc5f500a21f043f88413285a02641438858843b4834388842b124e086e28982208433080405881f30e4908060f9920d0e3a1c5c4a189b700a2523c4d189870402257c028948f13461854345891f1cf6141c4bb42018c2a014421083f90806421c4bb41f3a41a07cc100816484070a1c6b9420189d61c7c39182011356080c27d897284073efc4228833127d080610084eb09f625dc30a868b123e3e144a142018be613ac7df88490fe21854100861f050e01440278d72840313ac1a9868b00ca018c03380690b3a167c27c8201040624ec8508fde84071a04028889d004201a41d68f2c8403222c078889682cb1c640b241f3a41a1c6438f81e3036a268c27c84fd12de255c973893c83c7014402790e9134d07864bb834911c1071602681bb287906d634c936e82d72574255893e82cb039c4a3415180a2013c97a413d8c2e1a5c3888dc1027a1c24371823b1ff904f634b87112215015609e86a526de444c0a884dd0d7a1b0c9c98f25084e469c22c8405099a1284085802f057a01520a8d11307ee3e5c11886a526de500c0a8807f0d864e4c36484870cda199432b8473084a0354067923925be09cc89d8f4309d20b8c2cd8e6a82a3121c814413da2263e5c11886a526de12dc80b84248233444c7cb82310db2046480b873c826f18b421a413388c2107a058c06b0161043e0558c7d1cb22f34132410d8852108a085c68116b2107a07dc59f245503e62158f7281c316747af8f9e81630dd438640798cf61a4202ec05d08c64ee202ecff900f20d1402c805d14f60564058807d288a0d7c309842908063dfc54984f1217221243f8942d070e450a065c3351029000e30486e500060bc205ec40302b2143441840b1868a2ad2048d1930c01017603c834500b901f603a8ab880f3016447d8a6b04d61b9423181592772100c28691791e322ce4175844d08be2d1c59482cb095617945b7842b208a2dcc2c986e303c62b2c3278b6505461a541d18d710f3101661a4835308c64ee40ac8ff9247a017478c805914ba297c87d904480eb48f4a69406fa47a2ae202fcccd14f5017602e88af0692221a02ec26b0dca182400181590a1a0bc202dce4d02e2371a02cc7691569011622883fb2125010627787e910922204262403581be155200fd2c91c9d005e04888f08027144c1b487a104a205941e28db2801717742c883f10d864792003c3fb044500060038ddb000205fc6fa4001800e376c0588db5002e378c0288deb009e377c0268dd500ca007c6e980131bba002c0009023235a3c346fc85871b7e166445283531345000601080690762374c0268dd5058622fc3ac880d009e377c0098ddd002e378c16a8125000e376c0288deb00ce00042b88eb30af637e410f858707ae3c9c2d280050c2e1c1a005cdb500160b0c01a400b809a37540278ddf002637740059022806b37a40268dd5117e1d4c3d880511bd60e341e8804d1baa005c6f1804f1bbe0ee41dd80411bf1004e1308cb6801737a40268dd5024a036400b8de300a237ac00f80670ae2002c6ee81f300b242b407d400780a237ac0278ddf003e019c0d78035002637740f9902304aa15c40228db52826374c0c687831bd20e3402d821f0436017c6fc8005081637bc00386350a7e37ca02dc0511bd637a41e8804d1baa005c6f185d500b3016c7da4045806a004c6ee8067003e07cc13383870009004e01a804d1baa049c0288deb009e377c0328067006e08640098de900b2504c6e98cb7008a09543ac86250f0237ba02cc04f1bbe00d40268dd51b6a098465b80748027013c6ef8219006e01346ea812700a237ac00083d1002636d488c82610e6232dc7f38dd31bea49fc0bb8dd68027004c6e980352825004e0278ddf009a3754032806300ce01a40094035809e377c0268dd500ca018c033806900ba374c01a9119018a001402c8ddd002732dc12a801280b3006c8584035858601346ea805d1ba622fc3ac87ad0e861d5401a8127035e005c6f180511bd6013c6ef8021000235bc6fc80791bba01bc39891711bd201642b8805b075101660278ddf0436001400b8de300a237ac00f806703ea433c12a8db5092e001c02c406f80a237ac01083d100dd01e6161804d1baa01746e988bf0eb21dfc01a812700a237ac0278ddf00ca019c0008219038a3c740f087811ea236d42b88def07a24b6c6f4405d858601346ea8127002e378c0288deb009e377c010806905b6377403c805d1b6a09842e483d1075a37a203cd11900bb06046fa4017809e01346ea869f002e01e403e805d1ba501f603e80b182fa37d203ec3851bb5005e00b80798586504c1668dd280df45c46f4401780de01e40268dd5009e377c037807d0f26005a03ec0511bd637bc1e9804f009a1a7c4288dd508fa37dc23d8df31bbe087409480010f023d446ed8537118a10b446040799bde01446f5804d009e0c641868dd508fa37dc6ef821d02521a7400b83130f260abc42787810332376a03ad4131ba5) (ReplayFast.packedGroup 6 0x105a1c6c0010b6d0cfe00087c4863f000431d431380024a72186c0011a3505b6000816c83bf00040ef430b80023e0a184c00118f90b7e00082de852f000414b43078002480a180c00122cd0be600084ca85eb00046d942f3800235d2178c001202d0b6e000882485af00047c342d580021e92167c001102d0b2e00088c8853f000422a428380023322139c00111b109960008c8e849b00046454223800251e210fc0010ad5024e0008092843b00044764219800215fa101c00118f508060008c76814b000405241f9800231d20f9c00118dd078e0008d1c83c3000463141c58002317a0dac00118a105ae0008c4682cb00045ef415180022c92094c00115090366000899e817300044d940b7800226a2057c0011349027e00089a0810700044c8407f80022612034c001103d019e000897c80c70004418402f800200ba02dc00100fd01466e8809f1be9013e82e842b0fb901363099162808713c437b90b9073d006e2f891348003006c02180010376508a021c5030035008660e86fa80370084026800100364dfc47d401b809a006c021404d8692006c1a98887009e215200dc051201a013400d806300d20a54225405184860136026805111f60d1c43f4051809a0d54132404d800243da00ece5f1ccd0006000850302ae0564000814d003a00840f084eb009a23ec397821d28d6081c0a888bc809b0d7c1a4806504010086033801a800300040d7816f02e600840c88051009a016c7078ecb1c3e3b046f28083016e0364092847d22da02ba010c35b00a2013c4874001829a007400d8051009a4cc40ac815706b6000437688e1093e237422988191d86184c471844111e500069988159029a006c000802109ce019e4ac8c8080430d6c00e801b00a2013403381290a7e127c032802080034cc41ad801d017200040949015115904a61ad8349130e426c4a140b9868a0d1c44b886b232e019e1a4897680031464033804d0002399471480b9024e3912033c01d00360144026854b093e01940108345068e224c8cb886680cb1a349df40218692257a00ec01d02ca0194010898d003a006c2148051009a01a480a92df00ce25ec64089270c6e18c438e89b70252258c34d84a7128e39244b6899a825317fc276845310860d5404c93e71105019ea4e80658036007401081e3036a1c744db84eb08361434111831f06aa220a010c01d0e321c5c00d94a10e0a019200ec01d0a0a0082032c04f00ce0a0c1428243265d008600e802109ce512c83f944d116e266c811888303b63614441806300ce26bc14f89288043006c00e80650a6614b427f802112c501964db8065128e007402681c5034a25ec0a68f57124d01960dd801c808b17ec022401da3da0072010c051009a248a00ec98d00ca251c00e816b12c500764a3898d003a25ec01089b70252266c4b68926825300844db806503e616744a3867300a23b740268e29009e3a1c00081f91dce1b240f185b91d7216244d7812905e600347be41f98952144c36c41f380a2013c97491c7134d019600e84e9004300744bd898d003610a4028804f004201a44938c81075a251c1fd860710463c344cd8f23074642541028e831da2258c2c38f97134d0076032801d004201a4a4e8507036a07cc4db860709ca208c1d689472932041c9e241f38036249ca4e850712c613ac4c68429128e20dc84041b59902006a0b5c4ab29323b9a00dc27303e607e40b581b5059e090c12a801b0002014444e920d0a6a13ac7e8892712f617d41888843231a114c4b141b58596006c0f981f904e605ac10f81b500a24834210820309d60fe41ad9275108a3e2c77d8218836b0b2c90684eb069206d49ac824d040d0b2e02888b2843f07e40318051009e019c10f401b83e607e4139816b00360b2c0dd93590aba0d2437642cb89c60b2c0288927128e25ec11d90ca8597138c16a81b505950b56271868b06920b549ac88e085ab0b5407890a112090b56028823a8597014448b896f047603c200dc16b0036139c16589b68037006c0b582d5289a0b2e48f920d0596080c275897706b61c544a1401b82d6018c00d802100ce01a414f80ad059e001414582f910fe139c83f83b121210b56167944d136d0b3e0318067053e220c1458004859713e4906416b859626ac0318051009e019c0b584e7289a087a0b5c2cb135626bc4c1920d0a1a3c342758973127e264c167816b20f20ffa167c51324190b2e1a488f306aa0d4c0ab8877261622aa139c517241907e60fc820380a2080a132c34910b507e602881f9047713ac21241f986ea07e40f991db06d2220c1a38902843325dc4c388110403144c4af41f980a2523c1ad81f303f210842ce85b9080625643ad8201122e2434482861513d908063b68f7921963efc49e41f380a2483427581f304021ba410c8725291e08ec1ad850d033e09940288421231a0fe42f5827312de2434126905f21ce225a139c27322361312139c64b08a61bfc7bc81e484cb13ac4bd88a7124d08ee90681f30402086411d86e90e4a064c2868051291e13ac02884210bd60cfc9958223844609367df834911c23de446a423b80a21ba4392948f281e05640ab932b029a13ac10e82238692240a10ec3491f7e1cbc47042198e2e080437480b08407263c2104201840208643888203241a07cc4d789830a1a25cc48d893f1d7a)))) (q (q (ReplayFast.packedGroup 6 0x184c15482cf040d0b163078efb0e3e002c309822107f628fc84387e9167e1afc1858b40855311442b1868b1f7e3e144238845119e234c52d89651f160a9c15490fd07fa1312011c60f1df61c7c1f5800b0c2613ac277830514c6072c590858f0cf60fec16782070ac61a2c1628b570046202c83083972751008e36d8022858b1a2c2b1867b0db61afc011c7a701262862005c03f0c1e008c4ac91f11df6101c9ac8c1117420fec61b8bcf16b6489c1a28aa5058a13aca46869b001630a416785fb23821bf49e9868510910b169e8868b0d1a30bc1678bf484e3060497d402392b2008a124d44f1675087e1218295295d01e65dd8ebd1801008e1f286e1082e087c138802307aa2f8c12483650fd6507c22690d70c9a01e43378f0d0d364d6459b8345150e0bbc2ee93650302041477b83ab060109261ad835f1f962cda03cc3fb0dba132403c82cf17b501e60a68be31f7e1854424880126fe0cd459b402384e2087c228864700f2008c138821f0fd609245da841f06c909263f4860f07f641e49ab84a90492091434d80d880f3008c138821f0c1e10741fd8a3f20f22d3c3f484ab006e4d5c605895b047e2522011c271043e01e4239802318ce107203cc27100f21b841628c0b0d364d645b8839504e21a6c03c85190b5e0e4c8e04395872a0d1455b43938ac609c403c821f176a28fc3f3935916e22c5c155869312ca2adc2ee9365072643fa162c27100f2114410f82c5083e0d943f58646883f0d6c1af8fcb164d0b1651f8ebd0fd60d6c1b0835f10963f2c7df8ac92576040203ccc41174e3af41ad835f1f962d8a011c271043e11cc20e8a3f0fd6212c28c8079188251ac0218023161501e677d8a3f0fd6212c25585190c1e107c03c8ab728d6010c0118a5480f328fc3f384ab0dba146433d8fc30bae0e7407a91df1c92470436186c5058a01e2138c21f0a32101c1468c2508ae09c460b8f0d08aa2fb4255868d0dfe211c3e7844b083f0bbc2ee80f513f909c628c8407184a115c20b8b97051a087c20f8bed0d1a09c4833445786b60d7c7e58b5088ab146420f841688972a6c1a2842da6b22d4220fc513080e3094216828c843f105c28c840709d6107c10f943709de10b634d84070c1e3bec16791c1085a2124423880310161e3c04982430d16242c5cb8afd06c2112c22a81d50d42305c00581e9072e2a6c0579311223d11561b0868b121609d413780ab02f205fc0c084551536447c08481a488ab1fb46de831301b1112e57e81fd1e2a395463982751536060486444378746200c3e086a11e66103a216c6150936024c57e421f8a32101c20f84eb082e183c3708c2517c62ed436e83fb08a219f477d869b1216087c254851b01b20914216865b0b0631042fd935700761fa40ea935504ea05340bf81a4885b091434d8be308a22ed41fd8117023e10b42c18c410cee0e8c2fd813b26ae00ec2ce87d103aa1b44237826f047246d407a8f34885b1a6c24591e500162f64944421f92161a6c5da8be3043e047c267842d091607bc00592a92512479499f853b136110b622c842d005d087e485869b176a2f8c28c865b08b210b406c830d015e1b0c363805502b6236c10f8e492382270c58b91e9188110b61228583188219dc1d193572749107e28c948d184a13b4605441d84422ed220bc51907fd101e27283ff8c1e16b21f5c67d1e150f963888efa87af1a642d743d5880e2e041eb841d1706185c1f583d5260217dc5bd89f526b22c6c1f285bb068a29bc3cd940103e21b149f1830087d70f5c20e8b830c26206c1ff8f03083e2c6a1ead359083a2e0c2038b8107ae184c30b8b1b07aa0d1c33e861f13ea0a1c1f2860f04860fac0e590ff0a6a0a342778221218e1bbc73986c502fe144c42b4407882e101a20fc49b086d105e1a48416883b10748f88b80883b0f5c374861701610f5e5bf935907ae2c6a04fc6810562027ca3d4417a67a2c6a203c35314dd0ffe309835f10363c0c37e8f75263e2df43468acf07e3210424c43eb8c1e36621f2c60f1b3208840e5835f16fe19f4785828d1d6e21243f8860f07aa0d14537859116f64c0449a82870486187413f8093059e395486443d58b3a0f545be83d716fe167c5bd834713ea16441a28a6e87af0d244ac8b8087ab0f541a48b8087ab16748898220872f0edc94592690b150c2e1fd842b20c10a3e1cb9424851b0a341478bc907ca352c504428da6b22cbc146828f17921c7c1ea428fa6b21d42146d359165e3a641468345068e0d2493c8bc8851b0f5c5e5872507ca28245e381cb16ee4d6459783451502090c1468adf223a040c185428d8bea10ac9ac8b2f068a2a04309892d1262520c155884910961fc4395942d23b2443c1c3828d051e0e0c5e285290e1640142d0912e87cb4d641a38b2e87af4d6459783d706922f221ebd359165e1c441eacefb249d0f4e31f833f294504661e584fd07a2046424f43d189fa01561e58054879f04fc16a43c58a5e15142a485410069043e07292c280030004087410b8002042a001c001000502f600080bc806b000401a43bd80021e2214dc00105350eee00086f48773000438d40138002004a1d8c001080d0ebe00084568753000435940df8002037a129c00104a50e5e00083968117000404540538002014a175c00105d50e7e0008a3c8013000400443918002) (ReplayFast.packedGroup 6 0x2acc38e859f156d0ab62b88aa9151612ac54a869b091629f41d184c31daa4c4c2748ab70e3a3b6213aca8b07460fec2739295037608a42758a3f20f21fa425487c109ee1572114c5570ab212a4214804483ff2aa42158a7c80330fec00c41e98c260fec185804083030d6c76140efa3da1c5c3888b6e801714c40054079888a0c22011c273088a3e3c79d82ac801714ac12940018c1e008c18a80010302002c08181e880432c0ca0f8af8801709149af40018046000417081e711b607a2000c6e10046183c41182b303ce07c48c48001121602bc2ed400187ca183c011831509ce4f6c010800104422e441df83348003002c01193db07ca0acc0f8860f062a139c0108fe30be24c340ea911d000201e4077828d09da2f02077d4490076003c2558bf080f315840e58b5f160e2fe45f386a10cee1b7c34a82ab26a1000601193db07ca183c18a84e700424c3415981f11fc646240ea800b10464474370861301fa01e40e5835f0d420cac3fe80011e0608a203cc6db0ac213c4277828d15d21a8433b85db0d1e0aac3fe844d0e75008601182b303e20754005860f062a139c1f2911d27b60b1403c81ff0a461fd43f98f8b1e0609d4077861300423ea485c864b20262ba2077c2750c1e002c01193db062a139c1f2911d056607540f882c500f207fc29187f51f161fdc4018023056607c48c481d50c1e208c1f293db0dc21abc2ed844d01de404c7f542758c1e002c01193db062a139c1f2911d056607540f882c500f207fc29187f70fe21b84110832b175600042f89135176107fe03c860f0016008c9ed8823062a139c1f28617223a0acc0ea81f1058a1b1c13a868105861b8421584330862088436286af06563f844908925175616f400090c91762167c7138e851c2a22fc09281ff21a100061e080010602441203cc60f0016008c9ed831509ce0f9488e82b303aa07c416282b500f10b160e58335060a17d416283fb169e0b5a15ac42b056901e6011860f062a139c9ed83e5261a0acc0f8918903aa208c00586e10d5e176c226807903960cd418285f5058a0fec36b9012858b3054607839315ed01e601181f103aa0f949ed800b056a17d407784ab00f20b145f88be915d20e4e33b85791f8251aa03cd313168230041af807881df002c2fa802303ce4f6c34086e101de0a32182c1cb066a0e8c1828c0e866b08845d2430587460fec16bcc2d158e2fca162c28d09560e8c5f442b587aa08842558b9081df404c4218fab01321fcc29381af01de07a2159c0231e3e0ad415981e884eb008c0f6827506520b8213ac0230c1e0c540f68181048609d2154c1811e3d092627e849c847743f426483fb07a907a603390fe80474d640114183839630b448e8ba480470f940c1802303d2139ca2690c721761a9a0f4c1830046002c30b83ff09ca2d541a28a9e8307008c1f2824903060f9477d871f0986008c0058f2303d22aa453e8aad07f610ac98982a9151a0b3c55941e987ca060c011860f0486002c1a282c516562d9c2fa842b086e00ec3e882d683070f9477d871f0046060c2b282c483070f94011818316560d1453e4183801610ac2fa833508a207bc30788ad04860f9477d871f004643fc1828183072609d411d81e900cd0e4e261809902fe05e442184eb151a069471f84a5022e0c0471d41839df61c7c87f8305001610ac2fa84510486183c45683e50986185c370818303d2019c11d809925c205fc4218e3b09d61abc362856f068a418c32d8db884773bec38f867d21fe0c14005842b0bea0fec30786e1220a0e4c831839d251610343de8fab047628fa1c9c5bb0d560c040db80ee860b002c30b860f06090cd61f2802304910c167bd90630c6a279488241838c1e22b477d8f7104ea1b140c08d3e81df0394077818285af0b444a642c58c1e0f9459d8b5f01ce50e2154c59f040900662fa8613210e13bc2158ebd003103063f887c10bea104c154862280470c141f58023058a3bec38f82d7118e002c98f88451f162124155835f0c26183c0608451098a0d142778a7520c21afc55040c18c26421c347931f108e1e3c8eb88490fe21f041ea81cb0bea4d04206841309de40ac8a191d9285a0f740608135063a44aa16bc02306be0c141f582c51df61c7c005861304aa43fc1fc8401210e0b5c1c983d5039617d4277801986ca40ac8a1833500310e4e1af845107260e562778c3b06c90b5e1af8221072a1c5475e84eb05ad0e561a28a7e866b1fac3e1813507c612bc0d984c926da32143ed43058c1e002c77d871f00460fac16283050c260fec843842b03960cd41af871509d643fc200839305af2bac16b836f0236054c0d6439381260d1452843358856072c214931f1092202c35f8345151e2a841678aa3072e4632182cefb0e3e002c11083d508a20c1498f88451f160d1453a90ff09de482a182c34501262932162d011051a183c00586130bea0b142159045060a21243e087f1285a0a1c8828099118e104a182d48306be1bf41828ae9059e2bea182c2b901262faa162cefb0e3e0d1454b402387d6008c1468efb0e3e2d2c0058b1f0856411459e861304860c1446382c4860b2124177c0930b890b16146800b0c1e4d5c8308b4c8047183c77d871f0016184c01183d503960fec2fa842b00821f043f88413285a0aa604c82872209008e01182c50016)) (q (ReplayFast.packedGroup 6 0x8de0ab8fa303160b6413a416383ba13a20add30d1b7d02462a1815b02ae4c34a2a4085878a1c9201ac2470d0e09b404891891eb23e8c0c882470d0e09b404891891f4602149f381dd006a058c43290028123091c9f38085012208dc01a833b03ba1c947fe409184da094485a8091218108de0c8826d048e46cc9858fa301234ad411b9380810b0cec12393e703ba0214048823d0da61544392423d84da1a1c123809123123d640c88fa281431a6478a4091810a0244123938105d1024619d824727ce1a1c13686e723123d647d1819b012202842b99173031902862ab80a105bd0246123868704da46247d193e703ba037c11e40858676091c9f381dd1ce61a1c13686e7046e0fd42e1808501221c9421383cb05be0bcc8c4865d04a63e8a179c22d047a3e8a048c26d048e4f9c343823707ea170c34c808501be155c048866d05d3055c7d14091846e1b9c2708090810b0fd411b808484a7134c274423d82c613a20a0c1410ba5082e06f855c81d71c8c0dd87c90892111c041825307720c2410580eb047a08e411794a304fd03ae8458187033e03ac7e78c6484170c2410585b121163d3c4ce42d7860e5062165c4190e4612fc25e852b0a7e0a5c32085b107990b162cf9174856b0f2c02a83a6856706ec27f8086855b14fc2a380de854f44248bf80c2853f3a6c75883891ca50a26067829e84eb196489642298dbe486210bc3610639081604983a8812b0cbc80540458832011200bc095002d0166374805883ff147c52c41fb837619aa0eec6e7251d00ee2fd803a83af199c33441c780aa47da0a7c6dd0b9504ee03382e881ef1ae42c040c398860044613409d845a196433082cb0d9900f606383df0079026e1f691e4810f037c2ab408585e64b4a040c6171f3501fe119807e80fb0fcc2a6904880eb0fcc8c8406f9eea31fc37d406185620ef2029c69b2981011625a80348067117c017403180ea01ba008c14f006602740618451008a004415b9073029a026c9aa401180a6011422880c30cf20e8c0438033013a04ec23780f71a0e00042fd83fb00c216742b086dd0102071c03e8b1922260a8c34c8595181a0edc8fd80310d2a1ff43de87e70f4e1a848989355071e075c0428010838f00cc04e80c3008a114433c83a3010e04ec23782d106810206022803300020d4c624405388a2030c02286790746021c019809d027611bc2fd86dd0102021c2cf8033013a030c22880450d26026c58b9355029a014a09dc24700020e8c2fd83fb08a2167433c85610dba1f443e687cf10061f049ab8fab10761a84898860926aa075404c814d04da41cc78882a10cc20adc39d827b0b2e04ec2cf8693162d04ee8408c48813b0114019800100c2328a04dc3a30cf21fa43f388030f9e1a84168846e80fb00044da406180c20114197834d00f901860008033808a4d6409d93591476114404380450cf2158436e83fb0bf60e8c0e3851903f6076c2fe87a9169e003c3fe88050066026c27584a907c61f0c3e9840d129a07742148d8103fe027403080810fc211dc949409d8852240404e82410c32204a0ffc5a3013907ee9ac8d8126b201140438a3b038e19e433e871f09ce361452381bb0b3e08a452184eb0e65071e0fd8a35038e07fc2618a1f1bfa492a0ffc59d2226290c2cf8959148d07ee2fd81db00760d2c5af41c7942629244b68a34810f021c061c04501864d6459540c381860d345db40c380020d2c5024087810e011433c85610dba0fec0a784511b5e0e8c4a088851df2081444a80c30ffa201421583df1f561f4c9aa894d03ba021407b81c703f611d423b87390e760a941538011131600fc4da41fb829e01140438451110a225433c83fb040a10ac1ef8ef9100a1f4c0ee84b109ea1f620e3c3a30be20d5c93e80810e8211dc936414f829e01120afc4fd02bd053e0a781c683b34d6459d415f87a247da043c045010e057c0e3c35317c9057e043814fa6b2000451d4087810e053c5da413b827628120a7c04512b20d4c5db413b86962caa043c451008a19e42b086dd07f625044428ef9112a08143fe880507be146c7d587d326aa25340ee808501ee021c3ef876f096211dc193814e813b057c842408781861f2c21c40458ae229f445a88b115160fec1d18f2308a2011428c81c709d6021c4a08ef9112a081406187fd100a12a41ef84291f561f4c9aa894d03ba02147f787590f961d0c7a8809d042e09540ec81fb0872095410b8617051200d43838e6d23ba39a2043ca7d008a2a2c04385711e4620f42fd908104ea2ae2043ca8b0bf60e8c1fd88030f821a842069131044a030c1f081ff010e095c8c5813a83ff2a2c1d185fb0f8244c41fd840d0186200c35085190ae23c8c45888b503a610e439f87c71fce07743e68fab2666098493e41dd88a20e8c4a6813108cd071e2fd8a8b07460fec45888b5147e221483c8b4f0fd21f9c3f5859d044a0f8c3e087cf107e1034898894d0852030c09887310ef604ec0e98ab7038e42dc55c41c782be181c31c413b838e095c0ee4045951629f45548045095212ac09d8a9509d61a6c44293130b3a2adc8658ab90cfa1c74365404594fa2aa422885711e46011444a842903fe16744b68ab71572181c38e8638827729f45458aa90ae23c8c1d183fb095212ac54a869b055a146c4b6813b1572167433e91130d96) (q (ReplayFast.packedGroup 6 0x60403880b909de02dc007803f03ca144c00082cf068e2c9c55d8207090617dc1b0868f22ea0b14026859d164610a483184a509650606007803f1e0e079205cd4d1016f003c01f81e506a2073c7ca80b7014e29f205bc69b0cfa114403080b705420adc15f82bd149a1a3c0a7867700ce29dc305853a816f02e405b814d0301073e007803f03ca0d4453a80a782ae07e2027c2c3000210ac8308611141a0d44521400f8e1e003a021c4ab09da013a007c04305f6029c4ac800f26b2073a007c00f0956114c27684730002148c3fb87f50fe23e2c8098811140a10742e693c2839f000401f8fdd068e28b459540a78086029c1a3870f03b1029e00091f11425003e00780a700023cc438e8711184a28ac5cd8c1b08560a3483390950fa217340adc7f12785003e8f88f311736003c0ad8a9e801f029c7988c1b000228ac8ff828d22a6309425590670746003c21587d10f820984207415b9e6200040ad40a780023cc405391f102b70d4451540a788e60cd419780a700023cc438883471455029e30580011e621b844118a9f0d2e15f40e786a3014e056a19ad3591e621c3c5aa404385f60cd41ab840708123cc414684730442491422786f70db600fc4ac83fd082e2a6c5a880430cf60dac423913915f9105e4ac83fd02011026239803f12b20ff41108043175a4172203c2fb0d1a13c4239835f0dfe21147c5843305f60d5c7988345080e256454d4357866a0bec23982210d06182c798895908120a341ab892e881311cc110868d09e2113c922840920263af43f5835f109651bc20b440992b23cc4216800112b23cc41a38a26866b4d6417d84f1066a107c85c946b1f7e102220fc4731e62211c42287cf1f16256411083ff20ba107a19ac33505f61a34278847306be1bfc4228f8b086210ce2299013044110c634684f106be1bfc42387cf08e63cc421886070e3a208c110841f153110c6203868d09e20d7c37f88470f9e11cc7988c170442107e833828c880f11cc798828d248a088219ac34505f60cd420393591e620a3420bc4f108a60fec8098ac70fd6421c425861528d61026103848f05722b22203c47304410ffe000864905622d8a19ac4730442113c255868d09e2491419a867b07f6053c163846a866b00047988959144e1ac460b42fba3e20bec01f81cb12b20cd4239803f15520ffc1104335807e072c4ac8473066a0d14204840726b22d7a204c03f26b22d6a203c0011e6200fc751920e87ff3cc401f8aa5152e3a8c55443fd800228321fac001007e26f217dd1f1007e000417d8a35267a0fae1a38b5e85f700fc239833503960bec7518f31000228841a3933d16950bee01f8473066a25640e58f31182230dc279868d007e30dc7988c1127a20d6c89b922685e70bec17943bd877a19221f2c4d104c90f7e7648ecf0a3a393a1e4c13f0b7908a6227867704510d7608f819702fa0f2434d81b906ee3ae41849083094907260e4835c8793047408b8106858b1a2c16243bd86aa0d1c1a882b116ca4cf455542b1868e0ac41b583bd007e0a2c3098b57285a206c3f88f0321722d04a1a8b4d07f601021dec2b106d62c8a158c61300424c7c1b08849108a1fc47c593c307920ac401f861308562d5c0e5882f181e41a49aa8bf3029a07e2158c03f04422c8c5ce83d523561a6c15883bd17290f2698f88490fe20d4401f828b0c262a84a168a768437184495e821a877f212ca4d413da0e204f21dac59f1df21ffc00d43af812603f21d4c00114250e6e2418a00872f10641414393966e2b1c596438f837639921becdc51d610d5e30a861324f62f6a1a6cc3d0042210460043418002272a19dc5b323d6083c1e443278e461f22017c24f005d0c761fd85671ead0c5601780af073502c68f6871101610c2e34d83ae860f3ecc1a4835513c50c160aa936685f70c641c28e3685e738dc1bd8e4285d318f478792c523490b66363855885a319240088a2a8567147472b41db83b600ea0ebc1d70ef1071e204802e804301bc5858021161a071c57682b3161e1c4c28842b3838e2bb40378b0b0566106458142b380422c340e38aed286a2be40378b0b09de123c5848ad323522b82010c2b3161e071c576806f1616106401042b3838e4e84576402180422c0a0e3c1c7161a0acc3878021161d0ace58182b315f201bc58582d105f62c3a168c06f16160b446c28b0c85a34b9c57042b388c62c0a037c06f0e1e2c3a037c06f038e2c341a48355158a4c34324406f8c260acc5818021161a0004324806f0516206ca168ad28567294c1a9803f161901be3098f0305660d6c1af8ac505a22be4284806f0d1a2bb2168cf0327f22bb4159835f158a0b3c42a8f6f21b23c02159c6130dfa3dd4584868d059e2bb20e3c0010c920d1c9ac8ac480432b4c1689041106a3c0c7d5851905662be401091fd09de11345768fbf0a26071c58442d18ce62b82159c159208220fc3958f1915c22bb427884ad1e5d0a0e25a82b284a7016c141901a840b0814211423d9c220b4473a42379076211c85241dd8f9a1f3c781883b2149058e39180eb0da5056e1be83b4806b0da401a4091828a36fa01ac03502e23c4201ac16d006a058c25f809102b6153c0ab818882b7091c01a8163097e02447b1868704da056c11b4163806a058c96b833b048e4f9c0ee81631ec61a1c136815b0e4a) (ReplayFast.packedGroup 6 0x15619185df0e2e1a7430486810da20b7c319817b2209013600093b2807f000487c403b856a0f447cb9113022e0eec11882f08033000400c89d513ba013401d8443087a0d244e58f6f10aa3bbc76f403b8076277c00c89d500aa274402784fd13b2011401f88351e061bf41ad93f1084606fc0de84a51dbe519201fc00113ba013401f89da80ab00044ee804d13b601544228729007f00fca0a40558076277c02689db27f20182026c0010076277c00c89d513ba0154026861513b2110402789d11e260186a2289d2809f057c7cb83cb09fa059a026c9cd009a274401d804f13bd0156000803f13b9013e49789d300324eec4ea404d803210644ea403b803201ac4ea40198e1e00644e8803b2806274a01fc673139d00ee00089df09de277400c89d1139e428434582cf13b1006600089df13ba1a3401d801913bd00ee4e9862f139d006600089dd09e21a340ac850d139e27343398919046e17fc0d787d521e23e9c1ad913e802f00041834013800209aa008d2e72635003e0be816f09bd00068f880011e62004401f8017203a003c50b8a15002608844ac8a1b0076281a00bc01100023cc400b801912b2289a00cc0131e62005c14680111e6200fc0008a2113f210ac02688490fe200648ec86490b3a0ed4512404d80023cc498f809313a500662fa8f31007e0004510842b0f821fc48ec859d20c6144c31040178d36004c36d8011000200fc370801903961144026809f00e227ec4f48a3107f617d41af809313aa0aac98f8847059e28bc9e990e3047e19dc324860b002e10d420081ce809b4d64000803f13820d144f44019802601341ea8959002200049ac8a0f0022000400c835f13c50136009804d01260044000804f06be0152027c0110002013c02acebd139a47444dd404f80220d849ac8340809b004c34d801100c201c4049804d06c20d7c1a0404d88a213bc00083651d7a1fac500839b139a131434785c707f20134289810c807700040f493130c91004e01f800100223cc4515800f143e0ea433e8013097225645028fdd148e0fec2898055148603ec32484c70d86418c945933f084d004e008800f0002287c00991cf00220004a64801392b20004008800f143e004c1678a428027004400089df001e287c34d83a9002600fc5238fdd1e6228ac50283fb0dc203ec324860b002e073c01680d8802700045028a471e6228ac1fd803f146a114436e82d1139227ac33d82a3009e290c2b186930f4d0046008801323e20d1c0ec40138022004c4ac9359068e2cda009c0110026184c798828d07aa0fec215815b0081004e008803f039500464ac935900223cc4009834716a1004e145801126b2004c007803b1e620d1c59e8f0716aa184ca16881b1e060bba01dcf31068e2c7a009cf31007e0d1c5a5401180220dac0094011816e114405280b900223af4277941f0fd21fac401884b06be3efc10383fd091e0ffc2fe803a802301bc009800f0022024c5a44011802601bc05c80a5016e003c4ac824100220bb407c858507fa0d3207cc01108a203e41a88ab681f3180c1fd86dd0516086c5598371187a131402787e8817302940378013016e02e407c82b9020103e61a380b70026029403780f90572081a07cc6a9017203e40388b7081f30a2c09e40b988a23af4277941f06be1fac15c83be814b02dc009806f001e02941a3803f16be0fec2288f31075e21042629089040d029601f818080df34d4009c0b7014a004c03780b901f2040434d807103060d1c99e8b70839f042c22d821883070a2c09e809f068e081a09ec42b0c060fec36e861101f6086c311823f048220747c587bf26aa104c206814d01320e7487386e116ce4e9c22c88f103d602bc08541018c060fec36e800f180e2564605828b043608fc120947b169103e605c80130d02029405b83fb08a2003c38886970f0a208c3058d7b09d6131460287e90fe23c1c5fd8bfd0c2203e205cc013267a02dc052801300de003c38780b9068e2d2205cc0b7014a004c387848f00de1a0405c936b02020d1c5b8410187f610ac915859d222502e6305872080df003c05c806f08a2507c3f5884b09de3af408080710dee4a32080c48f0d320402037c451283e1fac42584ef26263ea4037410186b6040410191130b3a0d7c44283fe82030d8457840b988a2507c3f5884b09de1bdc340860b03d2208c7df871d24f60402009c0a5016e114400986f709de507c3f5884b0172076c8e880211f7e07a420b40b9814a004c05b8ebd007602e44ac81e926b2383201dc451283e1f9c3e787e910161f0427786f70cee4c4c1d1803b1f26095c4a488a9091e228a05cc3610041004e4ac80b9001e47c4605834700262dc205cc0b9027a00441a3935916cd04f6145861700021c440028eef027902e605c860b0e2244ea05cc351068e4d6453640a5814a0d1c9ac83f4814b02dc00791f1014a4cf401f800f017206061a38b3e817300fc4ac80b903020d1c1458613056214f42ce859f074902e601f8959017206061a38b5a817300fc30183fb068e0a2c3098ac309360d84347884922ea1f042ce939320c6081c1ce93d304b21052052c03f17f20fac01f869b12b230dc0fc814d26aa1fa43e080a5185a060c0e983a304ad029630580a4816f00fc05b80b9068e2c8205cc0b706a202e41a38a5a8173003c01f81e5239e))))) (q (q (q (ReplayFast.packedGroup 6 0xd241a98a5b025e11ac7b3803106920d4c02c801310c60d8410f8a4a825f3d9c018834906a6016420c8a5f25ce0cda095c56104510476122803280e701ec03984bb0721045e33f81230bb20b242dc903907de1b342ad90ab05b9044627784f107a1042e54881d50e91016602c8a6081ef19d43388a6481df03dc077812306aa27cc201850a820f03dc0838fbf040e1a346ce86ff01ca03bc33888e90dee072407786710d1a3efc10386990b623f6c107948f076e1a0406e84a9046e1f5423f844d078e077a083c473020e03f439181bb051d041e37284f109d603dc07284730216041c321845d08060ae4a48410b89e213ac07786810dfa081c34c85b11fb6037410784a903c2425c16581ca820f1be4231849b158503be30b80ef05f61a3408883eb020e13c408541078c2e03bc17d86ff1f7e041a088c61701de0bec34684f31bfe1bfc083c2071b3a10ca07bc61701ca21147c580f701de0bec08383eb07f6114c27984c4820f03dc42387cf01ca041c085c4630699041e833809e81ef2114394888d01cb041c07b8b2701ca2aec0ec8ccd06aa27842b6910700aa079c0da4107963e0f540ec80e515761c3c5958ccd25ce0c8c097849881ef0f543878b2b03b203dc24c887b25ce2c7c2318b2081ef03940498aba81cb1c3c59581d901ee03945918671128903de59380e516461c3c59581d906aa278407b88450e5242da07bc6091aee51ac1038243052a3f1c29a8d8701f903960ec8ccd03b203dc92f80e481ef1c3c595868f03b2081c08380f70b22474c2ce8b270be620243789174820f27841aa81d881ef1c3c1b08b2a81cb0d544f040dd8da200bc36540db84c20e849bd835304c1033e33f85b910bd032601c8ee680a306ec824807d02f605bc0be83e914ce4f6482c8421080a100402886ad0d7203dc08580e5265901468488050818b40741a88a8c81772a3423583450ff100f60a182d4807300e40d785131c7100e601c8e65006e042401e80d10a2605a201ec037025611cc002803d067e3b8428d80c91dd6064c6fa916f1c6500f601b81091c6a3ae40cc9180807300dc084869b08e61b4c36586590d02128c328867f1e0a39940c98199007a04ac0238eed1dae37d4719800507c600e405d80dd044e419201ec14502560424034907107ce0bb418b8ecd02223d343b087650ed600f47768ed71bea39f4112848c807b38bc6f680890e8900de01e81311c52045c08e8e65006e3ae408392091c5211cc0d0819b0662036a01bc1311cca3b9c09a803d1c52047c08b84731b7e48fc8388f211cfa3a1c0028eed006e012406292a11c720684a4b403d82621a6c714811f022e1a043658ee71cca04d401e82910252033c0028dd11bea0e0476681a11c721c0a01ece651dce11cca4f803d1dc104c6714811d022e047c0cb818f032a0e342398ee71dd638cc7668df51dc2146c978874d06ba3fec70b813125250e3634d847301a60a4408382c10cae19fc24e889f01b73b9c7198e1701b63b5c9e283db25450b06367833f0d950a46340838d21061b3a100c349052101e6a0b8f1e805f14340174063887e01e2017c02f0d761abc19186e502b207142b4866300c60692019c6e50066042a09bc02500520b02031c201026e17ac017815902fa14340e28f1f039a093c0314201826e17ac2f08159040104de1f2813708064d4a09bc02f0d5e04dc26a8264826f13ec287843103321b9409b828087cb00bc35783e50a92511437285ed016210c2026c04d13d20d541a6404d8692013202fc32904990006000805e810b000404242a780020a9a029c00100a5030e00080c288f30004a524031800200c223bc001224511d60008f68812b000404a447180023ef2235c001277111860008e0888b700047a24459800232b222bc001286511560009362889700048b04447800240ca21cc001206d10de0009006886700047f8443180021c92216c0011855107e00089b4883b0004621441780022c4a20ac0011595104e0008afe881f0004579440d800230d2204c0011825101e0008b4687ff000453543fd800223e21fac00111e90fae0008b5287a300045f743cb8002307a1dfc00115690ea60008be4874b0004582439b80022a9a1ccc00118610dc60008c3886af000458c434d80022d721a0c00117ed0cd60008ba2860f000460642fb80022dca177c00118910b460008c08857f000458a42bd800230fa15bc001176d0ad60008c4a856300045244289800221f2138c00110f109ae0008b6e84c3000461342598002308a12bc001188909060008a568463000455c422180022a4a10dc0011539086600089c68407000455841f9800213a20f5c001176507a60008b9883cb000456c41db800229ea0ecc0011651074e0008bae839f000450141c7800228a20dfc001143906f60008a32830700044f84181800229020b3c0011489057e0008c1882b700045d4413d80022aaa087c00117fd04360008b64820300045eb40fb80022f8207cc00117b902e60008bbe816f000454440a58002284204fc001167101c60008b7316522ce49228b6e805f3fe400086bb0d5e1b94087802f010a1c940ac81bb030d0176000805c805f51140ac862b08061b9421a917908be1174125802e80df4bec7a7828923b501561918055221901861cc845f038d0156138832100aa130414a86092429) (ReplayFast.packedGroup 6 0x4d5403287e7080e25948fa92a902aa1a2418640a3814605e476640a382ae017400982551c2237240458e4f031a04b405f918f0ee61dd40fc408b82e63b32041c0050106372412f808a813b3724045c3111bcd020e79e8e4f02fe3b3202fc67f01850166710875d1c2100d621f80d7147100360dd800d01a61d9c363800d07e6034c0a3897500120f4c13f400d806a12e402c8147001a1b1c01a84b900d2017c0028dbf010605fc1bc8ecc810709b4030d35900250166192824c806b016424c8035001a051c0d791a307aa02740728061000e411c15b4061800e0cd202cc00d028e468c04e86c7006a051c728904907de003402c80832346322436080510d9200c419180a92192022c0309090811705fc0b891c70921016602c86c7001a051c8d1904907de022c04ed13706d60cb2045c083000e0d7c135834d080e491404f40839d7e3b34762817f0816372202cc147001a1b24363864101a20164041860904723224a4782fd00a2004c191823921920a12041c36b226e41c2030c8e503f1016636486c70c8203447eb8150806b1b1c35a8709001b00340dc81991c060c2200ac03f07d50036363800d028e0dbc8388004801b06e414381470332065400a8051006a017402c82ed06e60bfc05d8e191bee38ac74481250019016691f8058806b0a1c01a836706da05b4048923f018a38647158e891cfe096c65b4015833206540a3801512ea4d6402ccf3f00250006000834501c9013e3918eb9000a0e2473281c1038609cc46640338496093c019402f81060c3a008c29d11d5001e9ac8006801f16ec1d58e48800f013c38780590692003c0088007005e018406d8b3b21960392030c06101160a3443180e4811719cc784808b16a2474c5a685f9228a43c4103868f1fb6084c560408b867a3fa2030c1cb1e122d2a017c0070022003c027870f00b20d2403080fd005e072c339808b16b63134a02820710822b0a045d1d31f8e2d5c7a58206805f03f4277828d0ce600bc8e98fc7169a4514103402f886200bc8848627055e0c8c883884101ed0186003800f009e1c3c02c834901b62cec5af8db90ce61144030843116e23fa441d87cf011617748f0408b873a119c254803983f200e2030cb3b23a64782017cac1280a2d42003c00700b20ca419582f10376022c281802185b20eea003c011001e013c3878059069206ec017806116760a3407280070bfe00840f8872324ae2cdc7cc88e9280a081c59681191579001e1a48059009e03940078061051a0fec3878b3b05c2041400382db096a0e4a003c05905c204148ea8a91009e0aec0dd802f060a003c38783490a06036407283bb03ae11040d28061166e053459d828d000e2cb2030c1bb005e00840738673005e06ec008800f009e01641a480e50bfe41040108f99107a20ec41a8723040e1f043e78f0324be027478484eb00c102765a88b4d02161712030c5ff0ce6114418e402f8376022a010d0c51cc900461bb837906f6003c027870f00b200440108005086200bc0fc8e3c805f18241ad81b7037209cc01783230612090c13e943104de0f9c051402f83f23a3a010c01106ee013c387805900420184017809d1cb205f475c402f80c20164387804f002200841ad800f0d020d54194832300d202a40fc80c103a23c5446b802f1be90306121828481531a642da908f0d950186387804f002200841bd800f03f23992010c295086100461bb837b001e013c3878059069206ec04583051cca391c39181bb01160d6c19186c503924c6c2c880e706c200447318ac900422afc2cf84ff23ea0cec103402f86223742007c04f0e1e0164030837b06f20ddc231802f06b610c4002829301520564185800f0612511483b9082801f236c0f98e4b013a003a054c56d069d00be37280c1005e236c05440c1852a0012030c04f0e1e01641a48061018203c48e98b67020e2d7ca0580e701de2d22083c34900b21c3c0278061018203c48e98b670bf21b9434091c310761f3c072906716921e542f28f190a0e1a6c2d3824502ba122c09d40f1818219cc027806100b20d2407285ff1f32081ca4786990dca1e542f283c70239030602780610e1e01641a48b3b23a62ccc92b80e5020e3e749028b2c815307cc2854061809e016407880c106520cac19181591fa6197c22e812f03ce018401980a9230904bea22908300b60c04a42400f9cb2003c02892c08183236c0f980c102b2143497f81c51efe0e7c9609117020a39441fb82528183236c0f984e3018103de83592d081e3013c3878059010a10c401788db03e6030627d8164809f0d541a480f113d2118c1a48355009e27bc00b86730e1e27cc2f9820125ce030437540f186aa0d2402789ef002e1c3c4f9887b1fd203068af88351e064c7c07b404f8e1e0d241aa89f3002e03048af89e1210220d478180f113d2110402782e501ef024c00c40f1802e0d24060915f28060d241aa870f13e60804317868b0d1e081c6ce801881830d241aa870f13e64b9c4f380c113d203c42718723071d03c61a483550e1e27cc97389e7018227a427181af0e465072060c70f06920d544f9868d0ce613c448c81dd06f64f04878839d0bb217ba02cc34906a6016407283fb025e1da4009870f0062184c078908709d613bc52f8a63012606ec52583610936501442480f70c1a011421480c0825f)) (q (ReplayFast.packedGroup 6 0x6ec02983bb097e03a2029c4ff00890086003801783b20dd41ad868103ba184c1b4836f030610542fb828b0d1e481c8ba8849109a16743f8872d278610a400b802101b613fc0228053035e0f62010c36903ba184c0c1835b06de105490388490fe24f0c1cb834d0856039200bc1d906d20dd40ee840700e206ec00b802109c60782038c071069900861b481d9080e0dd40ee861303060d6c1b78415240e21243f893c30852005c2818555004212fc0eb81b703c30fac75180e483bf13cc1f541dd86d20bea0ecc37506b6001c0da836f03b207741a381bd0856073a0eec1dd0c260d1c00c920710921fc4230862283b30dd40da800706de0d6c0ec8159024107761a382b0824314349128fd3080623947bf81670102117c09081a483b30a2c0e2c2b1037a02940e38ebd039d06d61a38007036a118c0e341b5836a0d6c28c800706ea0ac41388289038a0aac903884d0e5a029430981d9063240141c58059039d0766158920710921fc430981d90b3a118430f41d985621a0402981c9837e3a8c0e741c5814a0d6c158836f0032481c4228f8b108e1e3c15582870c260e0c0dd9005144604240fe81b7007e07240a681c4839320b411f827e838b120c6d38a3e836f06ec0ac84fb034906d61b7801883370e7407b4127848e43042c68fa280b317d434783611eee211c3c788490fe2184c1c381270c4645d41f0842f042e1dda01ac03500b1013e027805880c7018c02c40cf819e0162008c01100b1045e08b805880ab015402c40718c2e01c2037c06f00b1063e1748058810f185c04340858c2e02120bfc617041505f6193805882c7058c02c417b85ae01620bcc2cb00b105de153805880a7185c029417385fa01620b8c6170559008e011805882df185c23c416d9c260162001c00300b105ae20c805882d318a402c41678c2e37620b2d14900b1057630b8e5c82ab178c02c4151852e01620a3d21500b1051630b87668277185c90d413585b60162099c2c900b104c61e18058825f09cc02c412da91e0162092cf4f00b1048e97d8058823b509402c4119a3a60162089c50b00b1042e0b58058820f136402c40ff9b3a016207ecfc700b103ee800805881ef176402c40f1a3620162077d01900b103b67ed805881d7048c02c40e79f9e016206fc5b900b1036e30b843081af16c402c40d58e460162069c63300b103463048058818b181402c40c38b7e0162060c29500b102fe31b80588177111402c40b188820162053c44900b1028e3208058813b17c416240918e3211d2034c41900d100be34e802e811709a418f407b82b20c2a02cc00700b20d6c04e840d00f6096405182b501f63af40f54059812209ac04e808b00b2028c15a843106be144c76740a3a7420162048c0590a26016404e8091274210c2048c05906d60afc045851501220ad204ec0a304d6016404e8719056a0f1404584ff06d60da415f83611d95028e02c809d0e320ad41af808b00f609641d882bf0fca21147c581eb147e03ea04ec28300b102461b083691d9d022e02c809300b201ec12c80b1056a115c27582bf0d1e022c1df82a3037600ec12b85631aee211c4b280fa811702c415a82bf06c201ec22b8059096a1a6c12c84eb0d02022c13581bb008a00ec21e844303d6095c184829900a6059c2ce914f10120edc0fe92e30492109c3f680ed00cd022e053805880f7500c02cc05900f6056412c407b80f60b44279808a80f7022c0488259013a09ac02c814d00f60afc168835f06720a841528347077e059c191910720d6075407d82bd169e07aa04ec15700b102460ac805980b2022e05882b480b30b4404584f100b21bdc28c843100f60afc04882590a1a0dbc767409181160b4402c834303d5022e03d82bf06de519c206405980f60d7c02c407ba6b20b4405882b504d60d8c0f5807b081a0d0c12c808b108e1f54278869501f63bd41db88e481170ad420684f11f9209aa03dc1eb01620b4415a807b04d60d8c34a846304b24f4407d407b89e6118c12c4069896a037a032c231016e086c81381da80b7167c2164059857e3e941354029869a0d7c1b8401f803e05dc766401f8116007c1618e111d9a05e46e4805900b600a4710405b9c9e02fc0ce8ecf1bce07fc76283f307da3b241ef8ebf08ca03fa02ccecd02f2372470880830116393c1c28eaf04720164710819d02263b3c6f380d503fe3b1202ccecd02f23724708801f058600a645f87531fee487c6f3401f803e055c034401f9c9e0e14757801f0282019200fc0831c9e0e1475782391ad200b4014825100ba016c03d8bd9236a0bb434e809108d6007c25c809c803f3b241ef801f033a3b341f681771d7e3844232805881231a7411c807b236a12f40758087041a494a02dc25100ba00a401680831c9e0e1475782391ad2016c048800902920cb48da869d1f22027636081328123140c1dc405b84a2004c12280831c9e0e1475782391ad211ac04883df003e035402d841b0bc63e6a048c25108d6020c72783851d5e08e46b48009029247e48da8485224101a6009825502e20272032c1570026384404180a3047a0b34119826903ee3abc032806901221a742be40658106055c00980a3047a099c0c6834500ba03940fc808302ae004c051823d04ce063470882cd1d5e08cc003805d068a0fac163814d1ace3f64005809f0062) (q (ReplayFast.packedGroup 6 0x1c38782b100820bec010806a8083001c197800e8063001c020832f0062003a01bcebd000100c602a804106be1c3c28c800700620d1c0e2403180aa01041af870f0a32036c00d8007000207e42158ebd248a3b841e88081006e0fcc14d8e23027600c202ac0410e1e146406d801b000e056428693d91fa63c6417586570cbe00041a39245037e242c05e94450002491428c808119c201d42c1810f07463b6476982c105650106387801b000e4d6417d804108060282020d359000e0fac02a82550e1e0bec28c80db00020fec02040558e1e001c9ac82fb0a32060c009805510363c0c85c931f080e10542b6884100bd0156145861300a902d62288394814305647bf8001248a101a020c5f507d60d34277842b158e010420387c10a264db41888df6810f4d641ff401b800e006c05b9359068a027a00dc0871216006c14681590a1a4f647e980bd1e32117c3f682bb026e0c0c738401b810e001c010809f0e1e0ea41af80a1039606ec281801b10363c0c9fc86fd017200ec07c401b80020fec2fa850303761c3c1d48021013e1b7c00d93d3016a03e4424803b27f202e200dc00107f617d438783a90c2608fc887810100362b1c05c401b8a0606ec01d805301f210a400d40b5800217d43098f390202177407085908143130c1d4835f0c261b7c28c84ef0e020d9406d88450fd600040fc823b0bea0fec6d180ca810f001c0108067813e0d1c052405f875e526a010d30d00410156a1680008043008489b404381b205c415d403183ae0622017c02f060e003c00083a90956113c7e986570cbe03742ce80df112a1072017c30700ce0c1c000826120ba3eac3f984ed0a3214940d781f905bd003e387802f006201540218307001e017a033c4ab0751017e000851904c2017c34e80db0d96167415c8f8905dd017e340805e80ab500c387802f0a32036c0188054806f00042158519006e3b8408483a70a26059c71c40558a3207e40644031800200bc21585190e1e015401881b901b6021a018c0550e1e4fac0218051223a00c202ac055005e1c3c28c80da80ab1c3c03383a9005e12e425d84a90002107c17d8031058611641a380a10d920c242c880b5015610749d5805507461f4472b8dcd1db611a40d885a31e9102861808ffc810f07e40a28ee080cf1c3c017851901b6010c01785190e1e00c419091510c4d0156401841d1df21674889847080871c3c183804302b200bc28c812080870004017870f04c2010c1d4402f8e1e0dc40178067029a0284281870f06ae0c1c34a82fb012a0aac2318261037600041d480910aea0154043801f0cf6107425f84bd03de0c0479f823107ae07440f140678e1e0bec01783710376019c04881030a060692081c357072e0c1c34a846304c20ea422882ab03761b7c00081a1010e076425484bd00561e641d6841d068a08c42ee81b480cf1c3c03340a181220e5a017c70f06e2039415780a106de06ec0a985030356081408a843d08860bc4104802e81cb1c3c01840a186de019ea33837080ab19dc2ba4001800e000438782b6801f056428682b92085000600380010206073c986800f0206073c000805503ca0d8434780e50232056c03386ff108e004424c812b07a9004612180d1018209bc0f690b300220c4c6198681026203b406b83090141019e033833509de13c40fb41038206000402a81e506c2019c19a91ab21ee07a40a6909b07a900069ac8000801f003c9ac80e480ab0dac0728055068a076a02ac055039e4afc081c34701c90156191869d00ce0abc19a906b0576447446d815b01ea0f5433b805503d2049c22880e506be0d943f587d308de0e74277890b08a2040c262868d0d160fe424c831503a5040e2288067066a428c3e685d70932047c289890b061901562b6935b02060152033c13503ca07c424c846303d206ec0fd80e500ce076c152835f03fe4da2033c13503ca0dbc15791cb09ae452c80f811b0412140c1788067084507ee09a836b03c907c609a83b103c904d609a81fb020504d609a816b093104d61b0846303d204d40ab81ff0556039209ac135039e0d1c0fd80e4826b04d4309820b03e2076a105c31b05460d84802810908c606ec0f48503034a07fe0a68157067203920f8c1f1039e0d1c072802121c107c6985810381ca003e1978007068e00040e7810303fe18340f89365001e50041808201820a0cac17041ff83ca4c7c42288470d1e0aac1ea815b0ac219dc095932303ef126403d81e882070cbc000835f000e1bdc88e9107020607540f8845502b607dc2ce859f2716189c0e980db010a153c182821083ef0f542bb87fd1e06201c1ac8f7703a61a341f841f3a6b2027a005c00b03f1028636880a11f1904de016813683d7067c21d4169a20e0c8c340885f019e520419182af26ee0152079c22d0da60b9c06f80f302d104d606a80b10a0625c409a40238046030c0a8405b80b60e620f3c0c11e7d07760e0812f02c507669ae83b883af06dc6fa8dd109b60c420dbc15903f1012602480471c3505fe1fd841082e310f4221830881d3145c28182de80d70954030401f80260084035800700e2007c04a8ec500260084038809502e23b3200fc013037610a40bf806b00e2004c01080951ad2393c3408385003e3abc35a8663034501c601082fb03061054309849b10921fc49e184290a06) (ReplayFast.packedGroup 6 0x412401083a323c61b52010c347021900360048e512346003c00680c1004202b41e790a9080a1082010ce512346003c06080ad011a009c202802104f603b45a18421011e02fc0754021835a068c828807d0841003600481f91ca2003c006802101ee04cc1f78a6700fe2672010c021001207e472891a3001a00c401d807d007a267201dc009275607e40008e51234600141be806d007600fc1bf8898807f064c10e403b834601440c540319ca2468c1e790a9084a06740cb8188804300248d181f9004201f401e818c8043003c13d80ed04f207e401084c120920f340a185c1030d008613c827b03f20fa421285c103320622006c00f01810026007817901aa06ec08e40058d8e003c0a486c9000a028c0b28239001205e47288c890841002600786c9000a028c11c803101ee03ac36086b50042052400680012122033417c92eb1912061c2af83230cc63b847768ed71cca39f4714804b018e01da002c031001e03ac36086b50292003436483f300ea002426080050a32042c1928329045e08d47768ed71cca198c2cd803a8043003c0a4800d0d9200c401083f300ea002426080050a32042c1928329045e08d47768ed71cca3ab40a0803b809238041ee8dfb02c10086018800f004205e40db40318d6a003c0a483ef0982045c9d54021801e1b24051816502e603ac0009091019a0554046401f86ea03c200dc1c303b9006606184bd02c5005e77c8000801f003c9ac803f00621c3c003803b002e0e6c1ff822108c60d7c02d821a802f00ec01080170062006c003804306be00641a0805f0062001c1a0868d1eee21243f880210c26102400085f5095a188a00cc35f08c600641e880010d1a3ddc4248803108e17d48ba859d0b22007c350812b03aa441c20940198376118c1af861300023a8c0228f7500320ae422340458bea212442388450f821fc43e78f8b126a4d542ce814d0b22038c0874043869a101c23181e0807700fc00b8031000e00ec1ff8053069900ee003803f0042005c1af8513008e010c0dd803b0002080c2fa868b013a45d409e859d0c1a392434d84b501360112021c0470a26005c48581bb0d3612d40218044808f00c4289835f000e00fc01080170e1e036c1cd8073000a011c02c83990d1602742168591000216741314059a22604a485740478bce17ac94f842d013a0b3c1cc403f802e0b0c01f8f6300ba005c01f8f63000e011c02ac34507d5011e00d8017007e3d8c00380011d46024c020c345080d00fe01f800726b20d1420a403f8c260084018801b263e0d8418d82a3108e2134802878b0e5a011c169838b00b20002010c00f0e1e00fc231843900824d64010801b000e015420a83eb07fe4c7c34782a308a219ec42390e30f1e1f8c1038c73021a07f49a44055a6b2001c0208433007e118c010870f068a01941c3805480cb086c110805b89e6019202ac021000e01041a28241263e21147c58849003600fc231821b0c261c3c21c81bb00d200042fa83fb26aa33dc9ff403fa6b20084018846a801f4d64003800e8043001c010800f007e211c98f8031008210cc1d286fd08c6105c16780188083005c1218287295d00fe01f8021050e00c438780070082036c014836f01050106143803f03760dbc19182f2807f1ebc01f8017050e00c40039401008210b408780538376014c25a869b00d205c418282bb01b101060038017050e0004a00868100621c3c00d83a31df21a846bc859d0c3607541369199013202ac02081bb11ae036c02d805504e901062ce8021000e005c007940108aa000434080310e1e010406d805b1ffa015605483088083118c2818423087a010498f88490f8205fc1e8803b07950106340840f061212d459a403f80420a1c003800f0042001c219868d1eee21147c586db0036113c23987cf0f5e005c0189401000240fc00f85610cee0e8c350882703aa0a841368f1f11ae01e40ba80f5027211b425480e90349007e216846302bd005e387801b000e007c0b780db08c606ec00b8053007e01041a3836b0e1e006c00f816f000e036c23181bb002e014c03540418e1e007c06d8503000e007c38780db0376005c02983bb0d721ab402a83470082101c37383c880ab007c00b870f01b606ec1dd86ad0d7212a4003801b02de118c0298019108e1f54227868d068e010408483c909021b9c0ef4041800e007c38780db03760d1c0d3807100250066309931f00a9005e387801f01b6118c00d816f0c26001c2148539002e4f0c40d8f03263e00640208055882635642074041800e1c3c00d816f0c26036c23184292786206c781834706d60fac6ac8406803310a430993c310363c0c98f834700320da41b78414803306ec1d8841502ae06a200bc01f0e1e036c29c854b085206ec231801b02de184c0428007038e114402081bf0d3600ec221843d000206041da83bd0cfe057402a80190432005c18488d080ab0d8402a40198cf61a2c36d8f75108e44e41a2801906d6060a02ac3b100310106231805f038d00fe0e481c6803f010402a803f065e00c4026832f072e007a01fc32f0036001c043808108c6001c01f408780620132040c3b1068e072202ac00700621c3c00d805500260d340388463076201ae1f5840700bf3a8c000405580420dac1b48f01010e0a84035867b037a0064231931f0d1e0d847d081c68083)))) (q (q (ReplayFast.packedGroup 5 0xcca488107004a0ccc13f80bd1e860aa404b4017802e00860038026802f003c01080d701be1674003935902be0f2c1f586150d160d7c7ba88491006005c146402180621b14361800726b2008400782bb01aa007c0008169001e0134438801100b1008600780df26b20354003859d003e13bc000803b068e0084442809e8063018400780d726b2001c0188d0d040500c600780d5003e1674069803109de3efc424880b105607f479f4031a6b2001c02a821a805f4d641f54027807e003c01380f7018204640b68f7b1ed60392013d35901ca003c018803f261a01240138091003e004401740278096012401f8027007a003c09281230002167404c8940804f003c01f930d01d6012402180270cc219b41328112804f003c025803f004e19dc018804705561b7c34085610b4e011434a83b301ea3964195806e807f00fc1a39359008500c60248031277a00c4231801f00a200be004802e80a3500c018c051065e039401891cf008901461b58042806311cc004800f0062007c06a80508063017c00784730cf619dc018804b06460024067405f801e00f427684ab000241e47e1819b0095016e2f4824f039a02bc32a40598986112c22880b880a706ec0fc404d88660134021403b8e1e00ea017c70f005d01463878176809b1c3c04a404b8e1e1072024c70f0751011e3878356808b1c3c18340438e1e0bea01fc70f056100f6387826080631c3c118402d81ce004a015c1f91dd500a607f8206804f0e8c00040258dca03141118434803f003c9ac801f004a473c008804c804b001c387801f0d02072c007935906e20d341a08025074a00a400480270d32035c06e845b1f9100a60079359069a007c0e58847025610b41a381190379009e01280271e2a003c9ac81e70099009e0079359069a0d1c0de80d1018209da012c70f001e4d640148371003e072c1b780ff22960e640fe88090b3a00249c5401fa6b211aa001c1590a1a000a006c0d101f603bc097817a8013002400684030a1a524c2609049027e50f2006c009001e00140fc800d004a03440a384c12092050c00f80f721e64a2c0c388d1033e109a00fc009001a003c01280d1028e41240fc8001003e00149d5910306b6009c1d1829e804f10b420e8ebd02bd0096006800903f24d648d1800f003e009401380f7026605b4953928b14ce1f5c03e802b005a04b417a8185033e07ac8364027807607e400093ab004e00c201dc183038a0d7c158403180420e8c6e58e9b04ba39e2013c1f51e86092c13f4025801a00240fc800126b239448d1800f003e00140568027004a093c953827f050203dc7a1835b06de071410a80d70782) (ReplayFast.packedGroup 4 0x1c00080030042007c00483d101723af41af9359080d002600080030042007c004828d06860d7c0f940098042000c00f811103f20004255800d00123b9400990c31d8e06cc0cf81a11c6238946488df080270d7c017400d801e0084346801f06863e141af80250c2a4d64014400b800e002c0018027003e00c40068111005500362548039003d002e00980310016000c00f8027001a13bc00e400d801e3ba425d800d00c1004e01880230026002c0018027003e044411083d11d9e0dbc20791d1017100c6011800b0a2608849ac8040805b0d1410d4025a6b20132011c0010006007c01380130686002c00ec21b26b20152009c00b001e0d6c9ac802c8017007c00180130016003c039933d004e00942898035002a13bc0a8801c8017003c009933d0006009c00f8111004a00c40118063293e002c51c4023801e44243698023020a052c019850103423aea019c00f0da603ac00f80f30c6a11dca4f40318012019a012c00f01d60034100832b11b6022c7fe40138006014c013801f002600947668191033206547198eeb1c5237d4278917d00ae3242012c02706b60d7c89b83ea802713bc7758193032e06646fa8e331c523b34044835f197e48040594003801e000c9ac8013001e3f4c22e865f0cda14340ac93d908064c0c00186e5244a)) (q (ReplayFast.packedGroup 3 0x1a04001800b000215b419182af002e217c72c82e3001e12e425d869b02a2016c008800d0625004600784bb09720544115827e801b003c05d818e8003003c001800900f60004026800d01fa008400f803b002a3af41fd809f0b9e03e2006c00f001200440014009804200341af80090126000a004c00d000e002400983450481004e009831b0042007400f4013803e008427787e5108e1e3c347843705ee07f4009801d806e02da009c00f0ba20d2c0f380a4801b003c00f800700ba0fac010800d000e000c0498024801b13bc1ff83fd07ea000c1b287eb01fa081c04f868b016a19ec87e8b6b029d002602e802c8007) (q (ReplayFast.packedGroup 1 0xc00c8007000a05e40a8804e800f003c0008163000e029c09740078002003c00d817c8007000425f80010382000400780b102f900069ac80070012) (ReplayFast.packedGroup 0 0x1e00040b58001001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33654 : (runProg 6 (evenMask 217) (s33654,get4 s33654 0) p33654).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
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
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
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
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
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
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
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
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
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
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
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
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 43] [60] 0 0 (by decide))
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
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h46 h64 h78 h79 h87 h96 h102 h103 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u71 := (R u103 (R u87 (R u79 Z327 79) 87) 103)
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u94 := (R u30 Z1500 30)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u117 (R u103 (R u87 Z2848 87) 103) 117)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33654 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3778,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z938 u23 23),(R Z5134 u102 102),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5806,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2762 53),Z7087,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z175,Z4186,Z175,Z175⟩,⟨(R (R u87 (R Z1179 u71 71) 87) u119 119),(R Z5374 u106 106),(R (R u87 (R Z1179 u71 71) 87) u119 119),(R (R u87 (R Z1179 u71 71) 87) u119 119)⟩,⟨Z2212,(R Z6054 u71 71),Z2212,Z2212⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7577 u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u78 Z467 78),Z4419,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1373,Z5487,Z1373,Z1373⟩,⟨(R u103 Z2435 103),(R Z6348 u64 64),(R u103 Z2435 103),(R u103 Z2435 103)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u78 Z696 78),Z4652,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u32 Z1614 32),(R (R Z5670 u102 102) u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2610,Z6642,Z2610,Z2610⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z982 4),Z5165,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R u103 (R Z2026 u71 71) 103) u119 119),Z5831,(R (R u103 (R Z2026 u71 71) 103) u119 119),(R (R u103 (R Z2026 u71 71) 103) u119 119)⟩,⟨Z2882,(R Z7264 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R Z253 u14 14),Z4292,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1235,Z5397,Z1235,Z1235⟩,⟨Z2238,Z6122,Z2238,Z2238⟩,⟨(R u121 Z3037 121),(R Z7677 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z543,(R Z4509 u102 102),Z543,Z543⟩,⟨Z1423,(R Z5525 u102 102),Z1423,Z1423⟩,⟨Z2472,Z6418,Z2472,Z2472⟩,Z3304⟩,⟨⟨(R u79 Z750 79),Z4702,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1723,(R Z5689 u102 102),Z1723,Z1723⟩,⟨Z2678,(R Z6694 u46 46),Z2678,Z2678⟩,Z3614⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3880,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1032 53),Z5185,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z2064 103),Z5859,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R Z2910 u119 119),(R Z7433 u64 64),(R Z2910 u119 119),(R Z2910 u119 119)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4324 u102 102),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1282,Z5423,Z1282,Z1282⟩,⟨(R Z2290 u106 106),Z6202,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 Z3094 124),(R Z7778 u46 46),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4582 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1498 u94 94),Z5553,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2492,(R Z6489 u64 64),Z2492,Z2492⟩,Z3375⟩,⟨⟨(R u78 Z797 78),Z5081,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u103 Z1797 103),(R Z5760 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u124 Z2710 124),(R Z6805 u64 64),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4143 u102 102),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u30 Z1093 30),Z5332,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R Z2131 u106 106),Z5998,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2938 121),(R Z7482 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4392,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1335 u94 94),(R Z5467 u106 106),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2347,Z6286,Z2347,Z2347⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7839 u46 46) u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4618,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1560 32),Z5572,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6586 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3424⟩,⟨⟨Z888,(R Z5103 u102 102),Z888,Z888⟩,⟨(R u4 Z1837 4),(R Z5784 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2741 117),(R (R Z6981 u64 64) u71 71),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3787,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u87 Z948 87),(R Z5149 u106 106),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u117 Z1917 117),Z5812,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2783 117),Z7122,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4266 u102 102),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1195,(R Z5380 u106 106),Z1195,Z1195⟩,⟨Z2220,(R Z6078 u71 71),Z2220,Z2220⟩,⟨Z2999,(R Z7631 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z493,(R Z4480 u102 102),Z493,Z493⟩,⟨Z1386,Z5494,Z1386,Z1386⟩,⟨(R u79 Z2440 79),Z6370,(R u79 Z2440 79),(R u79 Z2440 79)⟩,(R Z3259 u119 119)⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4670,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u32 Z1623 32),(R Z5674 u102 102),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2632,Z6654,Z2632,Z2632⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3839,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z990 4),Z5170,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2030,Z5839,Z2030,Z2030⟩,⟨Z2898,(R (R Z7289 u46 46) u64 64),Z2898,Z2898⟩⟩,⟨⟨(R u78 Z262 78),Z4299,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u57 Z1245 57),Z5402,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2242,Z6140,Z2242,Z2242⟩,⟨(R u121 Z3041 121),(R Z7686 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4554 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u124 Z1435 124),(R Z5530 u102 102),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6434 u46 46),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3331⟩,⟨⟨(R u79 (R Z755 u71 71) 79),Z4714,(R u79 (R Z755 u71 71) 79),(R u79 (R Z755 u71 71) 79)⟩,⟨Z1736,(R Z5696 u102 102),Z1736,Z1736⟩,⟨(R Z2691 u60 60),Z6702,(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3629⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3884,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1059 117),Z5192,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2076,Z5868,Z2076,Z2076⟩,⟨(R u57 Z2920 57),Z7441,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4350,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1296,Z5427,Z1296,Z1296⟩,⟨(R Z2319 u46 46),Z6222,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u124 Z3098 124),(R Z7790 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u68 Z592 68),Z4590,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z5558,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2496,Z6502,Z2496,Z2496⟩,Z3382⟩,⟨⟨(R u1 Z828 1),Z5087,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1805,(R Z5766 u106 106),Z1805,Z1805⟩,⟨(R u53 Z2725 53),(R Z6855 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4158,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1115,Z5336,Z1115,Z1115⟩,⟨(R Z2158 u46 46),Z6010,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2942 121),Z7504,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4401,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1339 u94 94),Z5473,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2395 u102 102) u106 106),Z6302,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3158,(R Z7847 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u79 Z639 79),Z4626,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u87 (R u79 Z1593 79) 87),Z5577,(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6600 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3441⟩,⟨⟨Z897,Z5108,Z897,Z897⟩,⟨(R u68 Z1853 68),Z5790,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2750 117),(R (R Z7015 u64 64) u71 71),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,(R Z5155 u106 106),Z958,Z958⟩,⟨Z1947,Z5819,Z1947,Z1947⟩,⟨(R u53 Z2807 53),(R Z7144 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4276 u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u87 Z1209 87),Z5386,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2225,(R Z6094 u71 71),Z2225,Z2225⟩,⟨(R u57 Z3013 57),Z7640,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4488 u102 102),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1390,Z5499,Z1390,Z1390⟩,⟨(R u103 Z2444 103),Z6382,(R u103 Z2444 103),(R u103 Z2444 103)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u79 Z734 79),Z4676,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u65 Z1689 65),(R Z5679 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,(R Z6670 u64 64),Z2649,Z2649⟩,Z3581⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨(R u68 Z1006 68),Z5174,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2047,Z5845,Z2047,Z2047⟩,⟨Z2902,(R Z7388 u46 46),Z2902,Z2902⟩⟩,⟨⟨(R (R (R Z306 u15 15) u23 23) u39 39),Z4309,(R (R (R Z306 u15 15) u23 23) u39 39),(R (R (R Z306 u15 15) u23 23) u39 39)⟩,⟨(R u121 Z1268 121),Z5410,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2267 u60 60),(R Z6154 u46 46),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3086 124),(R Z7708 u46 46),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4559 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u30 Z1450 30),(R Z5544 u106 106),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2484,Z6450,Z2484,Z2484⟩,Z3351⟩,⟨⟨(R u32 Z777 32),Z4729,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R Z1762 u106 106),(R Z5701 u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u124 Z2697 124),(R Z6716 u71 71),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3914,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),Z5320,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2089 57),Z5962,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2930 121),Z7461,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4374 u102 102),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u30 Z1305 30),(R Z5445 u102 102),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2326,Z6238,Z2326,Z2326⟩,⟨(R u124 Z3102 124),(R Z7802 u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4598,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 (R u30 Z1511 30) 32),Z5562,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨Z2500,(R Z6518 u46 46),Z2500,Z2500⟩,Z3390⟩,⟨⟨(R u65 Z851 65),Z5093,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1822 4),(R Z5772 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2731 53),(R (R Z6880 u46 46) u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4168,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1125,(R Z5354 u102 102),Z1125,Z1125⟩,⟨(R Z2162 u46 46),(R Z6026 u64 64),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2951 57),Z7514,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4406,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1347,Z5477,Z1347,Z1347⟩,⟨Z2407,Z6322,Z2407,Z2407⟩,(R Z3207 u94 94)⟩,⟨⟨(R u78 Z680 78),Z4634,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u87 Z1597 87),Z5583,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2560,Z6611,Z2560,Z2560⟩,Z3469⟩,⟨⟨Z908,Z5113,Z908,Z908⟩,⟨(R u68 Z1860 68),Z5795,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2754 53),(R (R Z7027 u46 46) u71 71),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z973 4),Z5159,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z2004 103),Z5826,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2865,(R Z7171 u64 64),Z2865,Z2865⟩⟩,⟨⟨Z228,Z4286,Z228,Z228⟩,⟨(R u87 Z1218 87),Z5391,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2234,Z6106,Z2234,Z2234⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7661,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z529,(R Z4498 u102 102),Z529,Z529⟩,⟨Z1394,Z5508,Z1394,Z1394⟩,⟨Z2454,(R Z6398 u64 64),Z2454,Z2454⟩,(R u124 Z3296 124)⟩,⟨⟨(R u79 Z741 79),Z4690,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u65 Z1703 65),(R Z5685 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2663,Z6682,Z2663,Z2663⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3875,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),Z5179,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2055 u39 39),Z5852,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2906 u119 119),Z7425,(R Z2906 u119 119),(R Z2906 u119 119)⟩⟩,⟨⟨(R u4 Z339 4),Z4314,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1276 121),Z5417,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u124 Z2276 124),Z6174,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3090 124),(R (R Z7729 u46 46) u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4567 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1473,(R Z5549 u106 106),Z1473,Z1473⟩,⟨Z2488,Z6474,Z2488,Z2488⟩,Z3357⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z5074,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R Z1787 u39 39),(R Z5754 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u124 Z2703 124),Z6742,(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3649⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4134,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u30 Z1084 30),Z5326,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u121 Z2123 121),Z5978,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2934 121),Z7472,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4384 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1322,(R Z5452 u102 102),Z1322,Z1322⟩,⟨Z2342,Z6262,Z2342,Z2342⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7816 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4606,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u30 (R Z1525 u14 14) 30),Z5567,(R u30 (R Z1525 u14 14) 30),(R u30 (R Z1525 u14 14) 30)⟩,⟨Z2504,(R Z6532 u64 64),Z2504,Z2504⟩,Z3417⟩,⟨⟨Z877,Z5097,Z877,Z877⟩,⟨(R u4 Z1831 4),(R Z5778 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2736 53),(R Z6940 u71 71),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4181,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1157 87),(R Z5359 u102 102),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2196,(R Z6038 u71 71),Z2196,Z2196⟩,⟨(R u57 Z2955 57),(R Z7542 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4415,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1364,Z5482,Z1364,Z1364⟩,⟨(R u103 Z2429 103),(R Z6334 u46 46),(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3231⟩,⟨⟨(R u78 Z687 78),Z4646,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R (R Z5665 u102 102) u106 106),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2585,(R Z6626 u64 64),Z2585,Z2585⟩,Z3488⟩,⟨⟨Z915,(R Z5130 u102 102),Z915,Z915⟩,⟨Z1871,Z5801,Z1871,Z1871⟩,⟨(R u53 Z2758 53),(R (R Z7036 u64 64) u71 71),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3780,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z940 u23 23),(R Z5136 u102 102),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5807,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2763 53),Z7089,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z176 1),Z4188,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R u87 (R Z1180 u71 71) 87) u119 119),(R Z5375 u106 106),(R (R u87 (R Z1180 u71 71) 87) u119 119),(R (R u87 (R Z1180 u71 71) 87) u119 119)⟩,⟨Z2213,(R Z6058 u71 71),Z2213,Z2213⟩,⟨(R u121 Z2977 121),(R Z7611 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4420,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1375,Z5488,Z1375,Z1375⟩,⟨(R u103 (R u79 Z2436 79) 103),Z6350,(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩,Z3237⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4660,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R (R Z5671 u102 102) u106 106),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2611,Z6646,Z2611,Z2611⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3833,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z984 4),Z5166,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R u103 (R Z2027 u71 71) 103) u119 119),Z5833,(R (R u103 (R Z2027 u71 71) 103) u119 119),(R (R u103 (R Z2027 u71 71) 103) u119 119)⟩,⟨(R Z2883 u64 64),(R Z7274 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z254 u14 14),Z4295,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u57 Z1239 57),Z5398,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2239,Z6126,Z2239,Z2239⟩,⟨(R u121 Z3038 121),(R Z7678 u46 46),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z546,(R Z4510 u102 102),Z546,Z546⟩,⟨(R u124 Z1424 124),(R Z5526 u102 102),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6422,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,(R u124 Z3307 124)⟩,⟨⟨(R u79 (R Z752 u71 71) 79),Z4704,(R u79 (R Z752 u71 71) 79),(R u79 (R Z752 u71 71) 79)⟩,⟨Z1729,(R Z5691 u102 102),Z1729,Z1729⟩,⟨Z2679,(R (R Z6697 u46 46) u64 64),Z2679,Z2679⟩,Z3619⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5186,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u103 Z2065 103),Z5862,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u57 Z2914 57),Z7435,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4334,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1288,Z5424,Z1288,Z1288⟩,⟨Z2295,Z6206,Z2295,Z2295⟩,⟨(R u124 Z3095 124),(R Z7783 u46 46),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4584 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1499,Z5554,Z1499,Z1499⟩,⟨Z2493,(R Z6490 u64 64),Z2493,Z2493⟩,Z3376⟩,⟨⟨(R u78 Z799 78),Z5082,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1799,(R Z5761 u106 106),Z1799,Z1799⟩,⟨Z2715,(R Z6828 u64 64),Z2715,Z2715⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4150 u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1103,Z5333,Z1103,Z1103⟩,⟨Z2145,Z6000,Z2145,Z2145⟩,⟨(R u121 Z2939 121),(R Z7484 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4396,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1336 u94 94),(R Z5469 u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u78 Z2378 78),(R Z6290 u64 64),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7841 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4620,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1566,Z5573,Z1566,Z1566⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6590,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3425⟩,⟨⟨Z889,(R Z5105 u106 106),Z889,Z889⟩,⟨(R u4 Z1838 4),(R Z5785 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2747 117),(R (R Z6991 u64 64) u71 71),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3789,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 Z950 87),(R Z5150 u106 106),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1937,Z5813,Z1937,Z1937⟩,⟨(R u117 Z2784 117),Z7123,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z192 1),(R Z4268 u102 102),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u32 Z1197 32),(R Z5381 u106 106),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2221,(R Z6082 u71 71),Z2221,Z2221⟩,⟨(R u57 Z3010 57),Z7634,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4482 u102 102),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1387,Z5495,Z1387,Z1387⟩,⟨(R u103 Z2441 103),Z6372,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3260⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4671,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5675 u102 102),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2634,(R Z6658 u46 46),Z2634,Z2634⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3840,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),Z5171,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2044,Z5841,Z2044,Z2044⟩,⟨Z2899,(R Z7291 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u78 Z268 78),Z4300,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u57 Z1248 57),Z5406,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2243,Z6142,Z2243,Z2243⟩,⟨(R u124 Z3083 124),(R Z7687 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4556 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u124 Z1436 124),(R Z5531 u102 102),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2481,Z6442,Z2481,Z2481⟩,Z3337⟩,⟨⟨(R u79 (R Z756 u71 71) 79),Z4716,(R u79 (R Z756 u71 71) 79),(R u79 (R Z756 u71 71) 79)⟩,⟨Z1741,(R Z5697 u102 102),Z1741,Z1741⟩,⟨(R Z2692 u60 60),(R Z6706 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3885,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5313,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R Z2082 u102 102),Z5871,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u57 Z2921 57),(R Z7443 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4356,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u30 Z1299 30),Z5429,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R Z2320 u46 46),Z6226,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u124 Z3099 124),(R Z7791 u46 46),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z595,Z4592,Z595,Z595⟩,⟨(R u30 Z1505 30),Z5559,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2497,Z6506,Z2497,Z2497⟩,Z3384⟩,⟨⟨(R u65 Z840 65),Z5088,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z1808 103),(R Z5767 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2726 53),(R Z6859 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4160,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1121,Z5338,Z1121,Z1121⟩,⟨(R Z2159 u46 46),(R Z6014 u46 46),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2943 121),(R Z7508 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4402,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1340 u94 94),Z5474,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2401,Z6306,Z2401,Z2401⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7850 u46 46) u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z640 79),Z4628,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u87 Z1594 87),Z5579,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6602,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3443⟩,⟨⟨Z899,Z5109,Z899,Z899⟩,⟨(R u68 Z1854 68),Z5791,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2751 117),(R (R Z7021 u64 64) u71 71),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3801,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z961 87),(R Z5156 u106 106),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R Z1948 u46 46),Z5821,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2808 53),(R Z7148 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4280,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1211 87),Z5388,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2228,(R (R Z6098 u64 64) u71 71),Z2228,Z2228⟩,⟨(R u57 Z3014 57),(R Z7642 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 Z520 79),(R Z4490 u102 102),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1391,Z5501,Z1391,Z1391⟩,⟨(R u103 (R u79 Z2445 79) 103),(R Z6386 u46 46),(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,Z3292⟩,⟨⟨(R u79 Z735 79),Z4680,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u65 Z1692 65),(R Z5680 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2659,(R Z6672 u64 64),Z2659,Z2659⟩,Z3585⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3868,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),Z5176,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2050,Z5846,Z2050,Z2050⟩,⟨Z2903,(R (R Z7394 u46 46) u64 64),Z2903,Z2903⟩⟩,⟨⟨(R (R (R Z307 u15 15) u23 23) u39 39),Z4310,(R (R (R Z307 u15 15) u23 23) u39 39),(R (R (R Z307 u15 15) u23 23) u39 39)⟩,⟨(R u121 Z1270 121),Z5411,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2268 u60 60),Z6162,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3087 124),(R Z7719 u46 46),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4560 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u30 Z1453 30),(R Z5545 u106 106),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2485,Z6462,Z2485,Z2485⟩,Z3352⟩,⟨⟨(R u32 Z778 32),Z4730,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5703 u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2698,(R Z6725 u71 71),Z2698,Z2698⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z3935 u106 106),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1069 117),Z5321,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2095 57),Z5966,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2931 121),(R Z7464 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4375 u102 102),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1312,(R Z5448 u102 102),Z1312,Z1312⟩,⟨Z2328,Z6242,Z2328,Z2328⟩,⟨(R u124 Z3103 124),(R Z7811 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4600,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u32 (R u30 Z1513 30) 32),Z5564,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2501,Z6522,Z2501,Z2501⟩,Z3412⟩,⟨⟨Z859,Z5094,Z859,Z859⟩,⟨(R u4 Z1825 4),(R Z5773 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2732 53),(R (R Z6900 u64 64) u71 71),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4170,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1126 u94 94),(R Z5355 u102 102),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2189,(R Z6028 u64 64),Z2189,Z2189⟩,⟨(R u57 Z2952 57),Z7516,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z436,Z4408,Z436,Z436⟩,⟨Z1349,Z5479,Z1349,Z1349⟩,⟨Z2413,Z6326,Z2413,Z2413⟩,(R Z3208 u94 94)⟩,⟨⟨(R u78 Z682 78),Z4636,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u79 Z1598 79),Z5586,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2576,(R Z6614 u46 46),Z2576,Z2576⟩,Z3470⟩,⟨⟨Z911,Z5114,Z911,Z911⟩,⟨(R u68 Z1862 68),Z5796,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2755 53),(R (R Z7030 u64 64) u71 71),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3826,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z976 4),Z5161,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z2005 103),Z5827,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2878,(R Z7226 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z244,Z4288,Z244,Z244⟩,⟨Z1221,Z5393,Z1221,Z1221⟩,⟨Z2235,Z6110,Z2235,Z2235⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7663 u46 46),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u79 Z531 79),(R Z4500 u102 102),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u32 Z1395 32),(R (R Z5522 u102 102) u106 106),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2459,(R Z6400 u64 64),Z2459,Z2459⟩,Z3298⟩,⟨⟨(R u79 Z743 79),Z4692,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1706,(R Z5686 u102 102),Z1706,Z1706⟩,⟨(R Z2665 u119 119),(R Z6686 u64 64),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3876,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),Z5181,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2056,Z5853,Z2056,Z2056⟩,⟨(R Z2907 u119 119),Z7428,(R Z2907 u119 119),(R Z2907 u119 119)⟩⟩,⟨⟨(R u4 Z340 4),Z4315,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1277 121),(R Z5419 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u124 Z2278 124),Z6178,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3091 124),(R Z7731 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4568 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1495 u94 94),(R Z5550 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2489,(R Z6478 u46 46),Z2489,Z2489⟩,Z3359⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z5076 u102 102),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R Z1788 u39 39),(R Z5755 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u124 Z2706 124),Z6779,(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4136,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u30 Z1087 30),(R Z5328 u102 102),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u121 Z2125 121),Z5982,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2935 121),(R Z7475 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4386,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1328,(R Z5453 u102 102),Z1328,Z1328⟩,⟨Z2344,Z6270,Z2344,Z2344⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7817 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4607,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1553,Z5568,Z1553,Z1553⟩,⟨Z2505,Z6570,Z2505,Z2505⟩,Z3418⟩,⟨⟨Z882,Z5098,Z882,Z882⟩,⟨(R u4 Z1833 4),(R Z5779 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2738 117),(R (R Z6945 u64 64) u71 71),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4182,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1160 87),(R Z5361 u102 102),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2198,(R Z6042 u71 71),Z2198,Z2198⟩,⟨(R u57 Z2956 57),(R Z7545 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4416,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1367,Z5483,Z1367,Z1367⟩,⟨(R u79 Z2431 79),Z6338,(R u79 Z2431 79),(R u79 Z2431 79)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u78 Z689 78),Z4648,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R (R Z5666 u102 102) u106 106),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2602,(R Z6628 u64 64),Z2602,Z2602⟩,Z3489⟩,⟨⟨Z916,(R Z5131 u102 102),Z916,Z916⟩,⟨(R u53 Z1879 53),Z5802,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2759 53),(R Z7052 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3782,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z941,(R Z5137 u102 102),Z941,Z941⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5809,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2780 117),(R Z7117 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4254,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R u87 (R Z1181 u71 71) 87) u119 119),(R Z5376 u106 106),(R (R u87 (R Z1181 u71 71) 87) u119 119),(R (R u87 (R Z1181 u71 71) 87) u119 119)⟩,⟨Z2216,(R Z6070 u71 71),Z2216,Z2216⟩,⟨(R u121 Z2979 121),Z7625,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4476 u102 102) u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1381,Z5492,Z1381,Z1381⟩,⟨(R u79 Z2437 79),Z6354,(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3247⟩,⟨⟨(R u78 Z700 78),Z4666,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u32 (R u30 Z1618 30) 32),(R Z5672 u102 102),(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2613,(R Z6650 u64 64),Z2613,Z2613⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3835,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z986 4),Z5167,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R u103 (R Z2028 u71 71) 103) u119 119),Z5834,(R (R u103 (R Z2028 u71 71) 103) u119 119),(R (R u103 (R Z2028 u71 71) 103) u119 119)⟩,⟨(R Z2884 u64 64),(R Z7283 u46 46),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u78 Z256 78),Z4296,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u57 Z1242 57),Z5399,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2240,Z6134,Z2240,Z2240⟩,⟨(R u121 Z3039 121),(R Z7681 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4511 u102 102),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u124 Z1429 124),(R Z5527 u102 102),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6426,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,(R Z3314 u96 96)⟩,⟨⟨(R u79 (R Z753 u71 71) 79),Z4706,(R u79 (R Z753 u71 71) 79),(R u79 (R Z753 u71 71) 79)⟩,⟨Z1734,(R Z5692 u102 102),Z1734,Z1734⟩,⟨Z2689,(R (R Z6698 u46 46) u64 64),Z2689,Z2689⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3882,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1056 117),Z5188,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 Z2066 103),Z5864,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u57 Z2917 57),Z7438,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4344,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u30 Z1289 30),Z5425,(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨(R Z2316 u46 46),Z6214,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u124 Z3096 124),(R Z7786 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4586 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 (R u30 Z1501 30) 32),Z5555,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2494,(R Z6491 u64 64),Z2494,Z2494⟩,Z3378⟩,⟨⟨(R u1 Z814 1),Z5084,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 Z1802 103),(R Z5762 u106 106),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2721 53),(R Z6835 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4154,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1108,Z5334,Z1108,Z1108⟩,⟨Z2151,Z6002,Z2151,Z2151⟩,⟨(R u121 Z2940 121),(R (R Z7485 u46 46) u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4398,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1337 u94 94),(R Z5471 u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u78 Z2384 78),Z6294,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7843 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z637 79),Z4622,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u87 Z1590 87),Z5575,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6594,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3427⟩,⟨⟨Z890,Z5106,Z890,Z890⟩,⟨(R u68 Z1848 68),(R Z5788 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2748 117),(R (R Z7005 u46 46) u71 71),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3795,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u87 Z954 87),(R Z5151 u106 106),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R Z1945 u46 46),Z5816,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2786 117),(R Z7124 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4274 u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u32 Z1200 32),Z5382,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2222,(R (R Z6086 u46 46) u71 71),Z2222,Z2222⟩,⟨(R u57 Z3011 57),Z7637,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4484 u102 102),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1388,Z5497,Z1388,Z1388⟩,⟨(R u103 (R u79 Z2442 79) 103),Z6374,(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,(R Z3261 u119 119)⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4672,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u1 Z1663 1),(R Z5676 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,Z6662,Z2635,Z2635⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),Z5172,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2045,Z5842,Z2045,Z2045⟩,⟨Z2900,(R Z7342 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R Z277 u102 102),Z4306,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u57 Z1250 57),Z5407,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2264,Z6146,Z2264,Z2264⟩,⟨(R u124 Z3084 124),(R Z7701 u46 46),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4557 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1441 u96 96),(R Z5542 u106 106),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2482,(R Z6446 u64 64),Z2482,Z2482⟩,Z3339⟩,⟨⟨(R u79 (R Z757 u71 71) 79),Z4718,(R u79 (R Z757 u71 71) 79),(R u79 (R Z757 u71 71) 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5698 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2693,(R Z6710 u64 64),Z2693,Z2693⟩,Z3637⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3886,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z5315 u102 102),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2083,(R Z5954 u71 71),Z2083,Z2083⟩,⟨(R u57 Z2926 57),(R Z7457 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4362,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u30 Z1300 30),Z5430,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2321,(R Z6232 u64 64),Z2321,Z2321⟩,⟨(R u124 Z3100 124),(R (R Z7793 u46 46) u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z599,Z4594,Z599,Z599⟩,⟨(R u30 Z1507 30),Z5560,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2498,Z6510,Z2498,Z2498⟩,Z3385⟩,⟨⟨(R u65 Z843 65),(R Z5090 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1815,(R Z5768 u106 106),Z1815,Z1815⟩,⟨(R u53 Z2728 53),(R Z6862 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4162,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1123 u94 94),Z5339,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2160,Z6018,Z2160,Z2160⟩,⟨(R u121 Z2944 121),Z7510,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4403,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1341,Z5475,Z1341,Z1341⟩,⟨Z2402,Z6314,Z2402,Z2402⟩,⟨Z3205,(R (R Z7851 u46 46) u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u79 Z641 79),Z4630,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u79 Z1595 79),Z5580,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6606,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3445⟩,⟨⟨Z901,Z5110,Z901,Z901⟩,⟨(R u68 Z1857 68),Z5792,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R u117 Z2752 117) u119 119),(R (R Z7023 u46 46) u71 71),(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3803,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z967,Z5157,Z967,Z967⟩,⟨(R Z1949 u46 46),Z5822,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2817 53),Z7165,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4282,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 Z1212 87),Z5389,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2230,(R (R Z6100 u64 64) u71 71),Z2230,Z2230⟩,⟨(R u57 Z3015 57),(R Z7656 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4494 u102 102),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1392,Z5504,Z1392,Z1392⟩,⟨(R u79 Z2446 79),Z6390,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3293⟩,⟨⟨(R u79 Z737 79),Z4686,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u65 Z1694 65),(R Z5681 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2660 u119 119),(R Z6674 u46 46),(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z3586⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3873,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),Z5177,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2052 u39 39),Z5848,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2904,(R Z7407 u46 46),Z2904,Z2904⟩⟩,⟨⟨Z334,Z4311,Z334,Z334⟩,⟨(R u121 Z1271 121),Z5413,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u124 Z2274 124),(R Z6166 u64 64),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3088 124),(R Z7723 u46 46),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4562 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u30 Z1455 30),(R Z5546 u106 106),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2486,Z6466,Z2486,Z2486⟩,Z3353⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4731,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5704 u102 102),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u124 Z2700 124),(R (R Z6730 u64 64) u71 71),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3645⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4126,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1076,Z5323,Z1076,Z1076⟩,⟨(R u57 Z2102 57),Z5970,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2932 121),Z7466,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4376 u102 102),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1316,(R Z5449 u102 102),Z1316,Z1316⟩,⟨Z2332,Z6246,Z2332,Z2332⟩,⟨(R u124 Z3104 124),(R Z7812 u46 46),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4602,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u32 (R u30 Z1515 30) 32),Z5565,(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨Z2502,Z6526,Z2502,Z2502⟩,Z3413⟩,⟨⟨Z864,Z5095,Z864,Z864⟩,⟨(R u4 Z1827 4),(R Z5775 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2734 53),(R (R Z6916 u64 64) u71 71),(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4174,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1127 u94 94),(R Z5356 u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2194,(R Z6030 u71 71),Z2194,Z2194⟩,⟨(R u57 Z2953 57),(R Z7538 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z440,Z4413,Z440,Z440⟩,⟨Z1358,Z5480,Z1358,Z1358⟩,⟨(R (R Z2426 u15 15) u39 39),Z6330,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u78 Z683 78),Z4642,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u87 (R u79 Z1599 79) 87),(R (R Z5663 u102 102) u106 106),(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨Z2581,Z6618,Z2581,Z2581⟩,Z3471⟩,⟨⟨Z913,(R (R Z5128 u102 102) u106 106),Z913,Z913⟩,⟨(R u68 Z1863 68),Z5798,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2756 53),(R (R (R Z7033 u46 46) u64 64) u71 71),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3827,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z978 4),Z5163,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z2008 103),Z5828,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R Z2880 u64 64),(R Z7237 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z249 u14 14),Z4290,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1224,Z5395,Z1224,Z1224⟩,⟨Z2236,Z6114,Z2236,Z2236⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7666 u64 64),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4506 u102 102),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u32 Z1399 32),(R Z5523 u102 102),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2461,Z6402,Z2461,Z2461⟩,(R u124 Z3301 124)⟩,⟨⟨(R u79 Z744 79),Z4694,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1712,(R Z5687 u102 102),Z1712,Z1712⟩,⟨Z2666,(R Z6688 u64 64),Z2666,Z2666⟩,Z3603⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3877,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),Z5182,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2061 103),Z5856,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z2908 u119 119),(R Z7430 u46 46),(R Z2908 u119 119),(R Z2908 u119 119)⟩⟩,⟨⟨(R u4 Z341 4),Z4316,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1279 121),(R Z5421 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u124 Z2285 124),Z6182,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3092 124),(R Z7772 u46 46),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4572 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1496 u94 94),Z5551,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2490,Z6482,Z2490,Z2490⟩,Z3372⟩,⟨⟨(R u79 Z791 79),(R Z5078 u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1790 u39 39),(R Z5757 u106 106),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u124 Z2707 124),Z6787,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3671⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4141 u102 102),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1088,(R Z5330 u106 106),Z1088,Z1088⟩,⟨(R u121 Z2126 121),Z5986,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2936 121),(R Z7478 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4388,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1329,(R Z5464 u106 106),Z1329,Z1329⟩,⟨Z2345,Z6274,Z2345,Z2345⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7829 u46 46) u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4608,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1554 32),Z5570,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2506,Z6578,Z2506,Z2506⟩,Z3420⟩,⟨⟨Z885,Z5100,Z885,Z885⟩,⟨(R u4 Z1834 4),(R Z5781 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2739 117),(R (R Z6958 u64 64) u71 71),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4183,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R u87 Z1177 87) u119 119),(R Z5362 u102 102),(R (R u87 Z1177 87) u119 119),(R (R u87 Z1177 87) u119 119)⟩,⟨Z2207,(R Z6046 u71 71),Z2207,Z2207⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z7563 u46 46) u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z464,Z4417,Z464,Z464⟩,⟨Z1369,Z5484,Z1369,Z1369⟩,⟨(R u103 Z2432 103),Z6342,(R u103 Z2432 103),(R u103 Z2432 103)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u78 Z691 78),Z4650,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u32 Z1611 32),(R (R Z5667 u102 102) u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2607,Z6634,Z2607,Z2607⟩,Z3491⟩,⟨⟨Z917,(R Z5132 u102 102),Z917,Z917⟩,⟨(R u53 Z1888 53),Z5803,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2760 53),Z7076,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3784,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 Z944 87),(R Z5148 u106 106),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u117 Z1914 117),Z5810,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2781 117),Z7120,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z181 1),Z4260,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1182,(R Z5378 u106 106),Z1182,Z1182⟩,⟨Z2219,(R Z6074 u71 71),Z2219,Z2219⟩,⟨(R u121 Z2981 121),(R (R Z7629 u46 46) u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4478 u102 102),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1384,Z5493,Z1384,Z1384⟩,⟨(R u103 Z2438 103),Z6358,(R u103 Z2438 103),(R u103 Z2438 103)⟩,(R Z3258 u119 119)⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4668,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z5673 u102 102),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2623,(R Z6652 u64 64),Z2623,Z2623⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z989 4),Z5168,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R u103 (R Z2029 u71 71) 103) u119 119),Z5837,(R (R u103 (R Z2029 u71 71) 103) u119 119),(R (R u103 (R Z2029 u71 71) 103) u119 119)⟩,⟨(R Z2885 u64 64),Z7285,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z257,Z4298,Z257,Z257⟩,⟨(R u57 Z1244 57),Z5401,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2241,Z6138,Z2241,Z2241⟩,⟨(R u121 Z3040 121),(R (R Z7684 u46 46) u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4512 u102 102),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u124 Z1430 124),(R Z5528 u102 102),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6430,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3323⟩,⟨⟨(R u79 Z754 79),Z4708,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1735,(R Z5694 u102 102),Z1735,Z1735⟩,⟨(R Z2690 u60 60),(R (R Z6700 u46 46) u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3627⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3883,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1058 117),Z5189,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2073,Z5865,Z2073,Z2073⟩,⟨(R u57 Z2918 57),(R Z7440 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4346,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u30 Z1294 30),Z5426,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R Z2318 u46 46),(R Z6218 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u124 Z3097 124),(R Z7787 u46 46),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4588 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 (R u30 Z1502 30) 32),Z5557,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2495,(R Z6492 u64 64),Z2495,Z2495⟩,Z3380⟩,⟨⟨(R u1 Z817 1),Z5086,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u103 Z1803 103),(R Z5764 u106 106),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2724 53),(R Z6852 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4156,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1114,Z5335,Z1114,Z1114⟩,⟨(R Z2157 u46 46),Z6006,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2941 121),(R Z7487 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4400,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1338,(R Z5472 u106 106),Z1338,Z1338⟩,⟨(R u78 Z2390 78),Z6298,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7845 u46 46) u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z638 79),Z4624,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u79 Z1591 79),Z5576,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6597 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3430⟩,⟨⟨Z895,Z5107,Z895,Z895⟩,⟨(R u68 Z1851 68),Z5789,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2749 117),(R (R Z7008 u64 64) u71 71),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3797,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u87 Z956 87),(R Z5153 u106 106),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R Z1946 u46 46),Z5817,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2788 117),(R Z7141 u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4275 u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 Z1202 32),Z5383,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2224,(R Z6090 u71 71),Z2224,Z2224⟩,⟨(R u57 Z3012 57),(R Z7639 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z517,(R Z4486 u102 102),Z517,Z517⟩,⟨Z1389,Z5498,Z1389,Z1389⟩,⟨(R u79 Z2443 79),Z6378,(R u79 Z2443 79),(R u79 Z2443 79)⟩,(R Z3263 u119 119)⟩,⟨⟨(R u79 Z732 79),Z4674,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1680,(R Z5678 u102 102),Z1680,Z1680⟩,⟨Z2639,Z6666,Z2639,Z2639⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),Z5173,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2046,Z5843,Z2046,Z2046⟩,⟨Z2901,(R Z7384 u46 46),Z2901,Z2901⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z4308,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u121 Z1265 121),Z5408,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2266 u60 60),Z6150,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3085 124),(R Z7704 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4558 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1447,(R Z5543 u106 106),Z1447,Z1447⟩,⟨Z2483,(R Z6448 u64 64),Z2483,Z2483⟩,Z3341⟩,⟨⟨Z758,Z4720,Z758,Z758⟩,⟨(R Z1761 u102 102),(R Z5700 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u124 Z2694 124),(R Z6712 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3910,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5317 u106 106),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u57 Z2086 57),Z5958,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2929 57),(R Z7460 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4373 u102 102),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1302,(R (R Z5444 u102 102) u106 106),Z1302,Z1302⟩,⟨Z2325,Z6234,Z2325,Z2325⟩,⟨(R u124 Z3101 124),(R Z7795 u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4596,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u30 Z1509 30),Z5561,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2499,Z6514,Z2499,Z2499⟩,Z3386⟩,⟨⟨(R u65 Z845 65),(R Z5092 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,(R Z5770 u106 106),Z1818,Z1818⟩,⟨(R u53 Z2729 53),(R Z6873 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4166,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1124 u94 94),(R (R Z5353 u102 102) u106 106),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2161 u46 46),Z6022,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2945 121),(R Z7511 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4404,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1346,Z5476,Z1346,Z1346⟩,⟨Z2404,Z6318,Z2404,Z2404⟩,(R Z3206 u94 94)⟩,⟨⟨(R u78 Z679 78),Z4632,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u87 (R u79 Z1596 79) 87),Z5582,(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6610,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3446⟩,⟨⟨Z903,Z5111,Z903,Z903⟩,⟨(R u68 Z1859 68),Z5794,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2753,(R (R Z7026 u64 64) u71 71),Z2753,Z2753⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z970,Z5158,Z970,Z970⟩,⟨(R Z1950 u46 46),Z5824,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2859,(R (R Z7169 u46 46) u64 64),Z2859,Z2859⟩⟩,⟨⟨(R Z225 u71 71),Z4284,(R Z225 u71 71),(R Z225 u71 71)⟩,⟨(R u87 Z1215 87),Z5390,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2233,Z6102,Z2233,Z2233⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7659 u64 64),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4496 u102 102),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1393,Z5505,Z1393,Z1393⟩,⟨(R u103 (R u79 Z2447 79) 103),Z6394,(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,(R u124 Z3295 124)⟩,⟨⟨(R u79 Z738 79),Z4688,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u65 Z1700 65),(R Z5683 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2661 u119 119),Z6678,(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3874,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),Z5178,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2053 u39 39),Z5849,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2905,Z7423,Z2905,Z2905⟩⟩,⟨⟨(R u4 Z335 4),Z4312,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1274 121),Z5414,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2275,(R Z6168 u64 64),Z2275,Z2275⟩,⟨(R u124 Z3089 124),(R Z7728 u46 46),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4564 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1464,(R Z5547 u106 106),Z1464,Z1464⟩,⟨Z2487,Z6470,Z2487,Z2487⟩,Z3355⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4732,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1765,(R Z5707 u102 102),Z1765,Z1765⟩,⟨(R u124 Z2701 124),Z6733,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4130,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1082,Z5325,Z1082,Z1082⟩,⟨(R u121 Z2121 121),Z5974,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2933 121),(R Z7467 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z387,(R Z4382 u106 106),Z387,Z387⟩,⟨Z1317,(R Z5450 u102 102),Z1317,Z1317⟩,⟨Z2334,Z6258,Z2334,Z2334⟩,⟨Z3105,(R (R Z7814 u46 46) u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4604,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u30 Z1518 30),Z5566,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2503,(R Z6530 u64 64),Z2503,Z2503⟩,Z3415⟩,⟨⟨Z873,Z5096,Z873,Z873⟩,⟨(R u4 Z1828 4),(R Z5777 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2735 53),(R (R Z6931 u64 64) u71 71),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4176,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1128 u94 94),(R Z5357 u102 102),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2195,(R Z6034 u71 71),Z2195,Z2195⟩,⟨(R u57 Z2954 57),Z7540,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z450,Z4414,Z450,Z450⟩,⟨Z1363,Z5481,Z1363,Z1363⟩,⟨Z2428,(R Z6333 u46 46),Z2428,Z2428⟩,Z3211⟩,⟨⟨(R u78 Z685 78),Z4644,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u32 (R u30 Z1607 30) 32),(R (R Z5664 u102 102) u106 106),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2582,Z6622,Z2582,Z2582⟩,Z3472⟩,⟨⟨Z914,(R Z5129 u102 102),Z914,Z914⟩,⟨(R u68 Z1864 68),Z5800,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2757 53),(R (R Z7035 u64 64) u71 71),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z980 4),Z5164,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R u103 Z2024 103) u119 119),Z5830,(R (R u103 Z2024 103) u119 119),(R (R u103 Z2024 103) u119 119)⟩,⟨(R Z2881 u64 64),(R Z7261 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z250 u14 14),Z4291,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1234 u96 96),Z5396,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2237,Z6118,Z2237,Z2237⟩,⟨(R u121 Z3036 121),(R Z7672 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4508 u102 102),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R Z1418 u60 60),(R Z5524 u102 102),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2463,Z6406,Z2463,Z2463⟩,(R u124 Z3302 124)⟩,⟨⟨(R u79 Z747 79),Z4696,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1717,(R Z5688 u102 102),Z1717,Z1717⟩,⟨Z2667,(R Z6690 u46 46),Z2667,Z2667⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3878,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,Z5183,Z1023,Z1023⟩,⟨(R u103 Z2062 103),Z5858,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R Z2909 u119 119),Z7431,(R Z2909 u119 119),(R Z2909 u119 119)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4322 u102 102),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),Z5422,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u124 Z2287 124),Z6186,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3093 124),(R Z7775 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4576 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1497 u94 94),Z5552,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2491,Z6486,Z2491,Z2491⟩,Z3373⟩,⟨⟨(R u79 Z793 79),Z5080,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u103 Z1796 103),(R Z5759 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u124 Z2709 124),(R Z6789 u46 46),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3672⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4142 u102 102),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u30 Z1090 30),Z5331,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u121 Z2128 121),Z5994,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2937 121),(R Z7479 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4390,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1330,(R Z5465 u106 106),Z1330,Z1330⟩,⟨Z2346,(R Z6278 u46 46),Z2346,Z2346⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7836 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4616,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1557 32),Z5571,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2507,Z6582,Z2507,Z2507⟩,Z3422⟩,⟨⟨Z887,Z5101,Z887,Z887⟩,⟨(R u4 Z1836 4),(R Z5782 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2740 117),(R (R Z6970 u64 64) u71 71),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4184,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R u87 (R Z1178 u71 71) 87) u119 119),(R Z5373 u106 106),(R (R u87 (R Z1178 u71 71) 87) u119 119),(R (R u87 (R Z1178 u71 71) 87) u119 119)⟩,⟨Z2210,(R Z6050 u71 71),Z2210,Z2210⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7565 u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R Z466 u14 14),Z4418,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1372,Z5486,Z1372,Z1372⟩,⟨(R u79 Z2434 79),(R Z6346 u64 64),(R u79 Z2434 79),(R u79 Z2434 79)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u78 Z693 78),Z4651,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 Z1612 32),(R (R Z5668 u102 102) u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2608,(R Z6638 u46 46),Z2608,Z2608⟩,Z3493⟩,⟨⟨Z926,(R Z5133 u102 102),Z926,Z926⟩,⟨(R u53 Z1891 53),Z5805,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2761 53),Z7084,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3776⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33654 ok33654)
