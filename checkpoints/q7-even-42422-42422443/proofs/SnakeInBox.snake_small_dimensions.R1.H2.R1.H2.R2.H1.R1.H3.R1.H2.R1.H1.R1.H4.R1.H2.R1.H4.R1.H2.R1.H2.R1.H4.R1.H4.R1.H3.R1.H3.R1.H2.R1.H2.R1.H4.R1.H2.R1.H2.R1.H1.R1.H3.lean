import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s30923 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 102263641554996) (lf 286725) (lf 286725)) (node (lf 1450033) (lf 9150620984139798331438) (lf 1450033) (lf 1450033)) (node (lf 1777865) (lf 1022420479572934678) (lf 1777865) (lf 1777865)) (node (lf 14020088513050675347548) (lf 8191147084731138834454) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1171471) (lf 1035941173053407310) (lf 1171471) (lf 1171471)) (node (lf 105016045559963) (lf 918836586081779770) (lf 105016045559963) (lf 105016045559963)) (node (lf 57731139018789) (lf 140749300523056) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162407) (lf 7231916398394055458848) (lf 3162407) (lf 3162407))) (node (node (lf 1548429) (lf 1144050653250650117) (lf 1548429) (lf 1548429)) (node (lf 1035937878814244998) (lf 1117004865827897420) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941675) (lf 6493974566855176880140) (lf 1941675) (lf 1941675)) (node (lf 3473751) (lf 140750240399398) (lf 3473751) (lf 3473751))) (node (node (lf 3825541157) (lf 1144034160575987756) (lf 3825541157) (lf 3825541157)) (node (lf 100949364644900102929465414) (lf 9372081016405773746266) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056419) (lf 7305703364793423233038) (lf 2056419) (lf 2056419)) (node (lf 3539325) (lf 7969930291925018607676) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1105927) (lf 9060614196) (lf 1105927) (lf 1105927)) (node (lf 3959857203) (lf 1116994970222805044) (lf 3959857203) (lf 3959857203)) (node (lf 1126020317460381850) (lf 1022435873004388378) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304358953183) (lf 1044939577221775382) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 3288473613) (lf 136348502523990) (lf 3288473613) (lf 3288473613)) (node (lf 8389107757) (lf 1144016568389910586) (lf 8389107757) (lf 8389107757)) (node (lf 108202919607636519910162470) (lf 1022435875286089788) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3522863) (lf 7674692299359418548256) (lf 3522863) (lf 3522863))) (node (node (lf 1318945) (lf 1144009971319816236) (lf 1318945) (lf 1318945)) (node (lf 14564270279) (lf 9298140911126400680014) (lf 14564270279) (lf 14564270279)) (node (lf 8389501005) (lf 855785093665849356) (lf 8389501005) (lf 8389501005)) (node (lf 3277149) (lf 846773493143404592) (lf 3277149) (lf 3277149))) (node (node (lf 3154485291) (lf 837765192095268910) (lf 3154485291) (lf 3154485291)) (node (lf 8781650092566125297806) (lf 9372081023002843512934) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980549861) (lf 7305793436785970806798) (lf 16980549861) (lf 16980549861)) (node (lf 95666571690028) (lf 17181425756) (lf 95666571690028) (lf 95666571690028)))) (node (node (node (lf 335897) (lf 1035930175722176517) (lf 335897) (lf 335897)) (node (lf 12819308695) (lf 1144027563506122804) (lf 12819308695) (lf 12819308695)) (node (lf 8523604055) (lf 1044959918857977888) (lf 8523604055) (lf 8523604055)) (node (lf 141304291885304) (lf 6493974574551758274586) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 1812127763) (lf 1144034160575987717) (lf 1812127763) (lf 1812127763)) (node (lf 175925618933792) (lf 1116994970223247418) (lf 175925618933792) (lf 175925618933792)) (node (lf 62129454227529) (lf 1022435875957178438) (lf 62129454227529) (lf 62129454227529)) (node (lf 3473723) (lf 1153030366995988512) (lf 3473723) (lf 3473723))) (node (node (lf 29140078370853) (lf 1026922976333217836) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758980235) (lf 1035947767908483158) (lf 13758980235) (lf 13758980235)) (node (lf 8523735087) (lf 6789077437138304417806) (lf 8523735087) (lf 8523735087)) (node (lf 3309929) (lf 1153030368069730352) (lf 3309929) (lf 3309929))) (node (node (lf 33538393350181) (lf 8486340039101441851438) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027432137) (lf 1022424876948422668) (lf 14027432137) (lf 14027432137)) (node (lf 2039929) (lf 140747018567694) (lf 2039929) (lf 2039929)) (node (lf 125353386082348) (lf 1153035867104346182) (lf 125353386082348) (lf 125353386082348)))) (node (node (node (lf 10403029131) (lf 1026932871938015237) (lf 10403029131) (lf 10403029131)) (node (lf 1515577) (lf 1144039658134208564) (lf 1515577) (lf 1515577)) (node (lf 17248690337) (lf 1044959919260631078) (lf 17248690337) (lf 17248690337)) (node (lf 3326217) (lf 1044939577490210842) (lf 3326217) (lf 3326217))) (node (node (lf 6107127819) (lf 1117019159478976517) (lf 6107127819) (lf 6107127819)) (node (lf 15369576645) (lf 1135019264605601868) (lf 15369576645) (lf 15369576645)) (node (lf 1117020816129196200) (lf 124809468690524) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3227975) (lf 792723700545093668) (lf 3227975) (lf 3227975))) (node (node (lf 10846892702916925472774) (lf 1026933971449659436) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 114912724033677) (lf 1135043453861691478) (lf 114912724033677) (lf 114912724033677)) (node (lf 958563) (lf 6493974567954688507918) (lf 958563) (lf 958563)) (node (lf 3473779) (lf 7674728341350577111096) (lf 3473779) (lf 3473779))) (node (node (lf 11142328842871013457934) (lf 1026916379263680558) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 2007237) (lf 1022420479036063758) (lf 2007237) (lf 2007237)) (node (lf 9445854497302812229816) (lf 7231844335302459260950) (lf 9445854497302812229816) (lf 9445854497302812229816)) (node (lf 927837189810274350) (lf 140753058463836) (lf 927837189810274350) (lf 927837189810274350))))) (node (node (node (node (lf 548875) (lf 113258757996596) (lf 548875) (lf 548875)) (node (lf 3288719377) (lf 1135002771931398190) (lf 3288719377) (lf 3288719377)) (node (lf 1794139) (lf 1022435872735952918) (lf 1794139) (lf 1794139)) (node (lf 141304224719037) (lf 7969822184643240591382) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 96216999387275) (lf 1135020364117164037) (lf 96216999387275) (lf 96216999387275)) (node (lf 9224227824150619963546) (lf 8043708259921224646714) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 107598678076771388835266596) (lf 1022431476971077688) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326247) (lf 8191147090228696973344) (lf 3326247) (lf 3326247))) (node (node (lf 6375612443) (lf 1144052852877934716) (lf 6375612443) (lf 6375612443)) (node (lf 4899528773) (lf 9372062994310682837068) (lf 4899528773) (lf 4899528773)) (node (lf 1958059) (lf 720652912367501324) (lf 1958059) (lf 1958059)) (node (lf 3227993) (lf 1153043561538371622) (lf 3227993) (lf 3227993))) (node (node (lf 7046897705) (lf 1135032458745249836) (lf 7046897705) (lf 7046897705)) (node (lf 122609573945543) (lf 9371981942711529554020) (lf 122609573945543) (lf 122609573945543)) (node (lf 1728691) (lf 1153018271159943182) (lf 1728691) (lf 1728691)) (node (lf 3441023) (lf 8191327249606954909756) (lf 3441023) (lf 3441023)))) (node (node (node (lf 581639) (lf 138546787024901) (lf 581639) (lf 581639)) (node (lf 12550824099) (lf 112155958018100) (lf 12550824099) (lf 12550824099)) (node (lf 191323345494106) (lf 1022408385615937568) (lf 191323345494106) (lf 191323345494106)) (node (lf 141304358756543) (lf 7674737329858134196246) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 5436219409) (lf 139646433148933) (lf 5436219409) (lf 5436219409)) (node (lf 12819325103) (lf 9150566947541339553850) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266394310) (lf 1044938474623098940) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375413) (lf 1153024869437767712) (lf 3375413) (lf 3375413))) (node (node (lf 1335331) (lf 5771788332) (lf 1335331) (lf 1335331)) (node (lf 14564335817) (lf 9150611994532729618510) (lf 14564335817) (lf 14564335817)) (node (lf 15906676941) (lf 8191201122429109239820) (lf 15906676941) (lf 15906676941)) (node (lf 3375461) (lf 882809992380973104) (lf 3375461) (lf 3375461))) (node (node (lf 3154468899) (lf 981880382318608430) (lf 3154468899) (lf 3154468899)) (node (lf 62127843434573) (lf 9372081032898448162936) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523817079) (lf 7674737325460087685134) (lf 8523817079) (lf 8523817079)) (node (lf 102258474057733) (lf 7674737355146901635140) (lf 102258474057733) (lf 102258474057733)))) (node (node (node (lf 1384583) (lf 1116994970222804997) (lf 1384583) (lf 1384583)) (node (lf 16577405079) (lf 136347495612468) (lf 16577405079) (lf 16577405079)) (node (lf 17114587343) (lf 1022418281489170468) (lf 17114587343) (lf 17114587343)) (node (lf 3293443) (lf 720660608948895770) (lf 3293443) (lf 3293443))) (node (node (lf 10256777027746147745798) (lf 1035953267681312868) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 13624729795) (lf 9372062984415078187066) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642281) (lf 1044959921408114758) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375425) (lf 1153035864554209312) (lf 3375425) (lf 3375425))) (node (node (lf 88253503491431971867082756) (lf 1135009369000722476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14698504387) (lf 1144034160575987798) (lf 14698504387) (lf 14698504387)) (node (lf 16040911023) (lf 7674521152677973508110) (lf 16040911023) (lf 16040911023)) (node (lf 3539307) (lf 1153035865627951152) (lf 3539307) (lf 3539307))) (node (node (lf 90671650296583557193433100) (lf 9371783754641110941742) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6107619411) (lf 124803965747212) (lf 6107619411) (lf 6107619411)) (node (lf 13872496543863466033208) (lf 5903651740395191353366) (lf 13872496543863466033208) (lf 13872496543863466033208)) (node (lf 9060614188) (lf 8560289158177139441734) (lf 9060614188) (lf 9060614188)))) (node (node (node (lf 11476885643) (lf 1117004865827602437) (lf 11476885643) (lf 11476885643)) (node (lf 8120639513) (lf 1144040757645852724) (lf 8120639513) (lf 8120639513)) (node (lf 140752388227232) (lf 1022420481317765168) (lf 140752388227232) (lf 140752388227232)) (node (lf 3260685) (lf 8191246166121964421146) (lf 3260685) (lf 3260685))) (node (node (lf 14698373275) (lf 1135033558995271782) (lf 14698373275) (lf 14698373275)) (node (lf 56630151028807) (lf 981896876469731404) (lf 56630151028807) (lf 56630151028807)) (node (lf 892971) (lf 140752387334238) (lf 892971) (lf 892971)) (node (lf 3490125) (lf 6936804524210208047140) (lf 3490125) (lf 3490125))) (node (node (lf 15503532199) (lf 1144027563506122796) (lf 15503532199) (lf 15503532199)) (node (lf 1062963875027697804) (lf 1026940569324912730) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 974931) (lf 7231844330904412749838) (lf 974931) (lf 974931)) (node (lf 3424633) (lf 8191291218610912624696) (lf 3424633) (lf 3424633))) (node (node (lf 97318524510351) (lf 1144009971320143918) (lf 97318524510351) (lf 97318524510351)) (node (lf 48934106488855) (lf 1022431474152505358) (lf 48934106488855) (lf 48934106488855)) (node (lf 1024123) (lf 8191075027137100775446) (lf 1024123) (lf 1024123)) (lf 1026916379263352839)))) (node (node (node (node (lf 1597575) (lf 119852807651333) (lf 1597575) (lf 1597575)) (node (lf 7583703057) (lf 9372080992216517935150) (lf 7583703057) (lf 7583703057)) (node (lf 104576584825608357357961242) (lf 1022405086678351898) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606910140) (lf 7305757412386998288406) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 927837190414786694) (lf 119852807929863) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 4094124085) (lf 9150512904345811009594) (lf 4094124085) (lf 4094124085)) (node (lf 9003074085041039229092) (lf 140752723574840) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440941) (lf 7674674284960909033504) (lf 3440941) (lf 3440941))) (node (node (lf 1812127759) (lf 927837185984806956) (lf 1812127759) (lf 1812127759)) (node (lf 5436416069) (lf 1035941170838683726) (lf 5436416069) (lf 5436416069)) (node (lf 9224444023323630321834) (lf 7231862344203410636812) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3359067) (lf 8191183127821809025072) (lf 3359067) (lf 3359067))) (node (node (lf 15637749927) (lf 1135033558256893996) (lf 15637749927) (lf 15637749927)) (node (lf 122609439695047) (lf 9298276031209849946212) (lf 122609439695047) (lf 122609439695047)) (node (lf 8121131109) (lf 8191201123528620867598) (lf 8121131109) (lf 8121131109)) (node (lf 9060122629) (lf 1153043563014766652) (lf 9060122629) (lf 9060122629)))) (node (node (node (lf 1630343) (lf 139647037456436) (lf 1630343) (lf 1630343)) (node (lf 93091568025198314593337380) (lf 1135019264605519924) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232909938767) (lf 1022420480244023328) (lf 52232909938767) (lf 52232909938767)) (node (lf 9445881521099734106302) (lf 936831192039817238) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14026940559) (lf 119854284357639) (lf 14026940559) (lf 14026940559)) (node (lf 139650796044462) (lf 1026922977138868282) (lf 139650796044462) (lf 139650796044462)) (node (lf 9076870067985174806694) (lf 118760007295064) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178809) (lf 1044939577892864032) (lf 3178809) (lf 3178809))) (node (node (lf 11208532131) (lf 7516618796) (lf 11208532131) (lf 11208532131)) (node (lf 5302231115) (lf 9371981930616901648462) (lf 5302231115) (lf 5302231115)) (node (lf 7584211047) (lf 8191246158425383026700) (lf 7584211047) (lf 7584211047)) (node (lf 3506533) (lf 1044939578966605872) (lf 3506533) (lf 3506533))) (node (node (lf 3959775243) (lf 1116988373152989230) (lf 3959775243) (lf 3959775243)) (node (lf 62127843418129) (lf 1022401787203895308) (lf 62127843418129) (lf 62127843418129)) (node (lf 8523800663) (lf 1153030365788028942) (lf 8523800663) (lf 8523800663)) (node (lf 113254932512773) (lf 8191291225207982391364) (lf 113254932512773) (lf 113254932512773)))) (node (node (node (lf 1646761) (lf 1135009369739460666) (lf 1646761) (lf 1646761)) (node (lf 16577454247) (lf 119854284357684) (lf 16577454247) (lf 16577454247)) (node (lf 17248805081) (lf 1022435873675477028) (lf 17248805081) (lf 17248805081)) (node (lf 3514795) (lf 855780696558796826) (lf 3514795) (lf 3514795))) (node (node (lf 5972893719) (lf 1117018060974129252) (lf 5972893719) (lf 5972893719)) (node (lf 11953940559313576148996) (lf 9150512914241415659596) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136904835915977) (lf 999913473130086480) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522881) (lf 140748226527264) (lf 3522881) (lf 3522881))) (node (node (lf 125355601207458) (lf 981896874993221676) (lf 125355601207458) (lf 125355601207458)) (node (lf 51132458688525) (lf 1135032458745249878) (lf 51132458688525) (lf 51132458688525)) (node (lf 62129454063665) (lf 1153003977508569102) (lf 62129454063665) (lf 62129454063665)) (node (lf 3441009) (lf 1153043562209460272) (lf 3441009) (lf 3441009))) (node (node (lf 90673421238057828838834188) (lf 8486421103894734667822) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1794259) (lf 1022399588314824718) (lf 1794259) (lf 1794259)) (node (lf 141303956283625) (lf 7674539171474529533974) (lf 141303956283625) (lf 141303956283625)) (node (lf 138546786959365) (lf 999913472794525776) (lf 138546786959365) (lf 138546786959365)))) (node (node (node (lf 9887652990688889487364) (lf 1135019264605519879) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1531963) (lf 1135043453861691444) (lf 1531963) (lf 1531963)) (node (lf 843875) (lf 96763667775536) (lf 843875) (lf 843875)) (node (lf 3211535) (lf 1153043560733065242) (lf 3211535) (lf 3211535))) (node (node (lf 10805797005) (lf 136348502524016) (lf 10805797005) (lf 10805797005)) (node (lf 56630687948871) (lf 8486529206778466173004) (lf 56630687948871) (lf 56630687948871)) (node (lf 811083) (lf 7674485122781442850828) (lf 811083) (lf 811083)) (node (lf 3490127) (lf 882795693092667428) (lf 3490127) (lf 3490127))) (node (node (lf 15503581351) (lf 136347495612460) (lf 15503581351) (lf 15503581351)) (node (lf 44535523139655) (lf 1035947768579670106) (lf 44535523139655) (lf 44535523139655)) (node (lf 111830139851395718072385586) (lf 8191075022739054264334) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3187075) (lf 936853188714823740) (lf 3187075) (lf 3187075))) (node (node (lf 131404458762415) (lf 9298140893534214635566) (lf 131404458762415) (lf 131404458762415)) (node (lf 103367511432038939215151126) (lf 1044959917650018318) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072827) (lf 8191102048734865047574) (lf 2072827) (lf 2072827)) (lf 95665028186117)))) (node (node (node (node (lf 106663500660870) (lf 126450682724357) (lf 106663500660870) (lf 106663500660870)) (node (lf 11879694480) (lf 981886979388424244) (lf 11879694480) (lf 11879694480)) (node (lf 122610245066907) (lf 124807321698330) (lf 122610245066907) (lf 122610245066907)) (node (lf 1720444884832141422) (lf 8191201127926667378710) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 2214731791) (lf 125353386082390) (lf 2214731791) (lf 2214731791)) (node (lf 68723570860085) (lf 1035930175722405946) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892455) (lf 891816086956720188) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 1153022670414479392) (lf 3359023) (lf 3359023))) (node (node (lf 1288081172622163990) (lf 1035923578652311596) (lf 1288081172622163990) (lf 1288081172622163990)) (node (lf 7047094345) (lf 1144027563506188366) (lf 7047094345) (lf 7047094345)) (node (lf 7584194637) (lf 7674638245168773726220) (lf 7584194637) (lf 7584194637)) (node (lf 3490139) (lf 7231970450385677025328) (lf 3490139) (lf 3490139))) (node (node (lf 12416589993) (lf 139646433361964) (lf 12416589993) (lf 12416589993)) (node (lf 131406606491791) (lf 1135033558256975974) (lf 131406606491791) (lf 131406606491791)) (node (lf 7852564533) (lf 936853185627815950) (lf 7852564533) (lf 7852564533)) (node (lf 9060401157) (lf 999913479236993104) (lf 9060401157) (lf 9060401157)))) (node (node (node (lf 598021) (lf 981886979388424197) (lf 598021) (lf 598021)) (node (lf 12819308723) (lf 1026933971449659444) (lf 12819308723) (lf 12819308723)) (node (lf 6376087631) (lf 1022431475360464928) (lf 6376087631) (lf 6376087631)) (node (lf 141304359002361) (lf 140747555438614) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 11879587985) (lf 1117012563415990362) (lf 11879587985) (lf 11879587985)) (node (lf 3825606689) (lf 1035930176393625658) (lf 3825606689) (lf 3825606689)) (node (lf 66528037642343) (lf 124807723843652) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326265) (lf 8560172043696106668064) (lf 3326265) (lf 3326265))) (node (node (lf 12013887651) (lf 918836583665713196) (lf 12013887651) (lf 12013887651)) (node (lf 6107521035) (lf 9298276019115222040654) (lf 6107521035) (lf 6107521035)) (node (lf 8523735143) (lf 1153049057351761932) (lf 8523735143) (lf 8523735143)) (node (lf 3424615) (lf 8560172052492199690288) (lf 3424615) (lf 3424615))) (node (node (lf 11745452171) (lf 7600896323561772761134) (lf 11745452171) (lf 11745452171)) (node (lf 12396716465226540187664) (lf 1022418279878557708) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2040055) (lf 1153035863346249742) (lf 2040055) (lf 2040055)) (node (lf 119852807585797) (lf 1153049061109858372) (lf 119852807585797) (lf 119852807585797)))) (node (node (node (lf 1812045835) (lf 927853682484691020) (lf 1812045835) (lf 1812045835)) (node (lf 1107989974287270038) (lf 1035953265466703924) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 17248805025) (lf 1022418281623388198) (lf 17248805025) (lf 17248805025)) (node (lf 3211529) (lf 1153018271965249562) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 1144039658134208517) (lf 1269787) (lf 1269787)) (node (lf 125907840311491) (lf 1026932871938097228) (lf 125907840311491) (lf 125907840311491)) (node (lf 1117020816129425608) (lf 999917871176597592) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3227973) (lf 8560036937906308562980) (lf 3227973) (lf 3227973))) (node (node (lf 1368103) (lf 1117004865827602476) (lf 1368103) (lf 1368103)) (node (lf 51132458639373) (lf 1135033558256894038) (lf 51132458639373) (lf 51132458639373)) (node (lf 13577312605488510795824) (lf 7305604285601620901902) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3539313) (lf 8560136028093227171896) (lf 3539313) (lf 3539313))) (node (node (lf 25841409253391) (lf 9371864819434403758126) (lf 25841409253391) (lf 25841409253391)) (node (lf 1777875) (lf 1022408384407977998) (lf 1777875) (lf 1777875)) (node (lf 141303956054201) (lf 6493974572352735019030) (lf 141303956054201) (lf 141303956054201)) (node (lf 139647037456428) (lf 1153049061915164752) (lf 139647037456428) (lf 139647037456428)))) (node (node (node (lf 9887797121270329483268) (lf 113258758062158) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 94905178115550791936065562) (lf 918836584336949306) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1892579) (lf 1044959919931719728) (lf 1892579) (lf 1892579)) (node (lf 3490079) (lf 8560027928508030550048) (lf 3490079) (lf 3490079))) (node (node (lf 12684845197) (lf 139646433361925) (lf 12684845197) (lf 12684845197)) (node (lf 127007486189767) (lf 1035940071998275660) (lf 127007486189767) (lf 127007486189767)) (node (lf 1958125) (lf 6493929530858903093260) (lf 1958125) (lf 1958125)) (node (lf 3244369) (lf 6789194543922755797030) (lf 3244369) (lf 3244369))) (node (node (lf 3288670247) (lf 1035947767908483116) (lf 3288670247) (lf 3288670247)) (node (lf 44535523106831) (lf 1135026961187209306) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007219) (lf 7674593210272011567118) (lf 2007219) (lf 2007219)) (node (lf 3416479) (lf 7674737350748855124028) (lf 3416479) (lf 3416479))) (node (node (lf 8781505959783715651750) (lf 9150611976940543574062) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1549287205854838808) (lf 1022407285433204758) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 2072701) (lf 855780696290361366) (lf 2072701) (lf 2072701)) (lf 1135002771930857479))))) (node (node (node (node (node (lf 548869) (lf 112155286732807) (lf 548869) (lf 548869)) (node (lf 3288719405) (lf 9298194936729743179822) (lf 3288719405) (lf 3288719405)) (node (lf 2040025) (lf 1022424877619511318) (lf 2040025) (lf 2040025)) (node (lf 14020088513050675347516) (lf 8560081966206000955414) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3154255887) (lf 113258758275150) (lf 3154255887) (lf 3154255887)) (node (lf 105015911276699) (lf 9150503897146556252218) (lf 105015911276699) (lf 105015911276699)) (node (lf 107598678076773038304280644) (lf 846777891659677752) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211559) (lf 7674638256163890004000) (lf 3211559) (lf 3211559))) (node (node (lf 103364831690892) (lf 1144050653854679160) (lf 103364831690892) (lf 103364831690892)) (node (lf 1035941177416278150) (lf 1135019264605814860) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1958115) (lf 6789122472035066576908) (lf 1958115) (lf 1958115)) (node (lf 3490135) (lf 8191246172719034187814) (lf 3490135) (lf 3490135))) (node (node (lf 7046766629) (lf 1035953265466703916) (lf 7046766629) (lf 7046766629)) (node (lf 100949364644900102929465358) (lf 1035953266137808996) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056371) (lf 7674638246268285353998) (lf 2056371) (lf 2056371)) (node (lf 3359103) (lf 8191291220809935880252) (lf 3359103) (lf 3359103)))) (node (node (node (lf 122887) (lf 136347495333893) (lf 122887) (lf 122887)) (node (lf 11289668610479358230546) (lf 1135009369000722484) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 9224371956382669815962) (lf 1044959918455324698) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304358953151) (lf 140750240268310) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 5435957261) (lf 138546787303429) (lf 5435957261) (lf 5435957261)) (node (lf 68723570810925) (lf 8412697184591615311930) (lf 68723570810925) (lf 68723570810925)) (node (lf 108203214782563297027211302) (lf 103360737542204) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309873) (lf 7969840204539308245024) (lf 3309873) (lf 3309873))) (node (node (lf 270361) (lf 102258474123308) (lf 270361) (lf 270361)) (node (lf 15638012103) (lf 9371927887421373104206) (lf 15638012103) (lf 15638012103)) (node (lf 8389500973) (lf 8560117989505461846028) (lf 8389500973) (lf 8389500973)) (node (lf 3342685) (lf 8191201142220318539824) (lf 3342685) (lf 3342685))) (node (node (lf 3020251171) (lf 918829986595897390) (lf 3020251171) (lf 3020251171)) (node (lf 8781650092566125265038) (lf 1135043453861691504) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2072821) (lf 7674728318260832927758) (lf 2072821) (lf 2072821)) (node (lf 3490021381) (lf 1044957172092174430) (lf 3490021381) (lf 3490021381)))) (node (node (node (lf 598057) (lf 1035930177937129530) (lf 598057) (lf 598057)) (node (lf 16577454265) (lf 119852807929908) (lf 16577454265) (lf 16577454265)) (node (lf 8523604047) (lf 140752723378208) (lf 8523604047) (lf 8523604047)) (node (lf 3162371) (lf 855771900465643546) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 1144034161180262490) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 1135009369001164858) (lf 1597507) (lf 1597507)) (node (lf 62129454227497) (lf 124807858061382) (lf 62129454227497) (lf 62129454227497)) (node (lf 3506491) (lf 936836689597956128) (lf 3506491) (lf 3506491))) (node (node (lf 55528357437477) (lf 1035930175722176556) (lf 55528357437477) (lf 55528357437477)) (node (lf 13893198019) (lf 119854284357718) (lf 13893198019) (lf 13893198019)) (node (lf 7449731119) (lf 6936651389728249266190) (lf 7449731119) (lf 7449731119)) (node (lf 3359083) (lf 936845485690978352) (lf 3359083) (lf 3359083))) (node (node (lf 26941055082509) (lf 837765195719196718) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432081) (lf 1022425976460066828) (lf 14027432081) (lf 14027432081)) (node (lf 66527500640313) (lf 8560289127390813863950) (lf 66527500640313) (lf 66527500640313)) (node (lf 126450682658821) (lf 8191327255104513048646) (lf 126450682658821) (lf 126450682658821)))) (node (node (node (lf 10403045515) (lf 1035940073541779532) (lf 10403045515) (lf 10403045515)) (node (lf 3825639465) (lf 126451354222644) (lf 3825639465) (lf 3825639465)) (node (lf 140752388292816) (lf 140752723427366) (lf 140752388292816) (lf 140752388292816)) (node (lf 3178765) (lf 140750240301082) (lf 3178765) (lf 3178765))) (node (node (lf 6107389979) (lf 1117019160485757030) (lf 6107389979) (lf 6107389979)) (node (lf 15369609413) (lf 1144026463994560588) (lf 15369609413) (lf 15369609413)) (node (lf 1117020815994978472) (lf 127558583386204) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3342663) (lf 8191147092427720228900) (lf 3342663) (lf 3342663))) (node (node (lf 88859811084653856798556166) (lf 113257214492716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306155323533) (lf 1144050653250650198) (lf 130306155323533) (lf 130306155323533)) (node (lf 958547) (lf 6789122473134578204686) (lf 958547) (lf 958547)) (node (lf 3252619) (lf 8560172056890246201400) (lf 3252619) (lf 3252619))) (node (node (lf 11142328842871013425166) (lf 95665028513838) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 134154915823812) (lf 124807321600014) (lf 134154915823812) (lf 134154915823812)) (node (lf 9187586568371679461560) (lf 7305631311597431685142) (lf 9187586568371679461560) (lf 9187586568371679461560)) (node (lf 95666572017710) (lf 1153049062854688862) (lf 95666572017710) (lf 95666572017710))))) (node (node (node (node (lf 77978150488493595035746308) (lf 5771788293) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7583703087) (lf 1144009971320356910) (lf 7583703087) (lf 7583703087)) (node (lf 52233044189211) (lf 124804636835862) (lf 52233044189211) (lf 52233044189211)) (node (lf 141304224653501) (lf 8191183113528157863958) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 783705509597364358) (lf 1135020364855738446) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9224218816401005428890) (lf 8412643141396086767674) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 130307766132901) (lf 1022435875017654328) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260715) (lf 8560081971703559094304) (lf 3260715) (lf 3260715))) (node (node (lf 2214780943) (lf 95661001654316) (lf 2214780943) (lf 2214780943)) (node (lf 5436416071) (lf 9372081008709192351820) (lf 5436416071) (lf 5436416071)) (node (lf 1859787) (lf 8191075021639542636556) (lf 1859787) (lf 1859787)) (node (lf 3277145) (lf 6936804530807277813808) (lf 3277145) (lf 3277145))) (node (node (lf 11342766245) (lf 1144039658134208556) (lf 11342766245) (lf 11342766245)) (node (lf 114912858267791) (lf 1117018059967430756) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224480056518695862450) (lf 8191183109130111352846) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 3473791) (lf 1153040264479834172) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1171591) (lf 138546787024903) (lf 1171591) (lf 1171591)) (node (lf 33538930286643) (lf 1026932871938015284) (lf 33538930286643) (lf 33538930286643)) (node (lf 1567320846287716428) (lf 1022413883174158368) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 140204310257855) (lf 891795195766030358) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 9731956877) (lf 139647037456470) (lf 9731956877) (lf 9731956877)) (node (lf 17114325179) (lf 9298140900131284402234) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266394278) (lf 1044959920737026108) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424565) (lf 936853186835775520) (lf 3424565) (lf 3424565))) (node (node (lf 2617548835) (lf 119852807651372) (lf 2617548835) (lf 2617548835)) (node (lf 15638077641) (lf 9298185947122674466894) (lf 15638077641) (lf 15638077641)) (node (lf 16980484301) (lf 1153024868095590412) (lf 16980484301) (lf 16980484301)) (node (lf 3391845) (lf 891817191635730480) (lf 3391845) (lf 3391845))) (node (node (lf 3959808043) (lf 1026916379263402030) (lf 3959808043) (lf 3959808043)) (node (lf 62127843434569) (lf 138001326563388) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147495) (lf 891790797719519246) (lf 8121147495) (lf 8121147495)) (node (lf 102263641554988) (lf 8191246189211708604484) (lf 102263641554988) (lf 102263641554988)))) (node (node (node (lf 1646727) (lf 1116994970222804999) (lf 1646727) (lf 1646727)) (node (lf 12819259559) (lf 138546787303476) (lf 12819259559) (lf 12819259559)) (node (lf 140202699612367) (lf 846766896543399972) (lf 140202699612367) (lf 140202699612367)) (node (lf 3416479) (lf 8191075029336124031002) (lf 3416479) (lf 3416479))) (node (node (lf 1237126) (lf 125351842578437) (lf 1237126) (lf 1237126)) (node (lf 14161600707) (lf 9372080998813587701818) (lf 14161600707) (lf 14161600707)) (node (lf 108807751456828358694338600) (lf 140752723689542) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408193) (lf 1153040262600785952) (lf 3408193) (lf 3408193))) (node (node (lf 88255274378863047984037892) (lf 1144016568389681196) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14698504331) (lf 1035953265466703958) (lf 14698504331) (lf 14698504331)) (node (lf 17114718415) (lf 675618015605342222) (lf 17114718415) (lf 17114718415)) (node (lf 3285391) (lf 1153040263674527792) (lf 3285391) (lf 3285391))) (node (node (lf 90673421238059478307651620) (lf 7600977388355065577518) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5839151171) (lf 1022439170599796748) (lf 5839151171) (lf 5839151171)) (node (lf 141303956300009) (lf 6493947550754970746902) (lf 141303956300009) (lf 141303956300009)) (node (lf 136347495268357) (lf 1153043563685855302) (lf 136347495268357) (lf 136347495268357)))) (node (node (node (lf 13624369291) (lf 1117004865827602439) (lf 13624369291) (lf 13624369291)) (node (lf 11511308765289616048152) (lf 136347495825460) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 140751985574048) (lf 846773495223779376) (lf 140751985574048) (lf 140751985574048)) (node (lf 3293453) (lf 1153030366593335322) (lf 3293453) (lf 3293453))) (node (node (lf 120409073868939) (lf 1144040757645852677) (lf 120409073868939) (lf 120409073868939)) (node (lf 56630687899719) (lf 9150566957436944203852) (lf 56630687899719) (lf 56630687899719)) (node (lf 909411) (lf 140752723886174) (lf 909411) (lf 909411)) (node (lf 3408207) (lf 8560118002699601379364) (lf 3408207) (lf 3408207))) (node (node (lf 11745419427) (lf 119852807929900) (lf 11745419427) (lf 11745419427)) (node (lf 1062962225558880396) (lf 9150612001129799385178) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974899) (lf 7305631307199385174030) (lf 974899) (lf 974899)) (node (lf 3449251) (lf 8191327247407931654200) (lf 3449251) (lf 3449251))) (node (node (lf 105015240155303) (lf 8412697177994545545262) (lf 105015240155303) (lf 105015240155303)) (node (lf 47834326425623) (lf 1022435872199081998) (lf 47834326425623) (lf 47834326425623)) (node (lf 1040507) (lf 8560009908611962896406) (lf 1040507) (lf 1040507)) (lf 1026916381612605486)))) (node (node (node (node (lf 1335435) (lf 119855827861556) (lf 1335435) (lf 1335435)) (node (lf 91882494582086001678942224) (lf 918836583665713204) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 104576584825608357357895706) (lf 1022407285701640218) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1139548161054703804) (lf 7674692293861860409366) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 927837190347636870) (lf 119855827861590) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 4094124077) (lf 9298086856935755857978) (lf 4094124077) (lf 4094124077)) (node (lf 8707908163813707907236) (lf 104466221916220) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3457325) (lf 828750298540867616) (lf 3457325) (lf 3457325))) (node (node (lf 6375563287) (lf 95663283355692) (lf 6375563287) (lf 6375563287)) (node (lf 5973286981) (lf 113257214558286) (lf 5973286981) (lf 5973286981)) (node (lf 1941613) (lf 8191093036038052151308) (lf 1941613) (lf 1941613)) (node (lf 3391835) (lf 8560118009296671146032) (lf 3391835) (lf 3391835))) (node (node (lf 11879653541) (lf 1144040757645852716) (lf 11879653541) (lf 11879653541)) (node (lf 122609439694991) (lf 9372063007504822370404) (lf 122609439694991) (lf 122609439694991)) (node (lf 8121131061) (lf 1153024868229808142) (lf 8121131061) (lf 8121131061)) (node (lf 102263641554949) (lf 1153049060572987452) (lf 102263641554949) (lf 102263641554949)))) (node (node (node (lf 204807) (lf 918836587625283642) (lf 204807) (lf 204807)) (node (lf 11363716799950966136882) (lf 1144026463994478644) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 69825364451415) (lf 124807321747488) (lf 69825364451415) (lf 69825364451415)) (node (lf 9445881521099733975230) (lf 8191291199919214952470) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10805715085) (lf 119855828041818) (lf 10805715085) (lf 10805715085)) (node (lf 4094107697) (lf 9150611983537613340730) (lf 4094107697) (lf 4094107697)) (node (lf 1908841) (lf 15235268700) (lf 1908841) (lf 1908841)) (node (lf 3211577) (lf 140750240350240) (lf 3211577) (lf 3211577))) (node (node (lf 11476967587) (lf 136347495333932) (lf 11476967587) (lf 11476967587)) (node (lf 6107537483) (lf 1117005965339525198) (lf 6107537483) (lf 6107537483)) (node (lf 8523751535) (lf 1153030365653811212) (lf 8523751535) (lf 8523751535)) (node (lf 3539301) (lf 140750240481328) (lf 3539301) (lf 3539301))) (node (node (lf 90067113590792198824411146) (lf 1135002771930906670) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396716465226540220488) (lf 1022405085738827788) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7986798679) (lf 936826793993306126) (lf 7986798679) (lf 7986798679)) (node (lf 113258757996588) (lf 8560226106682844512324) (lf 113258757996588) (lf 113258757996588)))) (node (node (node (lf 109962438246534) (lf 1144016568389681157) (lf 109962438246534) (lf 109962438246534)) (node (lf 16577454231) (lf 1117012562409111604) (lf 16577454231) (lf 16577454231)) (node (lf 14967054497) (lf 124805576359972) (lf 14967054497) (lf 14967054497)) (node (lf 3547567) (lf 7231916395095520575514) (lf 3547567) (lf 3547567))) (node (node (lf 3825475609) (lf 1135032458745249797) (lf 3825475609) (lf 3825475609)) (node (lf 11953940561512800755716) (lf 9298086866831360507980) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 136904835915945) (lf 1022439175163199568) (lf 136904835915945) (lf 136904835915945)) (node (lf 3547567) (lf 8560289137286418513952) (lf 3547567) (lf 3547567))) (node (node (lf 125355601207458) (lf 1026932871938015276) (lf 125355601207458) (lf 125355601207458)) (node (lf 51132727140421) (lf 1144039658134208598) (lf 51132727140421) (lf 51132727140421)) (node (lf 13577312605488510992464) (lf 5903651735997144842254) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3457393) (lf 1153049059767681072) (lf 3457393) (lf 3457393))) (node (node (lf 90673421238059478307602444) (lf 918829989012013102) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1728707) (lf 1022401787338113038) (lf 1728707) (lf 1728707)) (node (lf 141303956283577) (lf 8191048005539336503318) (lf 141303956283577) (lf 141303956283577)) (node (lf 138546786959367) (lf 140751447752784) (lf 138546786959367) (lf 138546786959367)))) (node (node (node (lf 9887797105876965343236) (lf 1135019265344110668) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11585104750433446281258) (lf 1144050653250650164) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 811075) (lf 124806381666352) (lf 811075) (lf 811075)) (node (lf 3162391) (lf 1153049058291286042) (lf 3162391) (lf 3162391))) (node (node (lf 12684894363) (lf 138546787516421) (lf 12684894363) (lf 12684894363)) (node (lf 98530627489893313900199942) (lf 1026932872743518284) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811051) (lf 8190993956846249820172) (lf 811051) (lf 811051)) (node (lf 3539279) (lf 1153029267752779812) (lf 3539279) (lf 3539279))) (node (node (lf 8486285992611741450374) (lf 138546787303468) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 52232238784587) (lf 9150621008329054142554) (lf 52232238784587) (lf 52232238784587)) (node (lf 2023669) (lf 8560009904213916385294) (lf 2023669) (lf 2023669)) (node (lf 3219847) (lf 972881985733853244) (lf 3219847) (lf 3219847))) (node (node (lf 131403519221903) (lf 9371927869829187059758) (lf 131403519221903) (lf 131403519221903)) (node (lf 103367511432038939215052822) (lf 140752723230734) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2089211) (lf 1153012774138593302) (lf 2089211) (lf 2089211)) (lf 95665028186119)))) (node (node (node (node (lf 106501) (lf 126452897726516) (lf 106501) (lf 106501)) (node (lf 97318457376912) (lf 1026922976333217844) (lf 97318457376912) (lf 97318457376912)) (node (lf 1126021967331868874) (lf 1022424877887946778) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1720444884832141406) (lf 1153024868766679062) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 3288473615) (lf 126452897726550) (lf 3288473615) (lf 3288473615)) (node (lf 68723570860077) (lf 102262098280506) (lf 68723570860077) (lf 68723570860077)) (node (lf 57731273252903) (lf 936852083230507068) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408175) (lf 855787294031314976) (lf 3408175) (lf 3408175))) (node (node (lf 1288081172622163982) (lf 95665028186156) (lf 1288081172622163982) (lf 1288081172622163982)) (node (lf 7047159881) (lf 8412697195586731589710) (lf 7047159881) (lf 7047159881)) (node (lf 7584194605) (lf 792710506405560332) (lf 7584194605) (lf 7584194605)) (node (lf 3539291) (lf 7305757426680649449520) (lf 3539291) (lf 3539291))) (node (node (lf 15637815465) (lf 1135043453861691436) (lf 15637815465) (lf 15637815465)) (node (lf 8781650092566125297862) (lf 1144040757645934694) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980582645) (lf 104463134851086) (lf 16980582645) (lf 16980582645)) (node (lf 119855827861509) (lf 140751448555600) (lf 119855827861509) (lf 119855827861509)))) (node (node (node (lf 204817) (lf 981886982408585274) (lf 204817) (lf 204817)) (node (lf 12416606375) (lf 113257214492724) (lf 12416606375) (lf 12416606375)) (node (lf 8523604059) (lf 1022435873407041568) (lf 8523604059) (lf 8523604059)) (node (lf 17249067261) (lf 8560289131788860375062) (lf 17249067261) (lf 17249067261))) (node (node (lf 14027071633) (lf 1135026961187028997) (lf 14027071633) (lf 14027071633)) (node (lf 175925887434800) (lf 9150620990736868098106) (lf 175925887434800) (lf 175925887434800)) (node (lf 62129454243913) (lf 1022439174357893188) (lf 62129454243913) (lf 62129454243913)) (node (lf 3359035) (lf 1153029267484344352) (lf 3359035) (lf 3359035))) (node (node (lf 8338730055520019054755) (lf 927843783054671916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893214411) (lf 9372062995410194464846) (lf 13893214411) (lf 13893214411)) (node (lf 7449927759) (lf 5682272792713718054926) (lf 7449927759) (lf 7449927759)) (node (lf 3457383) (lf 1153029268558086192) (lf 3457383) (lf 3457383))) (node (node (lf 12550758563) (lf 837765193974366254) (lf 12550758563) (lf 12550758563)) (node (lf 12396716465226405969936) (lf 846753702403866636) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 17114783975) (lf 8191327224318187470862) (lf 17114783975) (lf 17114783975)) (node (lf 119855827861548) (lf 936857580318883910) (lf 119855827861548) (lf 119855827861548)))) (node (node (node (lf 5033271307) (lf 112155958018053) (lf 5033271307) (lf 5033271307)) (node (lf 1107986675349635222) (lf 125351842578484) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 17248755921) (lf 846767996055027750) (lf 17248755921) (lf 17248755921)) (node (lf 3227913) (lf 855787293628661786) (lf 3227913) (lf 3227913))) (node (node (lf 3959644179) (lf 1144039658738401380) (lf 3959644179) (lf 3959644179)) (node (lf 15369543875) (lf 1035940071327055948) (lf 15369543875) (lf 15369543875)) (node (lf 1117020816129425576) (lf 1022439175700070488) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3260741) (lf 6936768495413189017636) (lf 3260741) (lf 3260741))) (node (node (lf 25841275035683) (lf 1135019264605519916) (lf 25841275035683) (lf 25841275035683)) (node (lf 100344827885064449117683724) (lf 136347495825494) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13577312605488242360368) (lf 7674539167076483022862) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 3359091) (lf 1153024871048380472) (lf 3359091) (lf 3359091))) (node (node (lf 11142049619144025096206) (lf 927837188266770478) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 1728709) (lf 1022413881966198798) (lf 1728709) (lf 1728709)) (node (lf 136904835801273) (lf 6789122477532624715798) (lf 136904835801273) (lf 136904835801273)) (node (lf 95666571739182) (lf 999917870841036888) (lf 95666571739182) (lf 95666571739182)))) (node (node (node (lf 13758472331) (lf 981897977524863054) (lf 13758472331) (lf 13758472331)) (node (lf 11585104749883086422042) (lf 8043699252721969889338) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1859779) (lf 1044931878828441648) (lf 1859779) (lf 1859779)) (node (lf 3522847) (lf 6789194540624220913696) (lf 3522847) (lf 3522847))) (node (node (lf 1319053) (lf 139647037456496) (lf 1319053) (lf 1319053)) (node (lf 127007486173379) (lf 9150621000632472748108) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941731) (lf 6936651388628737638412) (lf 1941731) (lf 1941731)) (node (lf 3260753) (lf 8560081975002093977638) (lf 3260753) (lf 3260753))) (node (node (lf 3825541159) (lf 119854284357676) (lf 3825541159) (lf 3825541159)) (node (lf 52232238784527) (lf 1144034160576168026) (lf 52232238784527) (lf 52232238784527)) (node (lf 2023651) (lf 8191102044336818536462) (lf 2023651) (lf 2023651)) (node (lf 3441021) (lf 7969885255928744820796) (lf 3441021) (lf 3441021))) (node (node (lf 8781442908838841073806) (lf 9298185929530488422446) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12691900403601495359512) (lf 1022408384944848918) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 68727329366109) (lf 7231916392896497319958) (lf 68727329366109) (lf 68727329366109)) (lf 1135002772669693998))))) (node (node (node (node (node (lf 90119) (lf 112159246352436) (lf 90119) (lf 90119)) (node (lf 62125695688749) (lf 9371981913024715604014) (lf 62125695688749) (lf 62125695688749)) (node (lf 16711885001) (lf 1022425977131155478) (lf 16711885001) (lf 16711885001)) (node (lf 14020088513050675216444) (lf 1153018271696814102) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 5301985295) (lf 1117005965339246597) (lf 5301985295) (lf 5301985295)) (node (lf 9224227824150620029098) (lf 9298077849736501100602) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 107598678076773038304280612) (lf 1022420481854636088) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227943) (lf 7969786161343779700768) (lf 3227943) (lf 3227943))) (node (node (lf 2214813719) (lf 1144052852273938437) (lf 2214813719) (lf 2214813719)) (node (lf 1035941177349128326) (lf 1144026463994773580) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056431) (lf 7231844329804901122060) (lf 2056431) (lf 2056431)) (node (lf 3178841) (lf 8191291208715307974694) (lf 3178841) (lf 3178841))) (node (node (lf 3825606697) (lf 125351842578476) (lf 3825606697) (lf 3825606697)) (node (lf 100949364644899552838074382) (lf 9150621013826612281444) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1859795) (lf 7969786151448175050766) (lf 1859795) (lf 1859795)) (node (lf 3383707) (lf 1153035866433257532) (lf 3383707) (lf 3383707)))) (node (node (node (lf 188423) (lf 136347495333895) (lf 188423) (lf 188423)) (node (lf 1532083) (lf 1144016568389681204) (lf 1532083) (lf 1532083)) (node (lf 68725718605901) (lf 140752723329050) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304358887647) (lf 7674728322658879438870) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 3288604689) (lf 138546787303431) (lf 3288604689) (lf 3288604689)) (node (lf 16980091067) (lf 8486484160886587736122) (lf 16980091067) (lf 16980091067)) (node (lf 131407277777095) (lf 124807186972732) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162419) (lf 8191201133424225517600) (lf 3162419) (lf 3162419))) (node (node (lf 270353) (lf 112155286732844) (lf 270353) (lf 270353)) (node (lf 14027399365) (lf 8486529207877977800782) (lf 14027399365) (lf 14027399365)) (node (lf 7315497005) (lf 855787292689137676) (lf 7315497005) (lf 7315497005)) (node (lf 3318163) (lf 8560136023695180660784) (lf 3318163) (lf 3318163))) (node (node (lf 3959791659) (lf 927837185984856110) (lf 3959791659) (lf 3959791659)) (node (lf 8781650092016033906830) (lf 1144050653250650224) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007269) (lf 8191237152325639897102) (lf 2007269) (lf 2007269)) (node (lf 3490021383) (lf 140752388079710) (lf 3490021383) (lf 3490021383)))) (node (node (node (lf 79791760605869320014184452) (lf 102262098051077) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12416508055) (lf 125351037157428) (lf 12416508055) (lf 12416508055)) (node (lf 14967070927) (lf 1022408385884373028) (lf 14967070927) (lf 14967070927)) (node (lf 3187075) (lf 7305631313796454940698) (lf 3187075) (lf 3187075))) (node (node (lf 5838675991) (lf 1035953265466703877) (lf 5838675991) (lf 5838675991)) (node (lf 4765294659) (lf 1144016568390123578) (lf 4765294659) (lf 4765294659)) (node (lf 66527500738633) (lf 999907975571947590) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522875) (lf 8191291205416773091360) (lf 3522875) (lf 3522875))) (node (node (lf 55528894308389) (lf 102262098051116) (lf 55528894308389) (lf 55528894308389)) (node (lf 14698537163) (lf 1117012562409111638) (lf 14698537163) (lf 14698537163)) (node (lf 17114718439) (lf 855766402102116366) (lf 17114718439) (lf 17114718439)) (node (lf 3391851) (lf 8191291214212866113584) (lf 3391851) (lf 3391851))) (node (node (lf 33538393350157) (lf 9150422825756193669166) (lf 33538393350157) (lf 33538393350157)) (node (lf 941365585509941392) (lf 1022431474018287628) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13872496543863466164312) (lf 1153043559927758862) (lf 13872496543863466164312) (lf 13872496543863466164312)) (node (lf 126452897726508) (lf 1153040265150922822) (lf 126452897726508) (lf 126452897726508)))) (node (node (node (lf 11476787339) (lf 112157702848517) (lf 11476787339) (lf 11476787339)) (node (lf 3825639449) (lf 1117019159478976564) (lf 3825639449) (lf 3825639449)) (node (lf 122060287901856) (lf 1022418282294476848) (lf 122060287901856) (lf 122060287901856)) (node (lf 3195149) (lf 1153029267081691162) (lf 3195149) (lf 3195149))) (node (node (lf 12550627467) (lf 1135033558256893957) (lf 12550627467) (lf 12550627467)) (node (lf 1026932878649893058) (lf 8412697194487219961932) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 909421) (lf 17181728860) (lf 909421) (lf 909421)) (node (lf 3375437) (lf 8560081973902582349860) (lf 3375437) (lf 3375437))) (node (node (lf 10847144904496058220550) (lf 1117005965339246636) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1062963875027697860) (lf 1144052852273938518) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 958515) (lf 6936696425724523053070) (lf 958515) (lf 958515)) (node (lf 3375481) (lf 7969885253729721565240) (lf 3375481) (lf 3375481))) (node (node (lf 11142328842320922066958) (lf 1116988373153267758) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 52232775721031) (lf 1022424877082640398) (lf 52232775721031) (lf 52232775721031)) (node (lf 9445854497302006923448) (lf 7674566193072293806102) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 981880385338818606)))) (node (node (node (node (lf 1138823) (lf 5771788295) (lf 1138823) (lf 1138823)) (node (lf 7583703085) (lf 9298276001523035996206) (lf 7583703085) (lf 7583703085)) (node (lf 51133398212635) (lf 1022439171270885398) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153060609606975724) (lf 8560117995003019984918) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 927820697673220230) (lf 1144027563506122757) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9224227823600260169882) (lf 8486430117691059191866) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 128108474179749) (lf 124806918537272) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375405) (lf 1153018272367902752) (lf 3375405) (lf 3375405))) (node (node (lf 6375612439) (lf 837765192095219756) (lf 6375612439) (lf 6375612439)) (node (lf 5973286983) (lf 981897974504931406) (lf 5973286983) (lf 5973286983)) (node (lf 1859755) (lf 8560009903114404757516) (lf 1859755) (lf 1859755)) (node (lf 3293529) (lf 7231952435987167510576) (lf 3293529) (lf 3293529))) (node (node (lf 11879653543) (lf 126451354222636) (lf 11879653543) (lf 11879653543)) (node (lf 122609573945487) (lf 1135032458745348196) (lf 122609573945487) (lf 122609573945487)) (node (lf 2007157) (lf 1153022669206519822) (lf 2007157) (lf 2007157)) (node (lf 3506559) (lf 999902477678247996) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1237127) (lf 138547525812276) (lf 1237127) (lf 1237127)) (node (lf 31339638579237) (lf 112157702848564) (lf 31339638579237) (lf 31339638579237)) (node (lf 191323345494092) (lf 1022418281220735008) (lf 191323345494092) (lf 191323345494092)) (node (lf 140203773386943) (lf 8191246163922941165590) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10805715087) (lf 1035947770123173978) (lf 10805715087) (lf 10805715087)) (node (lf 140200551866543) (lf 9371927876426256826426) (lf 140200551866543) (lf 140200551866543)) (node (lf 8781695141208057757862) (lf 140754334220348) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473717) (lf 972881983854805024) (lf 3473717) (lf 3473717))) (node (node (lf 3422855203) (lf 125351036878892) (lf 3422855203) (lf 3422855203)) (node (lf 15638143177) (lf 9371972923417646891086) (lf 15638143177) (lf 15638143177)) (node (lf 138554371768524) (lf 882809989965053964) (lf 138554371768524) (lf 138554371768524)) (node (lf 3424613) (lf 972881984928546864) (lf 3424613) (lf 3424613))) (node (node (lf 3154468875) (lf 1035923578652360750) (lf 3154468875) (lf 3154468875)) (node (lf 62127843434513) (lf 1022395190134030348) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121147479) (lf 8191246159524894654478) (lf 8121147479) (lf 8121147479)) (node (lf 112155286667269) (lf 8560181070686570725444) (lf 112155286667269) (lf 112155286667269)))) (node (node (node (lf 1384593) (lf 1116994971229945914) (lf 1384593) (lf 1384593)) (node (lf 12819259543) (lf 139646433148980) (lf 12819259543) (lf 12819259543)) (node (lf 139652943790286) (lf 1022420480512458788) (lf 139652943790286) (lf 139652943790286)) (node (lf 3449251) (lf 1153009475872096282) (lf 3449251) (lf 3449251))) (node (node (lf 2214797335) (lf 125353386180708) (lf 2214797335) (lf 2214797335)) (node (lf 1613893) (lf 927853679196356684) (lf 1613893) (lf 1613893)) (node (lf 136904835916005) (lf 1022435876628267088) (lf 136904835916005) (lf 136904835916005)) (node (lf 3440961) (lf 999887084515459104) (lf 3440961) (lf 3440961))) (node (node (lf 88255274414891845003001860) (lf 927853678659469356) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1679437) (lf 125351842578518) (lf 1679437) (lf 1679437)) (node (lf 17114718383) (lf 8191029986742780477454) (lf 17114718383) (lf 17114718383)) (node (lf 3375473) (lf 999895880608481328) (lf 3375473) (lf 3375473))) (node (node (lf 90673421184014633310388236) (lf 918829987267182638) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6107586627) (lf 1044959917515800588) (lf 6107586627) (lf 6107586627)) (node (lf 141303956299961) (lf 855768601662275606) (lf 141303956299961) (lf 141303956299961)) (node (lf 136347495268359) (lf 1153049061244076102) (lf 136347495268359) (lf 136347495268359)))) (node (node (node (lf 7453250302387237781643) (lf 1117004866834595916) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16711622825) (lf 138546787516468) (lf 16711622825) (lf 16711622825)) (node (lf 1859683) (lf 1022431476434206768) (lf 1859683) (lf 1859683)) (node (lf 3326221) (lf 8191291202118238208026) (lf 3326221) (lf 3326221))) (node (node (lf 119859250946186) (lf 1144040758250029158) (lf 119859250946186) (lf 119859250946186)) (node (lf 47834057990211) (lf 9298140910026889052236) (lf 47834057990211) (lf 47834057990211)) (node (lf 909387) (lf 140753059471464) (lf 909387) (lf 909387)) (node (lf 3440975) (lf 8191201135623248773156) (lf 3440975) (lf 3440975))) (node (node (lf 127005338427555) (lf 125351037157420) (lf 127005338427555) (lf 127005338427555)) (node (lf 1062963875027648652) (lf 9298185953719744233562) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 811059) (lf 7674566188674247294990) (lf 811059) (lf 811059)) (node (lf 3473785) (lf 1153043562746331192) (lf 3473785) (lf 3473785))) (node (node (lf 97318524477583) (lf 981880383795314734) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232641372183) (lf 124804099964942) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007707) (lf 1153009475603660822) (lf 1007707) (lf 1007707)) (lf 1035923578652311557)))) (node (node (node (node (lf 1597579) (lf 125351036878853) (lf 1597579) (lf 1597579)) (node (lf 97318457376912) (lf 927843783054671924) (lf 97318457376912) (lf 97318457376912)) (node (lf 104576584816600607743361050) (lf 1022418280818081818) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2089087) (lf 7969840199041750106134) (lf 2089087) (lf 2089087))) (node (node (lf 1187857) (lf 125351037157381) (lf 1187857) (lf 1187857)) (node (lf 8389107771) (lf 9371873833230728282170) (lf 8389107771) (lf 8389107771)) (node (lf 9003056068993060733092) (lf 882808887701962812) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3506477) (lf 8191183119025716002848) (lf 3506477) (lf 3506477))) (node (node (lf 6375563279) (lf 981880382318559276) (lf 6375563279) (lf 6375563279)) (node (lf 7047028805) (lf 1117005965339312206) (lf 7047028805) (lf 7047028805)) (node (lf 7584194661) (lf 1153011673955860492) (lf 7584194661) (lf 7584194661)) (node (lf 3440987) (lf 1153022671488221232) (lf 3440987) (lf 3440987))) (node (node (lf 12416524453) (lf 136347495825452) (lf 12416524453) (lf 12416524453)) (node (lf 131406606491847) (lf 9372081021903331885156) (lf 131406606491847) (lf 131406606491847)) (node (lf 8389566565) (lf 882809990099271694) (lf 8389566565) (lf 8389566565)) (node (lf 112159246352389) (lf 999907981678854214) (lf 112159246352389) (lf 112159246352389)))) (node (node (node (lf 204805) (lf 927843786880041018) (lf 204805) (lf 204805)) (node (lf 11363716799950764785700) (lf 113255469662260) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 6376087639) (lf 1022424878290599968) (lf 6376087639) (lf 6376087639)) (node (lf 9445881521099197104318) (lf 1153035863883120662) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 11879456909) (lf 1117012562409111557) (lf 11879456909) (lf 11879456909)) (node (lf 4094107681) (lf 9298185936127558189114) (lf 4094107681) (lf 4094107681)) (node (lf 62129454243941) (lf 127558584090728) (lf 62129454243941) (lf 62129454243941)) (node (lf 3277113) (lf 7674728328156437577760) (lf 3277113) (lf 3277113))) (node (node (lf 12013838499) (lf 138546787024940) (lf 12013838499) (lf 12013838499)) (node (lf 6107553867) (lf 1135020364117442638) (lf 6107553867) (lf 6107553867)) (node (lf 7584211023) (lf 1153035863212032012) (lf 7584211023) (lf 7584211023)) (node (lf 3359079) (lf 7674728336952530599984) (lf 3359079) (lf 3359079))) (node (node (lf 11745452195) (lf 1144009971319865390) (lf 11745452195) (lf 11745452195)) (node (lf 12396576851988690042896) (lf 1022407284762116108) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17114800375) (lf 8191291195521168441358) (lf 17114800375) (lf 17114800375)) (node (lf 5771722757) (lf 1153035866970128452) (lf 5771722757) (lf 5771722757)))) (node (node (node (lf 1138699) (lf 1144016568994218042) (lf 1138699) (lf 1138699)) (node (lf 855785096216887446) (lf 1135026961187029044) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 17248805073) (lf 1044959919126413348) (lf 17248805073) (lf 17248805073)) (node (lf 3383707) (lf 7674638252865355120666) (lf 3383707) (lf 3383707))) (node (node (lf 5972959257) (lf 1135032458745249799) (lf 5972959257) (lf 5972959257)) (node (lf 13490495683) (lf 9371873843126332932172) (lf 13490495683) (lf 13490495683)) (node (lf 136904835899593) (lf 1044959922079203408) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178821) (lf 1153043561135718432) (lf 3178821) (lf 3178821))) (node (node (lf 15302172834) (lf 1035940071326973996) (lf 15302172834) (lf 15302172834)) (node (lf 44535388872717) (lf 126451354222678) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510992432) (lf 6493947546356924235790) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3482023) (lf 7674692312553558081592) (lf 3482023) (lf 3482023))) (node (node (lf 1433647) (lf 9150503890549486485550) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 1022405085873045518) (lf 14698569923) (lf 14698569923)) (node (lf 141303956185305) (lf 1153006177068728342) (lf 141303956185305) (lf 141303956185305)) (node (lf 138547525812268) (lf 8560289163674697580624) (lf 138547525812268) (lf 138547525812268)))) (node (node (node (lf 81000834017446539126980612) (lf 1144026463994478597) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11585104750433446281242) (lf 1144052852273938484) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 811043) (lf 999895880944042032) (lf 811043) (lf 811043)) (node (lf 3359007) (lf 6789140497428692369440) (lf 3359007) (lf 3359007))) (node (node (lf 1269901) (lf 138546787516423) (lf 1269901) (lf 1269901)) (node (lf 98531217785703672605851654) (lf 9150611993433217990732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 614443) (lf 1152999579327774732) (lf 614443) (lf 614443)) (node (lf 3178833) (lf 1153030367264423972) (lf 3178833) (lf 3178833))) (node (node (lf 1384489) (lf 139646433148972) (lf 1384489) (lf 1384489)) (node (lf 44535523139599) (lf 9371981937213971415130) (lf 44535523139599) (lf 44535523139599)) (node (lf 2007267) (lf 1153009475066789902) (lf 2007267) (lf 2007267)) (node (lf 3375485) (lf 882808887232200764) (lf 3375485) (lf 3375485))) (node (node (lf 105015105904783) (lf 8486529190285791756334) (lf 105015105904783) (lf 105015105904783)) (node (lf 103367511432038389123694614) (lf 1022401787874983958) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056411) (lf 6789194535126662774806) (lf 2056411) (lf 2056411)) (lf 95666572230702)))) (node (node (node (node (lf 303109) (lf 7516618757) (lf 303109) (lf 303109)) (node (lf 11879645328) (lf 1035930175722176564) (lf 11879645328) (lf 11879645328)) (node (lf 1126021967331868826) (lf 1022425977399590938) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1720444884832075870) (lf 936853186164686870) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 5435957263) (lf 9060614230) (lf 5435957263) (lf 5435957263)) (node (lf 4094074925) (lf 1116994970223034426) (lf 4094074925) (lf 4094074925)) (node (lf 108203214782563847118798918) (lf 1022431477239513148) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440943) (lf 7231970441589584003104) (lf 3440943) (lf 3440943))) (node (node (lf 1288081172622131214) (lf 1116988373152940076) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 13490512069) (lf 981897975981359182) (lf 13490512069) (lf 13490512069)) (node (lf 8389501029) (lf 8191147079233580695564) (lf 8389501029) (lf 8389501029)) (node (lf 3195229) (lf 7674692308155511570480) (lf 3195229) (lf 3195229))) (node (node (lf 15637881001) (lf 1144050653250650156) (lf 15637881001) (lf 15637881001)) (node (lf 8191291231262545068174) (lf 9298276032309361573990) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16712114405) (lf 999903580411117582) (lf 16712114405) (lf 16712114405)) (node (lf 9060614149) (lf 999917877283504216) (lf 9060614149) (lf 9060614149)))) (node (node (node (lf 335889) (lf 1026922976333217797) (lf 335889) (lf 335889)) (node (lf 12416606359) (lf 1117005965339246644) (lf 12416606359) (lf 12416606359)) (node (lf 69825364418639) (lf 124805307924512) (lf 69825364418639) (lf 69825364418639)) (node (lf 17249067257) (lf 1153043560464629782) (lf 17249067257) (lf 17249067257))) (node (node (lf 14027202705) (lf 1135026961187028999) (lf 14027202705) (lf 14027202705)) (node (lf 175925887434784) (lf 9298194943326812946490) (lf 175925887434784) (lf 175925887434784)) (node (lf 62129454243881) (lf 1044959921273897028) (lf 62129454243881) (lf 62129454243881)) (node (lf 3391803) (lf 891800693324169248) (lf 3391803) (lf 3391803))) (node (node (lf 1351717) (lf 102260353220652) (lf 1351717) (lf 1351717)) (node (lf 13758980291) (lf 9372081009808703979598) (lf 13758980291) (lf 13758980291)) (node (lf 7449927727) (lf 5903633721598635327502) (lf 7449927727) (lf 7449927727)) (node (lf 3506535) (lf 7674737344151785357360) (lf 3506535) (lf 3506535))) (node (node (lf 12550758539) (lf 8043618181331607306286) (lf 12550758539) (lf 12550758539)) (node (lf 14027448525) (lf 1022420478901846028) (lf 14027448525) (lf 14027448525)) (node (lf 2089207) (lf 1153040261392826382) (lf 2089207) (lf 2089207)) (node (lf 125351036813317) (lf 8191291226307494019142) (lf 125351036813317) (lf 125351036813317)))) (node (node (node (lf 1812062219) (lf 112155958018055) (lf 1812062219) (lf 1812062219)) (node (lf 1107989974287171734) (lf 1117018059967332404) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 14564335777) (lf 1022431475763118118) (lf 14564335777) (lf 14564335777)) (node (lf 3260681) (lf 1153024869035114522) (lf 3260681) (lf 3260681))) (node (node (lf 6107127827) (lf 126451354222597) (lf 6107127827) (lf 6107127827)) (node (lf 13758963909) (lf 112157702930508) (lf 13758963909) (lf 13758963909)) (node (lf 1049465172316979368) (lf 1044959922616074328) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3293509) (lf 855780697229885476) (lf 3293509) (lf 3293509))) (node (node (lf 56628003282983) (lf 1144026463994478636) (lf 56628003282983) (lf 56628003282983)) (node (lf 100344827939107644646129676) (lf 138546787516502) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13577312604388730732592) (lf 8191048001141289992206) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 3391859) (lf 936853188446388280) (lf 3391859) (lf 3391859))) (node (node (lf 11142328842871013457958) (lf 9298086850338686091310) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1777861) (lf 1022418280012775438) (lf 1777861) (lf 1777861)) (node (lf 9445854497302812360920) (lf 6936696430122569564182) (lf 9445854497302812360920) (lf 9445854497302812360920)) (node (lf 837765197262700590) (lf 1153049062452035672) (lf 837765197262700590) (lf 837765197262700590)))) (node (node (node (lf 13758505101) (lf 1026933971449659397) (lf 13758505101) (lf 13758505101)) (node (lf 105016045559987) (lf 8412634134196832010298) (lf 105016045559987) (lf 105016045559987)) (node (lf 1859747) (lf 140749300326448) (lf 1859747) (lf 1859747)) (node (lf 3195173) (lf 6936768493214165762080) (lf 3195173) (lf 3195173))) (node (node (lf 1548449) (lf 1135043453861691397) (lf 1548449) (lf 1548449)) (node (lf 927851487757353094) (lf 9298194953222417596492) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2056429) (lf 7231799293808627335180) (lf 2056429) (lf 2056429)) (node (lf 3342673) (lf 1153018272770555942) (lf 3342673) (lf 3342673))) (node (node (lf 7046766631) (lf 1117012562409111596) (lf 7046766631) (lf 7046766631)) (node (lf 52232104534031) (lf 9298276025712291807322) (lf 52232104534031) (lf 52232104534031)) (node (lf 2023635) (lf 1153012773601722382) (lf 2023635) (lf 2023635)) (node (lf 3473789) (lf 8191246184813662093372) (lf 3473789) (lf 3473789))) (node (node (lf 8781505959783715651726) (lf 9371972905825460846638) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12691900403601495359512) (lf 1022418280549646358) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 68727329235005) (lf 7674638250666331865110) (lf 68727329235005) (lf 68727329235005)) (lf 1144009971924451374))))) (node (node (node (node (node (lf 548871) (lf 113254932578309) (lf 548871) (lf 548871)) (node (lf 3288719401) (lf 1116988373153480750) (lf 3288719401) (lf 3288719401)) (node (lf 16711885001) (lf 1022431474689376278) (lf 16711885001) (lf 16711885001)) (node (lf 14020088513050138345532) (lf 7674674279463350894614) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 81605370723237347941498886) (lf 1117005966346223694) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 9224227824150620029082) (lf 9371864826031473524794) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 107598382910851810972958756) (lf 1022425979412856888) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3309863) (lf 792721501521838112) (lf 3309863) (lf 3309863))) (node (node (lf 2214813711) (lf 1144052852273938439) (lf 2214813711) (lf 2214813711)) (node (lf 1646665) (lf 9298276018015710412876) (lf 1646665) (lf 1646665)) (node (lf 1958091) (lf 7674566187574735667212) (lf 1958091) (lf 1958091)) (node (lf 3211609) (lf 1153040263003439142) (lf 3211609) (lf 3211609))) (node (node (lf 7046832169) (lf 1117018059967332396) (lf 7046832169) (lf 7046832169)) (node (lf 114912858300559) (lf 9298194966416557129828) (lf 114912858300559) (lf 114912858300559)) (node (lf 1859763) (lf 8191147080333092323342) (lf 1859763) (lf 1859763)) (node (lf 3408255) (lf 972880879779774524) (lf 3408255) (lf 3408255)))) (node (node (node (lf 319495) (lf 136348502523956) (lf 319495) (lf 319495)) (node (lf 1466531) (lf 927853678659469364) (lf 1466531) (lf 1466531)) (node (lf 191321265094732) (lf 1022407286104293408) (lf 191321265094732) (lf 191321265094732)) (node (lf 141304358887615) (lf 1153029266813255702) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 5436088337) (lf 138547525812310) (lf 5436088337) (lf 5436088337)) (node (lf 16912982202) (lf 981886980865081402) (lf 16912982202) (lf 16912982202)) (node (lf 131407143297191) (lf 999902478013808700) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277107) (lf 8560136014899087638560) (lf 3277107) (lf 3277107))) (node (node (lf 1319057) (lf 113254932578348) (lf 1319057) (lf 1319057)) (node (lf 15638012101) (lf 1026933972255146062) (lf 15638012101) (lf 15638012101)) (node (lf 16980484325) (lf 7969840193544191967244) (lf 16980484325) (lf 16980484325)) (node (lf 3514795) (lf 1153024870511509552) (lf 3514795) (lf 3514795))) (node (node (lf 3020251147) (lf 95663283404846) (lf 3020251147) (lf 3020251147)) (node (lf 1712209) (lf 1144052852273938544) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 1153029266276384782) (lf 2023543) (lf 2023543)) (node (lf 9060122668) (lf 140753059168360) (lf 9060122668) (lf 9060122668)))) (node (node (node (lf 1187975) (lf 102263641997370) (lf 1187975) (lf 1187975)) (node (lf 16577405095) (lf 7516897332) (lf 16577405095) (lf 16577405095)) (node (lf 17114587355) (lf 1022413883442593828) (lf 17114587355) (lf 17114587355)) (node (lf 3195139) (lf 7674566195271317061658) (lf 3195139) (lf 3195139))) (node (node (lf 5838659603) (lf 1035953265466703879) (lf 5838659603) (lf 5838659603)) (node (lf 13356277955) (lf 9298276008120105762874) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642313) (lf 1022439174492110918) (lf 66528037642313) (lf 66528037642313)) (node (lf 3350935) (lf 8560226086891635212320) (lf 3350935) (lf 3350935))) (node (node (lf 55528894341157) (lf 1116994970222805036) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893197963) (lf 1135026961187029078) (lf 13893197963) (lf 13893197963)) (node (lf 16040911055) (lf 7305586271203111387150) (lf 16040911055) (lf 16040911055)) (node (lf 3457387) (lf 8560226095687728234544) (lf 3457387) (lf 3457387))) (node (node (lf 33538124849165) (lf 9297996778346138517550) (lf 33538124849165) (lf 33538124849165)) (node (lf 1728595) (lf 1022435872064864268) (lf 1728595) (lf 1728595)) (node (lf 13872496543863466164280) (lf 1153049057485979662) (lf 13872496543863466164280) (lf 13872496543863466164280)) (node (lf 7516553221) (lf 999907975236386886) (lf 7516553221) (lf 7516553221)))) (node (node (node (lf 13624270987) (lf 112159246647372) (lf 13624270987) (lf 13624270987)) (node (lf 8120639541) (lf 1135033558256894004) (lf 8120639541) (lf 8120639541)) (node (lf 140752388292768) (lf 846773493613166640) (lf 140752388292768) (lf 140752388292768)) (node (lf 3244301) (lf 7674737332057157451802) (lf 3244301) (lf 3244301))) (node (node (lf 14698111115) (lf 1135033558256893959) (lf 14698111115) (lf 14698111115)) (node (lf 1630279) (lf 8486484170782192386124) (lf 1630279) (lf 1630279)) (node (lf 893003) (lf 1044959923018727518) (lf 893003) (lf 893003)) (node (lf 3457357) (lf 1153018272636338212) (lf 3457357) (lf 3457357))) (node (node (lf 127005338443943) (lf 1135020364117164076) (lf 127005338443943) (lf 127005338443943)) (node (lf 936861435992506508) (lf 8486529214475047567450) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974947) (lf 855771899660337166) (lf 974947) (lf 974947)) (node (lf 3408249) (lf 8191246182614638837816) (lf 3408249) (lf 3408249))) (node (node (lf 105015240155307) (lf 1135002771931185198) (lf 105015240155307) (lf 105015240155307)) (node (lf 52232775720983) (lf 1022425976594284558) (lf 52232775720983) (lf 52232775720983)) (node (lf 9445854496202495295672) (lf 720658409925640214) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 1026916379263352837)))) (node (node (node (node (lf 1335431) (lf 9060401204) (lf 1335431) (lf 1335431)) (node (lf 7583703081) (lf 9372062977818008420398) (lf 7583703081) (lf 7583703081)) (node (lf 104576584825608357357961290) (lf 1044959918186889238) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153060609606975676) (lf 855787293360226326) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 7600842263877932630150) (lf 1144027564110495822) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1548349) (lf 927843785336537146) (lf 1548349) (lf 1548349)) (node (lf 9003074085041039229124) (lf 1044959920468590648) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3391789) (lf 7231952427191074488352) (lf 3391789) (lf 3391789))) (node (node (lf 6375612431) (lf 918829986595848236) (lf 6375612431) (lf 6375612431)) (node (lf 7047028807) (lf 1026933971449725006) (lf 7047028807) (lf 7047028807)) (node (lf 1663147) (lf 6493992581253686394892) (lf 1663147) (lf 1663147)) (node (lf 3342681) (lf 7674674293757002055728) (lf 3342681) (lf 3342681))) (node (node (lf 12416524455) (lf 1117019159478976556) (lf 12416524455) (lf 12416524455)) (node (lf 131405666967695) (lf 1144039658134306916) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389599349) (lf 855787292823355406) (lf 8389599349) (lf 8389599349)) (node (lf 3539327) (lf 140750105575484) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1368199) (lf 139646432870405) (lf 1368199) (lf 1368199)) (node (lf 33538930286629) (lf 1117004865827602484) (lf 33538930286629) (lf 33538930286629)) (node (lf 1826911) (lf 846764697520144416) (lf 1826911) (lf 1826911)) (node (lf 9445881521099734106334) (lf 1153030366324899862) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11879456911) (lf 119854284357637) (lf 11879456911) (lf 11879456911)) (node (lf 17114325167) (lf 8486529196882861523002) (lf 17114325167) (lf 17114325167)) (node (lf 9076843046387410583718) (lf 124808529952848) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522869) (lf 999903581619077152) (lf 3522869) (lf 3522869))) (node (node (lf 3422871587) (lf 126450682724396) (lf 3422871587) (lf 3422871587)) (node (lf 1663051) (lf 1035941171509903438) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 1153029266142167052) (lf 1957999) (lf 1957999)) (node (lf 3457381) (lf 999903582692818992) (lf 3457381) (lf 3457381))) (node (node (lf 3959775267) (lf 95665028235310) (lf 3959775267) (lf 3959775267)) (node (lf 62127843418185) (lf 1022399588180606988) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523800679) (lf 8560181040999756775438) (lf 8523800679) (lf 8523800679)) (node (lf 112155286667271) (lf 1153030369411907652) (lf 112155286667271) (lf 112155286667271)))) (node (node (node (lf 1646737) (lf 1135009369000722437) (lf 1646737) (lf 1646737)) (node (lf 12819161239) (lf 1026940568519524404) (lf 12819161239) (lf 12819161239)) (node (lf 14967054545) (lf 1022425978070679588) (lf 14967054545) (lf 14967054545)) (node (lf 3482023) (lf 6936768489915630878746) (lf 3482023) (lf 3482023))) (node (node (lf 3825410071) (lf 1117018059967332357) (lf 3825410071) (lf 3825410071)) (node (lf 11953832472922519257092) (lf 927853680941187148) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 128108608659657) (lf 124808529150032) (lf 128108608659657) (lf 128108608659657)) (node (lf 3473729) (lf 1044923081460252704) (lf 3473729) (lf 3473729))) (node (node (lf 11275640994) (lf 112155958018092) (lf 11275640994) (lf 11275640994)) (node (lf 44535388921869) (lf 1117018059967332438) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040714415) (lf 8559964868217642598414) (lf 16040714415) (lf 16040714415)) (node (lf 3408241) (lf 140749300269104) (lf 3408241) (lf 3408241))) (node (node (lf 90673421238059478307651596) (lf 8043699246124900122670) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107586579) (lf 140752723214348) (lf 6107586579) (lf 6107586579)) (node (lf 136905775456441) (lf 7305604289999667413014) (lf 136905775456441) (lf 136905775456441)) (node (lf 136348502523948) (lf 8191327260602071187536) (lf 136348502523948) (lf 136348502523948)))) (node (node (node (lf 1155085) (lf 1135019264605519877) (lf 1155085) (lf 1155085)) (node (lf 16644513960) (lf 139646433361972) (lf 16644513960) (lf 16644513960)) (node (lf 827491) (lf 1022435874480783408) (lf 827491) (lf 827491)) (node (lf 3162383) (lf 1153035864151556122) (lf 3162383) (lf 3162383))) (node (node (lf 1319067) (lf 136347495825413) (lf 1319067) (lf 1319067)) (node (lf 56630687883331) (lf 9371927886321861476428) (lf 56630687883331) (lf 56630687883331)) (node (lf 909355) (lf 5903597691702104670220) (lf 909355) (lf 909355)) (node (lf 3457359) (lf 1153024869706203172) (lf 3457359) (lf 3457359))) (node (node (lf 15503515811) (lf 7516897324) (lf 15503515811) (lf 15503515811)) (node (lf 1695823) (lf 9371972930014716657754) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 720654011879129102) (lf 679987) (lf 679987)) (node (lf 3539321) (lf 1153049060304551992) (lf 3539321) (lf 3539321))) (node (node (lf 105015240155279) (lf 9150566940944269787182) (lf 105015240155279) (lf 105015240155279)) (node (lf 103367511432038939215151174) (lf 999877189246369806) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007675) (lf 7305658333195195957270) (lf 1007675) (lf 1007675)) (lf 1035923580867362862)))) (node (node (node (node (lf 1597603) (lf 125353386082356) (lf 1597603) (lf 1597603)) (node (lf 11879694504) (lf 102260353220660) (lf 11879694504) (lf 11879694504)) (node (lf 104576584825607806998102042) (lf 846761398985261082) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544902529118) (lf 846759199492243478) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1140973581) (lf 125351037157383) (lf 1140973581) (lf 1140973581)) (node (lf 33539064504365) (lf 981886979388653626) (lf 33539064504365) (lf 33539064504365)) (node (lf 9003074083391570215076) (lf 1022424880169648188) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522861) (lf 8560118000500578123808) (lf 3522861) (lf 3522861))) (node (node (lf 6375530511) (lf 1026916379263352876) (lf 6375530511) (lf 6375530511)) (node (lf 5973352521) (lf 1135020364117229646) (lf 5973352521) (lf 5973352521)) (node (lf 8389533805) (lf 7231916387398939181068) (lf 8389533805) (lf 8389533805)) (node (lf 3473755) (lf 855787295105056816) (lf 3473755) (lf 3473755))) (node (node (lf 15637749925) (lf 138546787516460) (lf 15637749925) (lf 15637749925)) (node (lf 122609439662223) (lf 1117019159479058534) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389566517) (lf 891817189354029070) (lf 8389566517) (lf 8389566517)) (node (lf 113258757996549) (lf 140750777466950) (lf 113258757996549) (lf 113258757996549)))) (node (node (node (lf 335877) (lf 102263641784378) (lf 335877) (lf 335877)) (node (lf 11363716799950966136868) (lf 981897974504865844) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 69825364451407) (lf 1022425977802244128) (lf 69825364451407) (lf 69825364451407)) (node (lf 9408965512754617893054) (lf 999881586957320214) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14026940557) (lf 1117012562409111559) (lf 14026940557) (lf 14026940557)) (node (lf 4094042145) (lf 9371972912422530613306) (lf 4094042145) (lf 4094042145)) (node (lf 66527500755045) (lf 1022431477776384068) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309881) (lf 882793494069411872) (lf 3309881) (lf 3309881))) (node (node (lf 12013854883) (lf 139646432870444) (lf 12013854883) (lf 12013854883)) (node (lf 6107521091) (lf 1144027563506401358) (lf 6107521091) (lf 6107521091)) (node (lf 7584210991) (lf 140746884349964) (lf 7584210991) (lf 7584210991)) (node (lf 3408231) (lf 882802290162434096) (lf 3408231) (lf 3408231))) (node (node (lf 12550791339) (lf 7527109347266800336942) (lf 12550791339) (lf 12550791339)) (node (lf 12396716465226540220432) (lf 1022413881831981068) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16712130791) (lf 8560226076996030562318) (lf 16712130791) (lf 16712130791)) (node (lf 9060401196) (lf 140750642446404) (lf 9060401196) (lf 9060401196)))) (node (node (node (lf 1006739467) (lf 927853678659469317) (lf 1006739467) (lf 1006739467)) (node (lf 1107989974287270054) (lf 1144034160575987764) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 14966988961) (lf 140752723410980) (lf 14966988961) (lf 14966988961)) (node (lf 3178761) (lf 8191147086930162090010) (lf 3178761) (lf 3178761))) (node (node (lf 5973155865) (lf 1135032459483644004) (lf 5973155865) (lf 5973155865)) (node (lf 13758931139) (lf 981896874993303628) (lf 13758931139) (lf 13758931139)) (node (lf 136904835899561) (lf 140752723771472) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195205) (lf 1153049058693939232) (lf 3195205) (lf 3195205))) (node (node (lf 15302197413) (lf 112157702848556) (lf 15302197413) (lf 15302197413)) (node (lf 51132727140365) (lf 1117019159478976598) (lf 51132727140365) (lf 51132727140365)) (node (lf 111225344864161882050265136) (lf 855768601125404686) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3506545) (lf 8191201146618365050936) (lf 3506545) (lf 3506545))) (node (node (lf 26941189316623) (lf 9298077843139431333934) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564352197) (lf 1022407284896333838) (lf 14564352197) (lf 14564352197)) (node (lf 141303956185273) (lf 6051252714582900473878) (lf 141303956185273) (lf 141303956185273)) (node (lf 139646432804869) (lf 1153043564356943952) (lf 139646432804869) (lf 139646432804869)))) (node (node (node (lf 9887797121270128132100) (lf 1144026464598868044) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11585104750433446215706) (lf 7600977394952135344186) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1876195) (lf 1022439173015715888) (lf 1876195) (lf 1876195)) (node (lf 3408159) (lf 7674584212968361459744) (lf 3408159) (lf 3408159))) (node (node (lf 1548443) (lf 138547525812336) (lf 1548443) (lf 1548443)) (node (lf 98531217821732469624815622) (lf 9371972922318135263308) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 109412288176133264657432618) (lf 5903633720499123699724) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3211601) (lf 1153035864822644772) (lf 3211601) (lf 3211601))) (node (node (lf 2751782949) (lf 1026940568519524396) (lf 2751782949) (lf 2751782949)) (node (lf 52232238784583) (lf 1117012562409291866) (lf 52232238784583) (lf 52232238784583)) (node (lf 2007251) (lf 1153011674090078222) (lf 2007251) (lf 2007251)) (node (lf 3391869) (lf 1153029269363392572) (lf 3391869) (lf 3391869))) (node (node (lf 105015105872015) (lf 1026916380069101614) (lf 105015105872015) (lf 105015105872015)) (node (lf 1777753) (lf 1022405086409916438) (lf 1777753) (lf 1777753)) (node (lf 2056379) (lf 6936768487716607623190) (lf 2056379) (lf 2056379)) (lf 1135002771930857477)))) (node (node (node (node (lf 565253) (lf 7516618759) (lf 565253) (lf 565253)) (node (lf 1466419) (lf 102262098051124) (lf 1466419) (lf 1466419)) (node (lf 1126021967331803290) (lf 1022431474957811738) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 14093884496544902529118) (lf 999903580947988502) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2214731789) (lf 136347495612421) (lf 2214731789) (lf 2214731789)) (node (lf 8389107765) (lf 1135009369000951866) (lf 8389107765) (lf 8389107765)) (node (lf 108203214782563847118798886) (lf 972880880249536572) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457327) (lf 7305757417884556427296) (lf 3457327) (lf 3457327))) (node (node (lf 1288081172219478030) (lf 1135002771930857516) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 14027399367) (lf 9150566958536455831630) (lf 14027399367) (lf 14027399367)) (node (lf 7315693613) (lf 1153018271025725452) (lf 7315693613) (lf 7315693613)) (node (lf 3244381) (lf 7969840213335401267248) (lf 3244381) (lf 3244381))) (node (node (lf 1400875) (lf 1144052852273938476) (lf 1400875) (lf 1400875)) (node (lf 8781587041621250719886) (lf 9372063008604333998182) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2040053) (lf 140750240202766) (lf 2040053) (lf 2040053)) (node (lf 139647037456389) (lf 1044953873557291096) (lf 139647037456389) (lf 139647037456389)))) (node (node (node (lf 598033) (lf 1026922978682372154) (lf 598033) (lf 598033)) (node (lf 12819308711) (lf 1135020364117164084) (lf 12819308711) (lf 12819308711)) (node (lf 6376054863) (lf 1022439171941974048) (lf 6376054863) (lf 6376054863)) (node (lf 17249050873) (lf 1153049058022850582) (lf 17249050873) (lf 17249050873))) (node (node (lf 7674638256168252850316) (lf 1135026961925505114) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 175925887369248) (lf 9371981919621785370682) (lf 175925887369248) (lf 175925887369248)) (node (lf 66528037642341) (lf 140752723673156) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440955) (lf 8191246169420499304480) (lf 3440955) (lf 3440955))) (node (node (lf 55528357404707) (lf 981886979388424236) (lf 55528357404707) (lf 55528357404707)) (node (lf 14698520779) (lf 1026940568519524438) (lf 14698520779) (lf 14698520779)) (node (lf 8523735119) (lf 6493929531958414721038) (lf 8523735119) (lf 8523735119)) (node (lf 3211625) (lf 8191246178216592326704) (lf 3211625) (lf 3211625))) (node (node (lf 33538124898317) (lf 8412553062806469427246) (lf 33538124898317) (lf 33538124898317)) (node (lf 14027448465) (lf 124807321583628) (lf 14027448465) (lf 14027448465)) (node (lf 2023655) (lf 999877188910809102) (lf 2023655) (lf 2023655)) (node (lf 125351036813319) (lf 8560226107782356140102) (lf 125351036813319) (lf 125351036813319)))) (node (node (node (lf 9597722763) (lf 112159246434380) (lf 9597722763) (lf 9597722763)) (node (lf 1107989973884518550) (lf 1135032458745249844) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 17248755873) (lf 1022435873809694758) (lf 17248755873) (lf 17248755873)) (node (lf 3293449) (lf 936853186433122330) (lf 3293449) (lf 3293449))) (node (node (lf 3959644171) (lf 126452897808486) (lf 3959644171) (lf 3959644171)) (node (lf 125907840344261) (lf 1117004865827684428) (lf 125907840344261) (lf 125907840344261)) (node (lf 9150634525732254580904) (lf 140752723837016) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3342661) (lf 7231916400593078714404) (lf 3342661) (lf 3342661))) (node (node (lf 56628003266595) (lf 113255469662252) (lf 56628003266595) (lf 56628003266595)) (node (lf 114912724082829) (lf 139646433362006) (lf 114912724082829) (lf 114912724082829)) (node (lf 974965) (lf 1153006176531857422) (lf 974965) (lf 974965)) (node (lf 3424627) (lf 972881985465417784) (lf 3424627) (lf 3424627))) (node (node (lf 91277957880799342247591950) (lf 981880382318886958) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 2007257) (lf 846754801915494414) (lf 2007257) (lf 2007257)) (node (lf 9445854497302812360888) (lf 855771900197208086) (lf 9445854497302812360888) (lf 9445854497302812360888)) (node (lf 927837185984806917) (lf 140752387293276) (lf 927837185984806917) (lf 927837185984806917)))) (node (node (node (lf 112159850864778) (lf 1026933973798649934) (lf 112159850864778) (lf 112159850864778)) (node (lf 105016045559979) (lf 8486421110491804434490) (lf 105016045559979) (lf 105016045559979)) (node (lf 1876069) (lf 140752723509296) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 855780696961450016) (lf 3309861) (lf 3309861))) (node (node (lf 12684894349) (lf 1135043454599921784) (lf 12684894349) (lf 12684894349)) (node (lf 8486430125394151096454) (lf 9371981929517390020684) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941707) (lf 6051252709085342334988) (lf 1941707) (lf 1941707)) (node (lf 3424599) (lf 8560118003799113007142) (lf 3424599) (lf 3424599))) (node (node (lf 3288670245) (lf 1135026961187029036) (lf 3288670245) (lf 3288670245)) (node (lf 52232104501263) (lf 9372063002007264231514) (lf 52232104501263) (lf 52232104501263)) (node (lf 2023603) (lf 855780695753490446) (lf 2023603) (lf 2023603)) (node (lf 3506557) (lf 1153030368875036732) (lf 3506557) (lf 3506557))) (node (node (lf 8781505959233624260750) (lf 1035923579323858990) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1549304248486395928) (lf 846759199962005526) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 68726792364093) (lf 7969786155846221561878) (lf 68726792364093) (lf 68726792364093)) (lf 102258474123269))))))
set_option maxRecDepth 524288 in
private def p30923 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42163c3864b0e261e0c32a8775084a18042b1840ea10305c44d841df8a66056423885af1e561e243268739093e077c25a847714b93cae299869d8bd618620efc69d0b5e11c42998159093e128c25984b505ce297484281371266146c29985eb02b23cac30c87830f161954327874d0d3e077c4d881f72101421627f907ca10317dc288839f0a2624cc1d39071841a156234ec2250b5e11c429985eb0bee05647958285051a0a3c30c87830f12195432687750e72127c25984b514ba11dc838869d14e141c623b85170c0e180c31285291e6303a4517842514a53cae29985eb033e06dc49989b1040a424430c4f2988ee1a762d085270921077e09b815912660684102855903be0e9c040839e826f1a7453881371dbb148c4994493a0da1e0a09bc4f90a0604dc0c8818b0d3a29c4312849314e642042f4852f0c321e0c32a87750c061a8615089328c4b16342ca849114b9124e34e8a71026e062c0c8818d00a2056453585170a8a29942a689b10a9628f42f4852f0a12141428184f9104e082c8428a21055608941428f311dba3ccc14784b50926189452e8f291e5e1244831858d1e56180c1bf878120e2194e32986a0a10b17a414a81ab03ba1a6434d86550c961dd435e86030aca09ca34ec69d126531ee2a78a3c8d3b04dc34e8c7b14e642062d7816914c931ee34e85452112299234ec137031606448408a5d0a3e11bc0c6852f02b24214539854b0a9a151451e8a6b136229940d08205211631ec24f87350e6e1ce432a864b0c9a1d343a2869d0aae13dc1ba81dea10b29ac2f58137031606448408a5d0a3e14bc10686190f061e2c32a864f0e9a1a7c2aa9085096a26c40b38a64a11b17ac84650978ed61ce2842c52f02b241ae4999011834208140ee413782b241ac098813714a642144d8816d0a9e153451e8a73086e404283dd07b093d422e25984b521022972808ca6b14ca16bc238852f0c2e1e243268739093e12d452e85a52021421609b8a530bda41ac098852f02b2422c539854b0a8a28f45328335213242142389097200b401427b509994d6151428b851514e229742d09010a12f11c439b8a490b66425617884a28e031cec3aa8700a11704dc52985ed20d605648459095085e10dc51e854714ca29ac10584710a5e141c30c87830f121e2c32a864d0c9e1d3439c869f094607740f182e709d202041ce83a70ab142568359095211716bc8455095826e294c49981590bda14bc846c1a12119424e30f9091a0ce0772847c4f70e2e1d543a3508d8c3e1e2c327869f0406077209bd06b026e422e0b78a64826f04dc844c5b31491404628184f9202104de24c906b0262140c27c813714ba422427083270b4a125a09bc13714e229ac28b84710a5e056425a8595093e1cd432a87290e9a1dd424285170bd214bc3018555038224ca844d06b0262140c27c907d8b4a124209bc47120d604dc098852f02b241f424f84b321022974843c4b514d5420628184f9210142160d08932a0fb1ce432687890a5e141c282850309f20f442d1858b08361834310842f20f329cc30bc5eb0c2d40462489011092d41ae524907920d61524532854d14e616bc2f584710a9e28f4297815905e241f283dc5eb20f5420e2d1860ca1031684248507f8e221e14372507d894641ee39c864d0f12185a83cd06b0a9a29cc2a79077147941ae41381730a8e151451e8a7320d641de21e8a48a0d726c48358a48a0eb024c0488063015a02bc73f90739bf2041472850718a5e082c0f1506b82b2151453985b10a8e28f4535852f010a082c835506f8e2241b63c28774a0d717ac30f906703c541a63aa869ea0cf1a7c3aa878aa0cb193c3c5861c892712cc16684810926297235ac0450d6a19763a5865ca0c70b1c17f4fe98b7e3fa2830d0611cf606247455061830a061c74b44a788f2129c288505f8262054282ec03105920cec17e4eb9a0ba3ae41888ec687230e4416482fca0bb0c6418a8eb4a0b3416482d830306020e241638364a0b70c7418f8364a0b30e447f35057805e063c029505580620c8c02950539dae1544764505188f217cc2dd858aa09f0cac2eb84e08cfb1dcc33e504d88ce118c093904b8782014a824c0850235411e2b78414a08b0cac02950438806119a820c3d1205317d42229028a07f153c1d2503d8f0a1aea81dc64b0f0d405623785990a3e405281cc477091d40de1e8841ca06b17d419f8420a06717ac29f83350c2e15a42075031834a09da817c78f057e1b4632986d0a05b038c13d502b8c0e13a41395029868a106a813c47705c6125a812c5970a460a8c30150238bee40861128284a03f17ac80f50198bd6406432a877520261af43258787203f186c30e855f09ca180a809c2750aca404a80ec78720371de435e50198bd61aec3c182750ad6186a80bc22104e540560a38488a02709dc2748602a0230c9c270500f8bd61c4438986550c961dd43c3860109ca185a806c2250515402e2f5854103421864804c4f7200f1e1c802c7790e89400e2c785210c0540062d68fff8b26099c2e44ffd8bda038c13b4ffb8406150415d86191ff31b247fbc7850f053fd629182a10c0d3fce2d186129fe30aa41424fef884216241454fed87a210827f5c42107aa00627f4c4790a9205c42584fe785920c127f2c5bd0c6d136e0d581a51239136626c805109b5) (ReplayFast.packedGroup 6 0x15241b28497091e0f0435bc19709c1193686981370c9a0a047d246a1904e15342a589b1147a024c0428dc48c9b43ac53890d3026e1a82128c25105521932128c2510c991a963a287790dd5193609b90d31f4909468868a73136215047a68a53026e434c12890ef0f12193437f86a5221a29cc2a08f4d14a643ac53890ef0f12193437f90d3026e1894517822514920f242d886b7211a24ca35bca49018633ac413815904b61adc7e583ef07ee118c82683bd0782067425583028d6f056467582e70962299424d826f033a3f8a352ce3d0482093c7b68f0902f629242d883c90c3e0fd418680d707fe09ac38686458e4a1ada30fc3c907e109465248f4d14a60f248698a73136215042f685a70c3e1e1c325875d21d629c409b827104a6090c2df825119d23f7c7b68e3d14ca3c240bd80c5018e057c13586b10c8a1a9411185710bfa3e4414080fd1ce2041476a510d826e17dc885c5bd0c5d44262fb82ad0c69441e32a868ca20b15fc14251038a66185a875c2a521d543fe3a384f6a1d704dc87550d587a2106a7a6c0e91e9942b61788daca15317a42d8861aa10b17dc842841ca12317dc074841f083a143c842c589051904de09b8a5301d204dc7a68a52a06f192c3bb4f8d875215627a6c5f7206d18962f683330a42421209bc5ed21a624cc7a68a2f0666149409b90911f1904de4998f4d145e14942f690a901b2189453990fd0bee13e428090ad054a149c535828b14ba14cc09b820d0afe43bc3c186550e9a155425984b521a93e3653884251f1a0a3c30387750caa1c4487cd0f9081d3e3686982a11f193d362f690a901b21894539893321fa3d342958640a1fb434c2fb847708f214342c38a5d14ca0a2c28f85af0a720a3c152861714e21e0c2ca90c38caa1dd43014f4d9266189453990a901b217b463b90fd1e9a29c4844c5230542430c8774f4da1a617dc1528a6b0c2642242bc8f4d051606dc10b50fd8c4a29cc63b90a901b217b42fb840d215a0a94535861321de146c2bc85a10f0e0a2c52e864b033e11bc3a284f6a15b18943204c778bee14bc29f8541147a26c419d8c75836e1442312d0a901b217b4869863b14d629c4856851721fa26c410590ff084a10345178933042e0a840d08c7718ea13dc3a186550d1a1d343ba81cb0aaa4294301813d0966189287fd0a914d6036487e89b10416434c10b8f4ca1fb17dc0db82ad0a9a18dc2bf828ca15343f48548a7314d6422487f510185c60d92854c61521fa43d48544347868e1bfa87ec5ed21a617dc87e8a73220229c47f98a6b0a5614cc51790ef06661e1c325871321f5440687e90f4a1ff17dc87f82ad0a9a3f9287fd0d3042e3cbc1408e56a1fb29ac844863b14e2434c87e8933042e0a8479150fd8bee06dc156854d050a15fc31b50fb882e43e61e48a48a1ef17dc7f950f58bf21902879ca65136205c425550f18f0a1c42856c5f70a5e14c429b8a65136216ec1568636882717b4209841109da42b2877d0d32147428c30b50ed854a43ae2fb90e98b46183a873c2ad042d439615489b0a1c714fc30e46a18d423e42870c2bf21bf1ddc3bc86caa1bb17a43c187870caa192c3ba87130826104427385630c01436e1e98018a1b310cc5244219a0da1a6210bc219009a085a869ca4921a6435c529834521b1435e21a8a48a1a72924869843514a5434e21785f721ae436c8628a73085e17dc2be90d2a1b729248628a730a96436621f8a3ca1af03a421150d589562992869c2ab0c6d43463508606a19f03a452950cd8e9a15621a3c76b0f110d0e1a383430031432e2f586012193124c863c5eb0b5e14e430c44a388e2128a862c4411491430e2498606a1830ab431850bf855e18c285ec47908fa05ca859d0090c2d1c6632a874309ed19463288718a1530a9453850a78bee0a2c06c84170ac624cc15085230c0542462d185f7212142062908425206710dc2f590810c021dd432a87110f0640ca840c437066a14fc2f5855f0ac6185c0b6840ea0f71de43894137826e41de098818b029d11b61a5846ca07701ac236c3490031077e1a0833d003105b681d8712826f05640ef8137036e24cc4d885330bd641dc30e9067202104de49981df0a6617ac83b861d02b2077c853907708da42a452990b3066a146c29985eb0f0e192c3a2816d09ee04dc0d085af210105b63c186550e9a146c237907a826f1e0c32a874d03be429c51790a914a642cc2fb813702b241dc2368511067a0d0419a851b0a6605b483dca5d0b4a124425990b882db14cc3c3864b0e8a146c2f584f7034226c43c4864d0e720564413907b14ca05b400c50bb8a361e0c32a874d217308342aa507b896a127a236c53308da11dc23c8a5d14ca16bc25a907aa16f425c3c450b3945e41dc28d85330bd642cc30e50b5844a0a32859c52b14e21e0c32a877521630a8485250af8bd61872856c5690c2d42a607490a8a15711ec23e8018a14b14ac2948a71214a2972854d0a7145e0cfc2fb8feca14f146c29983a9041a15643a686550f0641ac5245081a1022992835c5b1087a185a373c7550dcd077e51e81df14ca41ac84050a58b2a180a835d06b214716c452450a18eee1de43a7506b8a6617ac0ac86190f16193c34f906aa13f3fdc3a6509d8f0a1d3284dc2a10c05426619985eb210942461528612a1171554844c20d1265)) (q (ReplayFast.packedGroup 6 0x1874217861914e214ac5178333126606942938a5d08de29ac2f7851309f613e425984b514ca16ec25482e70d4a40862248a3c8d4b14d41d484f70d4a0e02378c7270de11876524861914e214ac5178333126606942938a5d08de29ac2f785130f06187453947838a6610cc2d890b28e771b4c36246198c3224ca350c7550e75187609b84fd09f2442a30cc5ef0a2613fc27e829b0c3a1e143ba861914e61a848528a2f084a294c1e884470835186630e87850eea069414d85ef0a26180c2af856504e61b143698a6b0f1e14cc30c461d834a0a6c2f786990d761e0c30e8a53204229cc139856b218a186a810c1a5026e13f427c85bd0c6218bc157844b136228f42a180850d7b080c0f0461d8d76069414d8ffc826f29ac09b8a730c3a1af486c8a528c3b04dc53985330bd6187409b8a7306a228842f585130f061e143ba9021145e14ac8528933053629c2810c78b0eaa1d1c09b8a730a661af45298351144217ac2898333213229c42938a5d126611bc0d284f69fe31e0c35d8fed8bd618642b582728d7b0f4409b8a7306a228842f584ff09fa106c210842f01b211145248a3d0b6214fc30b87870ef21af44998293206104de09b8a53088e04dc7f5ca531e6313fc27e90d48c4340f43ba4137826e2884310863b14e21a843ba87850d761c4414a8ce98bde038c7fe827509ea411a3bbc4fd09f23f92350c5ef0a26181c14d89328c4304dc51085ef0a2618ec5388295084a28bc85289330eea0694247c7850d763ff209bc51309f613e409b86550c9618845388a530bd2123c2128a2f0a5211244998a5d14d628f4150846f0a6a0cd4852877d0eaa1d1c3a984f72116068425984b521e5123e28081370c5213f424780d92169123e3258a5314920f2432a8a710bd2434c28984110e221e14247465586a229cc31d90ec8c970d44539844704a1123e3ba90d0882711c484a435188261c4c32587870e2219543ba86a114e20d444d881b721a617dc80f828f044a3fc2209c4130d4229c486990a91491104e3bb8a2f0826123c27f86a114e2434c2fb86251fda294a209c6a114e2434c06c8ce908253b762d785390c2d33a63508a711e621dde24785130d4229c42f5893314d60a8429990a5092643ba34fc0af0119123e3508a710d3e33a4247877708ee11e452e8a650b2a147486547778bd61a7c1478ce9091e3b7452990d30bee0d444d881b70eee103c2b485630d4229c430287750caa1e0c30d4edd8d4229c41a889b1036e17ac2fb902121de1e0c32a87751fd5123e2fb848f14a63b74806c50b0b0a108276ec48f14a61a845388351136206dc2fb902121de1e0c32a8edd20194086297853f0a220d1451e500d891e294c2fb874d07a210841a2833f147a28bc29f893314d608347c64c7785e21272247c28f0d4229c42f58425145e24cc29190fd18ee43bc3c186550e9a1dd4301858d0b2a2974171848f0966422c5354413a19e4374209469f8d3e33a606c8351136206dc2f590d30bee209c07480e514a642ac3bb90fa98f715e411483e305ae00623bbc32f066a31ec28846a1854a0d444d881b70bee1a848104745896a1552350c35121c91a7e1a889b1036e17dc15482888c9f066413743518bd6434c2a08ce90c9e0a3c2a085eb0d1e1d143bb82a514e224cc0d08523040642240e7860300de15842ca84f714ba0cbc1a88a2f214a0b8c1b5464f8d42433c2a085eb0bee193c538869f0c961d14875469f8a8217ac869869e8c9f193c35080d90a82434c2f590dd0c39193e2a085eb21a6193c289900d14e210945178529126629742ca861d0f0619543ba909aa01b193c2a085eb21a641343a28ce98c961a7e3c3861c8c9f17dc3278ff314e1193e86986a1084a28bc806882701ca42ac67485410bd618743c187870f161954325864f0d1a1d343ba87130d3e29ac2128a2f21a6209c8328369065e077c11490a6a0cb145c2fb806f12660684102855503c207342598085027a28f483e833b14ba144425a854714c940362a085eb222641943774ce98d42209c280850f037606f46748a71084a28bc00c82d701ea0daa674c50121ed1a862fb86a114e23fcc2fb850120191a863508ce914a615042f5825121a61094517861d0f061e2c32a864f0d921dd43779113222a42c40908933222f0a84888c203057d42c630a85eb222224cc28990b0a22b17e430a8640a2270e9c1de8a3d066a02141c1511188d60f74226910f86760d92886c32700a51a866748a530a8217ac869861d0f0619543a68775221a29c43128a2f126617ac87e85232066180451e858d0b2a0cec3508a5ca21b434c2a085eb0c3a1e1c325874519d2294c2fb90eb9fe64136289852b0a4e28bc4998a5d0666068423784f69fd7181c2908a2f1edb0cfc7f64ce9904e1c362fb83c105163fbc114846c8c9b0a9432646a18a520b8c247836509660e9c2a98a6a8c9b17dc2958ff2881b197402243c18bee143c0dd81bd1fd50946128850709f243ac5388f4d14a604dc86988271fbe109451783c114e615342a589b1147a1a84042807b1b8a0da41e1809087833d3452990d304a214bc2f6861d0c9a094428485f7201a1e1c32587450f0619543ba8f4d14a6434c09b8fdf0c9a39c420690eb14e210945178ce904a214bc283850309f217b414789330a46180c27b858d0b2a068452e89b105c6) (ReplayFast.packedGroup 6 0x1e600d80788193009406440878046021a0b1c02702c50596013816482c3009c0b042d3803e0b4a17ac02905e90bde01482f685e700a4179461b8bd6186a24fc471093d1a3e3bc868e8e4f1de4395465f8f0a197a37dc7850e6919d63c2867483671d2c0d946db8e961b6a334c74b0cd11b863a586fa8db31d8c36c46858ec61a12369c7630dc11abe36986ae8d2f1b4c34b467b8da619ea381c7270e051ba639386e88cf31c9c33c47258eaa43fa391c7550ea51c763b587688d571dac355470f8ed61cb2363c6c70e451b7e36386de8dfb1b1c38746e38d8e1bf236bc6c70dc51a9e39287408d471c9435146878e4a1a1a33fc7250cfd191e3b986468d171dcc38e46818ee61b5a321c7710c8519863b886808ae31d842b8465f8eb615c227bc74909ed088e353822283671a2c0d940458cc2011232cc65f0089195e32c80448c93195c022400b8c92002a323c64700151b1636286d322671e3c30b51318876038c13a856f0bd609dc27a856b09de185c884c7870e271de43898416a1c717ac87142738bde09ca13dc5ef04f509d62f7827484f317bc13c46018bd21802303c5e90c0d400e2f49002882f17b420b440f8bda103a208c5ed082110562f68414890b11bc242448788de121a244c46f09111a7e015869e9fd700c47f550e98a9a4422835c5f121d1418e0189062a0bf14fc835439180620e420c5c18b20bd413e0ce904e82e700bc0b9430180620c02182c03106090bfe01882fe85fb00c417e430380620c0a7f3c0311fcd18ce2f986328c6317cc31846358be618d2317c5f30c5d18de2f986369fcb17cc7f2441f8bea107a20ec5f508390a362fb828c884717d4211441b8bea106a210c5f5084143562fa90d48c1f17c4307413b88fa04ea047c02b011d024e0158092896311e425840cb805a032a048c02b0121022e015808a811b00ac046449188ee124224ac477092912be23c84ae895b11e425644ab88f212aa254c47909510a162fb8284850f17dc14342898bee0a22145c5f7051540962f49024892f11dc24b46138be2184a308c5f10c2118362f8860ca24300ac8904f018bd23c027b6c5f51ed940362fa900ca17b00bc85e4d15838a070468a46438c86002a897c2b91dad44b6045806500ce1442895cdc7020e39ca894d1290416083448f51299412080c4cb42cb860211ec165858aa24f1434285806d21553d6e7548f5b05723c9a892c539093d448605883872241448e2ba857b0bb94486033808ca23f110c2208b16a23b147c0a381ca9e0317b42f58b8096b316bc2d88b588bcf367c0eb8f008bcb17942b985e6880f101c029511b8b3e0f442c5511984da014a889c049001e054a885cd9d1f320de47ca4e499c92379c0888d6e880b167c20285dca18717a486151079fee1ca27f8c5e91fe11aee88386baa20b11bc39486a9090a08c425982610bbd43f62ca851d0c0717a430150fb8d5a1a4e3aa8692a1f33fe415e46058bd2181280bc1ab202d41b61e4843308213fc6301906d1fe11bbe3aa86eea1ef10cc30b50c3a1861aea879c78121df1b4415d50c98bd2432430150dd828e4372875c22104614396118872f8e5e1d5435650dd8b3211bc28f820303420a7424281cb21b31cb43b58690a16b080c85a50d3a0d21b0284ac31721291a663c28698a1a3051c62650cf82ee318284ad0950089432e022909500f1430681e86c8a16b06840ee50b188061772853c5b90bb91ce639c876b0dd942963aa872ea14717cc2fb81ef0561427629c849c8cb71d8c32d8044a08f0ee48238044a1371cb43b5877a83d707ac0b950998e0a19ce3b886728ebb1de43ae8570a12b199432c508b805a00bc12f50898b321d7e3b5875f0ae11c263b187088cdf1dc433747018b660fbc380849ca1071bdc332c7730cc902e605c8052a0fb02ec0295079853e0a5450d50658d421ab2826c3ff0cbb011432e870aa08f196c3b186f8a0633fe415d5021834a0a6c13b5007819e035c1f84ff38be23fca30ec2770c3a105a7f5c2cb05f91e0e065825e8e8f0b2c16383e28e8708a40ef47118be61534860461d8d8a1b4c38d46198be616ec2a2863089fb17d48414351834a06bc0a442518be2420a09bc1370c32288412890ed14e109463a18933051e187452985ed0c3228841a88a7304a204dc28984fd09f229ac3888425145e14a4852844914ba1df451e846f0eaa083419a85350e8e1d4c2aa84f7096a068453289b10b764302388c743051e187452985ed0c3228841a88a7304a2144c30387750f0a1c443c1833520411e0e30e8a530bda186451090d321f11d0e30c8a2106a229cc09b850109fa13e415586ffa20a18c2325c76b0dfd187630c864b1441186630c8a710a5628bc30e8a530e860cc451e84450f051d0e30e8a5309fe13f43a1842f21a91d0e30c8a7114d6149c52e852b145e3fac51e83a90a6a144c2378933034a17bc27b87430f0a1d342a984b514ca12cc3a387550f1613ec27c86a505ce12a42d385bb20f13fae30e8a530c3229c449981a50a4e29742378a6b0bde144c3c1842f089629cc29984f7200e428a3c1cfeb0c3b292430c8a710a5628bc1998933034a149c52e846f14d617bc289878314e640c430e8a3d0a6a0ea427b8553213a1d0a30ec5130bde18645388a6b0a4e29742378933034a14ac51783330f0629cc224861ca063))) (q (q (ReplayFast.packedGroup 6 0x466294bc4470c5d4a560cb8156a52715f41e985dd064e0b92948c53324794a3e26685e2a51b0bc482f843d0f161bbc1c0528b81c64802944d0c105754a1e10682baa50b06941395283896642fa940c63b04a149fe1068f32a42314cc2d484bf24221a728cec58924ce4674145510f877a443a93ad2750f151c9e393874ea45748ac3c4527d897e121493c85c6a4f712fc24152798e4e1d9a8c9d1930ed949de294836506d640e405b84d709aa014a93ac7230aa949ce2be85e2a4e33fdc30b526f8b2e0a64301526da13e185a935c0e91ed9484684f8552a0bb0c0417e905d242149a62a481f886db13748e384e286cf0db427f8366a4cf08a40dd828aa4cb126c0b15263800a01ca344c6d70d110e8e16282ce873b0e741d146a38a8a18da109c6590d46084a7eec2cf0dbe19b2783cf071fb949863aa8216a4bf199c039525d89f2141c1b4525b8b7a40b292cc4b516ad495e2de8632a4ab1b2415e5253861e196a928c0510435493e28b8597053e180a926c5bf0a9205c4255425d8e461b3a12ac25d0afe0952917c0ab245d492e2a385bf09554926124823d0b15491e1c482fca48b015c043524380be02ac0464fed9fee40f47f652418d961b2480d8ff71fd948fe2c3857b04b548f62f7923d0e4a1b043c58feca47b159c2b6923b8d3a48e680e8272a46f064c0a95235832a0542823c317014e411a919ca23052624d2918c29d05222522917c05f00fd48b60bc8164a4571c742e3465f8cbe1d92347c68f057548a684d8482876f15ac13943b3876600fc1db52278b7e12c2912c31719a9488e0958164a14702bc0f790a318ed48862d790c7216e1d2a90fc1ab03c1405e18e9016a43b1c743c4521b83de02bc10a521985420a5414f8922a42f0b9c1fa52158a46181a8ffc22523fd484e0568090a423151c2884d678222359a907c6ab04654836280828a8d1f1a3c365520b844a0962904c1830819481e15681b70e2215fc14652058b1e1812901c2250556479c8f4520184420a4413a51ff855247f60db828ca13342641fd51fb8b52186a37fc2ad0dfd47e62cd85dca3ef16c430d51f582e2097a03ac0a30776420c03a51f38a42181a8f8c1a1237547be3c6877f215e186c272855f0c0147b607191e4a3d706ac7fe51e98b7a0aac31851e78a120a328f2c2950f09478e112858a9feb15047fa51e1865a138a8efc1470b3212128eec4f504f5476e14c8752a3b3150485747558b7a15343aa51d78b561d7a8eac1ab0ec5470e29091c2a3a714742918984a16316d485851d18a9a0ab431b51cf866a150c1c251cd8ca613da8e5c5b50c65472602f8018a38f16dc25851c58a8227fa8e1c52312ad3f162a18fc4a38312cc25551bf866a0ccc56751bd8e3a17228ddc0850a8607828dcc335010a150c1c151b7823619ec38d51b58966124237fc54d036e1bfa8d9c4f5082d0b5e16b83e2a363110c87151af81d21c328d6c0e9206946ae14991a9834a09da8d3c54f0a21469638e86bea347099c119500f8b52163c80751a18a3a1654300406580ca024a8cfc1bb233b06f486d519b867e435284ec4cd213946662dd85450c5d465e29182a10c05403e807840f09ce13b430084930c2d465680e861a8da71b4c37c5193a14a120a8c8c4b305ce12a28abc33f0a520b8c8ab844f06c9463e1e883e2a31b124c301518b826a053a8c4c2210532460a8c3c2c705f9461608283f0a307180c8c0c62104e945fe2a285bb096212a40c884e2837304147114089837202240fe517d85ca0f8a8bdcec91d820de46ba51798db20b4a8bbd07b081d45d616786df008945ce3b985c522e31bec3b24ecb9d963b041f48dec85bf14a416f9038a2df17ac11086170eba1e1a8b6c063011545ae81b8766a2d302146d651678b3644da8b2c19d09b9458e2c884b70b8d1cf62cf85dc8e070cd41e487370e7a41ec3788703082e0e1408883f4a2c319643438160a2bf06dc142515d8d8a44c28adc06301254276294909ca2b30d1486a515787a20b8c1f14673819219cc3245155877a454e19d91018a5244028a8c0630d3d453e031808ca29b0ef419d839aa29715342da862ea2930cfc20d51478a9a18d28a2c5210c0142fe29490bea28714ac12851418a4e094289fc58f20df1484212913520de180289ec0b1012144ee3778716a27314ac30851378a56183289ac3c9084a44b6199840ea24b152c224862ea23714ac1b451058326055a87fc19b09b9432e19a840ea17f169484ec2e32071424e0d5827aa11b042c760506d8336138282cc5b5205b152c317502b8c960fba810c0af01213f160d08724873b141c1ce4f079e0e126c7e25017858e0c02809c0c5018e190c32450118b3244127fdc01b219518762f7861c8d4b0cc43524ff58bd6424a7f7c5e9205531de015912c8e0311c43804783a1161e0a3c2c5e920251de62f58ffa8ee716cc63b46ff8be61bfa3b8c54121191dae01890588ed317dc7f747638bde40b23b0c47122491d6e2fa911a8eab17cc85f47538bde405a3a5c471213907ae01781ea8e9317ac8364351803a0d423a0c5ef20411cd62f48ff48e5b14dc808472b816a0872250c471094109de2f78276890711bc241449d88e212720a5c01d0295053600e814c829300740a442cf803e0b3a168c01f05a101d600d807480ef006c03b4071803601c2039c01b00e5) (ReplayFast.packedGroup 6 0x107c9e0c34b00314efe0b7813a87ab0f541a4841aa77b161428853bb82421192825c3c320954ee628a84bf214a1c8c77683530aa54ede93a85a905664ed28e6c335239a46ea9dac4bf276748ac84c52758a66145484c84bf24e94bae1488147250a4bac87553b1852214549d486bb25094ebe14e8203275b068488e538da3d214249c653ab8c7a16d431853a9828e069494f53898eea13bc9c453a78876038c857861b09de13b42b4861ca74b3fa492693a386460bf23a2c20b0e894e86812849323b14e7e112828aa73b1504105902f215d4a7610281a1253a073a951d2a30aa94e6e90e9098a7330a8c0d08205204a44749cac6970f0146368c6869ca3b749bc31091daa50b088414b9284a027009480952778b3a49da63dc58918f54e2e2f59394a62b0c2498a530582fa4c12949c3d7252545ce2d99172a08f0354823470388721c0a165c03105951a9628c86a4a0eb00ac83a537f85224e2a9b6c31b26d94d9628b9364a6c3145c9b041e9852607a27e7c5a91f9d4c7604f931ca51b14fc946515d8876457299ec31b267941f6016907ca6230c74988526582fa49928b1c5ab22c542c631e90b0816b02d49bf5245871a44f2776c5151dd91dce29d8772a3a7025c92251c38a2e470a84ec59d21391d8628b91d28e9716bc3b041eb8b5e1d2a055c18d03d5022e055808aa2cf18fc8b352cd80464b32047c0ab011d1a8e2dd86a2a72f14ac7f95187863a461a831c31d20c54e562389009218d01ae03580eca7270a44105938aa723042c0868d8aa71f0a7c10590f3249d4e361559022a1d7164c875538ba5124c228dcc43923714e2681e8272a70f05b430b538589ca13a491d53838332014a9c0c54909594dfe0c9821ca6fb066c271537b8b4a1252119c29104650e2618f838906054de61ed83e10b15022e02f92430a9e022a9bbc02501a2196a9bac04f04394dce058838d229d4dc627f83a0a6df153c1cf536d83124dae06b865aa67b035c99e4007803e1b6432d8007059d4da6284850f074945fe8bf84d89a4b066c692406980d601a4288423384424c2497582328db70c441a986db059d45ae14f826721fa45ac8b1536781ca42aa9b2c20d232e4d8e8508558a6c3082c2aa4b238aee15f42f04b1996462c6421c8b48964710fc21a8b22a6bf17cc2a6862f0af614429aec53703c14d6e23885310e314d66266924ca5a7149c96953578a02184a9aac78f215d36ee6dd83e91b594d4e0428d7ea2bf08948af5351810a36e29a7c51724dd3f3e2c792be9f8736ec7e783791f854d360a38edaa6970bc425b8700a693199499946a78d4e132a9a3c2fd261e0c029a2c3572687015c9a150278a52409a9a1c09700e54d060958160a67f007c188840ca67b170c1ff533b872e490a7eec3551fba4cda36dc6db07f1491e18f9246a6730c8c180533781460d54039533586ae01ca999c05900e54cc60ce8052a65f0f44210532d89fe0e92995c24d04a6162a994c32105f94c9e12182390b154c960cb9054a63b1994340931ca6470f4420e5321833a09ba98fc3d907be492298ec359059e002403952538052494a98dc00d00a54c66185837707694c5e1ac8072a62b00a41629174a627067426f4407877e101a988c2c7202e0bf4987c54709554c3605e821c870f0e1c1c78510a617152c31b530985221d4a0f9c58f0c0507a60d28fec83a707a40f985108393072427481d2a60f04ac01386570cb219f4343814904060582982c027061e126c32c93038d0e0592822c31d072e461a692c0bd2089348669082b51a4932169818c6905723212981c2b5056e3192980c06321554bfe016802f247d4bf604c8be8a5f3154461c4afb896a2bea867c47708f2296452e84b914b532f697c8cbd06223352622cc45219e315297dc0ab00be022a92cc47708fa48da5a7c47708f22d6c92c8b4ea10f421c5324c45830605f462252f986320c5465b52f7813e029c5e2408f80be023a96fc32125bd4bd6026826ea5e7075c5f852f180a209ba977c55118e52d2e23b847916962d5c25f8b54a423145490852ed94b612dc531523588ee11f491a52eba07a1aa2974c029004a3012973cced19be170c64852e588ee11f4971c19702a54b8623b847922ca43fc66346a78d4e196296fc47908f60c0296ec0450dbe0b4a96dc787203609d296ccc8f057231e266dc599090208c2663cc4319220ae463f4c0d998e336c1f48c0ca5af018485552d58e361cec13a52d38b42184a968c0e70031426629985a90d39032613785c121320322966c025259a3542967c65d07f14b360138d7d049e367a36dc6db0e1504c6098814ea597165c2ca89aa850b08a40dd8284a4f7125c0cb90389ddb164493d4d299a523bb40e18f22a59317342e9858aa58f02b48b652c58792105a8ded1bd0f114b0e1558fe4a4e349c43b24157832a055a960c4170ca21e3482f52bfa31a185a3b9c4710ee54af62c4841925770f0414652b98e4642e295bd197214242e295ac60122d617128b9c53508e212e48b952b38efa1c8c2a950f78b6243da958d0370c054abe2dc91e2a55b12fc2e252ab8926438a8f1c5f723c54aa63c4871d0b89409e2d29026a54f12d429890b8a54b1a742778272a547171c950c71d0ea14a7e10681caa1d7099c87550b98a3642e294ec7190d1915c63928570a537487434e52998892)) (q (ReplayFast.packedGroup 6 0x539c3b440c981a20322983c01d260d49e628f84b723be49e48b154f5851e4e5a847c44729ea183484785730a0e4a5aa7ac44709f213fc94b857d083553ce283841aa8c716eca3154f18e2a1c6c3af873b09e609e2a77c3a706d145262239148a9db02146e054eb897212dc52d54e98c76450235dc6bb04e5539e27f8612a9cb14c42a9465f88de197c95654e3835609ca7c6c5191f19460614a91810c09538686a94df89fe3fcaa6ec2910461536e16382e4a3bb406c83d91dca9b314cc2a954d78a32256aa6ac0d90205511e2a9944706b547768ee8416a87b1484a1e54d387c60b342445157a2ae466aa68c0d91ed9533e283836aa99b17bc0d2851b0e49532e77692ad059a0fdc1f152ad8b224ab2a64c71d28e5531e18d865aa74f44c480e93a6a98b11045a354c38e761e3c3618651079210cc30b94c189da105aa5fc50f03f552f625c8772a97714fc51d54b98a7e10dc30b51f1840a47c21a0c07b06820da216cc52903be006416c8364a96702148e7546fa70a46320e6c1a1040a0732847d4b30c19108e2258345084651ba300c5170c0114f6238853d211d52de1b2832b27b9483e907877aa96b527c84c54b38aee106a8c8c3310aa646441c054b185464632a57c4b9093952b62d49102a95705b487b54a98a6643daa53c47909b233b286cd0d9223951462df9450a94b088411a472f8e5e08d28c2c441230948ee2a081ab247508b6242822d0b8d528e81e8728a817038c2f791d52816528635f9413082d527e3c3901b250950ee19a943aa05740ac3c453c187aa4f0420d52a59fee40f4952549d8f0e40dc812549b8a7e110c30b53df8a72128a9edc14f27b64f7aa4cc0ad0119525e09a858aa92b089c00c4ebb856e3aeaa49c1e90d19524613385a928e9523e0d29486a91b1494a43544fa036513c802548ba0d246eaa44cff70d19521e29f8331247952161339288a907112c9855481a07a4a129c5c539271551fe73f8df9021635faa3ec77f228951ee10191f0a0e3146c83854798a821a72a3bcff7213151d614e87788d1f0a749d782030d1d51ce35f8789254951c629182a1231949460279250a8df112c81643c181d20f0210cc219232d51b62de8630a8d73e446c981171c3551a619a80e308721872a33c985096e2632a32c2a522bd439613390e4a8c71514254546184164fb27b2c531097216ac7b247598e9e1d343ac901b0d32517e3689434a8bb16842938496a7c3082c9f0545b84ce4e4a9f0c5370ab1439614e90e4a0774f840b5903aa4fb148c8cb8203034249f43be545988e214ec19a8724a3af11c48eb46af8d5e1e02a2bc6212509515681e944ea8a70ef423254518a8e12a21c8d3a507220f52a27c4f30ada09ca335c26b0cd601caa26c6810ded512e8418072a4e715dc93954498632196aa23c4b3059a40e2a22c319076919ae322866aa887262c25a8992a88316dc254543f8af215fc2f1543d86621c92a1dc5430e491ad635a826aa87312cc9265437805e00c42585435841614dca0f921f020e0afa9fec53127f950ce4d78203126150c64bd820313d950be7f289b0a85b03648ff5083a1060ed224fc531097216ac24f5287a32e437c943542b81b2047aa14c4b90b56171a9ddc3a72775509e133938ea3cf089415591e725854a1e1509286a7af0aac9eb54258966178aa11c5350aa9002e343800a8277089c09d5421868a111420f541f835609da950c51f214a1a4c95081cf283b0b340378366a543147c24150eb834a0a440e590fb21d53d9695090b8836b153c1a28445278606d47b2541b8b7e12baa0ac535282950662a783450a21505e14890ea9d4f0acc15c8ea6a4fb1a4c0e750e58a36051c25f927d090a15ac87254158752154a944c29325124a12a09c4f10ebd470629b90690e461cb48e090b8a82341a439181dd0aaa47060ac91c0a81f15142dd84aaa81b152c9fd540b8bde1c5438d875f0e7613cc13d470385e21c0c3b9540988924c2a9fdc33b27f5501e92181029fcb15341578fe4a80b0d3c2ac5403877a0cec1b44d659aca377408b8ea4a8030adc6a14d6f9ade379c08b8ecc9b230ad46a1cd911c32043c6a14d91821a042c6c853919a823a546ed81171ac535069c88e0b021e35029ffc335082d3e3629a8f8ca7fb12e42aa53fb877a0e82144c2ad036e0a229fccba3171a12dc5cc53f7897e2e72211c57d084547f615691fca7eb1c8c2ac527d8a2a49f29f9c515097e3bb43938554a7e313e42838364a7df14ac8875357a6ae0a2a9f6c5370aa94fae2db84aaa2bf0aa48af53e5808a1b8c1da51f5a3ea4f944cc46a786321a9a9a6c29d26994ef628a84b5254e1c9c8ef526982e249a28fac20d0406282a7b5c5bf23e93d969de841a9c133dac70483ed1ec94fa625c8b88a10b4214287841ea7cf2dfc59d843116c54f961058920a7c72cdc5bd843116bd4f860fc869f03fd4f7e2708490a7bb49ec2709038a7b74f44028832727b3053c24853d7a04614247f253d58a36073a9e9c53b05e21c0c25152a1a54217129e8c49724f6053a9e7c44121514f3621d861aa79710ec8575177a1ee0f2421991770f0d4f2685c93c78e321d329e2c4bf0a2a429434987231dda073c1aa855ca39b082c93a4feb8a86080c0d091cc827706d40b5813a872349347f483231fd60e4421053618a6e4d829e1c3d525a2) (ReplayFast.packedGroup 6 0x1dfc38d873b0c762e8c861829523a21e12aaac5bd044a1e0aa16d42d0c0d554e22393c2a1970cd4865913b070952de1e88a98a87b152c1d2542d8a4626528eec61b0b622d6a13dc4330792530c8ee827b0f0e13bc30b5075974a41d4560942d2186474622380e316ed430e2f78ba528122ccc31986a30c6e18ec5cb84f90a0e14bc2a68ba308e2281c14a81ab296e1df43ba943d207a2c04a71919b23a215945bb8b8b0a3a430aa5bc1ab172e11c42f790fd171647445808521287a180c360856529c550b683a8ac10bde2e94a048b332aa618cc35186370c762e5c27c85070a5e15345d18471140e0a540d5941f0d821ceca1e8781160243f45c591d18b4a0b8ca5b90bea0eb2e948e88a0728122ccc0428995042e080c6bf80cb20e947468e8942d2aa710bc223940916b62ddc59993ff87924ffaaa8d0c7216e1d2aaa7c6ab28e555362b28602882716cc20954558afa1064317543ba50a407482f50d3835646ec8698ffca793146c9e450c38bde180c3be877528aa50ea13cd0c304f1137e23c847709bd48e60d2829b1fe33fc4aa685652471553634e855f1fe1552e28b8602845312c425582c9274506ee11481bb0519383e152828b0a023fca6c7cd8f1d36042c70755499c36042c6c954c19fee43c41e48433298243da209c53b082546d630591b50aa9551e2d792beaa8b16c495f55438e720e129c4d38528de4e24301416d82da46c2955c18b09624aac255534b8a764d2a824c5ef209155061e480e3082d54fe14d87410c4243f2824c43901c60cd4a1d86c10e2e54fa33bc0e3066a412433b907b203654fe20b856f2125437e8cb90df222d54f6147915e9f8b11bc7e2539b8b524e6aa9dc29523194e6e9cd92acaa7351dc3ba55378152028c0e75535aa6a116c22e8ed4aa6b3f5c22f8ec4aa674ee48bb4fc58a3e3f12a98c53f0a8226e285dc533217548762d494ad243a4ab2a97c493215d54b6863811c876f42bc30d84ef076d50ee0d5943aaa571e2c8ec55278b623fd2a8dc5b11689544607a8368aa1f14cc857535d840a4d72a83c4b50ee51c0e2d98702a9fb4944a72c0bd0789537e21a9134a7bf12d4a725387852a400a95ac295283e18840f952ab8646065c271522b8e36194439d877f23d94526014802727bd43e62d5851709724ad23a4c433270e1d22816c26104b53f8e2d4922b29593c263be872326c12e4625c84b517212afe2cf85e0957b152c1cd4abb8a662ae622085b10c2d2abe1908300954b082c7c64a99868a112c20d4a8da646435407b94de94ff14ac9cb810106d5287616683e2938301a40764943a1f247ea094c06301d9047608e8ab902522af431d863f157e2aec84c878f0da2250c1069275155e4b4c1478a1d04ce0aea094c129154a41045468ab9023a270455d863d157e287422192ab249d270655c8129154a4104546853507a217e408e85c10b1e19048a48a7f07524d944a14129825210d454c4129823a546c55f863d157604a453f913f153104a608e951b157e18f455d81290ece163c55c8a1d04ce53f42e385ad153104a62c7950e823b3f8c55e811d154a04a42238abf15324104546905f2a0e1e1c81b9511205a180a420c595232d04767f18abd025210bc784877d0eea1bbc7fb867510820484229812715324f3c55f8449151a1d544e08091010a473c08e83e91b7921064208fe3157a28744a19527054654a675481050196386aa93cfe3054d548e2d282e306ce49ec82555078a46250a816c5971439210609488410eea3c267f195071579210621790f11fee210420b83c9153121062768335151a112454c90f7157d04a60948abf108216f43aa902d13822ae45468085041637148108f5090870cac998484190822a3421f8a989083410454c8435154904a630a8fe3157a21044219523154a0f548209323151a110c29f8fa5215e0ac43c4871d278604a40b58f0901de410c2338ed515320c1455d83f7024604942d88fcb0b1e4c142e255259b8a042c71e55239fc62af4a8dcab90a664f2c3c39037249e28727f1c251228213e4a918f31154a546c7f19525157d3f8e5529141155e2ae43178a990b6a3f8aa8dcaaf157214cc29a8abf151a546c54c8fe39576136421a84bf1fc5548e55c95272a4614cc29a8abf08922a32a93ca99143a250c8a08aaf0b5a16c455d8abf21621d5425990dd1381548e8a08aaf08de09444a185132a462afc8478449154a2a342f687551fd62702a91d523088a2a94a92c94322822abc835828f1572168c10693cb24ea1e2c3c78abb0e461b4420190b9057654562599514aa4710bc4a1914314fe2ae454686172a43427ca8c551f84ce164c2e3551d8c7e4502798cf3104a1546e2da8639205954661068f8caa2f16c4881551584c2544e2dc85e2aa230a844a1550fa06e465c4a1550d886241baa85c5b90bc15426201846aaa0f28748128942aa0b16a430b44918b4a1242a81c20b057d540614794ff846e04f479454fd896612fc85f8aaea50318ec31784f9250153ee29f8edd0f161bbc1c251938b3618323b4d163096e464a1e0c3c10ed153e621a906ea34f06dc8d354f7827a0722a3ec65128f9432e1e484312195539e1998724a94f11dca5354198bea50628abc5a522ad4f7e2d793dea77f089c9df51df8a3e477a858c59f2161423e31d908e8ed30a94074828b0af2)))) (q (q (q (ReplayFast.packedGroup 6 0x2e3c23c8b9b035a49e44cc46bba06648d423b8b8f0b321aec56285850aea266428f829d028e31341528ba70c061df485294d2a06711dc5c785990d762b142bd8575206642445d38641239e147414f86030bc61df425990a523be2662848c477171e11f44cc8155053a051c1528c4ca0671aec5628477171e15ec2c39091096640cc12b82a9141643744cc46bb94de45a435d51d1a14a43e650e84828d7743e423b8b8f0a16161423e899902aa051c6248c4d0d76309c07984211826038c5bd46bb834a088415c86bb2239473e2018640a1f7100c2f1509188ee2e3c23c8b9b0af615d48484231844216640d28147223a43ec1184c5398a6120465c516984c243e423b8b8f14de16641108999028e08c4a4086a8a257051c4cc50f985262662848c5df035a423625b8ceca06715ec23b84790aea13640c885e1065a1372630d2f318c140268ef8b929e63145c8194ed38a4607ca75ec20b1e65215627c937090670a5430347dd8c7e0942380c5b50c7a4a5a0f1c70103c6011c018802b00961f748b3863f106e2154419883490ab18fc2cd88548fbb1c040f180310056168c3ee8835073a116c42ac60d09f24cb23eec701009620dc0f18047006200ac1b787dd228620ce79883c5107610c480747dd8e0220dc42687dd07ee18ec42a905f0f121c747ff88008e033b4c015803103c620cc75e883510a20fdc41b9009107610c4201884d0e023f467e88dbf06f23f1a804c1e3233620ca769c02b0062078c4198ebd106a3b4c21f88369da7116c1d3802b03c600b48044ebd877a0e72419c1e3006200ac0168ebd10aa20cc41a839d074e116c8048835208220ec21988369067211c419804700960dbc1e283a903c600ac0168ed31b6a38cc08595349d7b21444238833008e012c1fb8e31023a3af48468835078a0ea4848863d109a163c8b98836a12300c40158fc19b720dfc7e0508d9c620474423883303c600c401583f7073a392422d883b20b21094426858f21f13af6718811d108e20cc0f18047006200bc015804900963af441a839d1c92116c41d84251fbd3af61b783a9078a3ef47828fd7093618f475e500f9fae3f2c1bc8dc4a0135494a9a4ed3887a20da75ec4e11fa939261a2943c974b0cc494647dd8b5216ac42a8e3102391d2629f950483c710bc1fb844f08a611440f188350e9220ec2238855106e100c42687dd10a245045d247dd8a7e16c42c786170f121c742e284b3174a00c4016915710660cc43ee811d05e253ec8468e2e8fbb00c4017802b2702211c3ee83a926a138ae25a811c907f0bc408e474983c620d43a48451085e100c4268031005e012402583f7106e0f2438088512282094441f84e309f24d2c256811c8e030f2421288331c562154718811d05e214ec9a58701250620fa718c5450b7650da715c58f0b5a14fc87b87890e3a171425990bf174b211c90e883e83c71d242288453089e0034222883b01da100c0f1811d00560124025884d108e138425c912b1dad078e018802b0a8e0e7c0f184ff1066094421288508e931144229844f085e00c401583f7174a20d42228449106e20ec42a83c90e9204742a39437073e16dc27f884d04a2403c4284ba5889e38ac2288453006200bc0158e311b5620dc178811d174a489a718c10b1d7a0de47614e2b806200ac0168e2b1c620de46a54ba580561524a7687dc8e9316cc217800d005600b4222844901da20ec42a8e490a72185c3a487890c9646125d1ced309363afa5c5c5172a7207ca357c6af04692d6e0d085230a8217ac21283330e6a1df43ba87251fee159ca3c46bd83421af2560c883003129ae5608a6b01d22d6ca108b778882110c5894b5b96be10fc8208b3695832b045354b3381d25082560c2ab15812c064ca862e958329ac217909094d72a6c21f9041151d265628390d48f0b0cdc20b42098b721d6a0d6ca6b035a1e145bb82091582265414b93a6940f0a649d342098412281c5998ba2940f06b48af8a070a821e145bb843b0bda3fcc9cb92d3132a144c5808b8b03424774199846f20112cce104915f140e06b43c28b7708764e844ca4209835a1e145bb843b054a2e8c4ca949d23b9078e19d83bd073d06b65d2820915820aac0d641db83c613bc0ed4209974a1e145bb85bd035a0abc5038209224a2ccc8a283c916b5451621c8677066a06ac0719469082e0adca458716a18715047f850758b62530a5cbc523296123c621291448f0b41d45d18785174a2e5c2228b3316b623c41e08ac114d650ec4ca50758f0a2e945cb8445166614fc5ad85b114d626542cb9470972f4c8c06c878501d22b045ad8ba5088216c430d8787203646ac4ca4785888e1e1499180d9211e2e8c19f8b010a42141c22385bd0c6e29ac14f85970c061dd481e920105562b02477c5bd252d1e1622390d485db10fc8b442098c5218ec5d1820916ee466c580852123b629aa104c295035647ac39d878121fa50b45c58425160245545998b5b079251a20d6c5bd0c2a23bca04907516661c5c38d8b5b20d21bbc350867b21861e1456082252aaa05642098b9702e21a8c503842f088e150c5bb80852372078c8e781e50412081c18582ed033e06b40d4901328560a32861c6150b7a41d438b86ef16b6502459987550c6618c430c8a07085e111c2978b9716ee0bc4042833507091e1630a90750ca2) (ReplayFast.packedGroup 6 0x85607d8bc4816711dc23d832705ca07548488cb918ba075c636819b0a1613ec1b480b3042932fe23b847921fd32ee186936a997311dc193857b08f215d426c916507ba11842f04c3388ee11e423d8c39064a0d841728bb3069a006c02b809700e6199c331866f010e075461990911852075c87f8c2a9867310459083dd18752c86187802326da30b491a8c2703064ddc5fb8241186510ae2158c3d178202041d38c009277259c14c893a885702041d3830b178210ac5908c0181f63002618ca15147e0a6c4934c018a1611dc27d847b06d20b9402586b89643304407a809d1766015c1ab944a8d1718a4226442b8a160b9c2818081074e0e7c215847b08ee0d34172804b0d164dc435c8c308d17161428580d9084214342c384fb0aea0a3c14586130d162a4c0718b208d1710945448299146d10ae28580d905ce140c04083a7073e0c2c04e850d0b0e13ec2ba83b50dee1a2c600828f0516184c2158295054224ea215c42b01c62a4a600c09d00ba0ed437b866500e6044465c80cb180132e608080fd1765325e23c9016986b33b49798cd6983714e495f436188ee11ec1928360981b338466183ed1815300e6068c0307ca0f9c6024c0399820fb46044be5805a4b5a5e0cc9718362f040778c349783300c65d8bc1021e2f92601cbc117ca1ac422980cb186a042c6014c978d62325c5e08be5022a32ea64bc451197d2f060658c0300564c0460d8105186a32e428585850a1a161c27d80fb01de03f4210836b1836325ca21828b29622f04a7d8cbf08b232ec205829514f553ee57680e3150953b6a158b26a9a7047454e82f11521530e015930083db06340f690bca963118465f54a383de45b2a4ec0ef2901522e28584fb06ca48baa40c02d224d51a681790c698ab323c62a822f1955510e27d85750c2540ce281850d206642425edc099014a2f6aa1ec30709f609440d6858508ee15d41f1832519da50ac5c8907900e950b62998539131950ae25b84b503594fa6082810717a142862aa90a12a95327628b851d171d31361068c6880eb32ac6528c4d18d22ef464e83570386154403a534ba69630da912d22506360c646665225a44a33729dcc30f061a33729a5cc2909363102631cced18c6126c665533983324c3262bcced197e120462b512b971e44ac53747698a1a161c3b4532da3be528c9424cb7865a066c26f4bc197820d5c65b52f984ce4dfa977c47708f21362970cbb31856070c613516b8b5645aa93ec19102e547460c690bca1f348644cf8293159543ce0c08185188d321e5ea8bdd056a2f8262ccc590936321a806c0f723fe0a9a1b0c36105c92cc6150927c863f15ec2c3858108f215d418f82ca94ff43cc87e4769a6ce0a2a35dc57b0b0e11e423e8259015648fa35cc0fb01de449a250c47d08f6403212bc47708f2095c25084d922ca176c19386b18b0a15d41f145d589f615d430644a184ae128435d857b08f215d435886b90bba18fc3b484b514d22e8414f924f0ef61aac23c84b514d2166413085d5046d1da62ba857b0d621ae42ee863f0a2a161423c8a7f14d22e842cc876894ff14c42ba857b0d621ae42ee863f0a2a161453f85550ea21c3c5988a750b3243e2598c7510e1e16142ba859521f129fe2ba857b0d621ae42ee863f041a267c49b85990a2a16142ba8769a49e47443be46b98bb21ae467646b184c213ec3ee847714c22e542cb92871315128612b86bb08ee1284358898b041a193c63c46b1a5c2164435d85150d621904250825704c2142c23c8ce30c9e31e410689930a62458c3b4876d059a1c8c9dc8a7f16614b8635d847708f22e4c5cf899d277a29ca96cd2ef19c5331e0a38c468d7348d462b8479096a29a42eac1472855095e12b86b90baa11e423d847709b215ec2ba85e126724b64281850b0b0a331c229841b07362c6467552d988ee11e426c857b0aea1784196845d25c142460c890bc96632bfc953895c8bab095c23c847709b217542c2857516620f8a7b2c531256d2cc623b84790af6161c19384dd0322032c12d4a1d877a418a35cc47908ee095c0cd937521fd095e35d857b0aea095c2ef86b1a94e128623c934a84af1aec84884fb08f215d49f48b31265a095c30992d901fa310212bc2010d764fa412b8b310b0a11e42ba84a1132628744ce44a1a7d2085c0ea84790d7649e412b8b31265a323c66e80d718aa06040a3813f1eca2e7c1358531254e1ac435c87510cc21bf484b816107fe0c342504f65a4f211e435d93e916624cb462a8147040229a49f486bb0aea095c5988585143b14c450e93f2966311dc5c992f9191e099c5304257a7d21aec281850b08ee0fdc22f845b08a250b412b83a116624be45968cd519ce0dec5f84b318a06142c1d08479265a33546738bf106f62cc44b48b3b0b223d92a16c47921f650b499692d8a85b4be496c500da5a24032a15c47708f2510a9f4c6bb0c7e424212bc257042d4dc607b8101224d4d46152811ca12342442bd84790aea177c676934ba5f24cb625f84b5173d4be623b847927d22e4a979c55118fd49e623b847d02a942468488640a3bb02bc8e7c21b04af15ec2c381ef03da095a8b4cc85186230b41598c2aa1f7310497c8c2aa12315ec2ba90faa067093c0fe46bb94de40cc91a86bb08ee2e3c4cc814718ad1aee81982612122176435d509188ee)) (q (ReplayFast.packedGroup 6 0x47fc206d12905750fee31f826e871701dc5e0802b00ea17049784163824211aa03bcbc10332054c03b816283330144024807482a711dc23e815282c7015c09081630332321c07b8bd28333032c9f4416380ae02cc0cc9225004607b41c581631842308c6098189003a1034385933c82c7489402b8199016607b41c58163004603dc07a8c5503ee0624206870b056a4cf4650438b804632246468c8f182a31240c180f5003a195c5dc86652689066606a80d31915058e02b80b30af615d42f192251782140c285847709f611ec0f6816301ee03d41b482e500960c742509367073e08540cc830e842b13ec2ba8613144e30c451f8a37084a32920fbc01d00362ed20f6c10700ad05ce0ba90bd1889058e0118c23182a07b46098189003a1ad2059c0a725f901de5e0802b00ea01442bd858708f211f4065923f02e607dc12c407588ee13ec23d82e5068242aa02bcbc108f202cc02b807702c601d41fd831d0716085203ac02b015a117c07e80fb246a118410a807500a2087203ac76908fa11ec912801900aa10ac90c8074885713ec2ba861308ee11e435c842b14da299c25a8a5e885719bc21586848d7313ec28583690aea184c6718cab19aa31e45e68357038a256a342c99715860a44868442b88f212d408e842b132119be23b8ab513122e34215c29718990fee1fd846104290fee215847d0056117c07e80fb08ee05542bd85750bc61da427d861308f60c1c19283fb18aa116400c80cb00aa300c03a8b4f1696486425b8b508857118410a80ad00a2473a1fdc57b0aea178c912819919ba338c6478cab1992335463c8bcd01ae061401480a9038a0d5c7fd41ed9842308c2e18c14833311e486783fb285612fc531416380ae02cc5e08461180101de5e080570856015c23080b280af02cc02b8bc117aa11dc23d8077064e0b94015850b09f611f40b191c906d1058e23d847700ee0f7461d832705ca0d3423c83610716413c65f8bb309ba30dc6168c2b0cde05d4014830d01ae1ae203bc02b03320c94058816327060f7461d84790716058c0f6934b24f2309c620857b08ee15d461685e30b8601dc5c2814714c9058e1b08bb31856028493c92e1188211e41c5847708f60c94172834d187a02c461381830a1616141ee94c300ee30442108c2d00b201cc82b866718524d2c342812b02c625e40ea840b248a30fa0cccc4124f2309c0c1801d005611e461c831907ba30ec0cc8c2b21f628740548ae726ee2fdc855805f25c22634122847709f611ec9a5831d06820b92573c0a900561be461e83bb21560d5c02f8bb2833330e4015847d08f606640518ae6833349e40f680af298600ac23e847b03322b9e8e48bb2833330a401383dd1876310461c8319184e060c00e8ae7081a1c2c0cc933d185906666208c2718520074573812b0332014c18e9305186d2b9e614812b07ba30ec62080d7185a0664029831d186e4d2c16e8c1100b201bc285858508f230f4210835715ce01cc081840b0c9e18f4333828f04ae1a1457c939d24c928766168c410af615d41fb85c30bc643ec0d646b981423fea03bc47708f60c94172834d06c22ecc61d94c31822016403b86670e124cf2059c0570166310a338c6690e1519be23b847d25c64b82059cbc107ba02ca1c5c38b20c502ce5e080b3197210ae193821481672f040598bf32246085402892f122464b9c0d68cd719da15448ee8c7e87f711e484390ce842b142c23b84fb08f60852059d123178202cc23b84fb08f211ec192836105ca500c22b90630196300c5878b11211a2c52059c0b30af6140c22b862f04ae110c67540b387ba0dbc285847709f611ec059821585ca03ec1b440b397e6049c921808d00aa0c9c891830700a2012c09385d508ee11e423e80fd0ed2054c978821d25ce01d4a1e92191739015e5e0805701662f04040821518010c3e66a8379199108565e08361010252745e083dd08f20dbc83183250102115c601846118ba1ae40178c63113502ce23c836f20c630dc1bc8c3908ee11ec19282e5069a0d845d993430cce1c241b08bb3012e006c192847708fa0f7461d830d01662fdc1f4937701a205d41fd81530b82309c26f8183188102ce3428bb3012e006c040847708fa05545908c27188232fc8198c2b185205fc0eb934080af2f0402b80b3192e30da059cbc101660854040830f180a00b435c430f822203bc60e421588ee11ec19282e508f22872059cbc101023002043cb2b12c20a6c545405781022f042158c3300ae30041ee80b3010e11dc23d832505ca0d349a186630cde474c0ea836105ce020410a830f01de449c024857b0aea09bc23085dc861f13ec23c8c65191e474462c940311021ae210ac3dd2772021c23b847b064a0b941a693430cc619bc8e981d50cca199c04b801b004611f410a907d217a054c62286571976033c60442158102012435c40b3810e11dc23d832505ca0d349a186630cde474c0ea86670cca025c00d8023010211e423e81d7016631840b9818f02ea323c65d83dd19b902ce18781870cae0d84077948106c20f74893802f18be03445fd408786c203bc5d8811508ae2f2a02bc32700ae025c04d821506c232fc5db4057810e015c02e821506c203bc5d84087816611dc23d832705ca0d3404386710cca01cc10a8c5d8af611dc23c857508c2117426c91650bc1) (ReplayFast.packedGroup 6 0x2f4621e921c979714d439186ef075246425e3c3310a6a0e023a1c21f0411160e2c1874318e92f0e0d2829304e52f0600e9208894b43c481e8ce886030bf49a38301094a0e825dfc01f06aa0c448ba4bbd8efa181a12ec25d05752ee6784924e97670dfc79e4bb1840a4eb25d7c51723b52eb62da863d22492e762de82ab28112d6e9428147207a40425a7cf271a3e071c7734b4b8c6213e430641998332368c6d283771b41128628f84a096430a3c588c59b0c7e183a587c5150a821d1484f90c695cf0d5c79a4a37844248ea49dc2951275287606b92ce927706ac86148c7853e46323b4c44f06cd1c6681890ae8e0b12cc35dc5330aa91ae60db82a924d11ac629990b88ce70094339469f844a05c42df87828d17336c80a468588de42220e2c1c51dc519c62238fe48cdf145c3034115822a04446f4465d9ae2044c69e44dd9c86359c6ef44a188de1c64346911c8857477c14b90d886c30d8402943fb84420a64a374361885e3f94015803106c20fec447903f068a230c21a88aa87f710bc7f2836106390e2e017802b0a1e141c0ff436186c20da6220844310f10d86018802b085e40fc1a284410876224a18ec43f11550b769a183792105095e18e94da842b0f641ef858a83ef16f4892419983323ec41bc8faa83330dfc1bd8fa882c7142c27d836a81671c141fc405f809e0b34358403f809e0b342c2857508ba0f8a01ec09f007a02645d6802b2602027c01e8bb1007a027c0b18099175a4bdc5df81ef248a04245e5403d807a02cc02782cd291500f623e8163013211e402f803d01562f8a01ec09900be00f418f8be7009e058c0cc8bf108fa11dc91b8bd709022f6424d933917d62fc42bd847708f215d42f18bdd0b862e1201ec09900be0c7c5f3804f02c606645f8847d08ee48dc5eb8481012a11e4194803d042a2f6424d88c903ed00f6194804f0132017c18f8be7058a058c0cc8bf108fa11dc91b8bd7090200fc04a802d00a606345ec849b007a1b74168403d825600f49814215805e07de9c186ba80bf017c0b1869f03db0ef49174199865632fa0b1c21517b6054e015805f2155013e5e083dd009d0546150842c817b2fa40858c06811305d423b847d02a23112043c0af2945015e9a48656809f2f0423b8479009e0c9c02b83610332137202bc04f010e02245e0832708ee11e48b28bc1064e13ec23b847b05ca142c1b48cbf18e6015c10a834d08fa4bfc00c805500e619b4363842d0bf232148069371280644f2044c0cb1782013c193847708f60b9497284fb0a160da405e808700ae32fc10a81f7069a11e40b190170112054c15c8c8a82a711e48278cde817b11dc23c817509b9022697480bd03862fe40448c4e817b4ba47fd830d180a041460e82b70216530c07b8be0810f015c0278bc1064e13ec23b847b05ca142c1b48cbf042a4b940fb8479178e2edc5da80d502fe021c5d79017004a2f0c044c30d00e9021e5e08327197e2edc02b802d010e4dc415b8bbc810f015c5e08327197e2edc058910d033a0ae45dc40778ce20fe2027c0cb009e11dc23e807702aa015c04c84791782405c0f6816325d20d840fb8087179a2f1c5d78bc3176a0fa40c192ce810f2f041b081f700ae026423b847b064a0b941a6850308fa4d0c333865b02ea31140b9802f0032014c05e8089021643cc11f8bfc80ef11e45e0804f202e0d8402b847708fa021ca61815500ed021e02b8bc106c211e480b81ed010e11dc0a980772226449a0a9c057013e006c23c8bc1064a405c974847708f60b941a6836108fa00ac058801900a601540ba8152810f2eb45d794c3010d0856052809f176d054e0b1815283db4ee4660831b1991058e06a80cd1811054e32b866500e62ebc043c105176101de0fb92e917e22fac5eb8bad17a22f9c18d80d50306027c03ac3e9259d013e02b81211782142c23b84fb08f601dc027846508d601d404393e917a62f8c0a9951105c9054e281850b00960c74250839f0d15021e1208be280eb015c090846b178206640a9804f00ee140c285847709f611f423d816301aa03341fd8ccd18a230240168019094201d41a0831d073e33049b8837919421da40438215028e24ea0b1c16300ae2f040cc8153009e02cc03b922503da095c6228183030e00bc623937500e9095e5e0819902a6095c01180570cae199408582dd183209045fa42dd85ba2f941208bbf195e4d1465942dd980e302c9a280f5175d095e00e81f701ea304a0b1c057009e01dc5f8810b181e090465a404f80ae01dc5e08163005601d402782570c7a4bc2027cbc1033201dc015807500ae058c1fd84790856013c5cc937508ee11e45c3819902a626441068cc714cd013e02b8bc1005601d41c5842b009e06640a9922508ee11e410e82dd118a231c4c18b83041a31e46378c4718da03541ff8183014e197216ecbc1005601d40cc805700ee058c0908465085611dc3b083fb085e11e42ca82dd298648bc081828f201a180c3ba8ff72a1e4714857442b80ae0484232842f00ee058c76e8787206e10ac3378bc1033200ac03a83fb0942015c09084770ec20b74a61922f02060a3c80686030b2e4b2c527892d16b628aa337c02b21fa0a3c3b492188857015c0908465085e2f0476e878f0da200ac03a82dd1782066403b805702c60fec1308121245e530c081828f054e))) (q (q (ReplayFast.packedGroup 6 0x1bec1ae84b30002000c01c8bad0c7a135426b84b3003e006c17987730f2e215c171911900fa34ba179c85b0036007c1718d2f0f320e4a000c531000100e62cf84030c7a00de2da85e0800721d48aa88a90ee62232000c6fb1fee000c0008039006e16bca5c90f728f21d2c0f582f30d120582215c01b003a08340e4435d885614c4290835d0dca1094373877d0c020ccc8788563081e10ec21786e90eae1234454863d175a42c48a584b328c2154c1d487de891b14841ae86e521e2537a215c42b05421f1a05bc0b707890c9619283c485b7121c2cf840306b61ab43999041231e418c16d8731085e111c34885310a2e123440588a90b2e0a7caa3448d891a201c417884f0966429a246c5170b2e0a7c8648c4d0b72223446c85dd05e21232348c81d05b61cc4223842f0b2e1a4439782210d523fdc81e8edd17861f5a348c691053e165c3c9879f24d6432429087948d230b6c820801b0d22214c454888d235e0bc40808d328d2314e42d7829f0b2e007c027801d0d3a1a5c3c442db8c7a0b6c47c881d0b5e14e42cb94710f8d0b6e16d828f052a0a7c34842db8806167c8c7801f009e00746268209043e0b6c2cb86af249d0b6e11388150f220b6c968949506964cba399c59f0d5a007c02787331022165c3a1863d118222bc2d785390a2e54ec95788388e87204414f85970b3e100c00e88af249e1dec355823704c2542a399c4030d5a2044457829f0b2e0074927877b0eea1aac7fb823704c22c8c31e90c711811cc65ea90428d2f1aac3a182348c0b0a5434e8787203640dc30285651fdd1a56178843f1f951a463c891af0ffd121e1ad87cb0a461ab424388b50d221654467889f086a1a543d488688d2b455485f888509661c0a348c35b0f960a8400d801d035a552c1068c3b0ef9121e1ad87cb0542148c35684872192165c4114487a08222141ad87cb054217e43568901088e227c1ea932305e210fc18280e9054e3df2176c2f105d910ae2908425177a0d721adc6ad0fee0d6c3e581ad041a168c24389010c7653a430788cf054a208ca15842b1091121e2438ff3051e0a9441187c31091121e29381ad0e4e233a1adc6910c7e459c8a087c70f7a1eb429884870e521cc47fb86e906b61ec45d690410fae1ee487b87b48d232c8443085250c7e006c00e951d0d22232c83586950e661a5c0e881a5054a211234ac01f202a2072348c01b003a08340e486910d1a1a5438786e9090e0d6c7fb853110fa2eb446c85af03d251e441e94650fcd218631f9167003600744328b21041a07248a0869110c21c3c24348898036007400f8ef3016a34ba3fbc8fd080623f4356801b003a1fdc5d68905208222ec3e888a3086623cc1068edd0f161a4c0e4829d10511c9e2438727254d121e28a84868fef222435687f7114623742dc88e50b3a177431e890511e6417c3c586e706b642fc43748e591a612d4479435b8036007c198851907520d6a46ec4b30fef222435688f30fee2414451884f984e1dca3fbc53b0c7a1d543fb88290416021446e91cb0556213c98488e18d8241a490f48dd9146111c38188ba918b111c4ca8700903352fc9b747ed85e210fc6d6448d803a007c7d7848d1de91ea689a907f06bb006c00f8333084a0d72397c01d05325292244c01d0f461ef43d4859904421cbc2444487803a007c25a84868f870694110801b003a4a1436086bf0d261aac0e882350abe4e12356c7ed11ca007c35692d320d623143e188dd0c762c4447588e10a6608349f946ad90321fb447286ad0b261664470951d11891ab614787ed11ca0074356823504424d42356c28f0fda239400e86ad0d260a943e1811d034a301446e4489803a007c2cc848898771a4c0e447ed98761f0c2918c4f0efa1a4c00d801d03a206843f681a5023a31568af8c5181ee47fa627c7c3204a2062626c51d21fa426c6224c49888e466a5dec6e71779311600e801f0b2a122261fc0d9265d073600d801d039930ee15087c2986f0a7c14a8a129867034403a4ae798662b9c7a183551e6d2b9e1ac8ae69867346c68c83531a2d27463818950939f27444e58703139d30c64e68203129d30b645f88a711161c0c4744c2b9a56070c7774c298826309e85b905e984754bcaa54c198a6e30625ecc10f17b1308621890ca84f716c413d47458a2a1d12607c51f181d2f1e1d48bc6983b17dc8d3442b834a10aa118c297046108a628382288e0714ec3814bfd8b222ff23c2c2a11da51a7e154869e879b0f343c2444b8896392260cc51b253930560bf9306982716c48c24c118bda3faa3a2c5310e89303e14893a898170884a6e4c098b264392602c51b253d300e2c893b6980316a49d94bfd8b524ed25fdc01f26292fe62bb9292977f0d54003866700e600140048bbe97ef40dc80d822124de13a413943458b624e22075c0eb0a0e0d1481d4bf59c7237040858ed097e752b48838eec97d70a949694be989f213fc1cf4be79a123b0c1aa8eb697cb40943d94be3829e3ca25f0c0d501a617225eec5a92552526a5edccfd06ae38925ecc031005a042c5ebce2d06f238ca1ccc03100563b146b883791d7d022e1de914d073a022c92e439380fa014a1a1c39907261442180c03105fa0d0c18046f18de21d5a02bc01b00ad1ce62d6853505e212e41c0c49d0e720e025eac0ef26452f4e18883191f59) (ReplayFast.packedGroup 6 0x9520c8c02f0322014a3cac5330a82246a3abc13502a91d4e14b8b5a838b13fc27c802b00620e920e0cd29038a07040e38d1c838b071468945e5852e17923a5c1c7090206ba386ce591cde1544739468b85e2308233ac01f003a006c68845e584424cb494284b30d821afc2f290a50d56098434543939ba6042c6ae422b83ea448428841af92da06bc4bb822b01b20e4c4c594c10eea26144968161249e26220d7c1af128203a4115416182c206bc4a0822b050203641c9898b0f820f045888977130e16a421d93cd0f0e41ec9cb89530666105c1e4896c845706bc4a082250456383c4c445fb89ce158c2fd840e84570e4c4c5822b12ee10ec3868787206e1d843a585f90cea180a3a5c29f12591c360d7894107261d2c4c5422b835e25041c9898b0f8241047b693230e1a25844a9842f051e25b429f85b1045626242908675257d08ae3d881af930a08ac3c4896d035e261c1c9898b0b621c744c28271125a05841c982b10f32547a0d7c753131226140d7822a8ea72614115878720360e4c4c5859b0c7e2c44147860d125a44c427f9201187e25da115c393131614cc55c896c82c308ac0b086759312165c49643cb8966547a115c795130e1f041e58941044a19d44bb816113120e4c4c5896d079210cc2d893cf0f161e243c3878f045641a4325871d0da216fc34f8753122e171c2a084b30eae067c28484ab09520564173892d03ca0fd414f810b05791d5e81b907b044a408c146828f01b21d5a3cac7c107962504112867512ee05844c48393131625b41e484330bee16e42cf84030f2224b48cf829f279e0a343c380d920f640dc3abc41709ce180a33ac0e925750f2e1e583930eae262a1e5c393131605844c4896d215206be3c386ad125905861c9898b0f7a1efc33a828f054a25044968221274e25dc4b685b1088251cc51b861b0c96425c48b878b0f0e1bbc80d920104e6036406f80db09de13d40d79421072225844c1841305e21dcc0be8161070a1a0c088864707960fd233ad06b1fe613fc2809023128219d431f89868ceb0e4c4c589850a6616a484c8787203619d44bb879722b919d699780d9240224b21c9c393130a19d44c1863d130e12e43ca863b1312163c2de940912c21ed4a14876d0d421dcc4b647b5872618f43a989868ceb1e5430a86a3088e19d44bb47958f6a25dc155894101c60aac4a083930c76262431e89870b1e1d8431487950c061dd481e941f055e245a3dac3930c76262431e89870b1e1d844c286290f2a180c3ba903d0efa1c8c9919041233603644b08953075224b49f09201122e0ab44a047b192821f041e0475384ce24b21c9c755122e1d4c4c3839312820aac30c8985042e13643d8898287271d5448b8393131207dc847896112ee25b43c9c3c922890e4e1c981f7088e25b43c989768ea726143aa891704161d4c15589410eaa1ed45d689608f6b245c0d591bb0d36406c984892c8ea71d543a9891687270e4c2e0919913063f9448b898509b2085c3d8c4b904163d4a3d4c2ab24ad0e4e4c3914b239641644c2891712c21e541c982ab12810e4e10581ab2376434c34d8977203640dc84794e30726262233ac98b0a8a1ea44c487b112c22eb422489870b1e1d843ca860312da1dec3ba83c9086a16b489f864b0cea254c8a693fb077a0b9c04083ef07ee119409092c30236038c4a047b193161ea44c4836f0f2625b23d4c63b12da0f2494c89610c321d541558917228a25023c9c9610f26245c0428543066a10e43d487170dde1c8c1c282e705e2260ca3184b326c226123d4c793122e0f244b083350872105c06c80e31282480c31e892d130a509c4c347938792258419a84390f26105c06c80e323fe25023c9c7a9130e163c328877f130a1e4caa5953d12811ea631e87548f3f0ccc20b479d84420a441394799896612e492689828f2b1e544a08797852224b23cac28f27ad1e4e14a876103e51d4e0ea8985042e3af2115c9830f12163c2f4875312ee25b41e491d7130a08ac496475393061e2c350896d130a52f43a9422b8f0e40dc3c4871d0b1e552c11594288f23162c1f182cd009d1d5e21d844312ee1d4e82089608e97476476e89170d3e260a3a1cfff234a4802399c60f0c2215e49064731a7ea1e2a397c533034a083414981e90c0248f43a694048e4f1dd4419470f86260b4237dc2210d091ba634e901d24011b962df90168d5f146439194050e491a9623882f10d491ab614c8bf68d530ccc29990f72a661e2a13bc1a5299a1b0413b438b841a080c4e940eb836e47fc154838b01d51a5e23b859d0b1510162db84d108091a462b782748d132acc51091df128d18060d28533041a524c9ea456589f218ba26bca9f16c2279ca2d8a4a891b509c50a4487a9c60e4e2b2954a86bb0afc860875286b71df43ba878120d240f4a2f4327a02e0e7a179c20527d90b6e2f694e6839b146c0e6400186b6121c00082da800710948f940018d5a000400188cb0a3a1654622870f0ef6465c3e3400386ba21942ce82e3217e14a493d84d50f3a014c03e9522800300043468775249e000c21587a280070a843d140018d5a007c00d8003000218f4858803922ca0c9c697888902023cec07d8ebb1eed00067fb8531000243dc46c87270fad00064548001096a2252001cff70a620d7400190b1217e21d487b885a8007)) (q (ReplayFast.packedGroup 6 0xbf4288904100d51cae5db89cb1d721cac3a58ec68e5741846438c3b190a15440128bf9187e3134686467588060c0422d800705a60f641ef807b18ca040a169c47909b243ea0efc63b054d001e03d863b21ce001c5e980f7010e07fa003c3dd08060c04200937d08b63ae41ec83df00f61ddc0ef8c47010e25dc1698ec31a0e3a446f28eb5019e0d6400342d38e5619d45fc82d2988f01ec31d8bd3854e040a4c1c0a513052ede4c180a90142341a5c2c01501d91d2e7508eb51a0e1d2c73b49cba0c2260c4e58e7a8eef503c1259050892f013c5db8c6918f21d2c62343018b4a0c041ee8777092d23f647e8b8517a615447cc810d1c392f4e7d1810d1c412e1675885511d550c062d2847700f6100c2f983f70c4e188c22d840107b20f742c5849709fe319486a810301b20a0c1258fe5044e085c076801500c60c042588901964224042ae4b21841a082c4858919123a24342d58742925b07f485e463786162f4a263c4c1098e12ec5c241df89b22c844c58e96831b03340698e0680f7114407a8403031a479c1ee863b08b609bc02485bd0c9e17cc63783df07b224b403d90ab0b164c9c113863703be13e41b2492d854e48bca00892c98df3f9497d865c831b03d40c68fe525f5254e7f28216831b197431d8953031a07fa084cc6f020a04247194c5f98be3c32643cdd91bb60acc6ee4c859d0e15447674c7f821e34ea63ac63b18670aac153448198663d842408f0e90af3a0c42b8e9098df39b40868dd0984300946104c6d8a2e12fc46c495392a624b25adc283278603b24a9c2b9272124065ad890112a5319631d8c61854e31762f9862304fa162a003c00718ba3132098c18702fe06140988eea98bf15447b14c4d803e196c3338359262e00248ba4757809e345c6fd858b004a317c7fd80f71e321d5c0e38ede800b2054012800519f237f47018b231bf52056626881498bf345c02b8e52939734047408dd91d72272c7414c5d8cce498a62cc27d054d31160988c44890345a410682b70b1606bc7ac875709023ba2627c75702aa11f42c5413182ea04c441e4c4d86220c6479c4c45830206247724c3f85663a7261dce7b0aa23a5a619c2b505723c72615cea7056a3c92164c2c905f9309e00e8481062a4b72163c257058e4172610c029004e37ba5fcc0cf04ca30820a6c67d02992c860c081891cf1064e92c8193292e053a395c025164119d61d38eb91d26340c74b8bf91cea3a3c1ab8667090245e2169c675074e25dc75c80450cb61b7c333872b1856309c1698bbf19fd30ae6848bbf1d6d0b4e1698c279a0a4d146b44c21874e0d9c6f38cf71bd6375c6f08357090228aa169c48106a60b4a5fcce931a064d146b1472b9d9e35cc9a28d0c83ff36446a0418d842e1cac153854d031a06dc15681fe97ef3a0c72a81051bf92f566c48e59022238125dece8d020a38125adcd3f120218a46bf4b4f9b3e3acc0858e2296470d5499b8bbf0cce130c8bc4b21804634f248bc0a7122d273e1888fdc9397033c5df498b8992130c25e8b84931302544bb802b00a520567a383151e69137626e8814930f3a3479382b51e2926160518e55014637f40898f449307260c04f80a71a31260e68080a31d0525de4bb89830146027467749839a0e025c6b64977813e029c04c8cf092db39346ba81111bd925864b08901821624024b0cd3f12a7043c70049419b72042c71a492d822a1efa48bc0991b7124060868d868abb35846ec81171d11049e09380528ab71574272855a91fb3cbc73f810d1bf123e628b858f214123ae6c48e8d02163812472c1131ea12376106820b1229236687e85952451233e106820b1239232e30c863109b213e49ee48c192b20ea44b248a9840222a245dc549286d22a67ad82b705663a62451c4e11c62014a44fc10b1ba1223672f81051c39222625f84b5131d221608b8d7490fb4c6c0764875804a30ca434ce3f0216371a432c10b1c411e86106820b0f41218670d810d1f21215e1598ea090a710d448948459d2a3a241598ea4907b20f4422818702f23bfa422c83d1df205f4789483d82f606240c28efa90730624a244833897e4cb2417cfe9274a461c00b93d0902b3734721810b1aad137626e8107020a351208ac65d022a04140848d4c8cbb205408a865c902b354c6e481171c95178607e860e871720cc40a8d3706a634ba07fc6390b3616d430684f90c5e114c2f085dd033a12cc13084fb0be2032c22b842f2756183c8a09167211e2eb4090812701fe03cc152821d20aa1d54993823f096202445fc882f071520561aa83571f6d0e2e41c838b102a3d221c5cc310716273c49c867712a120e651389cb14ee4e4c567482f905e20ce7da8d3506b23f4a417c82f06aa0d4c69b482f9b4e39940888e26902b36241bc8f409023403c1bd83771b61201e5a78d1518551ffe15b82b91ea91fde14d81a50a46553413947df81c643c481e91b31ff910461e484350821160e2c385828faf03441f483fc826704cc0a745798af216241f1439f8a16140c1cf47c7844a0abc2de8782868b0884148859706890d76148835c8f874a342a8884e87e3401c15e80cd01aa0fc208ac10702291f0683491f08f7f3554720810b1b951ef675a83591a0d13f627e84ff265d1ee618b83fe8f6b00a482647b18a6652ea3ccc33b0a8e0e7a3cbc02d005e) (ReplayFast.packedGroup 6 0xf74002800723320054253845d01fa178406586ff06ce0e2c3b4855c80f7183c30885730ac90056002800700f6032c921809101ea0052050d0e917660c04a35409181f601ee06583dd000a001c03d890106ce058c22e83c3139602448a782828123450c08180150a5a024203dc005000e100c03d80cb01420ca423e83c525ea0a0a050c005000e11a403dc3dd08060014003919908ba03f40779323014212cc03d824a8143100c07780fd07be00142f0845d01960f740039199094e262c590870d014215fc09886c707162214286855105a63c9a363c0591f720d6498b86670cda1b6436382cf084e0b142058fc88aff0014077840308ba1c34590898b000e4c8c20080fd07be178406583dd2332129c9ee849509f2140483b862f115220f42bf828b10d23ee41ac898290d321a4442ce3502263f5a434c38b0aa253ec90c8f2688fb0ca423e419383263eea0b9c0f702e52046196906c900f0d7c1b18217228e079c9af476990223f04807428385064e4415c8ded110a3b5237fc1ef228e4082318c469080253920b0c88902c1028605089848c5b02840518f488abb2b4c513829f28d514b687482a688fb02c41e243d98a2e4d8caa5428392c21572125c38b100e27420c9c37f1b65005632e81151baa04347384007802a03d400383dd0ed102ae0d784b51321001e00a80f508920054002800722b6111c09480f70dfd001e22383dd0806113c002800708fa11e423b85030af64b7c5de8631186a02ac57892591869001e2de83d907be0f742018015000a17cc2c580f708a610040c988cb0c5a0a0c5c2824b2652001c913906d02e5064e00a83d90be60f7c07b800520d60f740c98495176e14b431689c083270f7c1ec844f019617cc2298005032621a25edc1c706aa3bc25e9c35706a634125e6d5491d512bc61c58c5718c62bc24e0c58b050627025dfc1330a212ef6196917e976f114c002892d81962d3a434c92d10d223ac2a8894093a325544a689d1129d2ed604c809f19e925064a08ec89767371c76b810b1c7d2e4606584dc930f0cec9b749839ede3d4c7ec8fcd1f7238fc06780a981522fea4bbc3dd02020d9a480c4f9299d227e4bb8901020e227a480cd5b020a352200ac01508a6112408180cb248600144b648a98c9e30d44e547778b36183a315cdb91cde044471a42398792502a0f7c1ef204105ce4548986802b0054002926082732ecc10b40158196114c2248403000a260c8a08139065a47848bf804d05fa0054046896c8273114c201844f000a24b4386898b186a260c8a080cb089217cc1ee83df07b225b44808105248618ac59081390b16092c11c8777107a05cc25381311842015c6268bda939717cc2de80070c61260e2248403000a260c19683df07b22e444e5804d01222ece90382a69397272c2704b91800a114c5adc0cb12d9260e1ec83df000a113c2298c35019617cc480862b13052c8668f8d390aa234d20dcc1b91cc5272e30c8c5920a110b6053933f06a61c842164901925a41cc48085511f35262e7e98f4f0aa23f824b6c96d1316357c0858dd49317041c0828d508f7f1efc4c58107020a34fa4c5cd61022237624c1cc590b1525de6f28d6d0222391a4a9cbbd1cb124b68298e8c920339840828e2091fb005c9a3485786ae33ea40ac33b22350186030807e8fff2ecc6c1436589f6142c1b2475787aa2e123a5c0d317f51cae96f839e8213042475546b786aa3dd233ac7ff10ad18de25f84b915e1129e1908302859317cca0794630592129a311c35317f514362458a2e800b117c00244c78556482a24bc20d0416242a245d4eb097e29621aec20b06b904260848f5c800b032c0024481897e28ba180c13520f20a5471542d3853e04d2165d00312490ab628b851b29ad095628b92b300d104d65c893f7170d01a62cb954a800b100c0028069032a09ba034c00500d218a409a41df802603b2034c00500d204d683b825480f70cb435b4069800a01ec20185f307ee188c1ef83d90802313c31d86230c4e17cc23b858b026a077c0818fe504960ab4245819709c201a47188b5a855b17cc31184770b160a0c06c81350326503c0a7804d22da24020efc47718c100162288004831b08ec2c5850d125904e64c18bb68263131c31b8fbf06123eca084c2b51ee101ae0858d98800b001403581090d46100c03d83f725ea193c2de8fe527ae040c98580d901222402084c40325e24bd42de905704be08940ef406b880601ec00283dd0be60fdc97892f50c9e4c8482b8fe505564deca078c750206001c06c8b21092d001e1ef83d9264d00164a983010806001435184d908b623f2002c63b0802116c180807b080617cc313862307be0f641ee8367000e04e4084852d000a138c26c917f009211e48288069050601aa002c0f702e617cc3bb80050262262c1568f1282e70b4c0c640058902260c002817305722052002cc5f06222efc0028d2282e7260c61580058aa22b9c0028757184e2efc68741098c76040c08484d908f23192084c17302110ab60988c4482e7260c31185f305a60a9c1568c5d04fa11e40278cbd25b205cc1658bbf06a64ba45e68c2717690b4e06680d31bea15447064139800e01ec22d83dd06ce0f641ef86230c4e18ec2008301080617cc169858b0cea03dc141852d00d21cac271917f009201ae5ad80170272))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dc0a9831e955f343c60394a68e9700f40278ccb0e96324236cc05f05ea116c67242f580be11e423d8aaf187a0bd402782cd06ca1b646208c3906a6301e687847908ee0244579942b15f11b6661e82f50db200f40278c7312c20d4c96b8c1f020a032c6034c738a16140c1cd85850836013c1668cbd06ca343c23b847907463354669809115ba2b3c2188ae88747343c027847708f20e8c0488cc919ce0b1498c944d059d1be62058b668db300f461e82f5009e017c2288d11009e0b3465e83651a1e11dc23c8ced19ae02441d1cd0f009e11dc23c83531a262bcc57c86f928561b641d18cc8987b343c97742f580be11e423d8c3d007a31cc6468469155e3384285850319860e6c667837719c60bd468780070c810bd602782c51a1e11dc0d682f5096e2c9a646c45119c931ce687847708f232dc1968c7326260ae46464d1386a60eea688c35319ad21a602782cd08ee11e462b8868983716cc60d4d0f8806017a40cd219246248ca0c6c23f03191b4e2a7881889bf012c02484de8773034c06b8e8485eb0c2c17a86d3077134368a185a3228245f217fd05b05fd07d60fa83429a1716a494d85c89a1314aca014d07a61a0144a724d058a8207822f3c5e71e65233e46781ac93ab099c4ea419383260ddc1bd8daa9a0715441dd4d019d0a170c7454cff86f60ddc6c049f5897212fc4fa43fd862e0ff267ec497286533ee7c483e91c3133e697681ac977f4a540cb8529177d33de2d4826704424a9492a4cf19ff24442677d1111ff251e2674c11d249a54c266fc8cb29c533762f58541034242ca2efc4b30bbd13568d081ae85bf167426a82de87cb0f941f68e1499b742941164b8587922e12666cccd086e10cc5894ccd963a10f45a14cc78792442212fca3318122bda12cc25f04b24bc482b4cc1840625ba65fc91513da26a44f78c0913d532eea3c9067216932e6259951285f7163c2cb8a4882df16fca28930f05f605ba50ec225143932d610181a1039532cea90905e995f100c2324cab8b624632652c4bf035d328605193e487971c741e54c978a3608140d081ce991f08b4a8f9283137d322e0d281ab123532266048b2c990f45c4a144c85a5221564037832f29dd308e92e8367202e453209ac13527f113462a382f909a25102269c5b709a6308a0b3c16709a64faa63fc5a90b622a72632c3bd08d128767f48c651ed512763a4849324090c0e82d830285d3145c2c784b90b56552c47c877d0ef61a84391871d093e12742a994290b8a05e417483ad14392a267be8f7b07ce3842342d05f151108b638e85930a2a12fc116868498f33fdca544c7581b247f2630c52918c131be1788bc698d3151c9f5477f8ca21dfc8f94c6185c63182632c0c3242d31862d293d098bf52249d74c5d86324f9262cc549179714645e54ba587522e921c0c2f1070109ee110827a8b0f08842c985ef29e115ee2bd8586989f40dc623d0fd0c06148c0d74c45897223e261fc3a70ab530ee2db859d251d30d604e93e498574b6c8574c27a32a46aa5e9c2e324ed21165e98844863f140c18f83a4984705a49874bd397a63d5c15c8f228f234af421045878aea161c2c2879083374c3499c819b0bc522364468eaa97f3016402e8cf4826741dc0994be79ebe3ab415c8f2c97a70adc15a8f10978b367470f810b1d5d1e7e1e4879e84f3165c11082788ba30f2419a92c08b9717442e5858a977b25141518a1e82ab4a540aa4133826607ea5dbc5a924e2171a5d9c5910b8d2e1629994ab082d1bee2f786fa9643145c299923895f7165c4034af18b3e463a513c5232471274680d90370fed15de2bb857d0bb9272e924951285af167c16b49c18b2a4afa4c5c335221252e24c2c29d12fd260e328841682ff061c0bf81791db12586027835906a62f12480c6bf0d56051c11a48fd8b520884a648ffe91b338bc71f849b1be5232e39d9354915300ac018839c82df05bc00c4889a74e2942442d107202921a663188c883e3145495141e783ce07c4288455d9ade157471b810b1b7d20f66cf8e230222398a408d1831295197632e8d6b1bc60444722465d8cba35640858dce8cbb041c0828d468727045432e8393021a31fa403c53318450b7618582dc8faf350c6b2411581b204523dec5ed28b11ee628e88d88f3303543dc472f861a1f5a386c43929650bce28d82f28dff146439746c78b664f4a33bc1772445197e21c86768c6f1124a0644c78b7a131a2edc5db264118c628c94468bc314dca08457f8b4246d229dc5910cbd0e0629d838080af027c02b42dd81460b721fdc59707f506d62fa81b48acb047425a8ab48abb04340878d4a86430c8417f452d9c5a38ec24d8df089970c6426540918c6e0242286d3e70a1a10dc2198b148a1b2c7c21e8b4488fb3cac84f86ba88db2f9c5e987bc87e73e0c7b482b51d890f7e105820d12250d1e7668ec506ae342a193c0a7013236d2180c5b10c2e0d1c1f94155a0ee23f40aa42d38f320052141c46d265d092e1a983571a5904e693685588263145428d81ae802b0cec92e832706cd001e003800524b60052050d12f1edd024657d8af4802b02440028007002a04c44038007000a02842344131800a001c00a8631014303ec048c005000e466420180151022032c0488631228642fc37f9199026203dc0508216826304e4081409187be) (ReplayFast.packedGroup 6 0x102e1d092fb0c6d0e860aa83bd08160d9c166914322aa41041d08a0913f627c44f38a11123e52a444289b288170ef4224929918450e861de8367059a500c2898155042e45548208297074210bc6328855258e0a8428289f9041a3d3c2058e5887430e844da82a1135e10b629992cb2a8a269a1d0d0250efa1dd48528ff7202a27f44fb951713c10a5e8aa904108ed08b67fb93ce82ab455482083a1045a085c30089fb13e21fe450489e72252147c1e48297175a284429984330b6252a43c587890f1e11f485287230c961b4425984c3096a156450189b30a8e13442db9441053a051c80a8155057e0fc42168ee0852f0a5c4e38b9d0c81180614b91552082459c9f7863b059a19344e186a3139108b61d0822d0c76247a116c60122aa410448d8921045a32fa351c9bd137610cc351422d922616c41e485ed29521e2c3c490a5121606bc116891c8d4726fc5f989c48c030e848b3891e8743455482083bd07422eb4300876108ef245448d81af1242244c429890b0b2a14cc23b460185421a8c4fb8a0b13c6180487e46a388064b2c2dd86a3024210bc65746a38542167c8cb9287100e1df413089fd214a1c8c95389b5140a477c2db94248a0b27ac4f689f313be16542998caa874317e414b915520820ef419d8641089218dc55e850507422c641508914874317e432084490742214c35189f9886a278a351c00708ca4b2c09085bb8542465c10690e08a0b18dc1de92fb06cd0e8610b85f90c8211242a590170b761a8c95592fb07424b0c48643a18bf230cc0e042c7a2aa0ef419d808b0742215482d85050a120b1c9f8429b853650ac4ff84bf140127d64fd8a09141a48745084231831e099c4fe91f50461123e4858921031e247214dc9f913ea27da14bd15520820ef414d8a07034a2c944fd89f114122c8c14b8bad0c6e283497d8367059a3bb42478728964b281c1389041077a20548a1939700de18ec147821705622c944f991f501c603e47284b25a74e06344f64b2393e228440718297226241d44f34297852e26ca503c29b140e342448f4a078536410497d8637122a248448f94f5274d0a6e5919155164a0a6c5918a071242038c28b81a504f226d2503c533144e2c8c503890a964b27dc071953f12350a6e5919155077a2eb431b92fb06ce0b3459281a505362c9c4fc80e32a7d2c9e2c78c47091e1dd2592c91b035e247425f87b90532242a591d04116462c6414d8914964741044f989ed0a66289c48a4b19a2aa41044f583bd175a18dc4f792fb06ce0b3463689ec962b0fa41f38f668bab175421d8441168507d658c81f508762c62586c29f054224aa557c2951779237646e943080cf019c2884a89a06242622abc4b3075214d42ab49cb835647542b682da87cb2a241f28cfa92c351dc3a645818b660e021cfc441073d07d62218580807b00f40fa48fd807a2efa2e5c03d0b95223601e92c883cf00f40f342c7807a0b1a115c03d04550d0e01e834290eb00f460e4215807a0852434c03d263d082601e820890b300f4a0c4791807a4de21c3c03d070d074e01e81d28eb700f49934753807a478a3a5c03d255d1cae01e90a28e4f00f463b46f9807a1d6a288c03d0a21162e01e858a8db3148c290895c8ceb0bc438646138aa20b02300c493279d16ae29985391731129614a84a489f713ec2d545d596f610d45af45ab96ca10d45c0458584ce295a1d1c61b23b247ec1d1458188822c322bdc5970b2a28aa2bac43b02c5137e64384de8a1714cca97866e89bf16ac26f44a5894a1c9a281c7170e46505227dc43b2989137e29894ae83df227c0f7888c89b3493408e447b8972264a23cc03d139511de14f954488372c241d48b3a87872a441d48a82874b2a541d48a86874716c44f2439f88862c521b2c03d26550d5618c8d0286530a4467b432188662e1213cc29904f10c7e2a08cde861f150465d43039fce0c0a17fc79121090b5e1e982d685eb0a5480c418f852223f20c6c2930c01059e2a4816682c7109431291030abe0ccc2b4947d081d054e0c7818c817b0c4459140b78a3e1d4a044c35717b5017e1868874809f14a4a91403f840219d201ec03d009e00fc04480b700bd0226044805e807f00f402782cd007e0d9205bc45f08ba34445574089807a117c672403d9a1e00f4017803109be02dc02f845b017a0d3462180890e9648d443440bd816e00f402f8503008e00c4285802b089e0e9402583c4816f00f402782cd06ca017c016802b016e054c6038353017a30e20a9c02b00620e7c02782cd06ca343c26f8cd517e20d4c1878858816f00f40158031073e00b46468ce1181a064c43c403d8b0202dc2ea803d08b615ea01ec0b70baa15d427d8613009e0b341b2805f08a2054c01e8c070202258201ecd0f08f211dc26c804f059a32f41b285030a16310466a803d02c64b7c1cd416388f211ec190804f06a6343c23c847709b20e8a0a9c5d508a2013c16683651a1e11e423b84d9199e33846718c0706aa2f249178bed0e560dec0a9927918a5054e687847708f22c9459484b9164d02de02f82f508b6310c61e86d900be0bd402782cd0a1613ec23c847b016e443c17f80b70786013c1668163069a116c227850b0b0a106c194847708f24b5c82581750e9648d482b8ceb18c6309462b86f8816f116c227850b0652013c5578359179e)) (q (ReplayFast.packedGroup 6 0x7062018089035a0fdc0c78061051e08c451685251066410444440618462100c04481ad0c5e18ec22f845107ee4e5c96994e100c2092c29d859103821a8a125c3f7158a0706149860080c33fcc28094e125a64e5ca328225042e0a2c2ea884502ae4bd403081c08463100c04481ad0c5e18ec22f845107ee25bc4cc824b25a653840d7897b0b2210cc118424b854a092a118c231049725140c789308463519410b8795108a098468540898c5e18ec228845b08060fdc118808904960a945f58ff329c204c40d78257126e26744ba82670b2612fc2d685c90eda1c8ca3294611241095e28084ff09f22fac0d7853304ae0e6c173939b12fa0c044b84257854a0894429828b243a03644be897108162592125c923129610b44a34089846218bc31d845f08a2116c20183f7041a0a5c0448a2515922a8414e82670b2616b42e48109a1de1dba044c20d054a2fac9cb8ff329c20d1c04482c7075207d47a2864f07e5022627f84f910aa0e6c9178257020611b457380870c9e44140848d210496022435b434794662bdc6048b08858f29046448b3a852f08c4317863b08a2116c20183f7082a0b9c14b82a517d64e5c7f994e109f213fc163839b0b620d1c3c494792952519465f43478b620a94106871d068e0a747ff850d1e460dc6a328216868f16c42998137255a293c51c8a2b2a4243da14bc41505ce08c4317845108060fdc14b919b058e022c1a3878b0f121c8c38e86b1096642fc1b88a21142a2f4450d43718a36083429987230ab231fc17385eb0a0a3ffc1b894d315663fa47e289c4868f52a43424297880608c463f841505ce14cc106862f0c76117c228845b07ee123c820839d058e48bc795878b0f121a4c391864b0e3a0d1c51086a91426286450d833322ee4b4c1478296868f3ffc5418aa9066610cc190861f020a0d1a247cc7f0a66123c2508f2a8a0b2a446048a8a8943083428d878b0f121c8c38e85591ffe0f0a247ca17142a32cc5094415846218bc228840307ee2a3429982c7060210542168a1917d64e6c5274415841a2aa4529829d054a519410b84411e450c062d890f708660f2481542c7841a0b1c1808a9d14920a9414e9465042e10ec7914301885a285c5f5939b14890b1e54b8b4514862fac6048b3e8463100c1fb89e7046214cc16382930a3608340d2818d0dfe07a4948924100361a343a6805b05760afc0e586b10ab2060404f80d300e6199c336883924a61b8c012944506e60cd41808890858f14cc163897d126625c414885b122b90b1e9cd818f213206bc495878725a6406c14791308463279c317863b08060fdc11889370e862672118c4030c5e116c228863b13ce123c1fb8505105e1284118876d13c2298452685ad255908c641784a1034a083428d829307ee4294349872327aa4ff40378815082a0b1c2598a611712516c9268230905f0694106829307ee1b0435f86930e3a4f540378815105e0b1c530900116a520be539911d1725105620a900914e514160d2820d0a360a4c201862f08b6114431d89e7091e4554282841509421b0434981cb027a0f74a2e4415841a52140d2820d0526295c5268a3307920ccc2b886c10d861a4c391865127aa156c1ab80e3082915c60d282931ff914160d2820d0a360a4c2598f29027a41dc0e5868d207a128487584b9249629a2250c1a505263ff45bf448f8b46123c0d2820d052617bc282857116fe29cc59d8b93066a14d42504571834a146c149857112ee4e5a2b8c5ef058e2dbc5968af714c22d4c21883350a6a0ea41108593079216b466885708a0b069428d85ef25a625dc41789e114ae29345198a4106660ea4a8c84310a6a1412417cb7f1676143419a8b3b0a6a146c584841b2a32141666893c6891f0fdc49b899d12ea25a4a2d859322e614142478993035e149c41749e78c5e114454648538882110c4af462f8b46183c30684ff0c5e03dc9974833835a063c5168931291e28ea317c5a30c1a183c152828f22864504201862e8a77296c0c78ab0858f0fdc16345058bde0fdc1108c090a7614144ba462f8a2613e41fb862f0c0220cc0d78853122a27845c993a716d527861069484922b28ac37f8a6090a72acc55b8a1b085b164c299842c90670fdc419846f0a26214c564813715062aa44a38c7f08760ccc1068cdd277a11f44e28885a8720472429c6a918124e6c4a546a99426286451286a9142d20ce1fb885327360b1e4198a33126e29342d682c690670fdc9cd88330e8714ec4ba80e30b5a1d0a429c137276226743fcd3a712f918060d686010b221a8c0d687f9111229ba3fcc18f25d62662351c1ad143e2a6c56282670baa16c48de91fa8c5f001c300846f0b7a1d540fb862f085e1a8c55389451386304454746a38bde322c3518ae9163a23744f68a5112f60cc42a184a08d4746fc64580e31ffa187436083c90d2625bc52393af13c518065b48ab1035e2d340718435034a0f2430e833315e514ee4bd8007130114161e485ad0a750b1e25f820d255a0b1c3b684ef257110b61338d0a88170cd419043a1980a04f42bf42c7a55a4f143b642978a3615642bf835729ed05568aa83bd02aa450c20582c7085e0e8423583f7080627d43b08297054210b44fe8a0b136a3024507442d87461e1c81b902521fa10b44fb4477842e49fa1d0c0fb07410b1e1d092fb058d) (ReplayFast.packedGroup 6 0x15603c80ef1e9e02542318f49018601dc5ea83972676526468f8055266901de03c80ef1e9e02547a58463017a3d2418b80d100ed00267a4831701a2030c36d83f900120b145ea87071e824cec3328d1f0c5a4c5a05ecf49062e034472c83e91e8203ec68f862d00b20d5c039866d0dc605441da83bb1e760dbc4e780bd05864e8c7a9417381f6347a0a8d0450222362204ac0ef1cb2114c472407988ae3d4408980ef1cb1018e74685df1a3e05cc09080cb12a623ac29d8e05021a3d449b98f490616018c04a80251e6614bc6408c7d01ee3d3c793835702a205d42f08f5300f21c2c13785db0b821e647a541518cb63fec38f815080f319a43708079076a0eec03981bf0a6a016c9e445e182fa08fc77e45df8196048407a895282e7032c090817312a514ee00d80f51a3d0c2e18583111e82411479d4095812a029c046838d1e9114be066852581963812286cb151c1114165eb8d4c89ef068410285e08943221c45087031171123e21d8118890f384c42b8e16890308340b044238a96108ca2a8a98847310d411c446da3760cd4389869a885b12e425a8ab286b70a541ad954a882b2f8413482bc8397148c04493950395102ea2b878487f72384a7143f387061bbca9543ab875a0eac82640578dfe015a1d0d03d01c61a443ef42e98a360834163c6930e460e82151c51928290a5e96981ae83f314c46224181841a082c487809312ba3f940c089390f8e47fc34f815912aa00dc0fc80e912a107e63638449129906061068925041a024c4ae820b121e3f9421782af0eaa16f42a68201030248043ce80e3033e13bc27a895124d207f40fc948312aa02040ac8037129a0bc4aa1841283030834049895d0e761e04927863b12b5024e01b820d0302253482f8787206e024a0c0c20d2082024c4a88c790ee9024e048895b249e2492048c0370b62024c15281811e561e2c3c786d116222fac15294650e463fcc151829709f20834358829d01220aec2df91c113a905bea28803102dd0a8e4ac81af239a243a14bc92514562c4424086b08303024c01b85b1054a2c440d68a2d04ce51944e9947512ad024e04980370b620a5c5168f2b0f161c8c1518297006e28b42d88f2b0f1e1b443c3901b0f161c8c3498803124a015e299851b052606940c6820d2356301415d8559057e060418c80d300ad0a8e3588924852f00dc2d882970546547457981af293e3caa151c221052200dc2d894730df60f24163895705462542163c599052208844809284854700dc2d885330dd2036431f84fc852f16c405b85b112b24a14a1d873b15a21e3c30d842f0866456457540b784420a44a3986ab0b26468a049c037012626dc05b8a831426524449c40b7942616c4a8e8a7d150224e462f8f2a812700dc2d880931506284c2c98267016e047486387890e3a50a454040b7806e16c40498a831502099c2c994391801024ea8e8a7d150224e40988a13041a4ef4442847c806f28a414b8ae1006e18fc56f8add01262b8c84c87890e3a1aac2d4859304ce547c5fe84b315b23ca45f5813d181629e201bc0b7006e0a5ca328ae0816f0a5c5708a79016e2b7c5149141129e4bac56c40b7945229e42dc8221052e2b842cd9141016e253a01bcadd14520b1c53c82a3006e2b7a163c9cd1452024c571829715c20a94588894f29222b7a151c09315c652d44a74093812629e414b8ae1211e2b5c2f6863b055647a43aa81f7129e2b7430c852f139a2b34a3d851b15b6068419a865308e213da049c29715c2423c56b863b10b61d540fb89cd159a024c163429785d22b7c56e8517068e29e451482210532165c1cd8ae30bf20a5c2a691830e020a8a174cadd07e62b3429a834714f228a4110829907362b8c42e885f10b60ba49a78adb0ef61dd4355903d282e4804139813d01c6067c9df955315ad0fce56e8517068e29e4514839b15c611248ed8fe513990d1e56e839b15c628a414f83f3068e2b7a1f9ca29249e1dec38e840b04ce50a456d869f271e27321cdcadd07e629e41cd83fb100e102e2cb8a2887f710ec2218ad716662b321f9cadd0a2e0a549d38ad707e6157c2b588072306110c06c942115990fce56e853307f628a21cdc2a1129d02de05b8ad8806f09c414b89cd15ba166c105839b15c618e400383f3006d0e6e10585b90b3618fc1cd85130c190e6e2cd80930a6e06ac9208fed05761d3413085df28c10a5e53c89cd15c20a5c56c851d23b628a214bcae1139a29e414b8adf18624be45144297939a30c41cd829707e709849bf8a2887370a542598add26c21d3c80d9037090d0a5e2ce951307360a5c571439b800e2b72049c293129d019e032806701250d1e31e8755139a0d1c223908f15ba1ea45708a79175e28a21a3c63d0eaa27345d68acd010a216c56b82c714f2480c155915b1b3d0b1e21c83350a8602148f581ab01c6434c32f86c10d86187405290690dde19e41e781e50e1a46e408f81790616033433942a381c62b5a14bc541144e253a12bccb10c523362125c3c9086a1f7a0e0c221038108c62cb90250546483a0e0c5970532483c9a740898a46180a030c62f0c76100c1fb8089035a08c403082a503822b145af8a6f0b5a3ffc110876720362f0a0e0c061054a100c04481ad0c5e18ec22d83f70b5225dc0e08a9b143e164c7ff87651fee417c54790410d45))) (q (q (ReplayFast.packedGroup 6 0x1c74368852f242236d444c811125a603cc736452f901e099c309951e8a4b14940158031073a00340078011005a2b047e1850507d236b408880ef1cd11496090802b00620e74292888f110e14bc147894304ce2022297c031005a4b4c1f28c0310fd14960238031005600b4024804b1f8614141f48fbd01fa4b4c2718fc90aa2087479f442384061efa20fc031005600b432e4151808e01240ea820b02a110462da863923f1064e0c98fd0881b361c1bc8f448617021418543f3842e47d400443ed9982278a1b5c0f906d50f5619d90bf11fa409a1d5c21700110e563a793e08707111c20f841d0a0e15f494b425d888e26544778447103218f4820919b04ba2ce45838ac7035a14641d48fe5141a1d649f0425d888e466c82088190706288c5618a93150a099c28c83a91fca271c9f0820b04b90e0e223932301b2466c82088191fca0e0c1339201207a1b24206438394da28fc51889b30eb22a921acc54115710c2e55286f1060714d419883a9070509de221853f010a0fca129c5b1149507fe4168295100104de0ff80eb14e204dc12840eb84ee29cc862830304a6294c0758a21088a0e52181c25314a603ac51082f501b24c8a13bc25314a607fc223842307aa46645248305147a1a54532425384a628bc212852101d61294510425381d6288414a80e321ae0e843ba91ed21fa1b0c52e865122aa29249ff8a3c81d704dc0ff82dd14e224cc13b8a7304a6294c0748b33149228f49e7878b20d251ec99780eb1361094e09b81ff05ba29c413b8a7304a624cc147830b08761e2c3c386250e4640dc51790fd14ba42fc25986b10359094e41391af14a604dc0ff82dd14e209dc539843b04a61e1c3129037145e24cc1508f9121fa29748aa844c85bb0a94308427783fe09dc5298289888e1ea213bc1ff271a07fc901828f03fe04dc07c82810c3229245328257145e500c51e830305e23e5a12bd4df084a1dfa0ffc933035a095c16e83590c7629c4150820d0e6a1dd487881ff042e3c820ffc1ff144209dc529828914920364208435984ae04dc7f9864084af07fc51082a50c820b74002828f14e208341d5812104ae0b7414781ff14420a9453892150eea43c413b835914a50eae870921486b328bca6f8a4885bb146c10682dd0c7629c4150827714a610945178359000a0afc09082578756095c51e43ab8892514a12bc63b14e20a840ff8a2104ee294c09b8827066a10e412b874f0e9a41ec81b86992a9647c42b189b1082e15342c18c7484af09dc52984390a6a083431d8a710542146c1ac82bf02420aec069800503fe28844118825026e209c1178559074e0eac232834104ae18a463d8c111ee626c407b91fc86b31b3c3658723206e43f452e90bf22aa12cca118a3c85bb19040ff865514410b3e360878b076d07fe0ff8a7105ba0b3c51742dd83fe29c431d8a7306b206b20ffc29505ba17e4138827714a604dc9d380e314e606b449982a7041a1d0472d8e4f207a189c314864f0e561b2406581ff057d0b7613b8a5301b20b7421782f514e6112451e81ad05870cd416142dd84e209dc52981df274e29cc0d6827714a6145c29784a50b2a109452e8c61145d09de16e8a7107da149453981ad208243549918a3d065e0364074853514420a54297856104ee24ca297c35b285d14961f685251e9a2882292c2dd14e214945178521104e04dc49d89b1036a0e561ca8a3c8a4b466c1f6c44714e6111451e8a4920be1e2c83482dd14e20e5451080e9126651ec8ff89b0872b14fc513893285bb209c1e08a21035a423c53982dd145e0d6637f8932861710ec9d3825314410b7630a8641059f24cc09b863b035a29cc162864d14410b16299851b041a06940f48293031a1d3464242c3852a038c1d0877523ca552c36185631305094e8ec8edd13621a7c532409584a60252035ceab00d63872126d39725a60b92117c1850312155210ac593053a468a0e3c2a526ad06fe1ab912c82ef068417441738b5202da095d01d00af14cc02b90b881930ccc190401d805a00746c980c901ee25b2064c01d01fa364a03ad1290011007600e8d7501f600746ba80311b6200bc6be802d1aa2003c02492cd19ea006c0778d5f1b822fe406080751b4e0c241628359059e1b54321812b045d01d60168d51003a35d40778d5f018205cc6c680311b62012410a83dd1b7a0fa4064401d801e0124117801d005a354407a81be803b071c6d3802f1afa05dc00e802d1aa203340188db1259a2ed410a83dd00ea36f20e3c02f1afa05dc0168d51019a00c46d892cd0612093467a8bb5038e3fec1ac8dc0849b048401680f512d90856184830d1b4e0f746de4173842a05cc4074215801e012410a822f829e35da10ac02d1aa208bc6c980fd01ee35d40dfc1051abd05ce0168d51006236c41f68dc507d236f40178d7d02f6033c0b98db908a637046ba891707ba188c6d34173805a35440188db107da37141f4844f1b79054610d8008817b0c5c06b8658812f0e548c34095849a085203cc0d5298d01de04b801b212a4d12031ca430882295a004c0090a49015619581908013018c03c80090c5a05ca004c07901de3d3c04a8f4b08c602f40048f3b1e920c5c72c80551e8201dc07d8d1f0036016416e80731b12199c336802b015a1c249bb86e30e5e05d41dd84c9221a3d4a03bc35702e5) (ReplayFast.packedGroup 6 0xc4007802b00922fa49ec41d9896a4a0c46b41178a2e10bc76e8787206e1e2c3918539022e15549278524822f10bc76e8787206e493c018802b096612d408b81e317d2003c02488170b3a4f6208bc42f1dba1e1c81b811703b1078e927880883b3493c4074117896a12cc76e8787206e493c3c586ef05e22f1c40b90bf1009045602e8005085e045431e863f11f6242428b88ab1062493c2cb877d0dde1a8439181d911b6045c25990bf10ee41bc461844518de223a08bd24f0efa1c8c35085170a6200c4017802b17721dcc08b41d98a6200c4017802b0e8a541c25a81178ffa223c2aa82010da50456002805d0932045408b88fb121214ec3ec8831277a236a08bc4990c76112422388ff11ee12e461641158092017424c80050096138422c8451005600b487a86290892111c08a8887035a1284035942b0752234485f886c822b012424c804b09c2003400780110b1e045456088b3113a54343818867285642fc46641158b1e14c425c8115006200ac0168f9f1d6221946a783e91b5d045695b87b680bb0174002842f022a18f431f811703b2237c474889b15761e1c81b924f10350766018802f0a9a16dc25884af0a8e12cc441888b0fc24d8484f950e822f00c4017888f11da151c8e3411580ba0014018802f022a38c408b8193111d045e0028031005e045c0f1888711fe06b42a3853303b212b20f1c031005e0034007801103c6064c56041e3885e52b43c58723001e01240f1888b063a12cc25f8be310fd0c7635887b283c700c401781938a8e489a08bce3121e90456217888111be238c22488ed0b5252b43c4871d022a43d44744115863a078a02ec0050326045c31e805d0229045e21788ed022e238c31f88e911be206c111c29f15f5045e476842f0e921e1c81b8223022e0c762e0800f0092237c25f88c904b7149c2d093da844710bc3a487890e3a16a40f1d51f1035045e474858f022d064e018802f244e0014024842f032638c432081e30096138c1378beb0a920ac43cb41e3806200bca0d41d9835a012402584b309c62fac3e7884d036707a43a686b0832738c4018802f0c7e15342db84af0966175c0c9890911f61ff45dc8830832700bc016825b044a438c3c587870e46406c81b819310a21fec984882c8327064c44e8847068a20820c9d361249e1f6a08bd1970f890456718889a80ef00b441887d904ce08346fa405d88b210bc023802b005a01240258e310c5218ec22388a311d2237c47188ad0bd216b426e8335227e0f2406c8863258a42fc38b87151036336c4644005806200ac0168049073a0174718863d022a01dc46f88e3000a180444d826f103622b4133843101e314347054077805600c41ce805d022a011c024804b0c7a228c01780210366045c2a885831b5a3c0c7de817d03b23f0c068810b02220e6473480f1032601dc69841d9805600c41ce805d022a011c024804b0c7a228c08b85510b0636b422f8bd91d7d045e023804900ba012c31e88a3005600c41ce81150366045c02e802b00620e7408a843f005600c41ce805d022a011c024804b0c7a228c0ec83771b5e227425c88a083b300c4017802b0a5e35e424d8da8836700c4017802b005a14b40d9837f06ee35220d9c031005600b4714837b1a8d04560238049009618f44518e31006200b44408883110e12e40028879101209bc133850d1c19017618e81e3022a176c02e88ab086e42041cd81b30732119465783f71142163c2d487490f121e1c38e90370b92171425990bf11320ad487e41b3806200ac45584370a7e04849e587870f1e442c80d90370da247b441b82a90fc6445c3db405d863a078c08a85db066a17b4018802f005600b421883c90a0a064c1f5853f20be16c43c3907b258a03042f0845f1f860fa46d68cc51e0603f402e83e50bfa17fc14a82a1053e1d74802812f044607640d945e1805600c40168505020a0e621f5c1e3063a0454018802d1062190414f8403195e03f41f24115805600c401685db121210dc28288a7086e0cd4018802b005a417c1e4878720f6105c08a811108be36ea0f1c31d0bb600c4017802b005a078c48488bf21aa1804283845f08860e644538505021636b4913832785e223a20f1c31d0bb617a4018802f005600b40f188c30f36224c82f85b1087a1e243c38505203640dc06285e11076184c232839907ee100c193810b11722fbc6bd8dad0b1e2f741f59305025e1d7a309c02b006200b421e850508be3f0c1f4910b1b5a0aa404287e48bc31fdc3dd41e380620c742ed802b0326466c991860108be078c3ba8ff7006200ac01691b110ee22ac21f85e10a0a0e641ab810b01ea33ca0f1d32301d218040f184032336184c43b93871205184e9918601006200ac1ce83690bbd180699180ef08c917860158031005a14146da8fbd17b20fa4a9a8fc28bbf036407482f503c5176e0158031073a223c44585db10f64c8c1b480d901d20bd441a45db805600c41ce888f110621e4a548787206e2f944044583805e00ac24d8d7b06f23c122a8c03100563f246e183791fa915362db88ba8a77149c2d0800f00924f6a297c03100563efc1bf8db68a4b1e9c1068820863b18fc31d8061063910362068f3e863b00ac018839d08ca14941b4831d111d14960908031005a00ac1ce8525113a22ac43c88a10b5247ec28287890f1e)) (q (ReplayFast.packedGroup 6 0xb42d485b1114100b6002801d001a003c07880490c7e09bc03f8461005a01dc0159391022a071422080ec838b00c40159369009209bc016939100ee18545e2861b0f0e406c0e2881301d22164158411580ee0014023804b078a0da430d8787203604540e2c0d904ce480445c80e9109904568cd881281e3011c02581c50a560f12076c00f0c7e036403b88a1113a224c2d4853301d220dc374880e80ff003400e800501da0ef403f40ed881200340238049009603b4152887c81db012c0028047272e0f12007c00500c2011c025846701e6184489c81d8801b03b400688a7001e01dc078889d10f210dc111880e81e3003c06c8077112603a41b481f6801f01dc00283bd114e03c4212839a801b03b406c8077000a0454074800d077a003c45f88f7019221ca007c077001e22cc18093ce801f01dc21294c110ce1dd49278804801b045407480d900ee1854006800f002207d410d828110f653043ba81e315810a0603b905f0f161c8c14080770a7e00141d384e7066a22cc2ac820d0f750a0603b905f0f0e41ec00283a700624b149468277115a3fa43f2421b8c2a07d445f85d11115045603b85b101b2045410d828110a2222ca4d8787203646ac3ea4281803a01dc1b480d90c2a0014018802d05ea177c41a905f0f161a8414082b11fd204741f28c290ee60bc42598fcb1c5a11840858ba2850300c40168f951c3e0fa47ce421ba08204560238049009621f200ec005089e115406c8011009604540748419088a3434002844f08ae115421780770c2a00c4015802d03ee2d3c00e8ecb0562042c7f48e2f04360bd441f883484370c9c44541f7906e0bd4453411581da001422b8455008e00ac0168049009621f48768115169e0a040fb8893114e10941a341f7805a001422a845700562f3400e8b4f089e011c01880491d96042c15b8e050552086a08ac00500ee18541de844c81db03b4002845701da0014015802d08aa2fd2076c02b005a157403b800508ba11840768fdf08760da4078d041112503b6018802d088238dc7e383e91fb501fe002804700960f140e280f71fe501de002802b005a01fc22a846101da01dc2ae40ed81da01fc0028455022a03b400288fb077a223c29a807f08b611541d3883101e2459c484859726ca1f62078c8ab0862240c4188031005a22ac024826f04ce03c203bc0ed00fe001422a8031005a116c4558047009221dc0fb88c3084a242431f890311f620c4137821d04ce143403b41f7800a011c0259041078904568cd88c281db01fc0028455008e00c4015804b01da112c8cd83c481db01fc08a800508aa1184006802b005a03b41c9407f80fe011c006800f002200ac024821d0eaa07dc1bf87f507322b020ffc1ff05ca0a4442842e5853e07fa0ecc1c507890546018802f0022012402591932282343427c836d0aed024e015802d0ff6108c3ea407f86f223ea002c00502a207640238031005e00ac024831d00fe08741bc80090f42024c36982e486031e1c81b924f10250b96023804900960b94404829f0b2e0d8440342e5805600b41d4830101de18aa03fc1d9008e003400880490096087403f83790012083404987d522820b941c5431d800a05440ec804700920c7410e8009041a450c3ea431d800a05440ec831d06f3011c024821d0fb20dde1068008863b00140a881d9063a011c018802b0092087400487a1041a261c3d9431d806200ac3b4842f008e012410e8009044614920ecc1d911ee011c018802f001e00ac024801d2282208410e87c9029e2334004814704063bd477b87f506f21b4c44141d991f60c7444188a9113a4f3c0ec8786863b23ec44e905f0f0e40dc41090250f91096e3e0878a82a300140a883eb022a0c720a8c25b001a003c0088ac1000e38c412d88810022003c0068ac102a2221c25c80490096138443c8031005e00b47e68f0707d223620a8c25b001a003c008837715821d540a887e086ef045471883eb088e104c44e889b106e224c23883772092144c28b9193114d104e08a83eb088e00ac209839906ed104e718811d115a0f243aa91450fdd0fae018802b0ed10f96018802b0fd90dde08a837707ca1f8a1bbc11506ee0f9618e914a86ef16d43fa800706ee1c0c3f2844708c50e761528b10822b16f415581148733021400e437f8f4200221bbc4b3096a17742ce87ea863b00ac00e8047006200b4024804b088e21f431583791c5e04447354301805600c48bd801d005a250408583791c5d096e22488a8822b0894845405d901e165c9b287b6804342fc46b4005800a017408a8021063a06b4180831d000a017408a8021085e3b743c4871d11ee126400780491042099c8b1825b11990c76180800500ba0454010842f1dba1e2438e878b0e4616bc18e84b92a3e1ac43d3431d91fe12640078049026e0c7412d88d0863b4ef43e74301800a017408a80212229045e40c9002804310bc76e878709321164006800f0022170431f8001022e23dc0ec8ac1004222cc44e82f1083e036407482f5108d00862e08edd0f12192c3c586a10dde14e42d78021066a227442783c905e2104c946830107ea0e140be831901a2027482641d9a06e41ec21784451166227489a886722a6233442087c8822f10bc76e878b0e46045c0ec86b10fa9076625984b511ae16740ec8873114e0c745d2888a863b) (ReplayFast.packedGroup 6 0x2ffc1f490451931011601a8bff1926041460b810b17be021c633810d014e0c5c019856709d613c42b0801b06ae011415c86e30dae1bf41da8355008e0ff41c285c70e3a1bb2023c47308e20fa417b404383121a9a00fc01f08e611bc0218ca9062a0b42021c01f08e611bc168847508de010c1888309193632640238c67008230bc02a80bb0d064c9433e8c4b0296070c1d64041806a2ffc082810b021a305c5ef9373194d007e01a8bff0dba1a1c0208c2f003e0c1c0218311062a326c65480590162042c5ef405988ea11c40c88398803f010461786df003e011601a8bff004a00cc082810b182e2f7c649808718ce0294022818502f2320c11f8c5a80ab11c418883150612326c6548c99017601549928c5b0cee312a020c6d5003e00ee01a8bff004a11d423980fb01de2eec60b80590182190a01ac0350482324a01acc830076316c0bd8bab006a32541ed83e1008100d623a84710076316c0b286830d0200d464f847308de1c3a04ac14d0d6501061b28c928077093c6494035975602546494033975600cc61780d501a6033464f8c8310d22ffa019c03b008211d42388033193e034406b8bff190603bc11e82450492305c62d81650d0619945d580fb19462eec02c93170f223252019c0cb17fe00ec01a803308ea11cc07780fb1946305c5dd80c100b2190c331931707830f7464a43ad81f62eea1cdc0ef182d0e660b28c5a87030adc3c2437f896a0e021bcc54f0a210dde201951286db46c4833947a86d30694149948c86c3034c335434788ca03ec1b343458b5a25d219bc4bf11f10c9e19b83390c8507ee21a954082d730245bd413b827605ac88281fa863b0b3480a430194de4d345c740638876018a17fc8cb250906fe28c85c725461db43b384ef0d261c8c83d81cf037e156a172ca6b154d0b8625b84b9156103ae2cb858f01d50b2603e8020856f124c8fd41179342045c4e482c9137a270c15b863b138e05544dd83c90bda16b414f924f04ae1df43bd89b7214a1c7464742c982aa045c4e4908f138e206422389a1137616b482090d5233626e427f850f136e400c3bd871d2a3e12cc4e1821d097e04744df82c90b4a0b8481c411782aa2684133859313760b944de9041022e26e4a9889b7087a2edc8ab89bf097e270a08bc2e5137a05544d082670b2626ec82089b92a6210f43a48bb70f161e243c387230d5640dc17f8117138d0bfe25981551342099c2c989c3097e54644df9501052d0b964e182e505b22432172c9bb0866055430a89a104ce164c2e089c30c8252a47f18789096612fc35589bf1e5204f4969828f046d0b6610683aa856f243410b8377138505564e282b705620b9415b89c902aa271c4dc844305b2438a0aac2b7139226ec0aa89c7279e0b663c390371386493c4d04155856e27244dd844105620b6422282b7139226ec22082b1137a05544db82e5138e18949e742e58c7e270c23b890c85b318fc7d242b7856e2eb44dc42b7a16200e40ce84b31386001c31e836f118a26f44dd82b7136e0b5c9d18703023a151484e84050c3208fc1b642b7918a26f44dd843113860adc4e38517216212cc2819134856f00e42cf89c3000e18f42da80ff250241ac5a5846b042e24341209245041a03dc3df42b3891604da141c5190a2a2b9210dc569081d076e09e821a82ef0a3c0bb41a9a3761c3404283ad03524c140ed42818246401c160424d81c6088414c92d5258906ce2d8830e831f14cc0d941458b2216a4148822104ce0ca40c792eb146e4a9410d80d50d921d940a282bb2a3e02942628212844716f4a04421d8a2e163ca5e82f10e6e425c26f90370ea2552c15993fc84370884148954f181507fe2cb8521118d07de2c985a9172d078e18b831b1f7d0766284850101621c9a0e2c20b001100160028bd2836b001417f4151800a0a0a093c005024d04e60028842822b001499840f1800a554a027c005009d03b600283c08173001416c4093800a525203fc005278101de002904a80bb00140da4053800a4f0a025c005235d01260028406808f00146924031800a4672017c005223100b600280b88057001486d4019800a0062010c00500a500762cf9512802314cc09c400d8a2a4f7a002c02d002201dc00288f710420d1444e400580ee00440168271001a00141d3853303fe008428b8ff1171624ec27a801d026e1f6c2a6880f103616c4946860510120ef4a108805084a204a010c077105a0124010873b0f1e3cac2d888a6804320b403b8533000a0e9c0238031005e00ac02593090f3a1fec0cf84e929b215642598201270207ec474854f096a00841e24049808e0124025874f0e46406c167930906c21fea016c011001a00140238049043a00b402e88510faa083400491ff08c2024a02ec0770a6600141d3807f1576017203fc78b0f0e1c8c81b9071249e1e9a016c077002223dc3e4889d279e1e1c81b90251041007628b80770a6600141d38031005e165c14f83d9231a0954864820b0b6212cc44d93810fc500460068077000a0e9c030801d002200b43d5884d108e083428d85330e624262016c01d00ee00141d3802d02e606b43e7853303d21d34838402d80ee00141d387a70a4a208414981a50a3614cc7f690cc8023168c008804b054a4d5c1268578803b018431f8150801f14ac162400d80ee0074006800f0c7e)))) (q (q (q (ReplayFast.packedGroup 6 0x9d20b4c5970a2e0884148918301b2038c0b4932313dd05a692782910b2e08843bd86ab234504a609b89b3134e0a5428b81f30efa1dd412589a922b2435462489a50a0e268c10e843f179626b2093c0a5025204dc093858f06b5049e29b820b035617cc525825d14aa038c21a83c908da078c2a58169024e02b451841698a2a146452f83d5146104a6003835d2612048436086c30e76119439186510f020e9c92793e109ae097427381fb03cd02960d680a5025229b412e8b5d0442164c5bc85ad047104a6094858f052a05a4a0f86bf0d5624c411091a282d3163c0b48267046505a606c932301c62942094c58f0a462cc486f82a7256a01bc09094d4814b28244d787f30fe2278c14a859704ce1ab42d686cb0ece105415d82bd2a3e3ffc05281870636102c10941278c6e085c89481291cad02b619980ac811f4eec15f406780ce074c0f68fe5022e18ec31e9041011e06b45618a9b143e2abc55385ad04ae08aa047d04106de3f9408b820b0a6e023c4248ac7109604dc54e8aa901d60a7c927938f177253e41ec878104ca098c18c86d127ca029ca81408f9fca045c2de94090a6e082c820854b0be6023c12285ad086a049c0b48a2303e20f5410c41698a6e082c2c98267284e053455a83d5150a146495184b309720474925823f02d2486c78841279fca045c2de94092082023c21a85ad0a6e082c31b81f10b26099ca138a850a324a8c25984b9023a492ca28824f047e05a417c8d41024e3a520f8ca23142603ac837408f9556509c50c40678c7a18ec0e981ed1fca045c033875722b6023c06c823d15222a740f8843f18920c2c54141f1958e2aa409b8a91153a0cd421a81f1249d08f6120823d048b2a7ca138a1684831234549423d8416021421f82171b0d023e2de81ad15362a3c0c8843f1b3a189c50f82671b1608fc978808f05fa42b408e406783a607b47f281170c7618f49918067035a2b0c54d8aa7151e287c55780eb0b5a5434115ca810456080c4a2422b84ce29fc15d8ab10d9a0f2c85f406783a607b47f281170a6e082c003863d0c764c8c1158ac715262a7c5558a23087e16b42c98267061605345428ab503ea019c08e422b83a607b47f281170a6e082c31e932301d608ac4248aa9026e2a4414f924f271e2ee41ec877d04ca41a437781a8845718f431d81d3022e03ac29b820b000e4c8ca138a19142a285ca86821d1426047403382199436206419b40678a8a17cc171852900ce032c1a38461072507d638184b3217e0b820f8c77521e24b120f6c447089218a422c81d30c7607b43148819054e032c0948d8e83db0a9ca038b9083cf29544f88b7d28b62aaa0f1ca3f16722774a2d8a9283b30cb4195846483a7074c06584c683a718f415582250b7a4bd40658258838716dc2574033a0ee00cca284191810a2a3a0c2c4b3085a13620bdc7bd0f163b72060c19f0be206940d08a8302aa2a4429580c082eb036417a41538b3e22342dc85cb0bc5053625f81f0829728440428b3c8227117c422410d8b721cf206bca6b0ba9022e1598cf880c7110401b4049829613ec06b8b4903ea10bc2ea808b00922d145c5829f00c5022e0a584fb169207d42178b410b5e044c01b810d0115012626884d3024e119c0248468829717540a59167006e2d2406686ff073a2a5a0a5cb45169242643c4871d0b5207d403182670b26547c5fe942909662cfc5a08f2920ee492a06bc5f91692175429980d7006e07d42178641022616bc5a084d109a6049c2cf840300c6119414f83a7077e09540178cb8822714cc0ff806281af10bc0fa808b169217541de810d0a8e035c9fd89df25f6020440a84fb019a45540d08b3f26ba165410c410d85ce2d0480b9221221e12d42948b3e81af1a7c2ea8a971692033459082c50a562d1a066c0cd087611044b540cd930210d44ba40c186760de205dc51f1381001619f8004816746dc96240ad83f61c5c38d873b139501d63aa821700e9026615388190041023e25893a30955021e0f3821680c71854031405988720b0a02ac3df07d9011e18681e2808b0aa450e4041848e054a01ec53919d100ee01d846b08ca18a401e834304fe0ac201dc38f045607641c340218076011401d80211f0a032c70d811308ae3e42010c03b0196386c0238e5d004202b40888d928043008401d84530196386c0238e5d02263e42010cf8b062e032c70d80d1008e39740128f8f008234ac00d835701464ccc333866d0e12196c3718175077600841fc83ff07d213247bf83231f25011e077803a808b03bc72e404181f600ee02080cb1c363aa4066802500763e3c0228d2b00aa0f742278f7707163e141888c4d263a1bdc1da83bb020a2f341b7820f008e397202acea90196386c235805526e6041472e405581962f32022d5290089011e8a88f26808b03d472e40419d52032c430403b814e3e1404f8099007634ac0f68d92807732b4052809f01323c9c6958d93245e023c1af836303a500d6332873e80671b94988401f803e00cc1cd801f006a2ffc0828c2f0226115c6534033808230ba00fc033193e007c1e0403399360114617804700aa0c5c019803b0165015600d83ac808f0114617803517fe011c5ef81110735011e01a8bff07ce011c6534045993600d45ff81050216043460b8bdf194e328c07a8bbb008a011e00f8c95006a) (ReplayFast.packedGroup 6 0x233c0d7897d02aa3cac3c5805d041a25c43508965087a541c4c785491fd205c42df83911796461c114836b030105562d88970829300ec14793a680774e5c01d4147824a048c0d493e48123051c80a941d0391023e09b81ad041a2dac9de946516e6085c65f934d06da4a540b78b1e807f04dc559829d0a664f2c3c590a50d261a245d8818502a900ee31f800f25a60244047842f007600fc07681c7126500fe31f800f007625c4047845508b210bc0d6809125a6251c01f844512fa038c064403f835e11bc0d6950f0f161c8c37781310a6617ac4b288c102920cc418182a30402233c240803f0e4a02042a48bcb033e090c0fe403b8c7e003c0d6808f085e543c3c58723012214cc37f90710076111407683c2807710bc228845900ce113431f800f035a543c3c587230d6214cc83883190dfe08343c786d10f12192c34992d30262019c09b829d003e1c6415f842b04c609940828aa906e200ea082c53305b606840828a9d28ca2792082c3b10b6203241e4810518261ed41fa408f8c7e003c0d6809125a614cc0338a8d00c2012409b950f0f161e3c39186d1038e083414e808f20e1071e0d68533035e25c44be846f0b3216c406483c922de03640e389468093110421d8048829325644b28f8d213e46c20a1c4411539003e0a1800f126216a4007814300ce05240ed822b123651e43c3907b0f121c744a292d32a3e519c11285bf12de168c9cb93570ea6255c06c83d112f6035c3cf422ba2be25120edc12702870524969800f035e300c0a180bc82e749344bc4149854a052400781271289059625984b901150526152828f001e02f40a490990f161e1c3c7906920361b440b28923286a242a0b2d0990f121c742d482670b26547c54484b304163ca40ed81168293182c147800f0b5242643c486ab0e3a052413385932a3e50a42598f29249a04f4a0b811c8293248c9d3892b00ba249c0a484b30972493449741498f161c8c151812da2ae249205ec1af0262164425f8489213249d4908939b17fa1e2c3c38211041e099c852901b12461e9424280bd0cfe0d440a4812d04e5050e84c878f0da21e2438e878b0d4242942d485910a2a12fc93a921127361054a8f84850402084418b8c15092e1ae424f892e827f16442c98a5a801f04fc007814302ca15040b989ae82cb003c0a1813f0b521a743c3901b250a26bc14985a90d3a1e1c80d91ab0f1641a4101921f020e33ba09fc13f001e050c08b9491143d050e0b2813f001e16a40a190c704ce0a742c987890f0e1aac38e901b2a3e4a1425994ff05c1059609f800f0286049c2d4811d249a12cca8f87651fee47ec9e682e48287049c50f413f801e08aca3285a9027e26bc133829d0b2603b45f589ed13ee4f340a387890d5608da09fc5a9292251e42a0830f0f161e2485290690e3a1af41528a6302b2207440f92d314b6164428f82390966120c2428bb30b8a050c09f82690626059433080830c9108e6925947b147508ae007863f28ca2fac29c84710b5208ac34e92212aa21e2c3c490a520d21c74a8f8a5b135e164428f9163090603b435e900b02ba09a4528808306662fea115c49905365244a75400f801e4b4c152800f25a6146c10685330b52426423e878b096612e41158177034a022e26c8116801f0834033863f011608cc007408b841a519493a851b041a16a411c89ab06da0c3c23e8a3902b212cc925808a8473083411c400f801e08e6133829d1511003e50d800f122908ce10692748457146c14782c6838f168c11281c6842b3db407b9396821306bc5518109041a2da2084cb690212459c5728283035e4a1437f86c116de1c8c5d680070822155c58d410996d6099c94481ae8067002410a863f088a10bc019823316922dfc11585ad1302295ca8f829d021108ce31f8233168a06b42d8897d0a3611f2119c5a9046647ec3c4871d2a3e2942119c5a9295a1e2c3c487230e3a1ac4a8f892a806708542288459088a10bc019803b83120ee431f822b00762d1445b88b5035a16c42998f2b12fa086409b878f05fe146c3688aa900220afc1528319014e413478f403b84c212cc2f885c31a022f9c15a8f1f0c1600ec6c2810b019637fa115c63f0b0a2dfa019c4b3042a168c31f845108aa1164222823316f62dfc25c84bf04562dd45b7860b092200cc81c42338c7e08cc2d4951a846718fc21782192062186a115c21925a63c7c7858f1d1cfa3c8418b80cb02ae049409184291bee3b6c39080251781086614792d304320a745278137097e294210cc97b194a25f210ac44517022d1c2d8800908aa114410c859f16f23cac10a8a550f1e11f436884b32a2609844c282ba843307cc00442158a2a14645b6915315d9084e2068cff0ffd07ce033864083e3038c13d41ed84b60d620f3c38908d5078e2d683c9282607ea0b4c5ad02d1074e17880851b2d05a62c98129844208e203fc589044e01fa093c0670b8219040938b5f02e6291a093c5ad024e0a4c094816914de2944220861b20821e1c51d901b06d246a4a68809082d30694110879d0d7e1aac10a4129852606942d685ef01c610d41e491ab274e187435f8a6f09e208842c9875e824f266405b8930814b14d4838406783da3f942de81d30c7618f403385ef014a049c0948291044205a426b825d141a16b40f3859301c610d41e485872942)) (q (ReplayFast.packedGroup 6 0x1a4c2158787206e41ec35091ff0d3e0364074804d22924ff432b86590c8a09ac0348b6d0876105c1e683cf0c8d01365c3924f14b101062af85af23fe1a7c0748b8716ce00fe21d88068077024c104402b844209d2007c4710a720b6a006c03b001a00aca74800f211e00fc00481ad027e1d540198cfd008247a402a85ad009a080c4fb92eb022d01364a281291235010600784f904a100fe006800f24c100ee2d1800d00761124030802b29d2003c89b860d0c1e13e401f80fd01ee032c235804d1a0e09bc004805107c60f4c9238041078a0cac25484810141010600780610c1e03f407b80cb008211aa028c325008302c44b6403f8b7a003201dc061001a003c03d80fd08cd00ae00791930a0213fc27c8777001a16d407f859b29d217c40308abf216254240cd80f70202055c015400d801a003c030906b01fa11aa006c5a300c2003c307800d081203f4233803b071a113201dc00f0c1e03f407b8b5a80570cac2e7813922ca02c49df806d003200ac3a380410961003600790ed0076027c0068073007e023c03980710b52014405b8a5080a308cc60180bc801b003407e8b10801b0034007806108d5003604f803b00a201cc006808f94ae260455693b116f5003601d809f00a201cc1d3800d007e01c490888b1115e051452840738212293a01fc03f1551003600787dd0a26459c028809f00760034574897b154e0184039400d874e14cc04781af01821e2c391855929b2003446e84b302e50306024950e811f14cc1d382d9041a41c4004874d261a3fdc0f481672a5901461d3809f0076003c16e839d0a2601445b78a5716fe05ac4c04051854a1ccc072802104320144047897b053a2942047c53312c2154a028c2a5011e25f2026c051009a0f12053c6c52401027e007906b01ee13f2039c6ff16d217945284071826e06b45b593b112f90176259808a807f28645518aa7181224fa01dc00f228100ce10b88dd0011007e10b81c4801f019c0078033003e00ec0938ac4807700fc00f8067001e00ec556894b006628946048ab725a6149c080804f150e2a84106829d0b26099c2d683c9086a06fc2598491027a08dc35586cd057500ee007803f00ce007c4a58033144a302455b92d3041a41045468215074a03f407b8455007500fe2f78033001e019c01f89370b260884a2d892100ba260407192010d7e1b0c32881e312e90176033800f0b4601840199041231e2a3410a8969230e10bc4ae897506620ea47f48739132500fe0198067001e146c10681a50526521401f8a33042a295c7fe86c10d261c8c60281cf027a01bc8138d0914c2290425f9422807f0834a428293034a146c2f7803f14ae4104520853506625464a27874e807f0ccc7fe86c30ca207ec526401f8066003c03382a51fe6144c9cb8beb01da007c14b893704ce457c2c8899923ea248429b83450299007e00f8a6f04ce0a748af91f5042e3c2c0ab8300803f097c8af8217003e26d452b8a610a6e06842f6833308de12fc9e4401f841a0a74604801f1e4231ac5b789fd066614dc0d08c19200a0d5c1ca4033801e019c31f81ad0066267410682a517d63fcc09b8b9309f24ef45cf915f0b7e085c955934c8067003c31f8067035a2b2401992d3172626749d88136806718fc0078067035a00cc5bf9041133a0834546821501ee03f422a841b0077032c0f78bf6806718fc007806715922674071828f0c7e06b40078067034a46ac36086c30d26194409b8c0f17260ba427681fb16c5003e007863f00e200fc425884900660dbc0d6809f0a36083401d828f0a66050c8d887190f161e3c85286930e461b4483886b12a3208bc15f83a70632029c1e181230cb6199c09b809115660ba42bf81a7027a01cc0e4403f854a00ea019c03b054a00cc31f800f035a027c28d820d00e200ec305828f0a66212454881432a1e1c6402e878b0f121e3c09b8aa90e46192c368826504c600fc83886b1057e0ba418c84f3020a0302019c2170c7e003c0d6809f041a01c401d853300ce17e41528a91022e0ac40a1950f1e5e1e2c0198177007d027e038803b0c7e003c152894680e300ec31f800f035a027c0a4815502e2003c31f8161119e06b401d809f0292182c2f8819f09ea21644b28071067e14444b885490f86263a038c00f0c7e06b401d809f0292058446781710c16067c42c8965036213d410782110c120a3c29989591182110c8d882cf0f1e1b9c37787230da22f1c15186310f9601c4333813724a6048c13282bc82e3003c31f81ad0076027c0a4828f0ff1058631f800f035a00ec04f814902c205c40aac1551e561e1c80d879d026d05c629984e9030a1d34941855482c318fc00781ad0076027c0a4847f0c160a3c0b0819f09b605c40c2cff702aa3caa0b8c9590a321f343e585330d921d3415f82bb0aaa1564069822f014e230435388590b5e45744be41618c7e003c0d6803b013e05244ac8519051e4a44a43833312ca41044be41498c160a3c29981a503d21bfc16282e924821a343a6886b0d82015a04fc03b0c160a3c31f800f035a14cc0a48161034a06340c781e90dfe0b14920801b0d1a21ac57a82bf0576447426084c301a6027c35a4161801e18fc0a481ad026200ec14781551e5611f43c587870f1e12cc0b0906920361b449269435123905260a4803b0c1618fc00781ad041a) (ReplayFast.packedGroup 6 0x71e00682ac838b003487c41c3801a44a20dfc00d1e0106ee0068828836b003441541b3801a07ca0d8c00d120d069e00688bc83470034479419f801a2e520cdc00d120906560068870831700344d94185801a22920c1c00d152505fe006899a82f700345834177801a2d820b9c00d158d05c60068a9e82d700345554167801a29b20b0c00d1751055e0068a1082ab00345b2414d801a2b2a0a4c00d1741051e0068b5c828b00345c64143801a2cd209fc00d141104e60068b3c825700345854129801a2e9a093c00d133d043e00687d2821300343e84105801a2b0a07fc00d170103f60068b7881db00345cc40e7801a23d206ac00d054d034e0068a7481a3003452540cf801a2952060c00d126902fe0068ad2817b003458140b7801a275a057c00d15d9028e0068a3081430034542409f801a2bf204ec00d10dd0266006895a812b003448f408f801a25fa035c00d12e5017e0068966808f00344a4403d801a2642017c00d132d000600080f7008500660dd81b506920d2c00c400180ce010c00685d30bb2463c82083d10bea173437c85d708f2461c047804b1032170406c80ef01ea02543ab82d705aa09b43ad823b085e115401781c318422624000803d015e017c0bf8f73008e413406a80d11bb9017e78f8f251db63c6c6fb818300bd00f611d81c3005e087c13080bf0402003440c806b013213bc272803d0b5609e43d8406b813a028404f8a6f146601ac52040a1801a2e9c5858b3d00d70ea4035409f8db2165c8c1409d801a2b2c4a58231144902660068819185604748188edc812b039c01d408f832a462c2e686f881173e047c383571a4d01ee89e921308d501ce29f81fe80e3019c144406d801a0262026c723187e4a82019c755006500a6817861a804b00a401283f4808301040d7402b81b200aa021c209044e0542013c043008201c4013800d00f5009e006804100860a3c038804d0a661a74187878b004e1a4c0e68072809b010c1478041041a14cc2b585b1011644440268a9f07f6043c18f404d8082075416c81f30b7218540268b170a8e47043c5806d2a1d022e0ea82d903e616e4026851b0d9e13dc2a38b1680f70a3c58791cd0002239c5ac8073809a083428d85330d3a11f467787790f16130c26080d30d261c8c64b8ca120e101c6020804d0dfe17ac299820d08de010c14780610f163cac2d8950f001a185454f8b1700db2ccc27d406183421a4c3578c96808700340208043009b0684237851b0a6617ac02693e10e9e1d348028ff70d32543c1be935c809b0684237851b0a6617ac026878b2a1e0dcc1bd90050d361af2026c1a120d23f141ba935c8087010c0208533162e16c434e878b0d264ebc51f404383aa085c0208b0f041a146c299804d008612cc86e825308f9010e9258042809b05640c5830f269a094a021cb590d3a1e2c34993af14cd010628d8041001a013437f8061156a010c8af81a105b207cc03686b12a3212cc5958071170e4e2c199804b16d901c6634815903662d42036c00d0082013437f8061156a010c0d0851b0a6617ac3a7874d1fee3cac2b3804b200a0ccc5b64061801a0104150802103e61704026820d0a6601842af85af0b62552c1ec92b70b764a1c3be83b101a60624349842b112e1a9a030c2a1041a146c29981ff0d3a46343c587870f1e01843498723206e1b440d190710cde0aec15f8357045e034c1358095039101360068041009a07cc16c802103aa0a841498042809b0034020820d0a3614cc026818f00da010c95b855f08f901b6106851b009a1aec3a68ff7001a01c40369478809b01041068615096601340ea821700e609c414982b11e2d01ce00684b3009a06842dc8041041a146c299807111a6235455a804b16da0db49e58b2b0f161e343c790690dde1c8c33c86d10e5a4d74838815902fa027418c9445261e051c9f286f5170e0b04067938b02be123c06e832680e318540ea8217008208341508f1705620104025861500920a840d093a100c2201a026c00d008201344fd8b210542045c02589eb08764b2c403404d801a01048af924d009a010c03887751fee14cc04585af0d3901c69278a1a809b00342998a27034a07a4149924111aa2e1c863868d0e9a04aa021cab522be27ea020c00d009a010402189fa80db16c45a84043809a297ca4882a711aa234c021828f041a146c299836d16562ccc5b6843b27961c649ce878b04ca098c09290690dde1c8c35890710632051c00786a680830a9c02688d511a6010c147820d0a3614cc8ff80e90d3e2db40208b87087611f425e84bb28d24e2c0bd80110e320494069833327c901862c785610abe083428d85330bd61a7423e878b0f1e1a4c39187250da24f54602907100b60d3c15d82bf0146060c1b040519072497a026c5f9054e0a3c299806d009a01842c694710b620142036cb8b0bf214cc0f9813705b2165c020947080c30a3c106851b009a098402885b108fa12cc1bb4051851e2e2c021820d0a3614cc5228895112e01a42cb826504c61df41ec92b721921a4ca9b86a6809b083429992870e32165c2208a4480870034153800d0346069c0d084f5051e083428d8533009a27ec96589ab0fce1fa42dd81f707b24adc94390c902460494021404d8a66010434e878b0e46146c106878f0da20aec11782bf024a048c23e90710632))) (q (q (ReplayFast.packedGroup 6 0x180c2cb8930802f01141e88077008a40a442980b50142005c00480cd0126036480c8087056e251a049c5f5206a108420e850f0a0e0d2c1a4809301aa01b42c584590b4a3a6c08182b1245e04ec0a840cd80ee01148148853016a028400480e900320aa43a983a30b1a16946278786816b011403b80a1001202d406c80e92082100c37c857910a6461c07780f70196406474f8ea31bba0fa449e40b5808a0f440229421084202840228349069601dc42985f5015206bc0498696814301dc02280090afa169c81488530c361e3c36882bd014240d42dc861b0f0e40dc004807304ce0b2a039c96512b201cc09b4087a1fa06bc0439003128d02862d3861b0f0e40dc87e81af01b203a480c8087200616e44a34087a2ae24e203bc045002e266403b85b900ee011400b8975208225a44ce821d0b7e264a03bc045002e41044b4807712ba25d421f830b12420ea41988009010e2674801821d0efa31644c9408792ea41044b4859f0806463c0fb82cd09661ee42c081af26b2264a03bc045002e25d4820896907a200248ab8f6d0ec206bc06c859521fa1df43bd90a50d421c744cc9507132601dc04386f924d6087c4084087836603dc01040778ae6169c2db94cb1339011602a804503e600244b593cf0f0e40dc043404580aa01dc00480cd12ea0f244cc8937249e1dec3ba864b0e3a0e844a580a1133a06cc2d6951f07e6011423d40a180aa24dc927877d0e46145c2cf840318aa2484a309515271d01de21d800900ee02844ab88070a16165c08e40a18876058c12b896e80ef10ec05481af0b4a0b8c29480a124f601da054c0090b2a43f44038775045a25ba050c34d0876015400485a505c6409c85f85292202454c93d836727e202d4259833d089a490c9d181330f2a4f2c3c587890f0e1e3c37787230c9641ec81b86d10142552c4b78963123616c41e483f10332084c8dc870d040e02a2050c5970bf624c467e8554810f25ec034892a80ab0194033806c803f036402140178ce216f4078844700ce01c489280172332456c182801f1222244c34a8918803f007c4b1898d05da25ba019c067006500260798b0d00120a8402a829f126d015603281cc8013002406c8055086e0cd404394b90f0e41ec96280a0810f0cd421b856902da105a02ac141039a021c2d885a900a9021e04393cd02820a7c1508787206e04dc2c788f1124a0ef48a981af180624c2043c29f0542249a004c1cd051e05042fb829f22be089414582870a02143c0d9808719fa00220a0c1cd00ca0504079829f054205dc4958937126210ec798950f124e1e1c8aa903709a905de0a080f3053e0a844958925126e0ccc21d91ef0c4a186c328821a82830a840bb829f126e0d342ff829f054203cc49589310a664f2c3c686790f161c8c834843b0b3e1e8c0e6828f22be1d2c4858cfd078e00c405093e126c203642d8811906420c644c584f5028105de079829f054204720a0cff503c205f4011411d9256109449241198246031408c40f3839a0a3c02540618a6e018204bccf123b101ee356878705320edc310901e806b17ac0d08537040a146c812859727321df48c681cb0d2641a439185670b5e050464b8d0505e615640309343006a132a038c067070501560328b6300aa05dc17d869f16ae14e42d7947112e101564f2806516c601540bb8137274225c202ac04916660e7a003c0670eaa015400380670c32088c04b8071168627b45b882f1010a51b492b80f32426115c03d40f381e6129c0f340f39b623b04065915b0371025e02a8007044601c458e4055800e015411180670c32001c04b840901e62cbc4ed8a8f01c60644731808103be3e842128acf023a3e9c93e82170bcd047625990bf216253b2079c22300ce18640038097066a03cc08b89e3245607ea079c22300ce186400380970a8602140c8811d153603cc3818425096600b40fa90b1035906460718d9f22b6398a04bc143028e04fc0768105066a19d489d81fa80f713e44f68b1d00f6021404b876b1b3636646ca835315d103ce08b811d03222a3c3458a9a80f72d0c4f68b1d03a62dc2003c0670446001c03d892d00ce01940ce80f3039a00820cec067000e088c03d80cb107901c603384470c6618d42be94f280cb16f403391250e220aac112938d24060194079892c80ab16f40338711224a01c40ce82ab044a4e34901806501e61e0c0ac805503f2276c4f686c713fd07e610b81f912c6080c065947e83f302146cf4055842e278c589805526a50676033854523d10196032915b05190286150829f125100fe2cb8595143500b6540802d150e00fc53b84430142284c2cb8c37100d00fe0508a130b2e00b45439041186e00fc53d402d81422a04033802d1506284ca138755022d00b60338a81000e2eb42da8abf216206743aa811704160024a7e9251005a11aa0fbc5e3000217720f9ca57130207cc3ba903d03ee4a1455641f781fe0a7c0f9877d0e461a4c291859718aa27cc9d78cb516de04f45bd81f705e61674259874b092a0f5c9398261250d07de07f829f16f626041068b7f036607e416c869f16e907ce81280fe836f39c471e81111b89052e0e183aa80cb06dc0324023804630d2006c00d029501d6006807483df003488f41db801a16aa0e7c00d09f504d60068134839b003440c41c9801a1592055c00d0155) (ReplayFast.packedGroup 6 0x4104991932f00ee2c4c217834b06922d7c01d853f1f9e06b200cc00707a2036403b8b5f00320bd40748a9a805f01dc03c802f158a001c0408b8f193a29bc003800921fa1dd481e91db2402282c06c804328420e440d6916b173502060038009000a2c142908a6f0b2e088493791830ef603643558043234606b2017c007001211049e78787206e43f4040802f1eda001406c82f51561020600380090a42400c30181ad0b2e010c0ba8a1e805f001c54089d1005d01e61128209000e06b413880d700f20e04017407d945a001452d4079844a08240d980e923fe0fca03bc5bd00ce111c5804071800e180c6238005238501be28e8037000a2d32027c009000d00be00b8006800b455481390bf032e053c0038005035a163c259813d0072100419584cf009e03d4080806f01f6499c23581d9155e00bc29180890efa1dd434986a11fee07440d28a9b085e019c03e402f800e2abc01789448073409c85f819700ed001616f800500e2333403c803927c501c60038009217e001484e84b300e225ec4c689630e0625ba038d0bf000a42742598071148e29445318703147501c60038523000e165c16f909d217e12cc03887370f0e01e401c807d16be3b745aa407d800e01f459b8c1b165d01f63b9905f173501e685f811500fa013a038c597256100be0038931131a258c4b78597044208d48328772802b47fc0a54007802a03f40038071028e1104a5b8128802b001c21a8146800f00540828071000e03640a3802f01fa01e4094816724021afc361865101022eb40d64081844217bc2c981e280f300bc07e8015020a001c06c814720ea026a017c14700f204a42d88015020a001c06c8c27005d01e6a5b8070802b001c00a80e901f900560328129028e16c421a83c900e2001c06c93cd0f161e243c390690c9641ec96284ed066602f41de802f002a01e409f86bd0102042c1fa82e701ea0b4a03cc071028e10d400380d900ca04a42d893cd0f0e41ec9628333017a00bc1de832f29821ca48af887501f2059c2948367063a051200ac071028e10d400380d900ca04a42d893cd0f0e41ec9628333017a0ef43c6867929821b24112848f0236030c04080790d3e457c07c801480f300bc0a385b1027e052c0e1877103660b040ac85b9205901c600380d9028e050c03c8129087a01c42e880fc80e301c4074800680f30194038c071027e04140a18079028e001c06c812920be1e1c80d809a80e3051c0a181050f2603f40548129000e07548ad8085087e019c22391990eae03b418290ac800f051c04981290b7a01940038067020a0abc892813f028601c43c980fc8127051c22080b52842024a04dd1ab005d024e07e80b5028e16c406e809b01260b9c0c981590c360284663409381ba051c05a80b30f0e41ec9628333014205640498192814313d40a380dd20ea03840e180a0816747dc0a34093819a051c1e485b107de0fd406280c70186037483a80b506de068c07380bd077a03c41d986f50166024c96286510f1a186a049c1a301ce13d4193815b025e04fc3b1809281670c5c2d88023208e03bc059867b09da44ca078c0b51cda0e5c44f84591cdd026e07e80dd019a051c1e480b506de16c40d180e701da076c76e878b0f0e1e34350907b0cf24b1408c8333017a0ef404d83f507de07ac25180c307ee12cc0be831b01de399c736876b072e14a444f813508b20432077c023208e046a04dc0fd01ba051c0768edd0f0e41ec962833306720f3483a85b101c204fc04d8771005d03868ff81050ae200ba04dc14705d63b743c68679034604fc0ae815f0136404c04181250235026e05a80bd077a051c08c836f0346039c08f809b0046085c72a40dd819a051c1e480b50b62068c07380e301c2037408291ff027e00bc0e185410c361dc43c5878f02b241a436886bd0222020c1fa861f05ce0c340c980ed02ba0bbc0af864305021922066c1470b62192c3c4861a816b050c05a80a9027e0334082853f028e10f42d886170f0e406c83d878b0dde03bc0fd838501fa059c90081070652010c0d640ef86620cd405e8f6d01f903360a382e705e23fa407640a98a7e051c21e85b10c2e1e2c83480a8816b14fc0a3843d0b62185c3c5906923fe04fc054d47b005d028609f9527028d026e0bc809b03ae4582049d1ff0209021e21f815480d343f40348a60803317548148b77003101ee0f7813880f30abc00340778592013a039c0092a9500665af843f166d005e0228409001201dc00b812500f6006482080870f121e1c3c7871d206e1b4487e8073057606bc2d4900322ae25343d687af00f1021e8d893cf12bd01ce0229041001243f40d79157010e165c0398926810f470c30140738b2e24a42cb855f00ee0064004804500f6407c3c786d1057643f40d79157208201cc4928331126233f43e19359125d01e629f858f1a16171c24e9003030e01e438f84268033011403b807b001200642c7826723f61e1c81b9003025a311a00cc00900ee011403d80190b4e186c3c3903721fa06bc8ab90410b7201ca00cc0170572011403b807b07a2006203dc42f22b2214a00cc04500ee17d4814807b009646b4074801904fa162c2cf89710b6201ca03dc077010e251c03d8136810f011403b80090806167c0548af103ee06bc17184b3099a470ca1690af0f161e1c39190370d76)) (q (ReplayFast.packedGroup 6 0x6e299820d0a36289c0c781e9031a1bfc14981a50d921d3400d93a725220afc15d9071034e016c091812500a1007e00b80468017015401581c5001600e4512924f0efa1c8c0218a95003e546400b401f8032007c55b801900862a54927877d0e461a4c8528017041a02941d380908087493c3be8693214a41040f98043003245541de8017156e0834048404384ae2a8201cc0390016145c02181f3094a01640718425148200648aa804e808700e4005802b038a41040098a41149a010c06c804b0366100c22a8af101ea03dc0659187009a00648ab804f802e54fc530404d8752022c24383e91ef1012e015806c8087004c217904114823db400c830b136a29047b6801907524cbc1978a4d00860e4409b873914d100e6005924f04421dd481e8bc3002d00de02181b2801700ac005814d01a601bc006819f2762049a015c22500ca00ac0048017004206cc10685f7080631541048153042e07cc01b8019001a01a43be87810e461b4415d826124e612cc9b0804d13f900de28b85e9084a095c3038c71009e27a2015c06501a608940938061041a00ac0d984030b3e082462a85b9037e07cc0ab8537006e178c13082bb0d1e1b3c0cf8723217e41c40298018806f068429b851b0966437485c819f0e9a0034266801902920ccc9ad402b824e0184010c0790041007e037800d85be00e2005c067001614dc0ab8531029200b400f400b80ce00b40aa814d0bde066c0d880190a3200ac0ab81ab006e02b407f90410272003419883030dd61bcc80d90050ca611cc23a856d23760794849922d01be036c0054037835617bc28c80850272410407f83330a7a07ea015c06702aa053400c801f029200ac2d9904102720cc41d4837f0e7216040cf8161096616742dc840303ed00b62178013039d007e0338155029a006400f9041005703fc19981fb0e361cec94580d2803f3fa4173924d096604e40258bc68033006400f80550255006600180370366167c201802d005600dc0d98055003e28cc4ec80192a2a2ee2016c055003e28cc00180370366100c2cf895d249e1e04368859700aa002400f820d05760984a898c3b09663d9457f402b80563154016403780aa002400f802100f22572015c02b00aa007c01b904115dd00de01b80550012007c12587750006493c519402b80aa007c56a802b15de0164001402b803e000c28b802b00aa28cc2cb80868057015400f8b091466099c0e08002803f000c031801f005615ec00f800900eb201c039c42f0025018e015801f001201cc572859500c6201a039c01f001200ac21d857b100d00ae039842f2a1e1e1c81b85a50056100c00f950f0f0e40dc015853300ea165c4928009030201f603895150e3101d6040801e805700ac00f4073803e018ca87878b0f0e1e3c39190370da200ac201801f001201cc1d384650242060415f40738a6641c400b402b81d601ca00fc0a3006e11042d88075005a000c299802b03e2029c00f80ae8057000c0bd802b016e028c01b8075005a16c40b48a3701e602ba015c17b006e1104a56878720361e2c3508075005a028c0f880af208202fca5e809f072203cc015407580060604051807518aa02da03ac0370882543c3c786d100fa0afc09285330e320994131878b20d2065404e81d500ea00bc0579041017e0db404c402f8882543c3c3907b0f161c8c2d883c9258a00bc273946118ba4f8203ec0370882543c3c686790f0e41ec3c5872320d214cc2d88195013a0a3c079915f015e02dc03a83c904160464962802f09ea139c0ee8d0528c24f840be808318b901d605b8099053a025c08386bc8067002403a803280ef03940de939e808b002435e804480c30024069829d024d014e3498c97040a01841ab821718e1012e37882a28027000c03b807f00fa41040298013293206cc04680e90096032c0db807b00f2005a046c06f00ff01fc104407d80fa41040298013011a02c4044c46908ca100c0d9407d81960e4c074807c810f007c8c44085887e1a9203ac29d011d019e033807480f701ec0f78086803300644ec40818012201a03ec0d5039a1f5a00cd38f04160064530407980da314416c4071a17642ba037c1b300d90136106800921fa1df42ca804d09de4ada027c0610ef901262948341050a02e2022c29d031500ee00181c3041a005a019cb0d019d00be21b898a8033002453f400780124322002c6150091000e02a803b009e00cc00c800700062b143be869316be095c0178033160a00148958999196a3154505402f8066001c290851d005d00ee01d801901c6013c0038a470b2e08848c09183084a01ba01dc04f0032001c21a825704961dd487e807d049a139c9374033803210ec00380330c4a186c2b4803a806700cc00c8007009e4e9c0168005156243f43ba8ff7279e2a6a019c0790f0e40dc0038019087618940048071000e002487e8045010a150400c843b081200ca022c0070012006421d84090d3e020429c803380660112042c9d3000a27da040caf9000a2e0a038c55f00e101e600c843b000e47649e78c5513c500ee21291ef0ca244b2001c019000e43f4001802e8067001c29192bf0176165c03e402f960a00145c7401980322d0c0038009005e1dd487e8b69000a2ba429086030b2e2942017cff7000e00cc9e78b7a8033001c01780090032001c7b680370a42) (q (ReplayFast.packedGroup 5 0x25403d805f08a242bc185878b003241a439191ad237649cc2748704801b100c003800d18aa00ea006c00b0a660014004808f27961e3c368843b001a03040038719057e098c1328c550242002c29980050012023c9e5878b0e461bbc8348109012a004402f800f08ca0e9c1de81c70ab1004619a91bb04ee13a40d486ba801f0494299808f27961e2432585c10212043c30a806b002211341e4836f001e0ebc064904d1825003e1e481250a664f2c3c4864b27ca00bc18b8c12801b0024002800700160a3c8af814b0076085c03b81b301e6023c21d8017011e0a3c03585b10022003c006847c802301ac2d8808f08760044006c131001a071a007c4b30b6214cc9e587890c961e3c368843b07920a043c586ef20d2457c04a81090352017c007816f0155003e8af80950a664f2c3c586ef20d204242d887890c961e3c368843b07920a040d4805f06320e9c25985b9044a043c2fb869724e609841608125001e00649f28049097a08fc987803c801f032406c80308013001400585330c2a00b4857878b0d260024215829d03750026004800b0a661854002802d00e2006c10690af0f161c8c83883190f1e1b443c4864b20d2170428d8007003a0a3c14e80f30066457c0da80d1031601142d883c906da009c0d08ff501060a0423f817d0d4e003c011401d8a66185401680710966083438c82610039006e201800983660024010401788a217640894009851e001c00281b322be052a002c01f06de002c00b801b0012083428b85332082001440380710e32157c2cb818900520044406880b1486048c09283190aea4f9200fc00b0c2a007c2268017041a145c005801f000a0024403855f00220e9c01481210111007e0058017003601cc0048533215e201c3c585950b2e1c8c0208a3522ae546400c401b801208345c585170a664f3c22085b10f161e2440380710e32004401486930c96158c2cb8189200e0c64092842b004a1ad2003c00b0a66006c0038a27002d001e0058007003641040f7801f00d616c4299806d01821ba406c8036803f14cc857878f0da21e1c80d87890c961e2c39186931786015c2b7856b004a061200dc1cd0036007c10680070bea002c2999041002607bc0b8818300e21c640f684b304c2045c015806d08a250fc93985b9249a1a5c0e4402b82ca05ca00dc02b003601ba015c009000e002c2c680748037007c00580070a6601b40008013085e114465c8070800f002c03681cd0366100c2cf801b003e001c0158019001a00fc00288068037006c9d38017011d001e28c85c1039a14cc00f802b0aea28642cb8035000e017495b402b841a14cc0b5843b00f9) (ReplayFast.packedGroup 1 0x18009000a001c00580c1000206cc0bf814b04ce164c34f8c01097200f2000c009000a001c00585330c2a0034074801523fe410400980010076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30923 : (runProg 6 (evenMask 217) (s30923,get4 s30923 0) p30923).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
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
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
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
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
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
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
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
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [48] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h64 h74 h78 h86 h91 h96 h106 h107 h112 h120
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s30923 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4260 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1182,Z5304,Z1182,Z1182⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6194,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R Z3179 u64 64),Z7235,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z281,Z4536,Z281,Z281⟩,⟨Z1476,(R Z5528 u120 120),Z1476,Z1476⟩,⟨Z2576,(R Z6491 u64 64),Z2576,Z2576⟩,⟨Z3498,Z7426,Z3498,Z3498⟩⟩,⟨⟨(R u78 (R u74 Z695 74) 78),Z4725,(R u78 (R u74 Z695 74) 78),(R u78 (R u74 Z695 74) 78)⟩,⟨(R Z1815 u107 107),(R Z5702 u120 120),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2741 117),Z6781,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3721,(R (R Z7604 u31 31) u64 64),Z3721,Z3721⟩⟩,⟨⟨(R u4 Z984 4),(R Z5171 u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1998,Z5837,Z1998,Z1998⟩,⟨(R u121 Z2939 121),Z6975,(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨Z3879,Z7754,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4300 u90 90) u120 120),Z88,Z88⟩,⟨(R u57 Z1242 57),(R Z5337 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2346 u110 110),Z6274,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3243,(R Z7263 u31 31),Z3243,Z3243⟩⟩,⟨⟨(R u4 Z346 4),(R Z4612 u107 107),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 Z1515 32),(R Z5558 u107 107),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2636,Z6550,Z2636,Z2636⟩,⟨Z3543,Z7447,Z3543,Z3543⟩⟩,⟨⟨Z758,(R Z5072 u86 86),Z758,Z758⟩,⟨(R u68 Z1853 68),Z5730,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2761 53),(R Z6830 u31 31),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3746,(R Z7648 u110 110),Z3746,Z3746⟩⟩,⟨⟨(R u53 Z1027 53),(R Z5194 u90 90),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2027,Z5868,Z2027,Z2027⟩,⟨(R u121 Z2977 121),Z7009,(R u121 Z2977 121),(R u121 Z2977 121)⟩,⟨(R Z4124 u86 86),(R (R (R Z7793 u31 31) u64 64) u110 110),(R Z4124 u86 86),(R Z4124 u86 86)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4401,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u91 Z1373 91),(R Z5372 u90 90),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u15 Z2420 15),Z6342,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R (R Z3312 u96 96) u120 120),Z7295,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4645,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z5581 u120 120),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2678,Z6634,Z2678,Z2678⟩,⟨Z3594,(R Z7473 u64 64),Z3594,Z3594⟩⟩,⟨⟨Z875,(R Z5109 u86 86),Z875,Z875⟩,⟨(R u117 Z1907 117),(R Z5791 u107 107),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2821 53),Z6906,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3799,(R Z7672 u64 64),Z3799,Z3799⟩⟩,⟨⟨Z1087,Z5230,Z1087,Z1087⟩,⟨(R u112 Z2067 112),Z5998,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3052,(R (R Z7033 u64 64) u110 110),Z3052,Z3052⟩,⟨(R Z4168 u86 86),(R Z7822 u64 64),(R Z4168 u86 86),(R Z4168 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4489,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1394,(R Z5407 u90 90),Z1394,Z1394⟩,⟨(R u112 Z2500 112),Z6442,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3359,(R Z7368 u31 31),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z614 15),Z4697,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u106 Z1752 106),(R Z5678 u107 107),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2717 u120 120),(R Z6690 u110 110),(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3645,(R Z7508 u110 110),Z3645,Z3645⟩⟩,⟨⟨(R Z938 u27 27),(R Z5142 u86 86),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1963,(R Z5814 u107 107),Z1963,Z1963⟩,⟨(R u57 Z2916 57),Z6934,(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3839,Z7706,Z3839,Z3839⟩⟩,⟨⟨(R Z1153 u31 31),(R Z5279 u107 107),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u106 (R u74 Z2182 74) 106),Z6062,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨Z3101,Z7194,Z3101,Z3101⟩,⟨Z4212,(R (R Z7851 u64 64) u110 110),Z4212,Z4212⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4272 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u32 Z1190 32),(R Z5308 u120 120),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2295,Z6214,Z2295,Z2295⟩,⟨Z3197,Z7243,Z3197,Z3197⟩⟩,⟨⟨Z310,Z4545,Z310,Z310⟩,⟨Z1497,Z5534,Z1497,Z1497⟩,⟨Z2585,Z6510,Z2585,Z2585⟩,⟨Z3506,Z7431,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z709 15),Z4732,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u4 Z1822 4),Z5706,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2745 117),(R Z6789 u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3727,(R Z7631 u64 64),Z3727,Z3727⟩⟩,⟨⟨(R u4 Z990 4),(R Z5181 u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2008,Z5856,Z2008,Z2008⟩,⟨(R u121 Z2944 121),(R Z6981 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨Z3883,Z7760,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4305 u90 90),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u121 Z1279 121),(R (R Z5354 u90 90) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z6298,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨Z3247,Z7272,Z3247,Z3247⟩⟩,⟨⟨(R u4 Z353 4),(R Z4617 u107 107),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1590 91),Z5563,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2660,Z6561,Z2660,Z2660⟩,⟨Z3563,(R Z7452 u64 64),Z3563,Z3563⟩⟩,⟨⟨Z811,(R (R (R Z5079 u86 86) u90 90) u107 107),Z811,Z811⟩,⟨(R u68 Z1862 68),Z5740,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2785 117),Z6845,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3775,(R Z7652 u31 31),Z3775,Z3775⟩⟩,⟨⟨(R u53 Z1036 53),(R Z5200 u90 90),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2033,Z5872,Z2033,Z2033⟩,⟨(R u57 Z3000 57),Z7016,(R u57 Z3000 57),(R u57 Z3000 57)⟩,⟨(R Z4133 u86 86),Z7797,(R Z4133 u86 86),(R Z4133 u86 86)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4409,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u91 Z1377 91),(R (R Z5387 u90 90) u107 107),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u112 Z2435 112),Z6358,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3325,(R Z7303 u110 110),Z3325,Z3325⟩⟩,⟨⟨(R Z517 u27 27),Z4676,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u65 Z1698 65),Z5585,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2684,Z6646,Z2684,Z2684⟩,⟨Z3614,(R Z7478 u64 64),Z3614,Z3614⟩⟩,⟨⟨Z885,(R Z5113 u86 86),Z885,Z885⟩,⟨(R u117 Z1914 117),(R Z5795 u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2845 117),Z6911,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3809,(R Z7677 u64 64),Z3809,Z3809⟩⟩,⟨⟨Z1097,Z5234,Z1097,Z1097⟩,⟨(R u57 Z2095 57),(R Z6014 u110 110),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3075 u64 64),Z7173,(R Z3075 u64 64),(R Z3075 u64 64)⟩,⟨(R (R Z4176 u86 86) u120 120),Z7830,(R (R Z4176 u86 86) u120 120),(R (R Z4176 u86 86) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4501,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u32 Z1413 32),(R Z5411 u90 90),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u112 (R Z2504 u110 110) 112),Z6454,(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3376,Z7380,Z3376,Z3376⟩⟩,⟨⟨(R u78 Z635 78),Z4704,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1771,(R Z5683 u120 120),Z1771,Z1771⟩,⟨(R u53 Z2725 53),(R Z6705 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3677,Z7512,Z3677,Z3677⟩⟩,⟨⟨(R u91 Z952 91),(R Z5147 u86 86),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z1974 u110 110),(R Z5824 u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2921 57),Z6938,(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z3860,Z7720,Z3860,Z3860⟩⟩,⟨⟨Z1158,(R Z5284 u107 107),Z1158,Z1158⟩,⟨Z2198,Z6078,Z2198,Z2198⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7199,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4281 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u32 Z1202 32),Z5312,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2318,Z6234,Z2318,Z2318⟩,⟨(R Z3208 u110 110),Z7250,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4591 u107 107),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u32 Z1501 32),Z5539,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2608,(R Z6530 u64 64),Z2608,Z2608⟩,⟨Z3530,Z7438,Z3530,Z3530⟩⟩,⟨⟨(R u15 Z716 15),(R Z5062 u86 86),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1831 4),(R Z5720 u107 107),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2752 117),Z6798,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3733,Z7640,Z3733,Z3733⟩⟩,⟨⟨(R u68 Z1006 68),(R Z5185 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2014,Z5860,Z2014,Z2014⟩,⟨(R u57 Z2948 57),Z6998,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z3910 u90 90),(R Z7767 u64 64),(R Z3910 u90 90),(R Z3910 u90 90)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4312 u90 90),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1310,(R Z5361 u90 90),Z1310,Z1310⟩,⟨Z2412,Z6310,Z2412,Z2412⟩,⟨Z3259,(R Z7279 u110 110),Z3259,Z3259⟩⟩,⟨⟨(R u68 Z367 68),(R Z4635 u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5573 u120 120),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2665,(R Z6581 u31 31),Z2665,Z2665⟩,⟨Z3581,(R Z7459 u31 31),Z3581,Z3581⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5084 u86 86) u90 90) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1874 53),Z5746,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2807 53),Z6866,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3782,(R Z7658 u31 31),Z3782,Z3782⟩⟩,⟨⟨(R u53 Z1043 53),(R Z5205 u90 90),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2046,Z5966,Z2046,Z2046⟩,⟨(R u57 Z3011 57),(R Z7021 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩,⟨(R Z4145 u86 86),Z7805,(R Z4145 u86 86),(R Z4145 u86 86)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4416,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u91 Z1385 91),(R (R Z5393 u90 90) u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u112 Z2486 112),Z6382,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3337,(R Z7334 u31 31),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z555 4),Z4684,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1736 u42 42),Z5660,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2700,Z6661,Z2700,Z2700⟩,⟨Z3619,(R (R Z7485 u64 64) u110 110),Z3619,Z3619⟩⟩,⟨⟨(R (R Z913 u66 66) u86 86),(R Z5130 u86 86),(R (R Z913 u66 66) u86 86),(R (R Z913 u66 66) u86 86)⟩,⟨Z1933,(R Z5805 u107 107),Z1933,Z1933⟩,⟨Z2878,(R Z6916 u64 64),Z2878,Z2878⟩,⟨Z3828,(R Z7686 u64 64),Z3828,Z3828⟩⟩,⟨⟨Z1101,Z5253,Z1101,Z1101⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6034,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3089,Z7182,Z3089,Z3089⟩,⟨(R Z4181 u86 86),(R Z7837 u110 110),(R Z4181 u86 86),(R Z4181 u86 86)⟩⟩⟩,⟨⟨⟨(R Z249 u14 14),Z4507,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1447,(R Z5415 u90 90),Z1447,Z1447⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6477 u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3384,(R Z7396 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z680 78),(R Z4712 u120 120),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1782,Z5693,Z1782,Z1782⟩,⟨(R u53 Z2731 53),Z6725,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3686,(R Z7542 u110 110),Z3686,Z3686⟩⟩,⟨⟨(R u91 Z961 91),(R (R Z5162 u86 86) u107 107),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1978,(R Z5828 u120 120),Z1978,Z1978⟩,⟨(R u57 Z2929 57),Z6943,(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3866,(R Z7735 u31 31),Z3866,Z3866⟩⟩,⟨⟨Z1164,Z5290,Z1164,Z1164⟩,⟨Z2212,Z6094,Z2212,Z2212⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7224,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩,(R Z4237 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R Z4293 u90 90),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z5332 u90 90),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2334,(R Z6258 u31 31),Z2334,Z2334⟩,⟨(R (R Z3233 u31 31) u64 64),Z7254,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4600 u107 107),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1507,(R Z5554 u107 107),Z1507,Z1507⟩,⟨Z2613,Z6541,Z2613,Z2613⟩,⟨Z3536,(R Z7443 u64 64),Z3536,Z3536⟩⟩,⟨⟨(R (R u15 Z728 15) u31 31),(R Z5068 u86 86),(R (R u15 Z728 15) u31 31),(R (R u15 Z728 15) u31 31)⟩,⟨(R u4 Z1837 4),(R Z5724 u107 107),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2756 53),Z6823,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3739,Z7644,Z3739,Z3739⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z5189 u86 86) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2023,(R Z5864 u120 120),Z2023,Z2023⟩,⟨(R u57 Z2955 57),(R Z7003 u31 31),(R u57 Z2955 57),(R u57 Z2955 57)⟩,⟨(R Z3938 u107 107),(R Z7784 u31 31),(R Z3938 u107 107),(R Z3938 u107 107)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4389,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u91 Z1368 91),(R Z5367 u90 90),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u15 Z2416 15),Z6326,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3291,(R (R Z7289 u64 64) u110 110),Z3291,Z3291⟩⟩,⟨⟨(R u68 Z377 68),Z4640,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1623 32),(R Z5577 u120 120),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2671,(R Z6614 u110 110),Z2671,Z2671⟩,⟨Z3587,Z7466,Z3587,Z3587⟩⟩,⟨⟨(R u65 Z854 65),(R Z5103 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u53 Z1891 53),Z5750,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2817 53),(R Z6883 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3787,Z7665,Z3787,Z3787⟩⟩,⟨⟨(R u117 Z1065 117),Z5224,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2055 u48 48),Z5986,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7026 u64 64),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,⟨(R Z4157 u86 86),(R Z7817 u64 64),(R Z4157 u86 86),(R Z4157 u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4472,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u91 Z1390 91),(R Z5403 u90 90),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u112 Z2490 112),Z6406,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3352,(R Z7342 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z599,Z4689,Z599,Z599⟩,⟨Z1744,(R Z5674 u107 107),Z1744,Z1744⟩,⟨(R Z2713 u120 120),Z6677,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3635,Z7499,Z3635,Z3635⟩⟩,⟨⟨Z917,(R Z5135 u86 86),Z917,Z917⟩,⟨Z1942,(R Z5809 u107 107),Z1942,Z1942⟩,⟨(R Z2883 u64 64),Z6925,(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3832,Z7695,Z3832,Z3832⟩⟩,⟨⟨Z1141,Z5257,Z1141,Z1141⟩,⟨(R u106 (R u74 Z2166 74) 106),Z6050,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨Z3097,Z7190,Z3097,Z3097⟩,⟨(R Z4188 u86 86),(R Z7842 u64 64),(R Z4188 u86 86),(R Z4188 u86 86)⟩⟩⟩,⟨⟨⟨(R Z254 u14 14),(R Z4520 u107 107),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1472,(R Z5523 u107 107),Z1472,Z1472⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6486,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3465,Z7409,Z3465,Z3465⟩⟩,⟨⟨(R u78 Z686 78),(R Z4717 u120 120),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1797,(R Z5698 u120 120),Z1797,Z1797⟩,⟨(R u117 Z2737 117),Z6752,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3691,Z7567,Z3691,Z3691⟩⟩,⟨⟨(R u4 Z976 4),(R Z5167 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1984,(R Z5833 u120 120),Z1984,Z1984⟩,⟨(R u121 Z2934 121),Z6965,(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3875,Z7748,Z3875,Z3875⟩⟩,⟨⟨Z1177,Z5300,Z1177,Z1177⟩,⟨(R (R Z2264 u42 42) u48 48),Z6178,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3158,(R Z7229 u31 31),Z3158,Z3158⟩,Z4247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4267 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u32 Z1184 32),Z5305,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6202,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R Z3180 u64 64),Z7236,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4540 u120 120),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1485,Z5529,Z1485,Z1485⟩,⟨Z2581,Z6493,Z2581,Z2581⟩,⟨Z3500,Z7428,Z3500,Z3500⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4728,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R Z1816 u107 107),(R Z5703 u120 120),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2742 117),Z6782,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3722,Z7615,Z3722,Z3722⟩⟩,⟨⟨(R u4 Z986 4),(R Z5178 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2001,(R Z5853 u120 120),Z2001,Z2001⟩,⟨(R u121 Z2941 121),Z6976,(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨Z3880,Z7756,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4301 u90 90),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1256 u27 27),(R Z5338 u90 90),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2347,Z6286,Z2347,Z2347⟩,⟨Z3244,(R (R Z7264 u31 31) u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u4 Z347 4),(R Z4613 u107 107),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1518,Z5560,Z1518,Z1518⟩,⟨Z2639,(R Z6553 u110 110),Z2639,Z2639⟩,⟨Z3550,Z7448,Z3550,Z3550⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z5074 u86 86) u90 90),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u68 Z1854 68),Z5731,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2762 53),Z6837,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3749,Z7649,Z3749,Z3749⟩⟩,⟨⟨(R u53 Z1030 53),(R Z5196 u90 90),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2028,(R Z5869 u120 120),Z2028,Z2028⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7010,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩,⟨(R (R Z4125 u86 86) u90 90),(R Z7794 u31 31),(R (R Z4125 u86 86) u90 90),(R (R Z4125 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4404,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u91 Z1374 91),(R (R Z5382 u90 90) u107 107),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u15 Z2421 15),(R Z6346 u64 64),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3317,(R Z7298 u31 31),Z3317,Z3317⟩⟩,⟨⟨Z493,Z4648,Z493,Z493⟩,⟨Z1659,(R Z5582 u120 120),Z1659,Z1659⟩,⟨Z2679,(R Z6638 u110 110),Z2679,Z2679⟩,⟨Z3595,(R Z7475 u110 110),Z3595,Z3595⟩⟩,⟨⟨Z877,(R Z5110 u86 86),Z877,Z877⟩,⟨(R u117 Z1909 117),(R (R Z5792 u107 107) u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2822 53),Z6907,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3801,(R Z7674 u110 110),Z3801,Z3801⟩⟩,⟨⟨Z1088,(R Z5231 u120 120),Z1088,Z1088⟩,⟨(R u112 Z2071 112),Z6002,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3072,Z7034,Z3072,Z3072⟩,⟨(R Z4169 u86 86),Z7824,(R Z4169 u86 86),(R Z4169 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4496,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u32 Z1405 32),(R (R Z5408 u90 90) u120 120),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u112 (R Z2501 u110 110) 112),(R Z6446 u64 64),(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,⟨Z3372,(R (R Z7369 u31 31) u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z615 15),Z4700,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u106 Z1755 106),(R Z5679 u107 107),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2718 u120 120),(R Z6694 u110 110),(R Z2718 u120 120),(R Z2718 u120 120)⟩,⟨Z3651,Z7509,Z3651,Z3651⟩⟩,⟨⟨Z940,(R (R Z5144 u86 86) u120 120),Z940,Z940⟩,⟨Z1966,(R Z5815 u107 107),Z1966,Z1966⟩,⟨(R u57 Z2917 57),Z6935,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3854,Z7710,Z3854,Z3854⟩⟩,⟨⟨(R Z1154 u31 31),(R (R Z5281 u107 107) u120 120),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z6066 u31 31),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨Z3102,Z7195,Z3102,Z3102⟩,⟨(R Z4220 u107 107),(R Z7852 u64 64),(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4277 u90 90) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u32 Z1191 32),(R Z5309 u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2299,(R Z6218 u110 110),Z2299,Z2299⟩,⟨Z3199,Z7245,Z3199,Z3199⟩⟩,⟨⟨(R Z328 u79 79),Z4548,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1498,Z5536,Z1498,Z1498⟩,⟨Z2599,Z6514,Z2599,Z2599⟩,⟨Z3522,Z7432,Z3522,Z3522⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z5057 u86 86) u90 90),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1825 4),Z5707,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2747 117),Z6790,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3729,Z7633,Z3729,Z3729⟩⟩,⟨⟨(R u68 Z999 68),(R Z5182 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2010,(R Z5857 u120 120),Z2010,Z2010⟩,⟨(R u121 Z2945 121),Z6989,(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨Z3884,(R Z7762 u64 64),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4307 u90 90),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1289,(R Z5357 u90 90),Z1289,Z1289⟩,⟨(R (R Z2372 u14 14) u48 48),Z6302,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨Z3256,(R Z7274 u110 110),Z3256,Z3256⟩⟩,⟨⟨(R u68 Z361 68),(R Z4620 u107 107),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1592 91),Z5564,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2661,Z6562,Z2661,Z2661⟩,⟨Z3566,(R Z7455 u31 31),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5080 u86 86) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1863 68),Z5741,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2787 117),(R Z6847 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3776,(R Z7653 u31 31),Z3776,Z3776⟩⟩,⟨⟨(R u53 Z1038 53),(R Z5202 u90 90),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2036,Z5914,Z2036,Z2036⟩,⟨(R u57 Z3001 57),(R Z7018 u110 110),(R u57 Z3001 57),(R u57 Z3001 57)⟩,⟨(R Z4136 u86 86),Z7800,(R Z4136 u86 86),(R Z4136 u86 86)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4411,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u91 Z1378 91),(R (R Z5388 u90 90) u107 107),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2441,Z6361,Z2441,Z2441⟩,⟨Z3331,Z7304,Z3331,Z3331⟩⟩,⟨⟨(R (R (R (R Z541 u73 73) u76 76) u79 79) u107 107),(R Z4677 u120 120),(R (R (R (R Z541 u73 73) u76 76) u79 79) u107 107),(R (R (R (R Z541 u73 73) u76 76) u79 79) u107 107)⟩,⟨(R u65 Z1700 65),Z5586,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2690,(R Z6650 u64 64),Z2690,Z2690⟩,⟨Z3615,(R Z7482 u64 64),Z3615,Z3615⟩⟩,⟨⟨Z887,(R Z5114 u86 86),Z887,Z887⟩,⟨(R u117 Z1917 117),(R Z5802 u107 107),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2846 117),(R Z6913 u110 110),(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3823,(R Z7681 u64 64),Z3823,Z3823⟩⟩,⟨⟨Z1098,Z5247,Z1098,Z1098⟩,⟨(R u57 Z2097 57),Z6018,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3083,Z7176,Z3083,Z3083⟩,⟨(R Z4177 u86 86),(R Z7831 u64 64),(R Z4177 u86 86),(R Z4177 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z4503,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1418 u27 27),(R (R Z5412 u90 90) u120 120),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u112 (R Z2506 u110 110) 112),Z6455,(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,⟨Z3378,(R Z7382 u64 64),Z3378,Z3378⟩⟩,⟨⟨Z645,Z4705,Z645,Z645⟩,⟨Z1773,Z5684,Z1773,Z1773⟩,⟨(R u53 Z2726 53),(R Z6706 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3682,Z7520,Z3682,Z3682⟩⟩,⟨⟨(R u91 Z954 91),(R (R Z5157 u86 86) u107 107),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1975 u110 110),Z5825,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2922 57),Z6939,(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨Z3861,Z7724,Z3861,Z3861⟩⟩,⟨⟨Z1160,Z5286,Z1160,Z1160⟩,⟨Z2204,Z6082,Z2204,Z2204⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7200,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4284 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1205,(R Z5328 u90 90),Z1205,Z1205⟩,⟨Z2319,Z6238,Z2319,Z2319⟩,⟨(R Z3209 u110 110),Z7251,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4592 u107 107),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u32 Z1502 32),Z5540,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2609,(R Z6533 u31 31),Z2609,Z2609⟩,⟨Z3531,(R Z7440 u110 110),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z5064 u86 86) u107 107),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u4 Z1833 4),(R (R Z5721 u107 107) u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2753,Z6803,Z2753,Z2753⟩,⟨Z3735,Z7641,Z3735,Z3735⟩⟩,⟨⟨(R u68 Z1008 68),(R Z5186 u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2018,Z5861,Z2018,Z2018⟩,⟨(R u57 Z2950 57),(R Z7000 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩,⟨Z3918,(R Z7768 u64 64),Z3918,Z3918⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4376,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1311 u10 10),(R Z5362 u90 90),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2413,(R Z6314 u31 31),Z2413,Z2413⟩,⟨Z3260,Z7280,Z3260,Z3260⟩⟩,⟨⟨(R u68 Z371 68),(R Z4636 u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1617 32),Z5574,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2666,(R (R Z6586 u31 31) u110 110),Z2666,Z2666⟩,⟨Z3582,(R (R Z7460 u31 31) u64 64),Z3582,Z3582⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5085 u86 86) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1879 53),(R Z5747 u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2808 53),(R Z6868 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3783,(R (R Z7659 u31 31) u64 64),Z3783,Z3783⟩⟩,⟨⟨Z1044,(R Z5206 u90 90),Z1044,Z1044⟩,⟨(R Z2051 u48 48),Z5970,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u57 Z3013 57),(R Z7023 u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩,⟨(R Z4148 u86 86),Z7806,(R Z4148 u86 86),(R Z4148 u86 86)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),Z4417,(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨(R u91 Z1386 91),(R Z5394 u90 90),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u112 Z2487 112),(R Z6386 u110 110),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3339,Z7335,Z3339,Z3339⟩⟩,⟨⟨(R u4 Z563 4),Z4685,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1738 u42 42),Z5661,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2701,Z6662,Z2701,Z2701⟩,⟨Z3620,Z7486,Z3620,Z3620⟩⟩,⟨⟨(R (R Z914 u66 66) u90 90),(R Z5132 u86 86),(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨Z1935,(R Z5806 u107 107),Z1935,Z1935⟩,⟨(R Z2880 u64 64),Z6917,(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3829,(R Z7687 u64 64),Z3829,Z3829⟩⟩,⟨⟨Z1102,(R Z5254 u120 120),Z1102,Z1102⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6038,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3091,Z7185,Z3091,Z3091⟩,⟨(R Z4183 u86 86),(R (R Z7839 u64 64) u110 110),(R Z4183 u86 86),(R Z4183 u86 86)⟩⟩⟩,⟨⟨⟨(R Z250 u14 14),Z4508,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1469 u31 31),(R Z5416 u90 90),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6478 u110 110),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3422,(R Z7397 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z681 78),(R Z4713 u120 120),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1787,(R Z5694 u120 120),Z1787,Z1787⟩,⟨(R u53 Z2732 53),Z6728,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3688,(R Z7545 u64 64),Z3688,Z3688⟩⟩,⟨⟨Z966,(R (R Z5163 u86 86) u107 107),Z966,Z966⟩,⟨Z1979,Z5829,Z1979,Z1979⟩,⟨(R u121 Z2930 121),Z6944,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3868,(R Z7736 u31 31),Z3868,Z3868⟩⟩,⟨⟨Z1165,Z5291,Z1165,Z1165⟩,⟨Z2214,(R Z6098 u64 64),Z2214,Z2214⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7226 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩,(R Z4239 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4296 u90 90),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5334 u90 90),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2342 u110 110),Z6262,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z7256 u64 64),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4604 u107 107),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1509,(R (R Z5555 u107 107) u120 120),Z1509,Z1509⟩,⟨Z2623,Z6545,Z2623,Z2623⟩,⟨Z3538,(R Z7444 u31 31),Z3538,Z3538⟩⟩,⟨⟨(R (R u15 Z729 15) u31 31),(R (R Z5069 u86 86) u120 120),(R (R u15 Z729 15) u31 31),(R (R u15 Z729 15) u31 31)⟩,⟨(R u4 Z1838 4),Z5726,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2757 53),(R Z6825 u110 110),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3741,Z7645,Z3741,Z3741⟩⟩,⟨⟨(R u68 Z1015 68),(R Z5190 u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2024,(R Z5865 u120 120),Z2024,Z2024⟩,⟨(R u121 Z2973 121),(R (R Z7005 u31 31) u110 110),(R u121 Z2973 121),(R u121 Z2973 121)⟩,⟨Z3942,(R (R Z7786 u31 31) u64 64),Z3942,Z3942⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4392,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u91 Z1369 91),(R (R Z5369 u90 90) u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u15 Z2417 15),Z6330,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u112 Z3293 112),Z7290,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u68 Z378 68),Z4641,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z5578,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2672,Z6618,Z2672,Z2672⟩,⟨Z3589,(R Z7467 u64 64),Z3589,Z3589⟩⟩,⟨⟨Z859,(R Z5104 u86 86),Z859,Z859⟩,⟨(R u117 Z1900 117),Z5751,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2818 53),Z6901,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3789,(R Z7666 u64 64),Z3789,Z3789⟩⟩,⟨⟨(R u117 Z1067 117),(R Z5226 u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2056 u48 48),Z5989,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z3036 121),Z7028,(R u121 Z3036 121),(R u121 Z3036 121)⟩,⟨(R Z4160 u86 86),(R Z7819 u110 110),(R Z4160 u86 86),(R Z4160 u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z4477 u107 107),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u91 Z1391 91),(R (R Z5404 u90 90) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u112 Z2497 112),Z6409,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3353,(R Z7353 u31 31),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z611 15),Z4692,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u106 Z1746 106),(R Z5675 u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2714 u120 120),Z6678,(R Z2714 u120 120),(R Z2714 u120 120)⟩,⟨Z3637,Z7502,Z3637,Z3637⟩⟩,⟨⟨Z918,(R Z5136 u86 86),Z918,Z918⟩,⟨Z1947,(R (R Z5811 u107 107) u120 120),Z1947,Z1947⟩,⟨(R Z2884 u64 64),Z6926,(R Z2884 u64 64),(R Z2884 u64 64)⟩,⟨Z3833,(R Z7696 u64 64),Z3833,Z3833⟩⟩,⟨⟨(R Z1150 u31 31),(R Z5264 u120 120),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6054,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨Z3098,Z7191,Z3098,Z3098⟩,⟨(R Z4192 u90 90),(R Z7843 u110 110),(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩⟩,⟨⟨⟨(R u78 Z263 78),Z4524,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R Z1473 u31 31),Z5524,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6487,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3467,Z7423,Z3467,Z3467⟩⟩,⟨⟨(R u78 (R u74 Z689 74) 78),(R Z4720 u120 120),(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨Z1803,Z5699,Z1803,Z1803⟩,⟨(R u117 Z2738 117),Z6754,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3692,Z7576,Z3692,Z3692⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z5168 u86 86) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1986,(R Z5834 u120 120),Z1986,Z1986⟩,⟨(R u121 Z2936 121),Z6968,(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨Z3876,Z7749,Z3876,Z3876⟩⟩,⟨⟨Z1178,Z5301,Z1178,Z1178⟩,⟨(R Z2266 u42 42),Z6182,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3175,Z7230,Z3175,Z3175⟩,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4268 u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1186,Z5306,Z1186,Z1186⟩,⟨(R u106 Z2282 106),Z6206,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3181 u64 64),(R Z7237 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u15 Z301 15),Z4541,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1495,Z5530,Z1495,Z1495⟩,⟨Z2582,Z6494,Z2582,Z2582⟩,⟨Z3501,Z7429,Z3501,Z3501⟩⟩,⟨⟨(R u15 Z706 15),Z4729,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1817 u107 107),(R Z5704 u120 120),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2743 117),Z6785,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3725,Z7620,Z3725,Z3725⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z5179 u86 86) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2003,Z5854,Z2003,Z2003⟩,⟨(R u121 Z2942 121),Z6977,(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨Z3881,(R Z7758 u64 64),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4303 u90 90),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5339 u90 90),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2356,(R Z6290 u64 64),Z2356,Z2356⟩,⟨Z3245,Z7266,Z3245,Z3245⟩⟩,⟨⟨(R u4 Z351 4),(R Z4615 u107 107),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u78 Z1536 78),Z5561,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2645,(R Z6554 u110 110),Z2645,Z2645⟩,⟨Z3553,Z7450,Z3553,Z3553⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R Z5076 u86 86) u90 90),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u68 Z1857 68),Z5738,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2763 53),(R Z6839 u31 31),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3756,Z7650,Z3756,Z3756⟩⟩,⟨⟨(R u53 Z1032 53),(R Z5197 u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2029,(R Z5870 u120 120),Z2029,Z2029⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7013,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩,⟨(R (R Z4127 u86 86) u90 90),(R (R Z7795 u31 31) u64 64),(R (R Z4127 u86 86) u90 90),(R (R Z4127 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4405 u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u91 Z1375 91),(R (R Z5384 u90 90) u107 107),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u112 Z2429 112),Z6350,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3318,Z7300,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z500 15),Z4673,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u1 Z1663 1),(R Z5583 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2680,Z6641,Z2680,Z2680⟩,⟨Z3596,Z7476,Z3596,Z3596⟩⟩,⟨⟨Z879,(R (R Z5111 u86 86) u120 120),Z879,Z879⟩,⟨(R u117 Z1911 117),(R Z5793 u107 107),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2843 117),(R Z6908 u31 31),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3803,Z7675,Z3803,Z3803⟩⟩,⟨⟨Z1090,Z5232,Z1090,Z1090⟩,⟨(R Z2079 u120 120),Z6006,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3073 u64 64),(R Z7035 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩,⟨(R Z4172 u86 86),(R Z7826 u64 64),(R Z4172 u86 86),(R Z4172 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4497 u120 120),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 Z1406 32),(R Z5409 u90 90),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u112 (R Z2502 u110 110) 112),Z6450,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,⟨Z3373,(R Z7376 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z633 78),Z4701,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1761 u66 66),Z5681,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u53 Z2721 53),(R (R Z6698 u64 64) u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3671,Z7510,Z3671,Z3671⟩⟩,⟨⟨(R Z941 u27 27),(R Z5145 u86 86),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1971 u110 110),(R Z5816 u107 107),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2918 57),Z6936,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3858,Z7713,Z3858,Z3858⟩⟩,⟨⟨(R Z1155 u31 31),(R Z5282 u107 107),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2194,Z6070,Z2194,Z2194⟩,⟨Z3103,Z7196,Z3103,Z3103⟩,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4279 u90 90) u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u32 Z1197 32),Z5310,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2304,Z6222,Z2304,Z2304⟩,⟨(R Z3205 u110 110),Z7246,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R Z329 u79 79),Z4549,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1499,Z5537,Z1499,Z1499⟩,⟨Z2602,(R Z6518 u110 110),Z2602,Z2602⟩,⟨Z3527,(R Z7433 u64 64),Z3527,Z3527⟩⟩,⟨⟨(R u15 Z712 15),(R Z5059 u86 86),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u4 Z1827 4),(R Z5717 u107 107),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2748 117),Z6791,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3730,Z7635,Z3730,Z3730⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z5183 u86 86) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2012,(R Z5858 u120 120),Z2012,Z2012⟩,⟨Z2946,(R Z6991 u64 64),Z2946,Z2946⟩,⟨Z3885,(R Z7763 u110 110),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4308 u90 90),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1290,(R (R Z5359 u90 90) u120 120),Z1290,Z1290⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6306,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3257,Z7275,Z3257,Z3257⟩⟩,⟨⟨(R u68 Z365 68),Z4632,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1594,Z5565,Z1594,Z1594⟩,⟨Z2662,(R Z6568 u64 64),Z2662,Z2662⟩,⟨Z3568,(R Z7456 u31 31),Z3568,Z3568⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z5082 u86 86) u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u68 Z1864 68),Z5742,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R Z2805 u86 86) u120 120),(R Z6848 u31 31),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,⟨Z3778,(R Z7655 u31 31),Z3778,Z3778⟩⟩,⟨⟨(R u53 Z1039 53),(R Z5203 u90 90),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2040,Z5954,Z2040,Z2040⟩,⟨(R u57 Z3002 57),Z7019,(R u57 Z3002 57),(R u57 Z3002 57)⟩,⟨(R Z4141 u86 86),Z7801,(R Z4141 u86 86),(R Z4141 u86 86)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4412,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u91 Z1379 91),(R (R Z5389 u90 90) u107 107),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2453 u79 79) u107 107),Z6362,(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨Z3333,(R Z7306 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u4 Z551 4),(R Z4680 u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1712,(R Z5654 u107 107),Z1712,Z1712⟩,⟨Z2694,Z6654,Z2694,Z2694⟩,⟨Z3616,(R Z7483 u110 110),Z3616,Z3616⟩⟩,⟨⟨Z888,(R Z5127 u86 86),Z888,Z888⟩,⟨Z1924,(R (R Z5803 u107 107) u120 120),Z1924,Z1924⟩,⟨(R u117 Z2847 117),Z6914,(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3826,(R Z7682 u110 110),Z3826,Z3826⟩⟩,⟨⟨Z1099,(R Z5249 u107 107),Z1099,Z1099⟩,⟨(R u57 Z2100 57),Z6022,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3085,(R Z7179 u31 31),Z3085,Z3085⟩,⟨(R Z4179 u86 86),(R Z7832 u64 64),(R Z4179 u86 86),(R Z4179 u86 86)⟩⟩⟩,⟨⟨⟨Z225,Z4504,Z225,Z225⟩,⟨(R u91 Z1429 91),(R (R Z5413 u90 90) u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2507,Z6470,Z2507,Z2507⟩,⟨Z3380,Z7385,Z3380,Z3380⟩⟩,⟨⟨(R (R Z651 u73 73) u79 79),Z4708,(R (R Z651 u73 73) u79 79),(R (R Z651 u73 73) u79 79)⟩,⟨Z1776,Z5685,Z1776,Z1776⟩,⟨(R u53 Z2728 53),(R Z6710 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3683,Z7528,Z3683,Z3683⟩⟩,⟨⟨Z956,(R (R Z5159 u86 86) u107 107),Z956,Z956⟩,⟨(R Z1976 u110 110),Z5826,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2927 57),Z6940,(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨Z3862,(R Z7731 u64 64),Z3862,Z3862⟩⟩,⟨⟨Z1161,(R Z5288 u120 120),Z1161,Z1161⟩,⟨Z2207,(R Z6086 u110 110),Z2207,Z2207⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7201 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩,Z4233⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4289 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5329 u90 90),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2320,Z6250,Z2320,Z2320⟩,⟨Z3211,Z7252,Z3211,Z3211⟩⟩,⟨⟨Z334,(R Z4597 u107 107),Z334,Z334⟩,⟨(R u32 Z1504 32),Z5541,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2610,Z6537,Z2610,Z2610⟩,⟨Z3533,Z7441,Z3533,Z3533⟩⟩,⟨⟨(R u15 Z720 15),(R Z5065 u86 86),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u4 Z1834 4),(R Z5722 u107 107),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2754 53),(R Z6805 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3737,(R Z7642 u64 64),Z3737,Z3737⟩⟩,⟨⟨(R u68 Z1010 68),(R (R Z5187 u86 86) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2020,Z5862,Z2020,Z2020⟩,⟨(R u57 Z2951 57),(R Z7001 u31 31),(R u57 Z2951 57),(R u57 Z2951 57)⟩,⟨Z3926,(R Z7779 u31 31),Z3926,Z3926⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4380,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R Z1313 u10 10),(R (R Z5364 u90 90) u107 107),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R u15 Z2414 15),Z6318,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3261,(R Z7282 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u68 Z372 68),Z4637,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1618 32),Z5575,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2667,(R Z6594 u31 31),Z2667,Z2667⟩,⟨Z3585,Z7462,Z3585,Z3585⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5086 u86 86) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1885 53),(R Z5748 u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2809 53),(R Z6873 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3784,Z7661,Z3784,Z3784⟩⟩,⟨⟨(R u117 Z1062 117),(R Z5207 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2052 u48 48),Z5974,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z3026 121),Z7024,(R u121 Z3026 121),(R u121 Z3026 121)⟩,⟨(R (R Z4153 u86 86) u107 107),(R Z7807 u64 64),(R (R Z4153 u86 86) u107 107),(R (R Z4153 u86 86) u107 107)⟩⟩⟩,⟨⟨⟨Z175,Z4420,Z175,Z175⟩,⟨(R u91 Z1388 91),(R Z5395 u90 90),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u112 Z2488 112),Z6394,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3341,Z7337,Z3341,Z3341⟩⟩,⟨⟨(R u4 Z564 4),Z4687,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u106 Z1740 106),Z5662,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2706,Z6666,Z2706,Z2706⟩,⟨Z3632,(R Z7487 u64 64),Z3632,Z3632⟩⟩,⟨⟨(R (R (R Z915 u66 66) u86 86) u90 90),(R Z5133 u86 86),(R (R (R Z915 u66 66) u86 86) u90 90),(R (R (R Z915 u66 66) u86 86) u90 90)⟩,⟨Z1937,(R (R Z5807 u107 107) u120 120),Z1937,Z1937⟩,⟨(R Z2881 u64 64),Z6920,(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3830,Z7691,Z3830,Z3830⟩⟩,⟨⟨Z1129,Z5255,Z1129,Z1129⟩,⟨(R u121 Z2126 121),Z6042,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3095,(R Z7187 u64 64),Z3095,Z3095⟩,⟨(R Z4184 u86 86),Z7840,(R Z4184 u86 86),(R Z4184 u86 86)⟩⟩⟩,⟨⟨⟨Z251,Z4509,Z251,Z251⟩,⟨(R Z1470 u31 31),(R Z5417 u90 90),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6481,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3460,Z7400,Z3460,Z3460⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),(R Z4715 u120 120),(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨Z1788,Z5695,Z1788,Z1788⟩,⟨(R u53 Z2735 53),(R Z6730 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3689,(R Z7551 u64 64),Z3689,Z3689⟩⟩,⟨⟨Z970,(R (R Z5164 u86 86) u107 107),Z970,Z970⟩,⟨Z1981,Z5831,Z1981,Z1981⟩,⟨(R u121 Z2932 121),(R Z6945 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3873,(R Z7744 u110 110),Z3873,Z3873⟩⟩,⟨⟨Z1169,Z5298,Z1169,Z1169⟩,⟨Z2215,Z6170,Z2215,Z2215⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7227,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩,(R Z4240 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4297 u90 90) u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z5335 u90 90),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R Z2344 u110 110),Z6266,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z7259 u31 31),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4608 u107 107) u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1511 32),(R Z5556 u107 107),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2634,Z6546,Z2634,Z2634⟩,⟨Z3539,Z7445,Z3539,Z3539⟩⟩,⟨⟨(R (R u15 Z730 15) u31 31),(R Z5070 u86 86),(R (R u15 Z730 15) u31 31),(R (R u15 Z730 15) u31 31)⟩,⟨(R u68 Z1848 68),(R Z5728 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2758 53),Z6826,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3743,Z7646,Z3743,Z3743⟩⟩,⟨⟨(R u68 Z1016 68),(R Z5191 u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2025,Z5866,Z2025,Z2025⟩,⟨(R u121 Z2974 121),(R Z7006 u31 31),(R u121 Z2974 121),(R u121 Z2974 121)⟩,⟨(R Z3958 u120 120),(R Z7788 u31 31),(R Z3958 u120 120),(R Z3958 u120 120)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4397,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u91 Z1370 91),(R Z5370 u90 90),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2418,(R Z6334 u110 110),Z2418,Z2418⟩,⟨(R u112 Z3296 112),(R Z7291 u64 64),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨(R u68 Z379 68),Z4643,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z5579,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2673,Z6622,Z2673,Z2673⟩,⟨Z3591,(R Z7470 u110 110),Z3591,Z3591⟩⟩,⟨⟨Z864,(R (R Z5106 u86 86) u107 107),Z864,Z864⟩,⟨(R u117 Z1903 117),Z5752,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2819 53),Z6902,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3791,Z7667,Z3791,Z3791⟩⟩,⟨⟨(R u117 Z1069 117),Z5227,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u112 Z2058 112),Z5990,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7030 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,⟨(R Z4165 u86 86),Z7820,(R Z4165 u86 86),(R Z4165 u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4479 u107 107),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u91 Z1392 91),(R Z5405 u90 90),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u112 Z2498 112),Z6426,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3355,(R Z7361 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z612 15),(R Z4693 u120 120),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u106 Z1749 106),(R (R Z5676 u107 107) u120 120),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2715 u120 120),Z6682,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3639,(R Z7503 u31 31),Z3639,Z3639⟩⟩,⟨⟨Z924,(R Z5137 u86 86),Z924,Z924⟩,⟨Z1949,(R (R Z5812 u107 107) u120 120),Z1949,Z1949⟩,⟨(R Z2885 u64 64),Z6929,(R Z2885 u64 64),(R Z2885 u64 64)⟩,⟨Z3835,(R Z7699 u31 31),Z3835,Z3835⟩⟩,⟨⟨(R Z1151 u31 31),Z5266,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6058,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨Z3099,Z7192,Z3099,Z3099⟩,⟨Z4200,(R Z7848 u64 64),Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u78 Z269 78),Z4529,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1474,Z5526,Z1474,Z1474⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6489 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3489,Z7424,Z3489,Z3489⟩⟩,⟨⟨(R u78 (R u74 Z690 74) 78),Z4721,(R u78 (R u74 Z690 74) 78),(R u78 (R u74 Z690 74) 78)⟩,⟨(R Z1813 u107 107),Z5700,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2739 117),Z6756,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3696,(R Z7577 u64 64),Z3696,Z3696⟩⟩,⟨⟨(R u4 Z980 4),(R Z5169 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1992,Z5835,Z1992,Z1992⟩,⟨(R u121 Z2937 121),(R Z6970 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨Z3877,Z7751,Z3877,Z3877⟩⟩,⟨⟨Z1179,Z5302,Z1179,Z1179⟩,⟨(R Z2267 u48 48),Z6190,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3177,Z7232,Z3177,Z3177⟩,Z4252⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4269 u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u32 Z1187 32),(R Z5307 u120 120),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u112 Z2285 112),Z6210,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3182 u64 64),Z7242,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z304,Z4544,Z304,Z304⟩,⟨Z1496,Z5531,Z1496,Z1496⟩,⟨Z2583,Z6506,Z2583,Z2583⟩,⟨Z3505,(R Z7430 u110 110),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z707 15),Z4731,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1818,Z5705,Z1818,Z1818⟩,⟨(R u117 Z2744 117),Z6787,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3726,(R Z7626 u64 64),Z3726,Z3726⟩⟩,⟨⟨(R u4 Z989 4),(R Z5180 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2007,Z5855,Z2007,Z2007⟩,⟨(R u121 Z2943 121),Z6979,(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨Z3882,(R Z7759 u110 110),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4304 u90 90),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5352 u90 90),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6294,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3246,(R Z7271 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u4 Z352 4),(R Z4616 u107 107),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z5562 u120 120),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨Z2658,Z6557,Z2658,Z2658⟩,⟨Z3559,Z7451,Z3559,Z3559⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R (R Z5077 u86 86) u90 90),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u68 Z1860 68),(R Z5739 u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2784 117),Z6843,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3763,(R Z7651 u64 64),Z3763,Z3763⟩⟩,⟨⟨(R u53 Z1033 53),(R (R Z5199 u90 90) u107 107),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z2030,(R Z5871 u120 120),Z2030,Z2030⟩,⟨Z2999,(R Z7015 u64 64),Z2999,Z2999⟩,⟨(R (R Z4128 u86 86) u90 90),(R (R Z7796 u31 31) u64 64),(R (R Z4128 u86 86) u90 90),(R (R Z4128 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4408 u120 120),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u91 Z1376 91),(R (R (R Z5386 u90 90) u107 107) u120 120),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u112 Z2430 112),Z6354,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3319,Z7301,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z506 15),Z4675,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u65 Z1689 65),Z5584,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2683,Z6642,Z2683,Z2683⟩,⟨Z3613,Z7477,Z3613,Z3613⟩⟩,⟨⟨Z882,(R Z5112 u86 86),Z882,Z882⟩,⟨(R u117 Z1913 117),(R Z5794 u107 107),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2844 117),Z6910,(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3806,Z7676,Z3806,Z3806⟩⟩,⟨⟨Z1093,Z5233,Z1093,Z1093⟩,⟨Z2083,Z6010,Z2083,Z2083⟩,⟨(R Z3074 u64 64),(R Z7036 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩,⟨(R (R Z4173 u86 86) u120 120),(R Z7827 u110 110),(R (R Z4173 u86 86) u120 120),(R (R Z4173 u86 86) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4500 u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1407 32),(R Z5410 u90 90),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u112 (R Z2503 u110 110) 112),Z6453,(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,⟨Z3375,Z7377,Z3375,Z3375⟩⟩,⟨⟨(R u78 Z634 78),Z4703,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1765,Z5682,Z1765,Z1765⟩,⟨(R u53 Z2724 53),Z6702,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3675,(R Z7511 u64 64),Z3675,Z3675⟩⟩,⟨⟨Z950,(R Z5146 u86 86),Z950,Z950⟩,⟨(R Z1972 u110 110),Z5823,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2920 57),(R Z6937 u31 31),(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3859,Z7715,Z3859,Z3859⟩⟩,⟨⟨Z1157,(R Z5283 u107 107),Z1157,Z1157⟩,⟨Z2196,Z6074,Z2196,Z2196⟩,⟨Z3104,(R Z7198 u110 110),Z3104,Z3104⟩,Z4229⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4280 u90 90) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u32 Z1200 32),Z5311,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2316,Z6226,Z2316,Z2316⟩,⟨(R Z3207 u110 110),(R Z7248 u31 31),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z330,Z4552,Z330,Z330⟩,⟨Z1500,(R Z5538 u120 120),Z1500,Z1500⟩,⟨Z2607,Z6526,Z2607,Z2607⟩,⟨Z3528,Z7436,Z3528,Z3528⟩⟩,⟨⟨(R u15 Z714 15),(R Z5061 u86 86),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u4 Z1828 4),(R Z5719 u107 107),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2751 117),Z6794,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3732,Z7637,Z3732,Z3732⟩⟩,⟨⟨(R u68 Z1004 68),(R Z5184 u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2013,(R Z5859 u120 120),Z2013,Z2013⟩,⟨(R u57 Z2947 57),(R Z6992 u31 31),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3886,(R (R Z7765 u64 64) u110 110),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4309 u90 90),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1299,(R Z5360 u90 90),Z1299,Z1299⟩,⟨Z2401,Z6309,Z2401,Z2401⟩,⟨Z3258,(R Z7277 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u68 Z366 68),(R Z4633 u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1597 91),Z5572,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2663,(R Z6578 u31 31),Z2663,Z2663⟩,⟨Z3570,(R Z7458 u31 31),Z3570,Z3570⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5083 u86 86) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1871,(R Z5743 u120 120),Z1871,Z1871⟩,⟨Z2806,(R Z6862 u64 64),Z2806,Z2806⟩,⟨Z3780,(R Z7657 u31 31),Z3780,Z3780⟩⟩,⟨⟨(R u53 Z1041 53),(R (R Z5204 u90 90) u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2042,Z5962,Z2042,Z2042⟩,⟨(R u57 Z3010 57),Z7020,(R u57 Z3010 57),(R u57 Z3010 57)⟩,⟨(R Z4143 u86 86),(R Z7802 u64 64),(R Z4143 u86 86),(R Z4143 u86 86)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4413,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u91 Z1384 91),(R Z5391 u90 90),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u112 Z2485 112),Z6374,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3335,Z7333,Z3335,Z3335⟩⟩,⟨⟨(R u4 Z554 4),Z4681,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1734 u42 42),(R Z5659 u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2695,(R Z6658 u110 110),Z2695,Z2695⟩,⟨Z3617,(R Z7484 u110 110),Z3617,Z3617⟩⟩,⟨⟨(R (R (R Z911 u66 66) u86 86) u90 90),(R (R Z5129 u86 86) u107 107),(R (R (R Z911 u66 66) u86 86) u90 90),(R (R (R Z911 u66 66) u86 86) u90 90)⟩,⟨Z1928,(R Z5804 u107 107),Z1928,Z1928⟩,⟨(R u117 Z2848 117),Z6915,(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨Z3827,(R (R Z7684 u64 64) u110 110),Z3827,Z3827⟩⟩,⟨⟨Z1100,Z5250,Z1100,Z1100⟩,⟨(R u57 Z2102 57),(R Z6026 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3087,Z7181,Z3087,Z3087⟩,⟨(R Z4180 u86 86),Z7834,(R Z4180 u86 86),(R Z4180 u86 86)⟩⟩⟩,⟨⟨⟨Z228,Z4505,Z228,Z228⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z5414 u90 90) u120 120),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6474,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3382,(R Z7387 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u78 (R u74 Z679 74) 78),(R Z4709 u120 120),(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨Z1779,Z5686,Z1779,Z1779⟩,⟨(R u53 Z2729 53),Z6716,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3684,(R Z7530 u64 64),Z3684,Z3684⟩⟩,⟨⟨(R u91 Z958 91),(R (R (R Z5161 u86 86) u107 107) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1977,Z5827,Z1977,Z1977⟩,⟨(R u57 Z2928 57),(R Z6942 u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨Z3864,(R Z7732 u64 64),Z3864,Z3864⟩⟩,⟨⟨Z1163,Z5289,Z1163,Z1163⟩,⟨Z2210,Z6089,Z2210,Z2210⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7220,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4292 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R Z5331 u90 90) u107 107),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2321,Z6253,Z2321,Z2321⟩,⟨(R Z3232 u64 64),(R Z7253 u110 110),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4599 u107 107),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1505,(R Z5551 u107 107),Z1505,Z1505⟩,⟨Z2611,Z6538,Z2611,Z2611⟩,⟨Z3534,Z7442,Z3534,Z3534⟩⟩,⟨⟨(R u15 Z723 15),(R Z5067 u86 86),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u4 Z1836 4),(R Z5723 u107 107),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2755 53),Z6821,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3738,(R Z7643 u31 31),Z3738,Z3738⟩⟩,⟨⟨(R u68 Z1012 68),(R (R Z5188 u86 86) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2021,(R Z5863 u120 120),Z2021,Z2021⟩,⟨(R u57 Z2953 57),(R Z7002 u31 31),(R u57 Z2953 57),(R u57 Z2953 57)⟩,⟨Z3930,(R (R Z7781 u31 31) u64 64),Z3930,Z3930⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4388 u107 107),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R Z1314 u10 10),(R Z5365 u90 90),(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨Z2415,Z6322,Z2415,Z2415⟩,⟨Z3263,(R Z7287 u110 110),Z3263,Z3263⟩⟩,⟨⟨(R u68 Z373 68),Z4639,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1620 32),Z5576,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2668,Z6606,Z2668,Z2668⟩,⟨Z3586,(R Z7464 u110 110),Z3586,Z3586⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5087 u86 86) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u53 Z1888 53),(R Z5749 u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2810 53),(R (R Z6880 u64 64) u110 110),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3786,(R Z7663 u110 110),Z3786,Z3786⟩⟩,⟨⟨(R u117 Z1064 117),Z5223,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2054 u48 48),Z5982,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u121 Z3027 121),Z7025,(R u121 Z3027 121),(R u121 Z3027 121)⟩,⟨(R (R Z4156 u86 86) u107 107),(R (R Z7814 u64 64) u110 110),(R (R Z4156 u86 86) u107 107),(R (R Z4156 u86 86) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4469,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u91 Z1389 91),(R Z5396 u90 90),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u112 Z2489 112),(R Z6398 u64 64),(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3351,Z7340,Z3351,Z3351⟩⟩,⟨⟨(R u4 Z566 4),Z4688,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u106 Z1743 106),(R Z5672 u107 107),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2707,(R Z6670 u64 64),Z2707,Z2707⟩,⟨Z3633,(R Z7488 u64 64),Z3633,Z3633⟩⟩,⟨⟨(R (R (R Z916 u66 66) u86 86) u90 90),(R (R Z5134 u86 86) u120 120),(R (R (R Z916 u66 66) u86 86) u90 90),(R (R (R Z916 u66 66) u86 86) u90 90)⟩,⟨Z1939,(R Z5808 u107 107),Z1939,Z1939⟩,⟨Z2882,(R Z6923 u31 31),Z2882,Z2882⟩,⟨Z3831,Z7694,Z3831,Z3831⟩⟩,⟨⟨Z1135,Z5256,Z1135,Z1135⟩,⟨(R u106 Z2164 106),Z6046,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3096,Z7188,Z3096,Z3096⟩,⟨(R Z4185 u86 86),(R Z7841 u64 64),(R Z4185 u86 86),(R Z4185 u86 86)⟩⟩⟩,⟨⟨⟨(R Z253 u14 14),Z4512,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R Z1471 u31 31),Z5521,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6482,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3462,Z7405,Z3462,Z3462⟩⟩,⟨⟨(R u78 (R u74 Z684 74) 78),(R Z4716 u120 120),(R u78 (R u74 Z684 74) 78),(R u78 (R u74 Z684 74) 78)⟩,⟨Z1789,Z5697,Z1789,Z1789⟩,⟨(R u53 Z2736 53),Z6749,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3690,(R Z7556 u64 64),Z3690,Z3690⟩⟩,⟨⟨(R u4 Z973 4),(R Z5166 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1982,(R Z5832 u120 120),Z1982,Z1982⟩,⟨(R u121 Z2933 121),(R Z6958 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3874,(R Z7747 u64 64),Z3874,Z3874⟩⟩,⟨⟨Z1172,(R Z5299 u120 120),Z1172,Z1172⟩,⟨Z2242,Z6174,Z2242,Z2242⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7228,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩,Z4245⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4299 u90 90) u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1235,(R (R Z5336 u90 90) u120 120),Z1235,Z1235⟩,⟨(R Z2345 u110 110),Z6270,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3237 u31 31),(R Z7262 u31 31),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4609 u107 107),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 Z1513 32),(R Z5557 u107 107),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2635,Z6549,Z2635,Z2635⟩,⟨Z3540,Z7446,Z3540,Z3540⟩⟩,⟨⟨(R (R u15 Z731 15) u31 31),(R Z5071 u86 86),(R (R u15 Z731 15) u31 31),(R (R u15 Z731 15) u31 31)⟩,⟨(R u68 Z1851 68),Z5729,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2760 53),(R Z6828 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3745,Z7647,Z3745,Z3745⟩⟩,⟨⟨Z1023,(R Z5192 u86 86),Z1023,Z1023⟩,⟨Z2026,Z5867,Z2026,Z2026⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7008 u31 31) u64 64),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩,⟨Z3970,(R Z7789 u31 31),Z3970,Z3970⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4400,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u91 Z1372 91),(R Z5371 u90 90),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u15 Z2419 15),Z6338,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R u112 Z3302 112),(R Z7292 u64 64),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨Z384,Z4644,Z384,Z384⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z5580,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨Z2677,(R Z6626 u64 64),Z2677,Z2677⟩,⟨Z3593,Z7471,Z3593,Z3593⟩⟩,⟨⟨Z871,(R Z5107 u86 86),Z871,Z871⟩,⟨(R u117 Z1905 117),(R Z5790 u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2820 53),Z6905,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3794,Z7670,Z3794,Z3794⟩⟩,⟨⟨Z1084,Z5229,Z1084,Z1084⟩,⟨(R u112 Z2065 112),(R Z5994 u31 31),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7031 u110 110),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,⟨(R Z4167 u86 86),Z7821,(R Z4167 u86 86),(R Z4167 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4480 u107 107),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u91 Z1393 91),(R Z5406 u90 90),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u112 Z2499 112),Z6430,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3357,(R Z7364 u31 31),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z613 15),(R Z4696 u120 120),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1750,(R Z5677 u107 107),Z1750,Z1750⟩,⟨Z2716,(R Z6686 u64 64),Z2716,Z2716⟩,⟨Z3641,Z7504,Z3641,Z3641⟩⟩,⟨⟨Z930,(R (R Z5139 u86 86) u107 107),Z930,Z930⟩,⟨Z1954,(R (R Z5813 u107 107) u120 120),Z1954,Z1954⟩,⟨(R u57 Z2914 57),(R Z6931 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3837,(R Z7700 u31 31),Z3837,Z3837⟩⟩,⟨⟨Z1152,(R Z5277 u107 107),Z1152,Z1152⟩,⟨(R u106 (R u74 Z2178 74) 106),Z6061,(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨Z3100,(R Z7193 u31 31),Z3100,Z3100⟩,⟨Z4209,(R (R Z7850 u64 64) u110 110),Z4209,Z4209⟩⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u86 86),Z4532,(R (R Z277 u66 66) u86 86),(R (R Z277 u66 66) u86 86)⟩,⟨Z1475,Z5527,Z1475,Z1475⟩,⟨Z2560,(R Z6490 u64 64),Z2560,Z2560⟩,⟨Z3495,(R Z7425 u31 31),Z3495,Z3495⟩⟩,⟨⟨(R u78 Z692 78),Z4724,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1814,Z5701,Z1814,Z1814⟩,⟨(R u117 Z2740 117),Z6779,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3719,Z7586,Z3719,Z3719⟩⟩,⟨⟨(R u4 Z982 4),(R Z5170 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1995,Z5836,Z1995,Z1995⟩,⟨(R u121 Z2938 121),(R Z6973 u31 31),(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨Z3878,(R Z7753 u64 64),Z3878,Z3878⟩⟩,⟨⟨Z1181,(R Z5303 u120 120),Z1181,Z1181⟩,⟨(R (R Z2268 u42 42) u48 48),Z6193,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3178,Z7233,Z3178,Z3178⟩,(R Z4257 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30923 ok30923)
