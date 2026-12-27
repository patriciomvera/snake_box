import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s33166 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293529) (lf 140751448506424) (lf 90117)) (node (lf 2751782949) (lf 8855274920576303972398) (lf 2751782949) (lf 2751782949)) (node (lf 14564335817) (lf 1044959918857977888) (lf 14564335817) (lf 14564335817)) (node (lf 8523735143) (lf 936836693355659284) (lf 8523735143) (lf 8523735143))) (node (node (lf 1384581) (lf 837764097616855084) (lf 140753059315816) (lf 1384581)) (node (lf 34637904994319) (lf 9150548933142830039098) (lf 34637904994319) (lf 34637904994319)) (node (lf 1098997070428668052) (lf 17180680252) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2007157) (lf 999895884366217238) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 16912539726) (lf 12013723795) (lf 12013723795)) (node (lf 828761849185206420) (lf 138553766740064) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 140202699612375) (lf 936838891842076684) (lf 140202699612375) (lf 140202699612375)) (node (lf 1153060609606975708) (lf 8560036935707285307424) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 120957017735316) (lf 8412499018511429255212) (lf 120957017735316) (lf 120957017735316)) (node (lf 12819325103) (lf 124808529559566) (lf 12819325103) (lf 12819325103)) (node (lf 66528037642281) (lf 999889286759481358) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260709) (lf 936853187104063524) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1204359) (lf 3391845) (lf 140750776483900) (lf 1204359)) (node (lf 15637749925) (lf 1135039059170557998) (lf 15637749925) (lf 15637749925)) (node (lf 6241689613) (lf 140752723410980) (lf 6241689613) (lf 6241689613)) (node (lf 1657386792662171696) (lf 7010591491709087449108) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 13624254603) (lf 810743599364210734) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651750) (lf 1135032462905999418) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804250415255) (lf 1044959921273897028) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147495) (lf 936856484699471894) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256777027746147745798) (lf 138553095921754) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12013854871) (lf 9372026978707803340900) (lf 12013854871) (lf 12013854871)) (node (lf 1892579) (lf 1153025967607234572) (lf 1892579) (lf 1892579)) (node (lf 9445881521099197104318) (lf 1044923081459990560) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1288063580436086798) (lf 8412553061706957799468) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 17248493729) (lf 1022435872601735188) (lf 17248493729) (lf 17248493729)) (node (lf 9150666052579048063176) (lf 8560081961807954444302) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3260721) (lf 999895885439959078) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1351813) (lf 3506539) (lf 8560181067388035842110) (lf 1351813)) (node (lf 11745452171) (lf 963869282746941492) (lf 11745452171) (lf 11745452171)) (node (lf 6107619411) (lf 124808529838128) (lf 6107619411) (lf 6107619411)) (node (lf 9445818464107210014928) (lf 1044949472692207636) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5301739535) (lf 837768495663366196) (lf 5301739535) (lf 5301739535)) (node (lf 16174686383) (lf 16912220238) (lf 16174686383) (lf 16174686383)) (node (lf 66526963769417) (lf 17181573219) (lf 66526963769417) (lf 66526963769417)) (node (lf 66527500640313) (lf 999887088541499418) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805780631) (lf 1035953265466703879) (lf 10805780631) (lf 10805780631)) (node (lf 1515701) (lf 1022399588180606988) (lf 1515701) (lf 1515701)) (node (lf 9003056068993060733092) (lf 6051207674188580175886) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3514795) (lf 990906277968969760) (lf 3514795) (lf 3514795))) (node (node (lf 1351717) (lf 8412697176895033917484) (lf 1351717) (lf 1351717)) (node (lf 11953940559313576148996) (lf 1044959918186889238) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1941731) (lf 8560145012202737745934) (lf 1941731) (lf 1941731)) (node (lf 3522875) (lf 8560118009296671146032) (lf 3522875) (lf 3522875)))) (node (node (node (lf 204805) (lf 3449251) (lf 972891881875374148) (lf 204805)) (node (lf 97318390292621) (lf 8855473082258443518004) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832787653) (lf 140754334187576) (lf 14832787653) (lf 14832787653)) (node (lf 2023669) (lf 7969714098252183502870) (lf 2023669) (lf 2023669))) (node (node (lf 11879456911) (lf 102263507648570) (lf 11879456911) (lf 11879456911)) (node (lf 1466515) (lf 1144052858179534934) (lf 1466515) (lf 1466515)) (node (lf 12765696388745191309338) (lf 936826797213990924) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 9445854497302812360920) (lf 122059750588442) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12550627467) (lf 138554572333168) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124557991190806554) (lf 140752723214348) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076870067985174806694) (lf 1153006176531857422) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277077) (lf 7010555471708161441828) (lf 3277077) (lf 3277077))) (node (node (lf 8412526040113757855876) (lf 9150620983040286703660) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1035945575462789254) (lf 140752723329050) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7584194605) (lf 999920073085517838) (lf 7584194605) (lf 7584194605)) (node (lf 3375437) (lf 1153040263674527792) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 548871) (lf 3440987) (lf 882809985133166652) (lf 548871)) (node (lf 3288670245) (lf 1035923578652573742) (lf 3288670245) (lf 3288670245)) (node (lf 1663051) (lf 1022413883442593828) (lf 1663051) (lf 1663051)) (node (lf 8523735087) (lf 1153009475469443092) (lf 8523735087) (lf 8523735087))) (node (node (lf 1646737) (lf 981879285692973100) (lf 1153049062720471132) (lf 1646737)) (node (lf 97318524510375) (lf 8855419042361449857082) (lf 97318524510375) (lf 97318524510375)) (node (lf 48934106587207) (lf 1022424880303865918) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980582645) (lf 7969822184643240591382) (lf 16980582645) (lf 16980582645))) (node (node (lf 7748434236364146507923) (lf 1026938371710943318) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098977826827436180) (lf 138553900974176) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 17047478490) (lf 7010555458514021908492) (lf 17047478490) (lf 17047478490)) (node (lf 1720444884832141422) (lf 999895885037305888) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 2214813719) (lf 9371729710346070769708) (lf 2214813719) (lf 2214813719)) (node (lf 17114325167) (lf 1044959917650018318) (lf 17114325167) (lf 17114325167)) (node (lf 132506789404901) (lf 7305658328797149446158) (lf 132506789404901) (lf 132506789404901)) (node (lf 3211559) (lf 8560145024297365651492) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335435) (lf 3359079) (lf 127557308317756) (lf 1335435)) (node (lf 8560118009301034123428) (lf 837768493180338228) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 61028197523471) (lf 91266109374502) (lf 61028197523471) (lf 61028197523471)) (node (lf 141303419363537) (lf 1153022669609173012) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 11476885643) (lf 95666437881902) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 1135033562417643578) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609976533143) (lf 1022438074980466758) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986798679) (lf 1153030366324899862) (lf 7986798679) (lf 7986798679))) (node (node (lf 1253401) (lf 125351037239303) (lf 1253401) (lf 1253401)) (node (lf 16577257623) (lf 9150666050922397696102) (lf 16577257623) (lf 16577257623)) (node (lf 57731139018789) (lf 999917873928011788) (lf 57731139018789) (lf 57731139018789)) (node (lf 17249067257) (lf 999903581618815008) (lf 17249067257) (lf 17249067257))) (node (node (lf 1297089471455625232) (lf 1135009372221947948) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 140750240546976) (lf 1022401787874983958) (lf 140750240546976) (lf 140750240546976)) (node (lf 9150666052579047833768) (lf 7969822180245194080270) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3473717) (lf 1153022670817132582) (lf 3473717) (lf 3473717)))) (node (node (node (lf 188423) (lf 3408241) (lf 1044949475510779966) (lf 188423)) (node (lf 1417261) (lf 9150566944242804670516) (lf 1417261) (lf 1417261)) (node (lf 1761491) (lf 140749300326448) (lf 1761491) (lf 1761491)) (node (lf 9445818464106941382832) (lf 140752387735572) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 79174434898054) (lf 98964972765236) (lf 79174434898054) (lf 79174434898054)) (node (lf 132503030833297) (lf 1117024657037197390) (lf 132503030833297) (lf 132503030833297)) (node (lf 12691900407449987383320) (lf 124809469689944) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 141303956300009) (lf 1153012774407028762) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12416393365) (lf 1117018059967332359) (lf 12416393365) (lf 12416393365)) (node (lf 1515673) (lf 1022408384273760268) (lf 1515673) (lf 1515673)) (node (lf 108203214782563847118798918) (lf 7010438366023221690382) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227913) (lf 8117540257918819696672) (lf 3227913) (lf 3227913))) (node (node (lf 88255274378863047984037892) (lf 9371927868729675431980) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026930679425286276) (lf 1022407285701640218) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958115) (lf 1153029266276384782) (lf 1958115) (lf 1958115)) (node (lf 3547567) (lf 122057602334768) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598033) (lf 3219847) (lf 1153040265016705092) (lf 598033)) (node (lf 130304007577741) (lf 9150666023434607001652) (lf 130304007577741) (lf 130304007577741)) (node (lf 16443482329) (lf 108858295500860) (lf 16443482329) (lf 16443482329)) (node (lf 2007219) (lf 6789140491931134230550) (lf 2007219) (lf 2007219))) (node (node (lf 14026940557) (lf 138550948438074) (lf 14026940557) (lf 14026940557)) (node (lf 31339638579237) (lf 1135032465053483098) (lf 31339638579237) (lf 31339638579237)) (node (lf 122610245001371) (lf 6493920523659648335884) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445854497302006923448) (lf 1153049058291286042) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10805797013) (lf 1144046255808168048) (lf 10805797013) (lf 10805797013)) (node (lf 1126004372998013082) (lf 1022401787338113038) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 57731273498697) (lf 720654009731645454) (lf 57731273498697) (lf 57731273498697)) (node (lf 3211543) (lf 828752495416639524) (lf 3211543) (lf 3211543))) (node (node (lf 10847144904496058220550) (lf 1135039059036340268) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5973286983) (lf 1022413883174158368) (lf 5973286983) (lf 5973286983)) (node (lf 16175177957) (lf 140752387686414) (lf 16175177957) (lf 16175177957)) (node (lf 3408207) (lf 855785088431390776) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 122058541875260) (lf 548883)) (node (lf 7046832169) (lf 1135024765519183918) (lf 7046832169) (lf 7046832169)) (node (lf 6107553867) (lf 1022421580024102948) (lf 6107553867) (lf 6107553867)) (node (lf 16175194287) (lf 8117306064141126238228) (lf 16175194287) (lf 16175194287))) (node (node (lf 7379454317793767374980) (lf 1026915279751708679) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 131403519221927) (lf 1035930175722487866) (lf 131403519221927) (lf 131403519221927)) (node (lf 12618104419557713690646) (lf 138003609010238) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16980549861) (lf 122055857504278) (lf 16980549861) (lf 16980549861))) (node (node (lf 1243022086067363844) (lf 138552827486294) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 12416606359) (lf 138555109081184) (lf 12416606359) (lf 12416606359)) (node (lf 1585320401323098144) (lf 1153018271025725452) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 14093884496544902529086) (lf 7969822190140798730272) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4228128791) (lf 8412526040109193527340) (lf 4228128791) (lf 4228128791)) (node (lf 12819308721) (lf 1022407285298987028) (lf 12819308721) (lf 12819308721)) (node (lf 132506789404873) (lf 999890386271125518) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440941) (lf 990906278237405220) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597603) (lf 3506535) (lf 122060555386940) (lf 1597603)) (node (lf 3959808043) (lf 1135009372758818868) (lf 3959808043) (lf 3959808043)) (node (lf 12322920480632667160590) (lf 1022438072832983078) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 132507057856721) (lf 1044916484390223892) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9887652990688889487364) (lf 1080959577006932014) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11215841098488869093392) (lf 9372026955618059157562) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8191327264458147414166) (lf 140754334302278) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2040055) (lf 140751448227862) (lf 2040055) (lf 2040055))) (node (node (lf 5972893719) (lf 126452897726560) (lf 5972893719) (lf 5972893719)) (node (lf 1107986675349635222) (lf 9372063008604333998182) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 130307766132901) (lf 5903624714399380570126) (lf 130307766132901) (lf 130307766132901)) (node (lf 17249018097) (lf 936856485370560544) (lf 17249018097) (lf 17249018097))) (node (node (lf 2886000675) (lf 1026915279751987244) (lf 2886000675) (lf 2886000675)) (node (lf 4765294659) (lf 82470016352278) (lf 4765294659) (lf 4765294659)) (node (lf 1007727) (lf 114358739238926) (lf 1007727) (lf 1007727)) (node (lf 3277113) (lf 122059750686758) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1237127) (lf 3359091) (lf 8560262132181328658494) (lf 1237127)) (node (lf 33538393350181) (lf 1116991671688233012) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698602707) (lf 124806918275128) (lf 14698602707) (lf 14698602707)) (node (lf 958515) (lf 936833394954944534) (lf 958515) (lf 958515))) (node (node (lf 1140973581) (lf 1116991672560844852) (lf 1140973581) (lf 1140973581)) (node (lf 1466419) (lf 139654889193550) (lf 1466419) (lf 1466419)) (node (lf 136903762043081) (lf 1044959922884509788) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775325369) (lf 1153022670011826202) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14564139161) (lf 1144039658738401380) (lf 14564139161) (lf 14564139161)) (node (lf 16711622825) (lf 1022421578413490188) (lf 16711622825) (lf 16711622825)) (node (lf 131407277777063) (lf 8117243010447808053262) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195149) (lf 1153042461624074272) (lf 3195149) (lf 3195149))) (node (node (lf 125905692565667) (lf 138550008610860) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687948871) (lf 1022421579353014298) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859787) (lf 972891878251495438) (lf 1859787) (lf 1859787)) (node (lf 3260741) (lf 8117423173124600873008) (lf 3260741) (lf 3260741)))) (node (node (node (lf 79791760605869320014184452) (lf 3408255) (lf 990910679236706392) (lf 79791760605869320014184452)) (node (lf 8707655931444491223180) (lf 9372062981116543303732) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16443449493) (lf 124809065988156) (lf 16443449493) (lf 16443449493)) (node (lf 2023603) (lf 8560027923010472411158) (lf 2023603) (lf 2023603))) (node (node (lf 7674638256168252850316) (lf 8926265422) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 33538930286613) (lf 1135039062123348058) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224362949183415074970) (lf 1153003977374351372) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1007675) (lf 738678303845810208) (lf 1007675) (lf 1007675))) (node (node (lf 14832328853) (lf 138555109204088) (lf 14832328853) (lf 14832328853)) (node (lf 1423171021246464044) (lf 1022413881966198798) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 62129454243881) (lf 8117288046444081840142) (lf 62129454243881) (lf 62129454243881)) (node (lf 3490079) (lf 8560118002699601379364) (lf 3490079) (lf 3490079))) (node (node (lf 11745435815) (lf 1144052855360962604) (lf 11745435815) (lf 11745435815)) (node (lf 7047159881) (lf 1022421579755667488) (lf 7047159881) (lf 7047159881)) (node (lf 15906676909) (lf 936831195797438484) (lf 15906676909) (lf 15906676909)) (node (lf 3342675) (lf 1044936275599523896) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 122058944577596) (lf 1204357)) (node (lf 12416524455) (lf 138550142828590) (lf 12416524455) (lf 12416524455)) (node (lf 119860392116362) (lf 1022435873675477028) (lf 119860392116362) (lf 119860392116362)) (node (lf 1144046262788341934) (lf 6789194534027151147028) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1812062219) (lf 1116987273641295879) (lf 1812062219) (lf 1812062219)) (node (lf 96218744414351) (lf 1144016568389992506) (lf 96218744414351) (lf 96218744414351)) (node (lf 122610110881991) (lf 124808530001988) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443547829) (lf 8117423158830949711894) (lf 16443547829) (lf 16443547829))) (node (node (lf 12147957909) (lf 1026940570868416602) (lf 12147957909) (lf 12147957909)) (node (lf 12416508055) (lf 1135033565236215908) (lf 12416508055) (lf 12416508055)) (node (lf 843875) (lf 122055186415628) (lf 843875) (lf 843875)) (node (lf 141304358887615) (lf 114359947198496) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 4228079631) (lf 1135006073687015468) (lf 4228079631) (lf 4228079631)) (node (lf 17248542897) (lf 124804502355988) (lf 17248542897) (lf 17248542897)) (node (lf 136904835899593) (lf 936845489046159374) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457327) (lf 999920074561912868) (lf 3457327) (lf 3457327)))) (node (node (node (lf 303109) (lf 3359083) (lf 140753058463804) (lf 303109)) (node (lf 12550774955) (lf 1080962874132250676) (lf 12550774955) (lf 12550774955)) (node (lf 16107839632) (lf 1022418282294476848) (lf 16107839632) (lf 16107839632)) (node (lf 141303419314385) (lf 999903580813508628) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 11611021453) (lf 138550143131694) (lf 11611021453) (lf 11611021453)) (node (lf 11879702701) (lf 138552827101262) (lf 11879702701) (lf 11879702701)) (node (lf 9076798001593970114710) (lf 15235530960) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 140752387751958) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825475609) (lf 16912220165) (lf 3825475609) (lf 3825475609)) (node (lf 66524279119913) (lf 1144052859924365424) (lf 66524279119913) (lf 66524279119913)) (node (lf 134705543946405) (lf 999880490666328078) (lf 134705543946405) (lf 134705543946405)) (node (lf 3227907) (lf 936857584882204704) (lf 3227907) (lf 3227907))) (node (node (lf 11476983971) (lf 963864884700430380) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 1022435872735952918) (lf 13624729795) (lf 13624729795)) (node (lf 811051) (lf 936853185627668494) (lf 811051) (lf 811051)) (node (lf 3391803) (lf 140752387883046) (lf 3391803) (lf 3391803)))) (node (node (node (lf 139271) (lf 3252619) (lf 1153042463637340222) (lf 139271)) (node (lf 33538124849165) (lf 8855464075059188760628) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698569875) (lf 1022435875017654328) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 6493974572352735019030) (lf 811091) (lf 811091))) (node (node (lf 3288473613) (lf 138550545784884) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 1144031961552781398) (lf 12148170915) (lf 12148170915)) (node (lf 1117012018962432152) (lf 17181728990) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 141303956185305) (lf 7969849208440028119066) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3959644171) (lf 1117024658043895920) (lf 3959644171) (lf 3959644171)) (node (lf 94905178124558541550665770) (lf 1022435872064864268) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076870068535266394310) (lf 5903651735997144842254) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162383) (lf 747687702123823140) (lf 3162383) (lf 3162383))) (node (node (lf 6641602578041397330052) (lf 9150611975841031946284) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023044291) (lf 1022438072027676698) (lf 127008023044291) (lf 127008023044291)) (node (lf 9224444023323630321834) (lf 140751448162318) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3211591) (lf 1153030368069730352) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1384583) (lf 3539327) (lf 122060556337244) (lf 1384583)) (node (lf 1433647) (lf 1116994970222968890) (lf 1433647) (lf 1433647)) (node (lf 16443285653) (lf 15235530812) (lf 16443285653) (lf 16443285653)) (node (lf 1859795) (lf 999890386807996438) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 131950321729614) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025196665124454420) (lf 1144052858447970394) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16980353243) (lf 1153009474932572172) (lf 16980353243) (lf 16980353243)) (node (lf 2056379) (lf 8560027928508030550048) (lf 2056379) (lf 2056379))) (node (node (lf 14832377997) (lf 139654889250942) (lf 14832377997) (lf 14832377997)) (node (lf 8523341883) (lf 1022421578547707918) (lf 8523341883) (lf 8523341883)) (node (lf 62129454227529) (lf 738668408241160206) (lf 62129454227529) (lf 62129454227529)) (node (lf 3277089) (lf 114360215633956) (lf 3277089) (lf 3277089))) (node (node (lf 15503515811) (lf 837765193437495342) (lf 15503515811) (lf 15503515811)) (node (lf 15638012103) (lf 1022435873407041568) (lf 15638012103) (lf 15638012103)) (node (lf 7584211047) (lf 1153006176934510612) (lf 7584211047) (lf 7584211047)) (node (lf 3178841) (lf 1153025970560024632) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 90119) (lf 3342681) (lf 1153040264211398712) (lf 90119)) (node (lf 3288670247) (lf 9150422825756193669166) (lf 3288670247) (lf 3288670247)) (node (lf 15638077641) (lf 140752723378208) (lf 15638077641) (lf 15638077641)) (node (lf 7449927759) (lf 7969714097152671875092) (lf 7449927759) (lf 7449927759))) (node (node (lf 1646725) (lf 837764092583575559) (lf 1153042465382170712) (lf 1646725)) (node (lf 34637770711055) (lf 1135024766324490298) (lf 34637770711055) (lf 34637770711055)) (node (lf 1098999269451923604) (lf 17181728828) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8121131109) (lf 1153018271696814102) (lf 8121131109) (lf 8121131109))) (node (node (lf 14161207443) (lf 139647037456462) (lf 14161207443) (lf 14161207443)) (node (lf 1098979476296319140) (lf 1144039658134208608) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 139652943790294) (lf 999889286625263628) (lf 139652943790294) (lf 139652943790294)) (node (lf 1153060609606910172) (lf 1153012774809681952) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 120957017735308) (lf 8855220876281263800364) (lf 120957017735308) (lf 120957017735308)) (node (lf 17114325179) (lf 1022435872199081998) (lf 17114325179) (lf 17114325179)) (node (lf 108807456308923179341512744) (lf 8560027918612425900046) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309861) (lf 7969849213937586257956) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335431) (lf 3424613) (lf 118761215164476) (lf 1335431)) (node (lf 12416589993) (lf 1135043457217134638) (lf 12416589993) (lf 12416589993)) (node (lf 1495254456089526340) (lf 140754334023716) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 1657386792527921200) (lf 936849887495389204) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 10403045515) (lf 95666571952174) (lf 10403045515) (lf 10403045515)) (node (lf 8781442908838841073806) (lf 9371972912422530613306) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609976631447) (lf 140752723673156) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147479) (lf 999906879482658838) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429659287) (lf 138553095569415) (lf 14429659287) (lf 14429659287)) (node (lf 12819161239) (lf 1135043460841013348) (lf 12819161239) (lf 12819161239)) (node (lf 1859779) (lf 122059750473740) (lf 1859779) (lf 1859779)) (node (lf 9408965512754617893054) (lf 140748226265120) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1318945) (lf 8486340038001930223660) (lf 1318945) (lf 1318945)) (node (lf 17248428193) (lf 1044959918052671508) (lf 17248428193) (lf 17248428193)) (node (lf 9150666052579048063144) (lf 1153018271159943182) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3309873) (lf 8560081975002093977638) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1613957) (lf 3539307) (lf 972891881472720958) (lf 1613957)) (node (lf 12550758563) (lf 1135024765921837108) (lf 12550758563) (lf 12550758563)) (node (lf 6107586627) (lf 1022438073504071728) (lf 6107586627) (lf 6107586627)) (node (lf 9445818464107210014896) (lf 140751448211476) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 5301985295) (lf 98965106835508) (lf 5301985295) (lf 5301985295)) (node (lf 11879686313) (lf 138553766740046) (lf 11879686313) (lf 11879686313)) (node (lf 66526963769369) (lf 17181728976) (lf 66526963769369) (lf 66526963769369)) (node (lf 13872496543863466164312) (lf 1153009475872096282) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12416393367) (lf 1035953267681312868) (lf 12416393367) (lf 12416393367)) (node (lf 12416622745) (lf 1022401787203895308) (lf 12416622745) (lf 12416622745)) (node (lf 9003074083391570215076) (lf 6493929531958414721038) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3383707) (lf 122059750637600) (lf 3383707) (lf 3383707))) (node (node (lf 55528894275619) (lf 8855419034664868462636) (lf 55528894275619) (lf 55528894275619)) (node (lf 13490495683) (lf 140752723296278) (lf 13490495683) (lf 13490495683)) (node (lf 2056429) (lf 1153025967741452302) (lf 2056429) (lf 2056429)) (node (lf 3244349) (lf 1153022671488221232) (lf 3244349) (lf 3244349)))) (node (node (node (lf 335877) (lf 3473785) (lf 122059750932548) (lf 335877)) (node (lf 95119232770189) (lf 9150620987438333214772) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832787605) (lf 104460248924220) (lf 14832787605) (lf 14832787605)) (node (lf 2056437) (lf 999887088273063958) (lf 2056437) (lf 2056437))) (node (node (lf 14026940559) (lf 1026922978548154426) (lf 14026940559) (lf 14026940559)) (node (lf 12550824099) (lf 1117012562409160794) (lf 12550824099) (lf 12550824099)) (node (lf 12765696388194831515674) (lf 999877191997177868) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9445854497302812360888) (lf 140751448260634) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14698111115) (lf 1144046255204073477) (lf 14698111115) (lf 14698111115)) (node (lf 105015911211163) (lf 140754333827084) (lf 105015911211163) (lf 105015911211163)) (node (lf 1908841) (lf 6051252710184853962766) (lf 1908841) (lf 1908841)) (node (lf 3293461) (lf 999895885305741348) (lf 3293461) (lf 3293461))) (node (node (lf 1368103) (lf 1135033561478119468) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 140754333941786) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 893029) (lf 8560280120191559106574) (lf 893029) (lf 893029)) (node (lf 3457357) (lf 1153042462697816112) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 155659) (lf 3473755) (lf 114361960480828) (lf 155659)) (node (lf 3825541157) (lf 1080959575597367342) (lf 3825541157) (lf 3825541157)) (node (lf 647243) (lf 1022418281489170468) (lf 647243) (lf 647243)) (node (lf 7449731119) (lf 6493992585651732906004) (lf 7449731119) (lf 7449731119))) (node (node (lf 1384601) (lf 981879282806915079) (lf 140753059430504) (lf 1384601)) (node (lf 97318524510351) (lf 9150566947541339553850) (lf 97318524510351) (lf 97318524510351)) (node (lf 48934106488855) (lf 114361960783934) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114405) (lf 999900282412793878) (lf 16712114405) (lf 16712114405))) (node (node (lf 1220629) (lf 1026938371845161046) (lf 1220629) (lf 1220629)) (node (lf 1098979476296204436) (lf 1117024657037197408) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 17047478486) (lf 936845488911941644) (lf 17047478486) (lf 17047478486)) (node (lf 14093884496544902529086) (lf 1153018272367902752) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214813711) (lf 6862999537914772619308) (lf 2214813711) (lf 2214813711)) (node (lf 12819325103) (lf 140752723230734) (lf 12819325103) (lf 12819325103)) (node (lf 136904835916005) (lf 936839991487938574) (lf 136904835916005) (lf 136904835916005)) (node (lf 3227943) (lf 1153025969217847332) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597579) (lf 3408231) (lf 17181573180) (lf 1597579)) (node (lf 1400875) (lf 8412553066105004310580) (lf 1400875) (lf 1400875)) (node (lf 1504262753983479878) (lf 1022424878693253158) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 141303419363505) (lf 855765297222090772) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 13624369291) (lf 95666572099630) (lf 13624369291) (lf 13624369291)) (node (lf 1450033) (lf 9371981919621785370682) (lf 1450033) (lf 1450033)) (node (lf 135804653068439) (lf 124809469542470) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114800375) (lf 972891878788366358) (lf 17114800375) (lf 17114800375))) (node (node (lf 1677910037) (lf 125353386082400) (lf 1677910037) (lf 1677910037)) (node (lf 855785096216887446) (lf 1135039062928654438) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 107598678076773038304280644) (lf 1153040261258608652) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 17249067249) (lf 8560145022098342395936) (lf 17249067249) (lf 17249067249))) (node (node (lf 1319065) (lf 9371783753541599313964) (lf 1319065) (lf 1319065)) (node (lf 140750240481440) (lf 1022405086409916438) (lf 140750240481440) (lf 140750240481440)) (node (lf 9150666052578913616040) (lf 999900281875922958) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3178809) (lf 140748628918310) (lf 3178809) (lf 3178809)))) (node (node (node (lf 319495) (lf 3441009) (lf 140751448555582) (lf 319495)) (node (lf 26941055131661) (lf 1135026964945125428) (lf 26941055131661) (lf 26941055131661)) (node (lf 1794259) (lf 140752723509296) (lf 1794259) (lf 1794259)) (node (lf 9445818463007429755056) (lf 1153049057888632852) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 95667176464518) (lf 1026919680013271092) (lf 95667176464518) (lf 95667176464518)) (node (lf 16174686377) (lf 138554572144718) (lf 16174686377) (lf 16174686377)) (node (lf 14564384969) (lf 1044959922616074328) (lf 14564384969) (lf 14564384969)) (node (lf 141303956299993) (lf 936845489851465754) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 14563877013) (lf 138553767010404) (lf 14563877013) (lf 14563877013)) (node (lf 2039993) (lf 1022413881831981068) (lf 2039993) (lf 2039993)) (node (lf 108203214782563847118798886) (lf 7305586271203111387150) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260681) (lf 999917875270189088) (lf 3260681) (lf 3260681))) (node (node (lf 88255274414891845003001860) (lf 1026915279752134700) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 1022418280818081818) (lf 1630279) (lf 1630279)) (node (lf 2056431) (lf 936857583674245134) (lf 2056431) (lf 2056431)) (node (lf 3178821) (lf 1044931877553012784) (lf 3178821) (lf 3178821)))) (node (node (node (lf 335897) (lf 3416479) (lf 140752388128836) (lf 335897)) (node (lf 130303739076749) (lf 1135039059573211188) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832836757) (lf 13959454780) (lf 14832836757) (lf 14832836757)) (node (lf 2056439) (lf 738672806287671318) (lf 2056439) (lf 2056439))) (node (node (lf 11879587985) (lf 138550948454458) (lf 11879587985) (lf 11879587985)) (node (lf 33538661834773) (lf 9371972930014716657754) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224371956933029675210) (lf 666609714691473420) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445854496202495295672) (lf 6125057710773940551712) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10805797005) (lf 138555109081093) (lf 10805797005) (lf 10805797005)) (node (lf 1126002723126591642) (lf 1022405085873045518) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 57731273498665) (lf 7010483402019495477262) (lf 57731273498665) (lf 57731273498665)) (node (lf 3227927) (lf 7010591500505180471332) (lf 3227927) (lf 3227927))) (node (node (lf 10847144907794660253702) (lf 9372026947921477763116) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7047028807) (lf 1022418281220735008) (lf 7047028807) (lf 7047028807)) (node (lf 16980517101) (lf 1153049057485979662) (lf 16980517101) (lf 16980517101)) (node (lf 3440975) (lf 114361557811256) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 548899) (lf 3375457) (lf 1044939574134423612) (lf 548899)) (node (lf 7046897705) (lf 1135026964542472238) (lf 7046897705) (lf 7046897705)) (node (lf 6107521091) (lf 1022424878559035428) (lf 6107521091) (lf 6107521091)) (node (lf 17114718439) (lf 8560027921910960783380) (lf 17114718439) (lf 17114718439))) (node (node (lf 1138699) (lf 1035922479140667399) (lf 1138699) (lf 1138699)) (node (lf 105015240155279) (lf 1080966172667281466) (lf 105015240155279) (lf 105015240155279)) (node (lf 12618104419007622332438) (lf 1044959920871243838) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2072821) (lf 140747555176470) (lf 2072821) (lf 2072821))) (node (node (lf 12147925139) (lf 138552827502678) (lf 12147925139) (lf 12147925139)) (node (lf 12819308711) (lf 1144050653250650208) (lf 12819308711) (lf 12819308711)) (node (lf 193520556802080) (lf 1153022669072302092) (lf 193520556802080) (lf 193520556802080)) (node (lf 141304358953183) (lf 999900283083882528) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 4228128783) (lf 8486313016404165951532) (lf 4228128783) (lf 4228128783)) (node (lf 12819308705) (lf 1022413882368851988) (lf 12819308705) (lf 12819308705)) (node (lf 136905372803301) (lf 1153012773601722382) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457325) (lf 1044949473765949476) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7158066364012550996100) (lf 3211625) (lf 140752253059132) (lf 7158066364012550996100)) (node (lf 3959775243) (lf 9371783757939645825076) (lf 3959775243) (lf 3959775243)) (node (lf 16107839688) (lf 1044959919260631078) (lf 16107839688) (lf 16107839688)) (node (lf 132507057856689) (lf 140747420958740) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9731940491) (lf 1080959577141149742) (lf 9731940491) (lf 9731940491)) (node (lf 91882494582086001678942224) (lf 1135043458022441018) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076798002144061571222) (lf 124809066971224) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783975) (lf 1153040261929697302) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214797333) (lf 131950321729632) (lf 2214797333) (lf 2214797333)) (node (lf 1107989974287171734) (lf 1144052859253276774) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 134705812644037) (lf 7010429358823966933006) (lf 134705812644037) (lf 134705812644037)) (node (lf 1157564759124410608) (lf 999906880153747488) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 11208532131) (lf 1116987273641574444) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 1022424877619511318) (lf 13356277955) (lf 13356277955)) (node (lf 909387) (lf 972855590743670798) (lf 909387) (lf 909387)) (node (lf 3309881) (lf 1044949473900167206) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1368199) (lf 3391859) (lf 1153040264614051902) (lf 1368199)) (node (lf 26941055082509) (lf 138550545481780) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134467) (lf 1022424879901212728) (lf 14430134467) (lf 14430134467)) (node (lf 974947) (lf 7969687076654419230742) (lf 974947) (lf 974947))) (node (node (lf 2214731791) (lf 1116991671687872519) (lf 2214731791) (lf 2214731791)) (node (lf 3959857203) (lf 1135026967226826838) (lf 3959857203) (lf 3959857203)) (node (lf 136903762043033) (lf 140752723869788) (lf 136903762043033) (lf 136903762043033)) (node (lf 141303956283625) (lf 855768595756974106) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 7969822190145161576596) (lf 138553901228134) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16711622809) (lf 1022424876948422668) (lf 16711622809) (lf 16711622809)) (node (lf 128108608413863) (lf 999881590177972238) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244301) (lf 1044957170078908448) (lf 3244301) (lf 3244301))) (node (node (lf 99517413531813) (lf 1144008871808598060) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821732469624815622) (lf 1022424877887946778) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859755) (lf 990906276761010190) (lf 1859755) (lf 1859755)) (node (lf 3293509) (lf 999903582692556848) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1106053) (lf 3441023) (lf 122060287901784) (lf 1106053)) (node (lf 1062946280693907596) (lf 1144052855897833524) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16443482309) (lf 120952923586620) (lf 16443482309) (lf 16443482309)) (node (lf 2056419) (lf 1153011674626949142) (lf 2056419) (lf 2056419))) (node (node (lf 1204243) (lf 9060483150) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 9372026973210245202010) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956382669815962) (lf 1153006176397639692) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072827) (lf 936838893184253984) (lf 2072827) (lf 2072827))) (node (node (lf 14832328845) (lf 1144050653720461432) (lf 14832328845) (lf 14832328845)) (node (lf 1564735) (lf 1022418280012775438) (lf 1564735) (lf 1564735)) (node (lf 66527500755017) (lf 999887087736193038) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178785) (lf 1153022670682914852) (lf 3178785) (lf 3178785))) (node (node (lf 15503532199) (lf 8412526041208705155118) (lf 15503532199) (lf 15503532199)) (node (lf 13490512069) (lf 1022424878290599968) (lf 13490512069) (lf 13490512069)) (node (lf 16980484269) (lf 999881590580625428) (lf 16980484269) (lf 16980484269)) (node (lf 3424599) (lf 140749836877880) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 140750642249788) (lf 1335429)) (node (lf 15637749927) (lf 1135032462100693038) (lf 15637749927) (lf 15637749927)) (node (lf 6241738821) (lf 1022438072698765348) (lf 6241738821) (lf 6241738821)) (node (lf 1974385) (lf 792714902304587796) (lf 1974385) (lf 1974385))) (node (node (lf 9597722763) (lf 138550008913964) (lf 9597722763) (lf 9597722763)) (node (lf 105015105872015) (lf 8486529196882861523002) (lf 105015105872015) (lf 105015105872015)) (node (lf 135804653084887) (lf 1022435875822960708) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007221) (lf 999903580947726358) (lf 2007221) (lf 2007221))) (node (node (lf 1253525) (lf 1035947769988956250) (lf 1253525) (lf 1253525)) (node (lf 16577405079) (lf 9371981942711529554020) (lf 16577405079) (lf 16577405079)) (node (lf 811075) (lf 140746884087820) (lf 811075) (lf 811075)) (node (lf 141304358756543) (lf 972865486348320800) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 4228046863) (lf 9371756731943835041836) (lf 4228046863) (lf 4228046863)) (node (lf 17248542881) (lf 1022421578950361108) (lf 17248542881) (lf 17248542881)) (node (lf 136904835899561) (lf 7969786151448175050766) (lf 136904835899561) (lf 136904835899561)) (node (lf 3506479) (lf 1153042461892509732) (lf 3506479) (lf 3506479)))) (node (node (node (lf 565253) (lf 3391851) (lf 936856487383826494) (lf 565253)) (node (lf 11611234443) (lf 1116991671688085556) (lf 11611234443) (lf 11611234443)) (node (lf 131955422724240) (lf 96763667513392) (lf 131955422724240) (lf 131955422724240)) (node (lf 141303419314353) (lf 1153025968144105492) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 774698310208405636) (lf 138550143148078) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132503030849709) (lf 1026940568519524430) (lf 132503030849709) (lf 132503030849709)) (node (lf 1777753) (lf 16846143696) (lf 1777753) (lf 1777753)) (node (lf 2023655) (lf 1153049058022850582) (lf 2023655) (lf 2023655))) (node (node (lf 5972959257) (lf 16912523360) (lf 5972959257) (lf 5972959257)) (node (lf 1405154423310975000) (lf 1144052860461236344) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 9003074085041039229124) (lf 1153002877996924942) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293443) (lf 8560181050895361425440) (lf 3293443) (lf 3293443))) (node (node (lf 12013854883) (lf 8412679162496524402732) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 1022438071759241238) (lf 14161600707) (lf 14161600707)) (node (lf 614443) (lf 7969849201842958352398) (lf 614443) (lf 614443)) (node (lf 3440955) (lf 1153049059096592422) (lf 3440955) (lf 3440955)))) (node (node (node (lf 204807) (lf 3375481) (lf 140752388079678) (lf 204807)) (node (lf 90673421238059478307651620) (lf 9150611980239078457396) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14832836819) (lf 1022438074040942648) (lf 14832836819) (lf 14832836819)) (node (lf 811059) (lf 6789122477532624715798) (lf 811059) (lf 811059))) (node (node (lf 3288604689) (lf 138550545121287) (lf 3288604689) (lf 3288604689)) (node (lf 12148170899) (lf 1135033564296691798) (lf 12148170899) (lf 12148170899)) (node (lf 1794139) (lf 17181925598) (lf 1794139) (lf 1794139)) (node (lf 141303956185273) (lf 999903581216161818) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6107389979) (lf 138554572144645) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 1022438071088152588) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076870068535266394278) (lf 7010456380421731205134) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178773) (lf 1153012775078117412) (lf 3178773) (lf 3178773))) (node (node (lf 8412490009117514285188) (lf 1135032461966475308) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 963880284776317062) (lf 124809469181978) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941613) (lf 8117540248023215046670) (lf 1941613) (lf 1941613)) (node (lf 3227975) (lf 122059750768688) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1646727) (lf 783720902088310828) (lf 1044956073788506204) (lf 1646727)) (node (lf 34637904994347) (lf 138550947987514) (lf 34637904994347) (lf 34637904994347)) (node (lf 1098999269854691524) (lf 16846143548) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1859763) (lf 1153012774138593302) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 131950455947342) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740197) (lf 1035953265466703968) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810651) (lf 738667308729532428) (lf 1810651) (lf 1810651)) (node (lf 141304224653533) (lf 1153011675298037792) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14832279693) (lf 139654889193479) (lf 14832279693) (lf 14832279693)) (node (lf 8523341871) (lf 1022424877082640398) (lf 8523341871) (lf 8523341871)) (node (lf 62129454227497) (lf 7010501416418004992014) (lf 62129454227497) (lf 62129454227497)) (node (lf 3178789) (lf 990882084149493796) (lf 3178789) (lf 3178789))) (node (node (lf 15503581351) (lf 8043618181331607306286) (lf 15503581351) (lf 15503581351)) (node (lf 14027399365) (lf 1022438072430329888) (lf 14027399365) (lf 14027399365)) (node (lf 8523751535) (lf 6051252713483388846100) (lf 8523751535) (lf 8523751535)) (node (lf 3211609) (lf 990906279579582520) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 155655) (lf 3359067) (lf 1153042463234687032) (lf 155655)) (node (lf 3825541159) (lf 1135009372356165678) (lf 3825541159) (lf 3825541159)) (node (lf 15638143177) (lf 140754333990944) (lf 15638143177) (lf 15638143177)) (node (lf 7449927727) (lf 8117288049742616723476) (lf 7449927727) (lf 7449927727))) (node (node (lf 1253521) (lf 94567060324396) (lf 140752388292696) (lf 1253521)) (node (lf 91277957943850287122169870) (lf 8412697184591615311930) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1098999269854576788) (lf 17180876860) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 8121131061) (lf 828744798835245078) (lf 8121131061) (lf 8121131061))) (node (node (lf 12013756563) (lf 981902375437156438) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296319124) (lf 1080990361923141728) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14967062742) (lf 1153011673955860492) (lf 14967062742) (lf 14967062742)) (node (lf 1139548161054703836) (lf 7010555469509138186272) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 120956615032972) (lf 9150368781461153497132) (lf 120956615032972) (lf 120956615032972)) (node (lf 1564847) (lf 1022438071222370318) (lf 1564847) (lf 1564847)) (node (lf 108807751456828358694338600) (lf 1153011674090078222) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326245) (lf 8117423166527531106340) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597575) (lf 3457381) (lf 120960238452796) (lf 1597575)) (node (lf 15637815465) (lf 9372062977818008420398) (lf 15637815465) (lf 15637815465)) (node (lf 1495254456089526284) (lf 1022413883576811558) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 141303419363561) (lf 8117396136133673811988) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 11476787339) (lf 963865986695086126) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651726) (lf 8855473085556978401338) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 118211661586583) (lf 124808530018374) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800679) (lf 936857584211116054) (lf 8523800679) (lf 8523800679))) (node (node (lf 14429642899) (lf 138553095938138) (lf 14429642899) (lf 14429642899)) (node (lf 16577454247) (lf 9372063007504822370404) (lf 16577454247) (lf 16577454247)) (node (lf 1859747) (lf 1044949472155336716) (lf 1859747) (lf 1859747)) (node (lf 17249067261) (lf 936853186835628064) (lf 17249067261) (lf 17249067261))) (node (node (lf 6509830169) (lf 8855274919476792344620) (lf 6509830169) (lf 6509830169)) (node (lf 104465954111648) (lf 140752723279892) (lf 104465954111648) (lf 104465954111648)) (node (lf 8855486620552901755048) (lf 7010591488410552565774) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3375413) (lf 1153018272770555942) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1105927) (lf 3285391) (lf 990906279982235710) (lf 1105927)) (node (lf 12550758539) (lf 8412697181293080428596) (lf 12550758539) (lf 12550758539)) (node (lf 6107586579) (lf 124809469362224) (lf 6107586579) (lf 6107586579)) (node (lf 8892402629997261095088) (lf 1153040261795479572) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 81605370723237347941498886) (lf 963869285229969460) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11879686289) (lf 1144039658134208590) (lf 11879686289) (lf 11879686289)) (node (lf 12691792317210438467608) (lf 17181925584) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 13872496543863466164280) (lf 8560027925209495666714) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14563877015) (lf 1080989263820882020) (lf 14563877015) (lf 14563877015)) (node (lf 16711622837) (lf 1022405085738827788) (lf 16711622837) (lf 16711622837)) (node (lf 1892455) (lf 6789077437138304417806) (lf 1892455) (lf 1892455)) (node (lf 3178761) (lf 1044949473497514016) (lf 3178761) (lf 3178761))) (node (node (lf 55528894341157) (lf 9150566939844758159404) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369543875) (lf 140754333909014) (lf 15369543875) (lf 15369543875)) (node (lf 1941707) (lf 936856484162600974) (lf 1941707) (lf 1941707)) (node (lf 3162431) (lf 855780690384879664) (lf 3162431) (lf 3162431)))) (node (node (node (lf 204817) (lf 3506553) (lf 1044949475913433156) (lf 204817)) (node (lf 97318390243469) (lf 1135033562014990388) (lf 97318390243469) (lf 97318390243469)) (node (lf 14161584277) (lf 107758783856700) (lf 14161584277) (lf 14161584277)) (node (lf 2007267) (lf 8560009908611962896406) (lf 2007267) (lf 2007267))) (node (node (lf 10805715085) (lf 1080966174076698682) (lf 10805715085) (lf 10805715085)) (node (lf 12550824083) (lf 138553095618650) (lf 12550824083) (lf 12550824083)) (node (lf 122610379350171) (lf 1152999579327774732) (lf 122610379350171) (lf 122610379350171)) (node (lf 9445854497302812229816) (lf 1153040262198132762) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14698373275) (lf 1144046255673950320) (lf 14698373275) (lf 14698373275)) (node (lf 1126004372998078634) (lf 1022398488803180558) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 62129454243941) (lf 6125039686479826386958) (lf 62129454243941) (lf 62129454243941)) (node (lf 3326229) (lf 8560081973902582349860) (lf 3326229) (lf 3326229))) (node (node (lf 10846892702916925472774) (lf 9371981911925203976236) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1646665) (lf 1022407286104293408) (lf 1646665) (lf 1646665)) (node (lf 7315693613) (lf 1153042460416114702) (lf 7315693613) (lf 7315693613)) (node (lf 3490125) (lf 140752387964976) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 286731) (lf 3490139) (lf 972881979022753852) (lf 286731)) (node (lf 7046766629) (lf 138550142681134) (lf 7046766629) (lf 7046766629)) (node (lf 614467) (lf 90166597746724) (lf 614467) (lf 614467)) (node (lf 16175194343) (lf 7010501419716539875348) (lf 16175194343) (lf 16175194343))) (node (node (lf 1646745) (lf 94564442800135) (lf 1646745) (lf 1646745)) (node (lf 105015240155303) (lf 1135026965347778618) (lf 105015240155303) (lf 105015240155303)) (node (lf 12618104419557713788998) (lf 124808529952830) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2040053) (lf 1153022669743390742) (lf 2040053) (lf 2040053))) (node (node (lf 1243006692703223812) (lf 1035945571099918422) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12819308723) (lf 138554572144736) (lf 12819308723) (lf 12819308723)) (node (lf 53332555800609) (lf 999895883695128588) (lf 53332555800609) (lf 53332555800609)) (node (lf 1720444884832141374) (lf 828750296393383968) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 4228128795) (lf 810742496161595436) (lf 4228128795) (lf 4228128795)) (node (lf 17114325179) (lf 140754333843470) (lf 17114325179) (lf 17114325179)) (node (lf 128108608659657) (lf 7969741115451901263886) (lf 128108608659657) (lf 128108608659657)) (node (lf 3309863) (lf 936856485638996004) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3424615) (lf 122060286918716) (lf 1335443)) (node (lf 3154485291) (lf 8855274923874838855732) (lf 3154485291) (lf 3154485291)) (node (lf 1504245711217672206) (lf 1022425978204897318) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 132507191877809) (lf 114359141892116) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7453250302387237781643) (lf 1026916381478387758) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688749) (lf 9150666026733141884986) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804116066455) (lf 1044959921408114758) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130791) (lf 990906277297881110) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214797335) (lf 126452763508832) (lf 2214797335) (lf 2214797335)) (node (lf 1107989974287270054) (lf 9372026979807314968678) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 107598678076773038304280612) (lf 140752387670028) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 17249050873) (lf 1153025968949411872) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319057) (lf 981879282807193644) (lf 1319057) (lf 1319057)) (node (lf 1153025970560958624) (lf 1022407285433204758) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 892971) (lf 1153022669206519822) (lf 892971) (lf 892971)) (node (lf 3211577) (lf 8117423167627042734118) (lf 3211577) (lf 3211577)))) (node (node (node (lf 581639) (lf 3457393) (lf 8117540274411494113342) (lf 581639)) (node (lf 33538124898341) (lf 1026919677798645812) (lf 33538124898341) (lf 33538124898341)) (node (lf 1728707) (lf 140754334122032) (lf 1728707) (lf 1728707)) (node (lf 974965) (lf 5903651740395191353366) (lf 974965) (lf 974965))) (node (node (lf 95667109314694) (lf 1026919677798285319) (lf 95667109314694) (lf 95667109314694)) (node (lf 16174686353) (lf 138555109081166) (lf 16174686353) (lf 16174686353)) (node (lf 16711885015) (lf 140752723837016) (lf 16711885015) (lf 16711885015)) (node (lf 141303956299961) (lf 1153018271965249562) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 12416458905) (lf 138553767026788) (lf 12416458905) (lf 12416458905)) (node (lf 16711622825) (lf 76972458213388) (lf 16711622825) (lf 16711622825)) (node (lf 108203214782563297027211302) (lf 936831195394785294) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3293449) (lf 1153040262600785952) (lf 3293449) (lf 3293449))) (node (node (lf 88255274414894044227608580) (lf 1080958476085887020) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 56630151028807) (lf 84669039607834) (lf 56630151028807) (lf 56630151028807)) (node (lf 1958091) (lf 8117459183229922230286) (lf 1958091) (lf 1958091)) (node (lf 3195205) (lf 140749300006960) (lf 3195205) (lf 3195205)))) (node (node (node (lf 598041) (lf 3359103) (lf 122059750948934) (lf 598041)) (node (lf 792728653582860428) (lf 9372026952319524274228) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16443449541) (lf 15235416124) (lf 16443449541) (lf 16443449541)) (node (lf 2023651) (lf 936838892513165334) (lf 2023651) (lf 2023651))) (node (node (lf 14027071633) (lf 117656670355534) (lf 14027071633) (lf 14027071633)) (node (lf 29140480991253) (lf 1135033564565127258) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956933029675162) (lf 936831195260567564) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1040507) (lf 6493992592248802672672) (lf 1040507) (lf 1040507))) (node (node (lf 14832378011) (lf 138555109187704) (lf 14832378011) (lf 14832378011)) (node (lf 9224227823600260169882) (lf 1022407284896333838) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66528037642343) (lf 936836692953006094) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326231) (lf 936849888569131044) (lf 3326231) (lf 3326231))) (node (node (lf 10847144907794593103878) (lf 1135043457082916908) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5973286981) (lf 87967574491168) (lf 5973286981) (lf 5973286981)) (node (lf 16175177901) (lf 6789077440436839301140) (lf 16175177901) (lf 16175177901)) (node (lf 3457359) (lf 990893079265771576) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 140750239547452) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 1080959575597514798) (lf 11342766245) (lf 11342766245)) (node (lf 14698504387) (lf 1022425978070679588) (lf 14698504387) (lf 14698504387)) (node (lf 16040911023) (lf 1153011674492731412) (lf 16040911023) (lf 16040911023))) (node (node (lf 1006739467) (lf 1080958477495304236) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221903) (lf 1116994970223116346) (lf 131403519221903) (lf 131403519221903)) (node (lf 122610110882003) (lf 140754334236734) (lf 122610110882003) (lf 122610110882003)) (node (lf 16980549813) (lf 936853186164539414) (lf 16980549813) (lf 16980549813))) (node (node (lf 1220755) (lf 119855693693018) (lf 1220755) (lf 1220755)) (node (lf 12819308695) (lf 139654889193568) (lf 12819308695) (lf 12819308695)) (node (lf 193520556769312) (lf 855760899175579660) (lf 193520556769312) (lf 193520556769312)) (node (lf 141304358953151) (lf 8560118000500578123808) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1812127759) (lf 8855247897879028072492) (lf 1812127759) (lf 1812127759)) (node (lf 17248542905) (lf 1022418280415428628) (lf 17248542905) (lf 17248542905)) (node (lf 132506789388489) (lf 7010555459613533536270) (lf 132506789388489) (lf 132506789388489)) (node (lf 3522861) (lf 140751448342564) (lf 3522861) (lf 3522861)))) (node (node (node (lf 106501) (lf 3309929) (lf 127558247841852) (lf 106501)) (node (lf 11745468587) (lf 981883680853704756) (lf 11745468587) (lf 11745468587)) (node (lf 14027391120) (lf 140752723427366) (lf 14027391120) (lf 14027391120)) (node (lf 141303419347121) (lf 936853186030321684) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 95117487743115) (lf 1116988374025961518) (lf 95117487743115) (lf 95117487743115)) (node (lf 11216124826914795094032) (lf 9372062984415078187066) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076770979996205891734) (lf 124809335406684) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783959) (lf 999920073622388758) (lf 17114783959) (lf 17114783959))) (node (node (lf 3825410069) (lf 131948912312327) (lf 3825410069) (lf 3825410069)) (node (lf 1107989973884518550) (lf 1135043461646319728) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 134705812644005) (lf 936830095883141134) (lf 134705812644005) (lf 134705812644005)) (node (lf 3162371) (lf 8560172043696106668064) (lf 3162371) (lf 3162371))) (node (node (lf 11476967587) (lf 138550008463404) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 1022425977131155478) (lf 13624713411) (lf 13624713411)) (node (lf 909355) (lf 122055320633358) (lf 909355) (lf 909355)) (node (lf 3326265) (lf 140751448358950) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1630343) (lf 3424627) (lf 999920076306743358) (lf 1630343)) (node (lf 33538393350157) (lf 1144013269855109172) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430134419) (lf 1022425979412856888) (lf 14430134419) (lf 14430134419)) (node (lf 974931) (lf 999883789738131478) (lf 974931) (lf 974931))) (node (node (lf 3288473615) (lf 1116991672695062580) (lf 3288473615) (lf 3288473615)) (node (lf 1482931) (lf 1117010363385905238) (lf 1482931) (lf 1482931)) (node (lf 16711885001) (lf 140754334482524) (lf 16711885001) (lf 16711885001)) (node (lf 141303956283609) (lf 140747823611930) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1269787) (lf 138553901244518) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 1022425976460066828) (lf 1531963) (lf 1531963)) (node (lf 131407143297191) (lf 8559964868217642598414) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260685) (lf 140752387833888) (lf 3260685) (lf 3260685))) (node (node (lf 125905692598437) (lf 8486529189186280128556) (lf 125905692598437) (lf 125905692598437)) (node (lf 118210990497987) (lf 124808529657882) (lf 118210990497987) (lf 118210990497987)) (node (lf 2056363) (lf 122059750490126) (lf 2056363) (lf 2056363)) (node (lf 3342661) (lf 1153025970023153712) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1187975) (lf 3473791) (lf 1044953874765250648) (lf 1187975)) (node (lf 1062944631225090188) (lf 1026922976333381690) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14832672917) (lf 124809334456380) (lf 14832672917) (lf 14832672917)) (node (lf 2056403) (lf 7305658333195195957270) (lf 2056403) (lf 2056403))) (node (node (lf 1543675923) (lf 125353386082382) (lf 1543675923) (lf 1543675923)) (node (lf 33538661720085) (lf 1135043460169924698) (lf 33538661720085) (lf 33538661720085)) (node (lf 1810525) (lf 936836692818788364) (lf 1810525) (lf 1810525)) (node (lf 2089211) (lf 8117306070738196004896) (lf 2089211) (lf 2089211))) (node (node (lf 10805747853) (lf 1144050653854679160) (lf 10805747853) (lf 10805747853)) (node (lf 4228341807) (lf 78071969841166) (lf 4228341807) (lf 4228341807)) (node (lf 66527500754985) (lf 8560009904213916385294) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211553) (lf 855774093315112996) (lf 3211553) (lf 3211553))) (node (node (lf 11745419427) (lf 9150395804158429397038) (lf 11745419427) (lf 11745419427)) (node (lf 14027399367) (lf 1022425977802244128) (lf 14027399367) (lf 14027399367)) (node (lf 1135039063399366828) (lf 1153003977911222292) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3473751) (lf 936853188446240824) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 114362497417276) (lf 1597573)) (node (lf 11879653541) (lf 1135033561612337198) (lf 11879653541) (lf 11879653541)) (node (lf 5033730061) (lf 124809469263908) (lf 5033730061) (lf 5033730061)) (node (lf 1657386792662171752) (lf 936845489448812564) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10403029131) (lf 138550008184839) (lf 10403029131) (lf 10403029131)) (node (lf 131403384938639) (lf 8855464078357723643962) (lf 131403384938639) (lf 131403384938639)) (node (lf 122610110881943) (lf 1022438074846249028) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023543) (lf 8560145016600784257046) (lf 2023543) (lf 2023543))) (node (node (lf 1482901) (lf 1080983766262743130) (lf 1482901) (lf 1482901)) (node (lf 12819259559) (lf 9150666049822886068324) (lf 12819259559) (lf 12819259559)) (node (lf 811043) (lf 936853185493450764) (lf 811043) (lf 811043)) (node (lf 9445881521099734106302) (lf 990879885126238240) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1288063580436119574) (lf 8043618180232095678508) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 12416589985) (lf 1022424877485293588) (lf 12416589985) (lf 12416589985)) (node (lf 136905372803273) (lf 8117360104038119899150) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211569) (lf 1153049058962374692) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1155205) (lf 3441003) (lf 999906882167013438) (lf 1155205)) (node (lf 11745452195) (lf 138550545334324) (lf 11745452195) (lf 11745452195)) (node (lf 131955422724240) (lf 124806381404208) (lf 131955422724240) (lf 131955422724240)) (node (lf 132506789224625) (lf 1153029266679037972) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1171471) (lf 1144009971790233646) (lf 1171471) (lf 1171471)) (node (lf 11879702697) (lf 138553095569486) (lf 11879702697) (lf 11879702697)) (node (lf 66526963769431) (lf 127558584238184) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023639) (lf 7010483408616565243930) (lf 2023639) (lf 2023639))) (node (node (lf 5973155865) (lf 16912539744) (lf 5973155865) (lf 5973155865)) (node (lf 1405189058262794264) (lf 16845135932) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 9003074085041039229092) (lf 5682272792713718054926) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326211) (lf 1153030366995988512) (lf 3326211) (lf 3326211))) (node (node (lf 12013887651) (lf 1135024765384966188) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 124809469149206) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 109412288176133264657432618) (lf 8117423154432903200782) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3473723) (lf 828759092486406192) (lf 3473723) (lf 3473723)))) (node (node (node (lf 335879) (lf 3408249) (lf 1153049060707205182) (lf 335879)) (node (lf 90673421238057828838834188) (lf 1135032462503346228) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564352197) (lf 1044959920468590648) (lf 14564352197) (lf 14564352197)) (node (lf 679987) (lf 7010483406417541988374) (lf 679987) (lf 679987))) (node (node (lf 9731956877) (lf 138550545801268) (lf 9731956877) (lf 9731956877)) (node (lf 1532083) (lf 1135039061854912598) (lf 1532083) (lf 1532083)) (node (lf 12765696388745191374922) (lf 140753059471464) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 141303956054201) (lf 1153025968546758682) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12550627475) (lf 138554572316784) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550600218) (lf 124809469067276) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8781695141208057757862) (lf 7969687072256372719630) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3195157) (lf 6789194542823244169252) (lf 3195157) (lf 3195157))) (node (node (lf 8412526037914533249156) (lf 9371972904725949218860) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035937878814244998) (lf 138003608715290) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584194661) (lf 999917874062229518) (lf 7584194661) (lf 7584194661)) (node (lf 3293511) (lf 1044949474571255856) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1187973) (lf 810742499852582956) (lf 140752254009436) (lf 1187973)) (node (lf 34637904994343) (lf 1144016568389845050) (lf 34637904994343) (lf 34637904994343)) (node (lf 990910679371776148) (lf 127550328954940) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1728691) (lf 7010555464011580047382) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 136348502523982) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 1080989262411497568) (lf 101716973625493) (lf 101716973625493)) (node (lf 16980353243) (lf 7010501415318493364236) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345131228) (lf 6494001599448057430048) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 87971266199692) (lf 139654889267326) (lf 87971266199692) (lf 87971266199692)) (node (lf 1432213954964701230) (lf 1022425976594284558) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 66527500738601) (lf 936838891976294414) (lf 66527500738601) (lf 66527500738601)) (node (lf 3195173) (lf 122056797028388) (lf 3195173) (lf 3195173))) (node (node (lf 8486285992611741450374) (lf 837765194645454894) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270277) (lf 124809469231136) (lf 14564270277) (lf 14564270277)) (node (lf 7584211023) (lf 6789122476433113088020) (lf 7584211023) (lf 7584211023)) (node (lf 3227993) (lf 122059750834232) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 286727) (lf 3391835) (lf 140752388030520) (lf 286727)) (node (lf 7046766631) (lf 9371783754641110941742) (lf 7046766631) (lf 7046766631)) (node (lf 8560262142083443769540) (lf 1022408385884373028) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8523735119) (lf 999887088138846228) (lf 8523735119) (lf 8523735119))) (node (node (lf 1384593) (lf 963864887183458348) (lf 140752388325468) (lf 1384593)) (node (lf 91277957943849737030778894) (lf 8486484160886587736122) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761367) (lf 17181925436) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 936849887629606934) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161240211) (lf 117656670437462) (lf 14161240211) (lf 14161240211)) (node (lf 9002839869819446395028) (lf 1117019159478976608) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 139652943790294) (lf 1153012773467504652) (lf 139652943790294) (lf 139652943790294)) (node (lf 2089087) (lf 936845490254118944) (lf 2089087) (lf 2089087))) (node (node (lf 120957017686156) (lf 1135002775152082988) (lf 120957017686156) (lf 120957017686156)) (node (lf 2089151) (lf 138003608616974) (lf 2089151) (lf 2089151)) (node (lf 108807751488355205487591464) (lf 6494001589552452780046) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3162407) (lf 999903581887250468) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204363) (lf 3539301) (lf 14899871804) (lf 1204363)) (node (lf 15637881001) (lf 1144052855495180334) (lf 15637881001) (lf 15637881001)) (node (lf 43435743043599) (lf 1022418281623388198) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192074417) (lf 8560117993903508357140) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 13624270987) (lf 981880385204600878) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715618958) (lf 9150620990736868098106) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 135804653068487) (lf 1022435875957178438) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800663) (lf 999907978994302998) (lf 8523800663) (lf 8523800663))) (node (node (lf 963853893275631750) (lf 125353251864672) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16577454231) (lf 1144052859119059044) (lf 16577454231) (lf 16577454231)) (node (lf 1876069) (lf 140751448145932) (lf 1876069) (lf 1876069)) (node (lf 141304358969585) (lf 7969849211738563002400) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 6509830161) (lf 9150422824656682041388) (lf 6509830161) (lf 6509830161)) (node (lf 140750240546992) (lf 140754333892628) (lf 140750240546992) (lf 140750240546992)) (node (lf 9150634525732254580904) (lf 936849887092736014) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3424565) (lf 8560118003799113007142) (lf 3424565) (lf 3424565)))) (node (node (node (lf 122887) (lf 3375473) (lf 122059750883390) (lf 122887)) (node (lf 6862972516324592599178) (lf 8855419039062914973748) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12470404365078690807826) (lf 1044959919931719728) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 9445818464107209818288) (lf 1153042460818767892) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 783705509597364358) (lf 963869285364187188) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16174686381) (lf 138553900974158) (lf 16174686381) (lf 16174686381)) (node (lf 12691900403601495359512) (lf 1022438076188426328) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 13872496543863466033208) (lf 1153011674895384602) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10805780629) (lf 1117018060839911524) (lf 10805780629) (lf 10805780629)) (node (lf 1515689) (lf 1022407284762116108) (lf 1515689) (lf 1515689)) (node (lf 57731273252903) (lf 675618013457858574) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211529) (lf 140751448309792) (lf 3211529) (lf 3211529))) (node (node (lf 88253503491431971867082756) (lf 1135026964408254508) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15369576645) (lf 1022405086678351898) (lf 15369576645) (lf 15369576645)) (node (lf 1941675) (lf 999906878945787918) (lf 1941675) (lf 1941675)) (node (lf 3350935) (lf 114361020940336) (lf 3350935) (lf 3350935)))) (node (node (node (lf 335889) (lf 3187075) (lf 140751448604740) (lf 335889)) (node (lf 130304007577765) (lf 9371981916323250487348) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832836805) (lf 124807723647036) (lf 14832836805) (lf 14832836805)) (node (lf 2007251) (lf 1153009475603660822) (lf 2007251) (lf 2007251))) (node (node (lf 11879456909) (lf 1116994971229945914) (lf 11879456909) (lf 11879456909)) (node (lf 1482805) (lf 1144034160576036954) (lf 1482805) (lf 1482805)) (node (lf 122610245066907) (lf 6051198665889813790732) (lf 122610245066907) (lf 122610245066907)) (node (lf 9187586568371679461560) (lf 140752387784730) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 981886983751221386) (lf 1144046255204073479) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1126004372998078618) (lf 1022399588314824718) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 66527500755045) (lf 6493974567954688507918) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162391) (lf 1153018272636338212) (lf 3162391) (lf 3162391))) (node (node (lf 88859811084653856798556166) (lf 9150666019036560490540) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528773) (lf 1022408385615937568) (lf 4899528773) (lf 4899528773)) (node (lf 892973) (lf 1044957168870948878) (lf 892973) (lf 892973)) (node (lf 3359055) (lf 1153049059767681072) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 286739) (lf 3539291) (lf 990896377800671292) (lf 286739)) (node (lf 3825606697) (lf 9150548926545760272430) (lf 3825606697) (lf 3825606697)) (node (lf 745547) (lf 124805576097828) (lf 745547) (lf 745547)) (node (lf 17114734831) (lf 936838892378947604) (lf 17114734831) (lf 17114734831))) (node (node (lf 1646761) (lf 1026915281966759980) (lf 1646761) (lf 1646761)) (node (lf 97318524477583) (lf 1026922976333529146) (lf 97318524477583) (lf 97318524477583)) (node (lf 12618104419557713788950) (lf 124809469476926) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16712114357) (lf 114359276109846) (lf 16712114357) (lf 16712114357))) (node (node (lf 10182836929063844724740) (lf 1117010364392734806) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416606375) (lf 1144046255204073568) (lf 12416606375) (lf 12416606375)) (node (lf 193520556802136) (lf 8560081960708442816524) (lf 193520556802136) (lf 193520556802136)) (node (lf 1720444884832075838) (lf 936849888300695584) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 2214780943) (lf 8043591158634331406380) (lf 2214780943) (lf 2214780943)) (node (lf 17114325167) (lf 1022405086275698708) (lf 17114325167) (lf 17114325167)) (node (lf 136905372803303) (lf 8117315068041846112270) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326247) (lf 1153029267752779812) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597587) (lf 3457383) (lf 140751984590908) (lf 1597587)) (node (lf 3959791659) (lf 9150422829054728552500) (lf 3959791659) (lf 3959791659)) (node (lf 1504262753983479822) (lf 124808529756198) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 141303419347177) (lf 990873288056471572) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1155085) (lf 1035923580867362862) (lf 1155085) (lf 1155085)) (node (lf 62125695672337) (lf 1135039059975864378) (lf 62125695672337) (lf 62125695672337)) (node (lf 9076798002144061571270) (lf 140752723689542) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130775) (lf 122059750555670) (lf 16712130775) (lf 16712130775))) (node (node (lf 3825410071) (lf 126450683084807) (lf 3825410071) (lf 3825410071)) (node (lf 1107989974287270038) (lf 1135043460975231078) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 107598678076771388835266596) (lf 5534689832924518449166) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 17249050865) (lf 7305793446681575456800) (lf 17249050865) (lf 17249050865))) (node (node (lf 2617548835) (lf 94564443078700) (lf 2617548835) (lf 2617548835)) (node (lf 140749837828256) (lf 1022418280549646358) (lf 140749837828256) (lf 140749837828256)) (node (lf 909411) (lf 855761998687207438) (lf 909411) (lf 909411)) (node (lf 3227961) (lf 1153025969352065062) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1171591) (lf 3482023) (lf 999917877283455038) (lf 1171591)) (node (lf 24741897609229) (lf 1080962874132398132) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728659) (lf 101161714024504) (lf 1728659) (lf 1728659)) (node (lf 958563) (lf 7010456384819777716246) (lf 958563) (lf 958563))) (node (node (lf 1187857) (lf 1080962875541815348) (lf 1187857) (lf 1187857)) (node (lf 8855234388183685070992) (lf 1144050653250650190) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14564384921) (lf 140754334449752) (lf 14564384921) (lf 14564384921)) (node (lf 136905775456473) (lf 936849887898042394) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14563942553) (lf 1144039658604183652) (lf 14563942553) (lf 14563942553)) (node (lf 16711622837) (lf 124803965485068) (lf 16711622837) (lf 16711622837)) (node (lf 131407277777095) (lf 7969669057857863204878) (lf 131407277777095) (lf 131407277777095)) (node (lf 3326217) (lf 999920074293477408) (lf 3326217) (lf 3326217))) (node (node (lf 99517413499043) (lf 1116987273641721900) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687899719) (lf 124804905009178) (lf 56630687899719) (lf 56630687899719)) (node (lf 1958059) (lf 1153030365788028942) (lf 1958059) (lf 1958059)) (node (lf 3227973) (lf 7969849220534656024624) (lf 3227973) (lf 3227973)))) (node (node (node (lf 598057) (lf 3383707) (lf 1044949476047650886) (lf 598057)) (node (lf 1062946280693907620) (lf 1135043457619787828) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14564237461) (lf 118753900298300) (lf 14564237461) (lf 14564237461)) (node (lf 2023635) (lf 999889287296352278) (lf 2023635) (lf 2023635))) (node (node (lf 14027202705) (lf 119855693643854) (lf 14027202705) (lf 14027202705)) (node (lf 33538930286629) (lf 9150666044325327929434) (lf 33538930286629) (lf 33538930286629)) (node (lf 9224371956933029609626) (lf 999881590043754508) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007707) (lf 6789140497428692369440) (lf 1007707) (lf 1007707))) (node (node (lf 10403094669) (lf 138555109081095) (lf 10403094669) (lf 10403094669)) (node (lf 33539064504365) (lf 1022408384407977998) (lf 33539064504365) (lf 33539064504365)) (node (lf 62129454243913) (lf 7969714093854136991758) (lf 62129454243913) (lf 62129454243913)) (node (lf 3408159) (lf 8117396144929766834212) (lf 3408159) (lf 3408159))) (node (node (lf 11342766243) (lf 9372062976718496792620) (lf 11342766243) (lf 11342766243)) (node (lf 7047028805) (lf 124805307662368) (lf 7047028805) (lf 7047028805)) (node (lf 16980484325) (lf 7010438369321756573716) (lf 16980484325) (lf 16980484325)) (node (lf 3490127) (lf 122058139205688) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 114362363183164) (lf 1138821)) (node (lf 11879653543) (lf 1116988373153349678) (lf 11879653543) (lf 11879653543)) (node (lf 14698504331) (lf 124808529739812) (lf 14698504331) (lf 14698504331)) (node (lf 17114718383) (lf 1153012774004375572) (lf 17114718383) (lf 17114718383))) (node (node (lf 1812045835) (lf 1116987274514333740) (lf 1812045835) (lf 1812045835)) (node (lf 105015105904807) (lf 138550948134970) (lf 105015105904807) (lf 105015105904807)) (node (lf 119311441748119) (lf 1022425980218163268) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007269) (lf 7969849206241004863510) (lf 2007269) (lf 2007269))) (node (node (lf 12147925139) (lf 1026940570734198874) (lf 12147925139) (lf 12147925139)) (node (lf 16577454265) (lf 9150621013826612281444) (lf 16577454265) (lf 16577454265)) (node (lf 827491) (lf 114358605021196) (lf 827491) (lf 827491)) (node (lf 141304358887647) (lf 1153022670414479392) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 4228079639) (lf 9150395803058917769260) (lf 4228079639) (lf 4228079639)) (node (lf 12819243169) (lf 81370504724500) (lf 12819243169) (lf 12819243169)) (node (lf 132506789388457) (lf 7305703364793423233038) (lf 132506789388457) (lf 132506789388457)) (node (lf 3440943) (lf 1153040262869221412) (lf 3440943) (lf 3440943)))) (node (node (node (lf 172037) (lf 3342697) (lf 17181687868) (lf 172037)) (node (lf 11611234467) (lf 1035926877187457076) (lf 11611234467) (lf 11611234467)) (node (lf 131955422724240) (lf 140754334040102) (lf 131955422724240) (lf 131955422724240)) (node (lf 132507057660081) (lf 7969849205141493235732) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11610988683) (lf 1116988374160179246) (lf 11610988683) (lf 11610988683)) (node (lf 11216124826914660876304) (lf 1144052856300486714) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9076798002144061472918) (lf 14899871843) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2089207) (lf 1044957169407819798) (lf 2089207) (lf 2089207))) (node (node (lf 5972893717) (lf 131950455947360) (lf 5972893717) (lf 5972893717)) (node (lf 1515577) (lf 9372063014101892137072) (lf 1515577) (lf 1515577)) (node (lf 128108474179749) (lf 7969660050658608447502) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195139) (lf 1153029267484344352) (lf 3195139) (lf 3195139))) (node (node (lf 12013838499) (lf 1144008871808450604) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 124808529625110) (lf 14161584323) (lf 14161584323)) (node (lf 811083) (lf 140747018305550) (lf 811083) (lf 811083)) (node (lf 3359035) (lf 1153040263003439142) (lf 3359035) (lf 3359035)))) (node (node (node (lf 57349) (lf 3506547) (lf 8560280146579838173246) (lf 57349)) (node (lf 59926672416781) (lf 8486529193584326639668) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698569923) (lf 124808529903672) (lf 14698569923) (lf 14698569923)) (node (lf 974899) (lf 1153006177068728342) (lf 974899) (lf 974899))) (node (node (lf 2214731789) (lf 138550545121285) (lf 2214731789) (lf 2214731789)) (node (lf 12550840499) (lf 138552827183190) (lf 12550840499) (lf 12550840499)) (node (lf 16711884953) (lf 127558584352872) (lf 16711884953) (lf 16711884953)) (node (lf 141303956283577) (lf 936853186432974874) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3959644179) (lf 1117024657909678192) (lf 3959644179) (lf 3959644179)) (node (lf 34638710399003) (lf 124808529543180) (lf 34638710399003) (lf 34638710399003)) (node (lf 135805189808295) (lf 1153003977508569102) (lf 135805189808295) (lf 135805189808295)) (node (lf 3293453) (lf 1153049058693939232) (lf 3293453) (lf 3293453))) (node (node (lf 125906229502117) (lf 8855464070661142249516) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023060679) (lf 1022435873004388378) (lf 127008023060679) (lf 127008023060679)) (node (lf 1663147) (lf 1044949472289554446) (lf 1663147) (lf 1663147)) (node (lf 3162439) (lf 1153029268558086192) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1253511) (lf 3506559) (lf 140751985573976) (lf 1253511)) (node (lf 1062946280693858444) (lf 1080966172667134010) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16443482261) (lf 14898978876) (lf 16443482261) (lf 16443482261)) (node (lf 2056371) (lf 936839992024809494) (lf 2056371) (lf 2056371))) (node (node (lf 1812111379) (lf 126452897726542) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025198314593337380) (lf 9372063002007264231514) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510321755) (lf 999887087601975308) (lf 6510321755) (lf 6510321755)) (node (lf 2056411) (lf 999889287967440928) (lf 2056411) (lf 2056411))) (node (node (lf 14832378005) (lf 139654889193477) (lf 14832378005) (lf 14832378005)) (node (lf 69823216705583) (lf 124804099702798) (lf 69823216705583) (lf 69823216705583)) (node (lf 66528037642341) (lf 1153009475066789902) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244321) (lf 882795691481989156) (lf 3244321) (lf 3244321))) (node (node (lf 127005338427555) (lf 1135006073821233198) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270279) (lf 124808529707040) (lf 14564270279) (lf 14564270279)) (node (lf 1957999) (lf 936833394820726804) (lf 1957999) (lf 1957999)) (node (lf 3490135) (lf 999903583229427768) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138823) (lf 3375461) (lf 122059078811708) (lf 1138823)) (node (lf 12416524453) (lf 9150666020136072118318) (lf 12416524453) (lf 12416524453)) (node (lf 7315628101) (lf 1044959919126413348) (lf 7315628101) (lf 7315628101)) (node (lf 13577312605488510992432) (lf 1153018271562596372) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11476770955) (lf 1144008872278605868) (lf 11476770955) (lf 11476770955)) (node (lf 7010555477762724118670) (lf 9150611983537613340730) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311441649815) (lf 124809469526084) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523817079) (lf 1153025968278323222) (lf 8523817079) (lf 8523817079))) (node (node (lf 1237015) (lf 138553095569413) (lf 1237015) (lf 1237015)) (node (lf 12819259543) (lf 1135039062794436708) (lf 12819259543) (lf 12819259543)) (node (lf 1876195) (lf 999903580276637708) (lf 1876195) (lf 1876195)) (node (lf 9445881521099733975230) (lf 122056528592928) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1288063580436119566) (lf 837764095133827116) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 17248493745) (lf 124808529608724) (lf 17248493745) (lf 17248493745)) (node (lf 136905372803241) (lf 999895883829346318) (lf 136905372803241) (lf 136905372803241)) (node (lf 3244337) (lf 6789194543922755797030) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1220741) (lf 3457387) (lf 8560172060188781084734) (lf 1220741)) (node (lf 12550791339) (lf 1144013269854961716) (lf 12550791339) (lf 12550791339)) (node (lf 1728595) (lf 1022424879364341808) (lf 1728595) (lf 1728595)) (node (lf 141303419117745) (lf 122059750539284) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3154255887) (lf 1144009971924451374) (lf 3154255887) (lf 3154255887)) (node (lf 11879702673) (lf 136347495694414) (lf 11879702673) (lf 11879702673)) (node (lf 66526426882121) (lf 127557308473448) (lf 66526426882121) (lf 66526426882121)) (node (lf 2039929) (lf 7969714100451206758426) (lf 2039929) (lf 2039929))) (node (node (lf 10268893333) (lf 1035953267547095140) (lf 10268893333) (lf 10268893333)) (node (lf 11511308765289616048152) (lf 1022395190134030348) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8707908163813707907236) (lf 5903633721598635327502) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3416479) (lf 972891879459455008) (lf 3416479) (lf 3416479))) (node (node (lf 8338730055520019054755) (lf 9371909854331165917228) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 138003608682518) (lf 1613893) (lf 1613893)) (node (lf 1958125) (lf 999903580410855438) (lf 1958125) (lf 1958125)) (node (lf 3506491) (lf 936849889374437424) (lf 3506491) (lf 3506491)))) (node (node (node (lf 598023) (lf 3424633) (lf 1153030369411907652) (lf 598023)) (node (lf 97318390292645) (lf 9371972909123995729972) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564352149) (lf 140752723574840) (lf 14564352149) (lf 14564352149)) (node (lf 111830139851395718072385586) (lf 936836693489877014) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805715087) (lf 1144013270325116980) (lf 10805715087) (lf 10805715087)) (node (lf 1466531) (lf 1135043459901489238) (lf 1466531) (lf 1466531)) (node (lf 12765696388745191374874) (lf 7010402336126691033100) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 136904835801273) (lf 972891879056801818) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14698111123) (lf 138554572144647) (lf 14698111123) (lf 14698111123)) (node (lf 94905178115550791936065562) (lf 1044959917515800588) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9076843046387410583718) (lf 999883789201260558) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227925) (lf 792723698397610020) (lf 3227925) (lf 3227925))) (node (node (lf 8412526040113556504708) (lf 8855473077860397006892) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466154191170060422) (lf 1044959918455324698) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 925805) (lf 1153040261392826382) (lf 925805) (lf 925805)) (node (lf 3342663) (lf 140751448440880) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1253509) (lf 810742494416699399) (lf 17181688016) (lf 1253509)) (node (lf 26941189316623) (lf 8486466146488078221370) (lf 26941189316623) (lf 26941189316623)) (node (lf 1098999269854691476) (lf 127558583386172) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 9224480056518695862450) (lf 936845489583030294) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403111059) (lf 16912523342) (lf 10403111059) (lf 10403111059)) (node (lf 134702591025317) (lf 1117018059967332448) (lf 134702591025317) (lf 134702591025317)) (node (lf 2072797) (lf 7231862344203410636812) (lf 2072797) (lf 2072797)) (node (lf 1153060609606975724) (lf 7010510433512864399392) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 990879889287708812) (lf 6641611587432091074604) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1564859) (lf 114358739558414) (lf 1564859) (lf 1564859)) (node (lf 66528037642313) (lf 8117306060842591354894) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227941) (lf 140748494700580) (lf 3227941) (lf 3227941))) (node (node (lf 1384489) (lf 8412553062806469427246) (lf 1384489) (lf 1384489)) (node (lf 15638012101) (lf 138003608764448) (lf 15638012101) (lf 15638012101)) (node (lf 7584210991) (lf 720657308266528788) (lf 7584210991) (lf 7584210991)) (node (lf 3277145) (lf 1044949475108126776) (lf 3277145) (lf 3277145)))))))
set_option maxRecDepth 524288 in
private def p33166 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcd419680ff0286049a23ec47d0cce121241fc3bb076611ea41cc7c10f92203a34ec6f50d66184c38e4651881e13dc8b1851321a620121b5c6f30d2642ca1b2c69d145e0dac53886510b8e170c2df838306ca1c723f9c8610fe51a768b58a6f0bd629a42f78a5b147617f42ed85170be6265c11786f10b7a20e443788470c3a15945318563107e213c43a85c10b7e45bc1e585590d3a1acc88d508d88964232896c5bd0c3a44b441c516f8bfa16f48ad842aa2db20743f7482f81de02423f0c7c90f811ee615c82a08e1f0ae415246fb909e20ba328c7b922d229c42fd836b145e1bb432883790e1d194643a884f107e45a453885fb0ca229241b58a2f0dda176c2078a6f0bde17cc52d89970a2e08bc2de4651a2d229c41b58a2f0bb6194453785ef0bd617cc37d8a5b14d2265c28b85fb045e45b443787e1108e29a451d840b084a188412a8433204945b637688390b7a45ae2058a3a8e171bb4385865706b121b61bc83588ca3112c32887b994d217ac53746518b8613d42e284f102aa45a4538836b145e1bb42ed861b0bf61ccc2f785f314b6265c28b822f06f21c3c436887510e221bc427886b103e211c41f87b90c4216f41ae836108360944328852ea2d31c9453751678c3e0aac1505165888213728b1c6f102b613828a8c72522a144e60b283688fcf21bc3f351218a32448285dc6a50c021c22857c5d10cf213c284bc3d10a910dae1b589f511ab1be411f90ba90770384064473f8bd61cbc37f44b789520cd21b5c36b096e182437686f914de425c39f883b09fe235284bc37b0c121bb4438870ea12b0ffc04848d5a136176c2f985ef132e296c207822d0a2e16f21b5c36b0e0e1424857436b91aa234427d82e58df242541b5909705c60b9489c5161a21201c284ac6f90bae090c1229094a2bf1ddc3d7c8590f5d457611085a8a2b720ec43587e8900320043d9c8110f650d963388364a2b317ec38451578c22191a8aac83f0b79454e30882a0a26f1be433e82e305ca44dc27943698df208fc1c08368a23f21bc40250cd8dda1c3a857ca6f0df242bc52484fd02ca13b427786670b8a1c12857ca6f223e1bbc207915106fe42bc270815509fe4332857ca6f100e1cfc438872f14d242bc3928a710bf61c3a8a8c6f9218b1a4c862514f8c0e1c3a88fca51223e05948a7511f89ea29bc52886f9223e0dac33e84ed229f13dc524511f89ea171c84d50cd8df2433240dc37f103542be1b990ae90371be416e83668e831d0440d50af8df242bc4fa837b14e20b7488f908ea15f1be4857510b80e2442c19f514d8df20da28a5c69308fd4526226844f006512de0b28a48896312dc33784b0a28f1bb435286010e15153628c854ca28b086c10a853ca287148429281fca2834284384513f884a44643f086590e871d0c41c85bc901b1d04406513d8df20daa89dc86b100d44e620b9137882a00ca21cc439100d44d68928872a267148c2928032a2631a9c38447e3909e1f8a85dc381217544be84e8846a25b21bc423512b8bf644a6376870aa24f0b7488f512590c220b2891c5cf0b7e09ba2e5c5cf0b960d9284fd09f0b7944861e8854ca23f173c2e5837f06c94476163826ea23729c4384c6ed0e11446626e8425100a21bc3f04799909e1e6288bc6ed04620ddc1438711222b1e644278874a22703340658027010a049a888c6b1221f0d2c373510d867a01c4885c7b1221321143a5510785c219fc081832e8aa30ecc1ee429180a6154414881fca20b010c05080ba8617010410a81b303b90c0618086690615018e0338063012e02c216bc2d706c9440e35e8126a1230b54197449b8d76424224ac495093619fa79ccf3f07d23ce20a4c03f02920242880c5210aaa176287fc1b303b6076434c8304a1fb06cc0ed50fb8d360c121b1c05506c543e60298235046e07f287bc51f0a460f2279dc217042a09ba79ad0f71e893cbe7978f3b07ce3cd2797c3eb07de3cba1b1c3b907b50a5e14b83630372091a87bc3ef1e6143d60a8840521e53bae10182091dd53c0687a8f0104023be287ac207041a3baa879c05304320242878c20f0675000600680010416071a877c4e90bb143b6434879ca1d70fd421d50e98c7210f2873c05507f20242872c5210dea1acc33f50e3872a0e7c78250e188061b6c31c85a88efb21a43be47d790ce1f5a86fc6f50d56437630b83890e39067e1ba80c3033d0d4e37985ef0d221bfa1a8c35106a6024286dc4030121436635784d1095d435e43787b683df0b7c1a381ef06594356860850ea1a721bc40944398e7e21c2219c433011210e2849d09309e543462f98272a15b145c34385e52159433e28f853aa19b0d9c1b486690b8e1c12865c6bd0cfd432608e8180a18f0d3c18250c589fe1c0285fc4ff217d430e0ad8360a183427440950bf8d121bcc3968700a17b074c04850bb85ba0d9285cc871216f21ac3dc50b585a60d62859c4ff0df942c637984ff0e0942be16e823f06c942b60e2852ea1570b74854c6f906c9429e1ff85a8a14b1a7c376822f05a60dbc1bc83590f721cfc438870ca1471bb4304822d0e1642862de8871213f21ac41d509d90de21b284dc6930e0942663a08876a12f13c433e836aa12b13c4849c45708b200ca848c5210c2a07ec2b0508f8d6e1c8a846c4f909d5168e20583d1085516862d0808f0b45) (ReplayFast.packedGroup 6 0x44601b8110839b00e40e641eb809607aa086c03702190f4e02683d28e1b1bb4386454b8a32152a40ec86b10411fc643787f08fb721bc41447d1908a1f423c0c8450f011d5642287548f4321143d0473990b21ce23e7c8590f9d1e2e42c878a8ed721643b5475f90b21d7a3e4c8590fb51e563e487948fef20743fb47e5903a1f923b8c81d0ee120de4279154906b213c426482390c2217a3d3c8610f4d1f1e4308822888f1f1c22347d58f8e1f52408c7c7106d200e3e388028fbf1f1c3ef4807902220d23d1c8110f451e36408878c8f0720443c1473790d21cda3e6c8690f991cd643387348f8b219c3e2478790ce1e1a32fc8570cbd1fc6428865e8b7b210c2de474f908216f23a6c83d0b79111e3f8844680e31d3c03847478e9a01c23a2c74700e11cf63a28070802b1cf400a473b8e76005239cc73900291cde39b80148f831f043e4887922510d761bc815b06b61974376835d0b76195c2da912910e221ac40384e2a29f1bb48a743598de20d621b0c6f106c10d6e378835a86bf1bc41af44e18dde1382271c6ef09c5137637784dc89bf1bbc26f452d8a2e14b2297c5170a5d475e02a91d6a3a7013c8e951bf8a4646fa307c6f50c1d20ee027883aa34714848d1511b846a446a39fc6f30e7d440e02891028523085c148509b8de6426a862c6f32189451628f91448aa301542a851eb8c0e44c216bc6f905ad43f610a90fc852f02a414b50e1844e438286ec6f521b907f602981fc87bf01541ef43e380aa0f8a1eec05507b90f6e02a83da87c301541f0471f8dea1c7a38ec6f50e391c8637a87208e471bd4391508f8dea423a0edc04103b513be37b84ee89db1bdc276436d8df20db2279c6f709e513ae37b84ea89e31bdc278508d8dee4232380c6f30e0106fe29281be877b148c1de40cd809e03322b0c5210ac1049e02881268197013c06540c7809e031a064c04f019102ee01e80ba8a7b147c29e45418a3e15022afc5210abd1576290855c8ab714842ad45598a4215620ecc04103b1078602081e083bb01040ee41df8082077a1e4c04307910d9e37c83668a7f147c29f45438a3e150a382c6f30e091c0e37987028dff1bcc37f46fd8de61bf28ecc04f23b142d602090b48a7717a429d51b78bda46da857c6f7215d450e0299142a1ef010c87b50df8e52437a8add15b0b7947a612a82511a091cd639a8014a3cf031c05291e5814e1762764cec91e06062c6c951e39bd6062c77451e187be148c1dd867ea3bf19fc08485d0a3bb174c12282430cfe114e2298455006517462e985d1015a44ca8edc1870302027405d50998c02152a3f7d0990fdd476607191d2a3af0ee41ee51d58cca19b437051d3814e0322416c52103f620b28e8c6ef0de22a328e7c5e5038a096a8e6c6ef0dda2be2388c6050d4a1c428e5c5250ba6077413851c98a2e146458c51c7881610ba8e2c68d09ae1b928e1c6af0d1a133437251c18c12180450e46eb88921202374c6e90cc21baa8dfc3f707fa0ef28ddc14502861b928d8c68d089619fa8d4d18b005a03fc0fe8334a16b01e401181dca0271f043e491baa0130d2c1c283a69eb304d48864793909e1e4a6bccf7f1c660bcc7f9486d846242d2416c58f0d5a468a3f6c1c51efd1e463c890128f6f213c3f647918a524022039d1a90b1e254c2b180430a76252c01f804100e618448db889b0582437c4bc87912366180435286ed0bca145c343852d103e21bc3db8829070a152c0f182a1045608fc47482d306de21b23c8c03f008207148d940738f2201cc1a788d880e70d2c35888b9010201cc8d4858f003607f48d88563008614ec4a585170d0e35e419682d105ba23a43788231105a226c2f2836f0a5a207c43787b706ea0d626bcc8b900fa00f400b807300820e5c1bf88e904ee031c44d836f1eb23d7c13f8d78a37b0b1c13b51bb90f2451a8dcc44b0905469601e804123491e463c882c1070a0eaa1a7c03f00820d3a412c2f70f53209442787a8a36f00f402082bb046a09c23c8c03f008222e48d891b3008614ec4a591a90ac60d2c1d786870a2e0aac163889b0bca08b4296882310c21e4412d836f07520dfc47451b5904621843c851b1807e01048d891b391b20d3e1a78300a363010c29d894b038a20b444d51af8b9e191a8d6c1c5181d46ae1008c32a327464c03851a98d1a467a8d3c34b06fe0cb28d2c23904e9183e307871ca34718342ad4805900a21bc409850ea34318441608642905b0b1c416519f86961ac4371453b8a3e14ea416c03d008209da3f5c82d10c21faa2c9c2dd065914ee34585930a75467626684aea337213c41251998c0215223a4c8590e9201c28cbc14301210a3614681fc8ecf219c3b3517f829a45fa429c86b10a6197a3a5c74b00e143b63fd875d90d21d723a8c75121da0ada8cac0710162464e8c187468ffb1ff442c91918eee06a28c7c50319b546363d7879ea31701440298334a3131a1c42ac86110aa197a8c3c8590ff91d664338758a30b0d2c372518390d21d428c0c14f22ff03ac048517d86961b8a8bdc0ed012145e60ba8272a2ef2f8c0c48bc49233246448b8090a2eb01c40e4877d0e8d1d2e3a5810d108a1d82884c07122121ffa8b9c2c901211dfe42c877ea2e30544048516b859a0b2c048511b8576434e30882a4a1671bcc27f909a94770d7441c84e2890b)) (q (ReplayFast.packedGroup 6 0x3d42458120a627136434686ad0cfd4c4622e846d0cfd4b7e06e92dea61f14dc1e4530d820a19fa985c0f502191b3e36785a70d721362984c1b703b94c1e29a81dca60b14dc2d5475780da01a403781c70f061d8c3ab9303821e002c05852f980da01a4006800f25f14c0624f8126a5ff0c6c188867ea5fb0c8433f52fb8ea602c297cc0b1256e043297bc0f702194bd625483daa5e71d7408652f1835e07a2062c09501894bbe04d80dd01911c2e84e90d70e154bb633d866d06614bae89490b906b14ba610e81dca5cf1a6c08e830506124b9610f81daa5c71ac419652e1835e072c0f485270a8a169a84ac04321294b7e04d80baa5bb208c36252db8d4612f424652d98dde1bb457b52d781aa034c78352d5840607aa427c6a5228e44d442750ff87e643fa969c6a5228e20ac968c82310e54b3e0d781c6a59b09940ed52cb97460bd460f52c9a19a430428942d185a2139440d52c78df20b7486552c581be032a961c10f0eba1da2168c2d10a114b063049128a4bb06546b542d1a2a20b44272925ca57f0b7419752bd841a4582168c2d115e14aee061860b0f6e471a95cc6a72251497616e925ca56f1d543b052b1a2c24ac295aca4f15fa07144e652b38d3e1c32958c7ff098d4abe8ee90a8a55b07ec19a52ab81fe049a954c6550b6613727fac3451fe94a9e16e867ea54b1a6c33f526d901e20343f0887724d94a8e16e837f21514a8620285aaa53f0714343852c8b7716ec1b0442d86fe10b294cc37b0e1949b61bc90cd0e1a16d432b8360a40f0dec903526b8682486e16a90faa40f18248664ff585aa481a328c6d30ab10b4626d82d10a1110b61a583a885a34a6438d871724361adc27a87250e522abc59a926d14422abc0ad8b0d09b613d42828acb0822458c405880f223e1edc37d87e1102610cc328850f1fea2cac0fd849b079612a4215842d066a16d40c982d110bd3fd630186a1238e02f40c781931d2a3b5c092816701520a94154839f03c649ac7fa526d959610448b1880b0f6e49b294dc6b721b94a6690d86b70dea136c1c390dd0e3a16fc2e4929f02b645bc94c84490a0945be27a916ea533202c94c8693253619fa94fc36b155d4a763508854a53719a437f52998f6e28849368acaa52f0b7c0fe529586820b54943529386ea08c442f52918696470a947c2d5068a0c0a946c23504e54a2e11a82a4a50b056c1af521b8b964a141c682dd09ea486a942c725071a202c3db82dd24124a14510521ba43645ba17bc1c505ed172e1c682dd0d6e172a944c0c307a210c28c2c68d23094a1e08e90faa50b49c456552838d32433a940c5b709b949fe0618de9241e3b9a93ec09b0065496630b9258a4f30e0493c4a0b8c12282a93dc15b06c216ec8b15279847e0b5a93bc0c30c160a1293ac189031a3a5a3e1c7c30ebe043a939c3b3090149c6061860b238d12461e58490a18f1a3c863526f8bae09ca936c4110186182c217526b8d82152a2e5c5cb0e39423684684f924d3171484d52678d36047423f526588fe11f434b83c8a4c7112423f5261848642a292fc085087949761c18366a4b70e64391525987121c8a92bc75d0e89075e0eb92558be2150a929c22f06de0d7a928c22f249f0b4c1af524d8be61c12925c483029e0ff426c5249847242a2923c0a50199491611c82d6a487090c1229148a4830e04904523fa1721c3291ed09d09ba48ee2d98708a473158c1e58558a46f112c23d5235836e0762172c16505c91fde1d983da8cbf1fdc32f52338c261acc1fb84050ab148c630986b30ac2156410d85aaa45f112423d522d83123a7a915c3890d3948a6169885ea44f13fc23d522581fe440a911d13b09b9483634b920ca44317bc34886fca43f219c36187db8fb6216a90ecf4d1e7a122c733521b82aa0d9a90cc6ed06f20b4c894885310e1485e406865ea3ff17bc8ff52158146031a909c68d09aa1b92418c2270b4920ae34185670d89124e2088441105620c489d916d0fee138c2188195092548463d187468f830de43e0835ca41f028c066520d8b7e433a905cf571e9a1b0478b51138e8e1e8c15a508ba226422a904c23f2151481e3478304a40b0484901c7670e79480634b90cea3ff1a4486751fd814620ea8fdc0a301910afe15f82bd012147e627b840f108147de22584eaa3eb13dc8de47218712185c39051f385a60d828f8c6b521b947be07180caa3db1edc40551e78316144a8e5c49909b146f620784dca36335dc0c88d56a35308740f051a7844a16928ccc41109b945fe16282c3012145be20784e0a2cb1d1c3d182b6a2ab12f4361513f84620d8288cc2250b51445e07080caa227401c3609084a1ff0ecc1ef50e38ace1b0a861c6ef227d28ee3788a3aa133102c8b750978dde4462849c04f23cd21be28f91ca90db0b848d44485a3161212435c6f7212521a602090fe90cf1aa484b48618c12445a42fc6f12185168e30185a290b3146484c47118dda1c4242bc6f723612146378886c909f14648cc484d8bda46f2146c05305192116111917e90870b748d348418dde459241ec051222520a6200843490430e84871452b8a2e14aa2a4c5190a91072601c81c8839700e40e541c78072071a1e0c03b078102c601a80b082430124090410f806e043a062c0470189079e02581e683d3012c0f441e5809607920f6c04b03d9) (ReplayFast.packedGroup 6 0x2e646058c5105ea2e52a0bc0d3170150561f2932d2355504e39686fea82309d49748272a81f2e3c09b8bf8a16317cc33290b0a81b18fc219540b85e204d4087540988024cc2a03c8351015501628f85212807295c52d856d14b14fce3d6833aa3574fcc65e4c07980e46ac60f540185ea4b3a9ffc63b0b412e8609d813317414fae2e993fd0cf219ec28f866500a60c2c89983050632042206ec0dd27d54ff6020803d04e94fd62e9867b0a3e1494332827304de234c9fa53fba2c21b043d8833ea7f3035c9fbc09701614ba628f852525d14fd618281dca7cf147c29086c127cd4f969f28a6297334fd45cc82ef17214fd617882f3181d301e1068207180d4fce1f78c98a7db4fb43a253f181ae2d5a9f7c7490e8a1d4c981c75d26054fb63ae811085fb0bf466453eb8136031a612cc25188e080c6194c258422081c61253d387ee4f4a9f4c27f17114dde2ee9376a7cf298c52d93e58aca29a29f1ca590ace2982664c51f0a4a3322582d3e315f615dc58253e38ace15b457e47a5a1ae1e929f0c52917e52ed6026804917694f7e06d9164a7bb19b433c85210a460f7425a53db99ba33343608c5ea7b332d42868cb2a7af147c292822103b90b26164864690df01f404380e901de21ba9eac8070e8d4f4e290852309320f7a809d183016124d61fd83c891a700fc469485186ee404c428492f981614a462949298a3e1484494892f0aca24d29e8d21105614f3e18582a0a79303a421a53c78b3a19029e2c7870e79332610f81dc995732ac664848b17794bf615d8642a213085c0fe48d381fa027489948cd880618f499848018d221c12368c16302be00ca2abc5fb0d3e44a202fc04900be355a2aad109098912b619e8801098d12962df85c70549017e026804b1b9e364c25285530aaa155c466805f0dc21b44371405f97162e340258d93009a373c2528557119a154c97e84ad00be377c19081f32622433c2a085f1277d017e25685270096364c18c8dad009a373c25285531bd6151402d805f00ba1b042c288110f6a0cf2256d2fd0096364c18c8dad009a373c25285531bd60c2c6c284ad1bbe1b04469894985de36da256c04b1b264bf41858d8517162e340268dcf094a155c46685531bd60c8433f931108be12b2466c04d1b9e012c6c984a50aa637ac2ab92fd171a2e2c334869706320c2c6d68d85278e377c9888471095b37242568d3a894b4bf40258d93009a373c0288b8d17160ca419083191b5a233424f84a52386377c34b830b279236149e38dea919b36b40258d93009a373c87f8dc912921a3434b830b1b0a4f246f593c70a52377c466847127894f2610d93c8929301346e790ff1b5a012c6c98b8d23c2023c1fb83f92426377c4a493cd86164efc9e5c5f1219d25266f58dc91b0a15044a453c987f2169a9e3c6970d1a25243608dc911a611e49e2c2f31a754bf634d92fca78703b421a49498d8214a44a447ff8fa21ffa256c2f30a522332252c4a5095a19fa97ec04b1b2601346e78b8d171637646f483f525ea12a41f083bb0aae4bf29e0d10325f94efe0d981d8a5b7110496d526185ba1aec19742e385c649829dec5430442433a295c6830a554ec635593b08ca31ab4328867e9a3303b407783aa8daf34647be82531f911b3636686d70cfd4eee1d4863f07494ee606f9214a26f19f489b486b8bae090c122886aa76f1104271535f858e190a952d35f10b5192e22492a48c93192c2df864890cf146443353b58d121cfa9d9c141024d4ec61c193af8e521c728f3c741085e479c2705175841a45d29d6c5010e454eae9c7861ca43f17f428c856d243d4ea641a861ca26f13cc20b9136a3231d248c853a78d624a9a9d2c40b08554e8e2bb86c2a7430bbc296539f89f2426a9cec7310b1e467a953c6f9254d4e6e43988230d854e660fe832ca72f036415880b123061e729cad36d0d854e4e36187db8fb615229c8c6c5271f208c425538d844207829c5c3ff07914e262c586e6a70f0f448f588750f6e10aa9c2c6f50d6e4e0e16a867ea70317ec2ef861ca6ff08bc1ac537d8ac64dee155861ea6f31aec33f53778bf61a7c2bb935b22514dd620a83c8a6e74d8c43a481d903a212296ed2dd10e54dc6201843aa6df15dc296936d0d8914ae2bb852aa6db207442e42db85b6044c182536b84ee09cc0e7823b00654da622584fb24cd4d9e08e8300a6cb15942955363906a187a9b0c66f0dcd4d7e84e8708a6bb44bc384535ba25e1872039c59f00e602429acc28303c91b4636f86d10632156a9abc103020219fa9aac23d03ee4d4e30a82a0a6030514980535181ea043a9a7c10f06764d363d98762a697151c0f35349805200c41e480bb0d2e4d1e0e893458be214f29a1c7df0f1d4d063c381e5267f09e4063533d81ae00d402480f50e954cee3fe84c4a6731b7c20285a70a861b7c99085e90b4d1db63ef876c9d4f01340248ea6a66f184c39147a38e8e1e8c1595175809600e40d7917503ce1e1c3bd873d0af2072299ac5a92667022c26c533181de10f2997c08509b14cb6074843aa6570fe41f053298cc219bc23f53278faa1d92992c14f09b145d601c856f0aca45d2991c08f010e10ea990c6df0b514c7e1f58748a63b1aec30a81fb0ab54c6e2e285d704dd4c662f983338d2a1c12195c3330ce20caa98bc227080a1b7c2d55315826e))) (q (q (ReplayFast.packedGroup 6 0xf442498866aaaf010401e826caaab1a642d0555382ce03f40c355518c2e0e3c847554f805e059aaa6d30d02cd36ae0618daaaa97039c05d55498bce20da1dac3b50831551e748818f1b69541678995051d1544de2fe862090d721ac89b913caa8b2cd4aa1cb1f0ace2caaaa0c577165d54fe41a8620a6df17749b7553d830e039c8ed553b80aa0f640195539843207f23edc7db0d8954de2b28b32aa6b0514093535383f64d4a956c6bb25592c6e2b68b1aaa670a8441d82a8aa6316a429e552faa5a023c1ff81d90a7945168a2853d214e150aa96c543277a0762911d1310882488c438552b8e86211aa94c22707f216aaa93c2c72a4b17b432355239f160964690552183f6542c19a832d005e547e0a18126aa3b07ec35d931d065a158c19b86c4a6fb1854150937d0ab5546e2b1861e89df545c36884ed09de1164a8cc417006506fe0fc81beaa2f115c20a84eaa75317742bb93a8aa2b15dca89d2dd0aad4dce2fd85dd0aae15dc9b951678c2a4c740fd856322cd54463088235057617b4150830b04dd543e11c90aaaa1b08d42f685d89477056c866870d0b6a16cc32a8a3aaa17126ca3d931ca7234e4430f537f85a60dbc9bf52e184024b82256c13d095901ce2ce8072a55f1be495750c3881e430aa83c6ed2a0d4c4e9e993128ff704dc3fd542f840e50ba328c5210ca14fd62e093f4a7d717049f5534f826a4d3a90fc6a9243d1b3e1fe86cea3bb1be48ee51e180aa478284cc5df2131425e20790968fff0fa43ff54f1827a53c2a45c20729154de68a19378a67b04b499e53878c0e4e1a99cc22726714cd6202933490d3085443454fb8d6a53eaa79c13129e5539e11294e6a9af04d4a6b54d387f6534a8bdc05122f552f61a094bca65f088c997540184025002a10c0e128415426099810ca697081c9a55321844e4c82415c6a1105546163589184a9070884a4154df8442537a983c221260d51960a7945ca8a3087ca285411827e5192982c22126094b3e10092ce90df1704437452b8bba14aa99bc5c12821219e3018866a5eb0fd497a40c581a20312966c21d259921663528858851b085c14648438d62210a02fc04700bd1a66359933683af1a640eb455187e6154287ec04121f9541e28c90a1228d54160c78daaaa070aec946550189fa2002a7fc83906bd53f635d8560a9f7184c99b84a90ac112de24d81fb096d45c61119170a9f308740ec54f7880618f411285aa8fff04c41d8848b07821ffc26354f58d2e1502a41c3ff2905119623284790cfd53ce24580f9024153c6360833ca9df1ae42af54ed809204c43a4528383b24a0c0ed54eb835e0722a74c68b0a79539e3198267059d5396120829d23c9538e02981f90065538607191faa9bf14dc0ee54dd81ee04dc08654db827a1d22a6cc0e124294be697c8756a9af0bcc08854d5a4621682a69c04301d2024401283c8a9a303a405d50db844a436aa67c0ab01521762a66c6972925532e07782250c7a0b3aa64c0ed0879531e01881daa98b038c21a517b828245eaa61c6b50c1d53060b0815d226552fe145909381c2424aa5ec2d5060552ee1fa83dca65f087c13642a781124cba14fc2a70b9e0a7aa5cc7010e061a2434a8364900317bc40042d785ae1a542e38704a96f08d415c84a504e55276358949ca96b21e486654b389de13c4228850aa9630b741bf9248a95f07440df54ad85ba0dfca4e53658bba4d92a55d15921821452a54c0df23f5529e228850109d552963b88876a9470b0486954a186824242a4fc669065d52761a5832ea93718342ac530b82564c2aa4cd103285619faa4bc4a9024d5256395860ea92717a429e54918492077a986c1072619522e141948aa91f06bc0f2531587ee0242979d31525e61da2a46c61b0865522e2a381eaa9131b543659356a6270fdc0a7849926260f7aa43c027019109de07180c884db09b42e38276a90b01343a5530f87fe4c3a3b6c1210eda0f4a9bcc02d03fa0b849bc47fb898e4bcc3fd54838a6e169aa40c40509b151fe1fa83daa8fb07649e581dca8f70fe41ed5479844e0242a3bc4fb28eb112c278547381be0322a38c4fb0a0951be9ab8126a8db10049e4546b863e0c9c33f546987ee0f6aa33c7750351519607d8126862f0c5c186867ea8c7088487354618d6e1c7a010c3470041517e22584eca8bb100426c531f809a4c7a010c01900420242a2dc017003e024217fc2ff05f619fa981d1832605404e19e934f0f5a002c8095459826a0bc4878934da69a0442a2bd3572865515620093c2a8a70ed41e4545185f60772a27c2270b4d513609992f68143027c05085d8a8971274a2253bf842a4efaa24c08b011e049c26c86b126ad1d2e01b874a859317b416454478d261c02a22c1452555510e22484b8a88300f40728090a87f100421e47d98f9a1f62145c28b052a1762a1ec0e9014202eaa1dc085011a10d2a1cc08b011a154c2d4543787f2154c8eb530587fe4c12a1ac535061550ce0a2849d024d50c63a387b3067550be02583eb0a8e1d1ca16c78d03d143b607b8137021a43b4262542b8946040c0935429870e142aa13c201035e072aa12c227043e14f2a11c449099a1a3424047f787e61fda86dc0ef21b55086147941f83fa00a4063541d80760fb48b0541b814644caa08c5d328210d161a28cc8a833014402992ec9733) (ReplayFast.packedGroup 6 0x5a1e2f691230c8d1e463c88f74a58703d409592c290f31f8443c914ead0b1e043d856838bf64332249c6a909255a061c49494acff158c98e566387f208842d553d5870e1a629adc6330bb14b76b0685ed057607c4321864721ab100c2d34aab81be031a554c69f25ba57a2553c79f0f160792552c56d0aca2c8a2c3d3d50b0d2a6e86a95e8950f064c6f24a7f87ee0f7a4d1ca7f1346595c5544a7facc62a9453f8a870bc22aa4a8090c515361cb43928aa715561a7c2bb85fb26b64562b0cd6190845598e53f8a872bee2aa2adfc2c72b7d29fe53f8aa8a44f0c441d24a9188f605dc2404a7facc62aacb3f8aa70d3e2a4420784f7218a1cbc55285fb244e488c2248a7eacff42fc5544815902a204c89d909d23ea19543865663acc64314554567d870e5742b3dc3870e395536a67954cacf34adc985567781fe59d60518166ace71cac284567184264642b37d2ef1b6d51861c39460a8f3100ca3c566d9bd2063c75c566b8d4e4562b34c69f0e11599e2b1929eaccb17ac1b552278bbe1a4c27b870910ea21dc3f187410846143c1df84bb244d598e3928aa8acc307147c352178dde47e42209216a33311048cc565f877e042c241565d81ea1d2ab2dc40f106d596627f880086bb0de41ae55bd8bca56f2af3c51f2bcd569633d95a4a75b1bcc9d654f1842653c2b03c6a72c0d56ce1c295b28a9b1a942a641bf85be06fa94fc5e5253d4c862029320a8a306dca28560f8572583a9b6c40f09ee1092415c56726da20aa412c5e5253e0714412565789fe59562f9909aaca704cc3a55651819a3752b27d27122da1efab26c5c7055156463599590ac970dbc4f856498ada159c52c56478bfa2b42b22c5ef2b154e3e2bb93a3271e55a2b21c1d1263559062fc861ca9ff08bca7f563f8816456a3cdd16d0f3558f61df856323fd0d661188358ac77177c89b55638bfa558ab1cc3f10aa94db69b69612ac6f0ecc1e445bba16e44ec2dd56358d2e4f2a97ec5ed0c224bf2b19c65923e958c62ef8620ac5f17ec30e562d8c0e5522b15c40b157958a627d945e8b7716ec27156278366537ab12c5170bc65882b11c40f09ee458ab10c6f10c1208c441b46958d2a1cfab0fc6f1045e178441b561d8bca2962b0dc52b274658661df84bb08f54e8e34193a2ac2f0ff42415615845e261ab09c6830bc614b2b08c6930e7d583e11a826e947712f4287435d86ba42e451d560d846a184415d82a0ac171f8443c87bf101a110489485b309c5582625986b90aa1581e3039128ac031824b0056058b8a1734321560384be099c2ec56018c0e28322aec60d0ab916462c886b90c1a0f5c2ac55ff8bda190aae9c60d2ba557f62f98702aabf15dcaaf55fbaa761582387c6170e1d57e61fd843aabab02141674557abaa155aafbc4fd2bbd57d620592398c3a48e421555f3853e090413b41f7847a07daae9c5e92ba557c62018434abdf03548b255ed84621d0a9cac577272a14aaaf5c6f1045e55262059548abd31a7c8ac52818dde1c24439928110e1579e29085a119b946d62ee82ad253e46d48e747a9838a4a7c3d482f88f4b0b4c11781c506be1e9417c55e586f24dfa8abc2c122ad578e169869f25d70ddc304823125d50ba629682e90d89578642a880909b9577e2f5872f0e05577687e832aabb70d7c86bd0d7103d576616a83410659575e73e85cd294d575643890b726fd574e2c486428e87182c2058742875b0d240d583acaaff1044abf55d18d6e1c7e282871eab9f17c418555cd8b9e09caae5c5e9219d57262f68270ab8f07d419644f38cfa55ac20a84f2aa33545ca8c84eaab8b058c20b84f2ab8707d4a9955c18c0e1c22adfc5ed04e5567616385ed223608d4ace556d8a3255b2adec567253d1536300854ca5830ddc96055bb91aa0b8c0fe55b982ca206a57dc57715f556de11a861705720a9415092ef03e207d4139826d0be20772adac375018636eaad9c23505724d4aad8c5dd106d56be07b934eaa6306040c3809d02cd54be0ec952f2a61508610b9420ab5b059c0be55aba5de05f2ad4c0eb2b4f085c16755a58cca147c87e8302ab4716fc84755a18d6e0e1ca4a559f836e19faab5c2df2ad556769778272ab3740bc81c86c11fe5566635a867eab2f010401f8308a75b1a549c14f058c2e39f635a93ac9b2b3c1473e818f1b29137e0ad926d09bd4a0642a913b2501115e857845709e1543610a81fca51f1844a86445788ae116494785d8aa7f17f4a9f559593ae159c4ef559383b20b7c19a4343838209b208cc2d502320d0c18255918c261562ac7c835103156362f78542ab17010c0208542ab131ad42574f218d823c82ac3c235251654cc97781b304e156163f18422ab0714643018411106d1156092845502114df62c4931ca53b146494e51dd8d7a47720fbc1f726f94d863339360ab031ab42ac46718cd219c4373557f8c1620daabec05300aa1582abdc08f03f955e60d981fcaaef17e42b686a10a9555d62b686a10d8955ce95683dcaae317f430f473b8f1a1cea947c241047a00ca347c68f251d55be228867eaadb180c3a1556b85c200caab4c5fd0c39559e0fd832caa534c74a94849aaacb023404585aaaac71774ab0c5770c39557e295881d903a1872aaec56d1631556e30986b30ab555668fd82a88b731bc4404880f10aa1f842dc83608927)) (q (ReplayFast.packedGroup 6 0x2ac428f8b210a422cb4336867b0b82199435f85670b4231fc59c90b10dfe27ac1cd836f065a569453652218a3e2c842908b2d0ba617041a583410b420b446648a6d0ace307c60081c5073a478e13789eaa3734fa461951b585e20bcc7bd51218a3e44828b7c22d236929c6201912a94cf29c452f856714cd44a62e385cf0c8544862248697258d153625a83cb217644d42a650e3806207e41ee50cb88921a4c9634eff8a1a41da59bd56b2195219e2d187eb10cd2cd62ce859f01211bf62f786910e5a1bf2594c40b270d2c7635090e29627181cb344b118c261accabe4aefa3c63d5a55fc18f1e812ab62c79580952b0104a314a1f821e003c0e549e78e62467a47dc05100aa12e247cc8fb11f200ca4acc6bd05be19fa4abc379253242e489f44138826138a435c6b110ad0d4e02a931485a30d4c5568a1f15de25644ab886b05a20b92435c353155a287c577895912ae0594435435386a62cdc1bc8a95166a21d450f8aef09f20d4c59b86f1273e20042f98b1d13ce145c1178abe959310cc839435386a61c9459a4353962208c43788ac90c16030cb1f8b1d06a62cd2534c1432555287e59a84ff166a200458e8a1f2cae279a50fcb350d262cd458982d7166e287c5568eff224229a40e2836f0a4e092438285bf09ee42ec7bd8b290d76598a890cb3721762ca435d82d526313bfe28b8a1f155a08bc5898b370dde21d455fd62d1591287e5898b37166a2afc4008b1d0bca3bfc50f8609045a2cd44008b1d0a2e2c4c59b86ef081e428454a4effa4f22cd44008b1d049229a40e28381166a20045898b37157e0b5c17181df09ee3e12589cb0716692c4694d8a1e9617461c2644aff8c0208bc2f395068fb31f641e94ae384fe3bfa56ac18b1b7d2afe46a837b143d2a568a78ac88b771104b0585bb06c221c42da912894a3451c89a8858942f0fd41ef49cf8d52448216bc2d7162116f635a925885af5a9c2de8ae309fa285c16b85e3157d0b5e91585bd15c613f416b8a9526fe1ef43dd919b0f4e273ca808afe939f0b5c54a836f05a616f45718687038a2c2a3a6c5bd15c60b5c54a874d162213f4afe9221139e2bfc2f28a5115aa0b4c343937f038a1ef43dd919b0f4e2c2e29782f9077e042c34991b895ab16f45718b1109fa52e2528c36f2971068608f81a08e9b0b5c54a83792d4a2c4a388d0af0dee13b42788415082e142cab586b70cfd16f68b78ad508922c44349871116261bcc16b8a950de21cfc585840f0bf6177cb2b84ff2166273c40085c1045e2bfc28b85bd0e9a1e543e386bd275a19fc52882df06de1a1c0e281df1ef60974210852ea2df2c449158b1122de5844585516f85ae2a54117840f0e222c4c2fd913110ea2c4416b8a950de2488cad884f5157f200457f4711957e2c448b7840f0bde2bfc28b82d7152a17cc4e7822f0bd62c2c388880d0bfa57ac3de815b09c619741b087252d49574e156963aab63145cad8516f85ae2a5458887250e2220340ad916f0e0544ae290851f0b4d1c463888b108e9f1a740fe4711960e2c4c3888b0b10ee285c89586530e9d285e5838a1716251d3eae9871116162c1c58985fb05ae2a5437885df0e9d574e16b8a95045e48aeb2b89ce960f1c948624a1785ae0de454a474f8e9e102c55f4711ad7a1c4455f922b05ae2a5450b89cf045e0b0437885e708165afc3a78aff0a32574c583522b8c0e180c589922b160d285e38886112d7a549c97e8403046a17b416093c904e51c4650b82d7152a568458983770f7e1c44b5489ce8e230b5c54a95a116260ddc304823110ee5b043888b06ad830b1cb5e95d315fe0b5c54a86f1157e5afe28b85e308161d3ab5ec72f162151ee2b0855b077251eab5dc3c50d2e0764a9694f50b8a17a42d483f907794e1634b851f0d6e1bd42e38235048245249c2867f2a5a0f14ab547b9846a1ee216bc2d710355ae611081da85af0b5c0b28ae2a2a33a4c0c78db685af0b5c589915116215ac634d9384acc30f1424142d7962205541bf870709b65ac416b916f101a21dcb5c42d785ae294417196b10a125984348873f0866411ab30c2e72d6252c44e78aff03be5982b5cd14f157d44863019120ad6f5644918853307795ac6b588b10ad6b104427056b384360caab58d151162623541bd8a16ad5f0f14a9647b98c2e1ee2b56c09d006555be37b956ead570e1415082bf02460d2419556a9a6fe294434d873f16214c6640095df0d360ccc98c83410b7e598c18156a7a52a2942b52c3752536285ab51c69b008200fc1835663a1fa1584b31855aa9430e1ca50460f8d3a183c59547398ebe1ce402d810ead43158c2bb95912a855a7e6d68e8d031e3c5aabfc6f12afd57b6220815b09c5558628b95ed108e5582abfc15b082255fc3de880b0edf1dbc949563f8a2e178cb1f91c68edf1974271419f82b610440cf876f227642dc271865d227d4e4e35183d10c064e4a9b1c5fd26c545563519154aac317f4ab055038bda540aaf6c6f12bd95a760d281a728614d7e2f6935ead371904b4b8642ad333f5c2948f66ad2f03bc21a53938ace4e4ab4ac567109d5a4e1bb937284b7097406c825aa47b447c91e56918e12181c30489f8a2bf04e40d4915f06755a3e2059624ad1b1024b12568b8d3e57a496893a2ad1318241bb90ccaaff08c4abf45b98b72138aa4ac3832929) (q (ReplayFast.packedGroup 6 0x1a3e2e9867b298102d634780b50cca1cfa98cd29f21ae4dfa976c405223948861138a70a23b08948954b2d8a3e1494596459f97d209445f740b5816a0d045398cc90d1e174c28f911d2546167a88ec5d30b8244728ddc27303b52ea65d48b69031e2f1a8dcc21b03f93146202912a92f7085c8a149778112021c895459fa73e2ada2cecc431836094c5ad42c98416083c60441d38a42149416582c103f902d634782c9058e27c434782c9058e174c95180b503a6199405a867b060629ca164c5d32546199405a867b0606170413789f114e6074e28f8ab72972488205ad41928c61a3c30d866d0b9219ec28f85c10a4a148c02080b525d207740ef830b27ae07fc124832d066231743218c4707364cdc63f8c012b0204e43cf87af06760bc405b8c51174502d6347851f0a4a4c6433d8665060a02d4020941928c61a3c30d85c90ba61704a098c5d0c8a311c63f92ed041e04fc07d913312ee25ec58a8b3b0592092413981d32b4a026c1f28ccb1712130caf742c9a8c619b433d851f21fa27c41968255070a2d7c513809b237102d6336866505921b9c9eb80b50cca046205ac68f0cda199416486e50dce18ec28f85252d7216749eb8041283219ec182811301690b26b05868f0cca279c02094190cda172428f85c10a4a19942ce859f2d721b641648647012246ec9f0560b8082506434786652cc6582c076814f166a279ab31c66d0cca1b9c31c86e4ac171a3c33289e70e6257f631e83aeab4b100433d8665060a052c0e95581841e036c15b4c55984e151c62a41d38082174c2e0827303a603a404851738a3e1494020821d22e6076aabec5210a46127c1ef553789ca142298cc21d058e076a85ec6c1221902d689985c10a464dac05a90bca5db147c976931906155306a60913ca8c71a3c33285630a3e2c9c2908b330ace279c59d53e18cda19ec2908525065e0a349765291a7c22f92915c17502d2174286cc6a9242d2c6e27b8af88d1f147c29086650d1e43642b18b1b233e1cb4a9b8b26a1b3518c28f852524560b9c86c8c5d252242c40ef93f4a523518c86c8c5d24560b9c336867b0a3e4a44196830b27eb307c1778c7ea5230dfc55b897928c6436462e922b05ce5064336867b0a3e14942918c7f05e20bbc1b78ba3183e27c41859337066202dc62850d9a4560b9ca31866d0ba619ec28f85c10a4216849eb90d9065a210c5cc929121660e6455b826f273f52e44f8922186de303a86cc2e727ae518c93c85210a3e1684a0c92210db22e6486c9410a457518c336867b0a3e1484332922b0b424fd4abe8225234e10143728399065a4e7cad2557da8c6504ea0c867b2d46174c28f85c10a4a199418182db2d7244cc05b8272a7eb148428f85a10b821994a098a72a457518c336867b0a421494332950714e60c14181957d03a64fd415c81fd065a0e648cf922aa7eb174c9518ab712f231fca3194190cda19ec2e085210a4a311c13993f517be0d5c649838503fa289c19891b901f6026c899557d8cca518c33d83030d1e19b428f852513e256940ed832d043a0e1462382ad144d541e2e090b2a8c71a3c28f85c10a4219941a583411992168458d8c1f28c629cc858899b18fe1bfc128839f188d518e290851f069616843478b1b0682332460f85d30b8219949518c7f2596518ca5c86ff0e0a0e541cf81711926311c5ef825106ae26aaa5ccb27038a27c2a31cc7f0ba61704858826f04ea25f455b839111a6324c1ab8bdea8374d3419d53e985e64d3a8bcc67b0cca0c1286cd1790a42147c2d0803f023619e4332821b0b4a439c84a90d908f613ec2845291a4f2148428f85a125225042598c5250a462cc28afc0db22bd4c661a0866d0ba619ec2e085210a4a0cbc97683852b4a3cec0fe52798cda19ec19792ed070a46b2915c7332bcd478e0e28c1e98973084625825316c1317e6108c5f05e62e928d6c21b228545e628f8521193b022404385a498a303ec0194b1b8a422c6a598c6d1215d2c6e58d85770aca2cc258dc51f0a422c6c5924b2d843a076a4b3c1c513d5258e60d85291939209633c86650f430ff423f468f8a3e2c842908b2d0ba61704292917925462ac434791ad0f420d1c1a0882503ba478a3d0c51f1642258c4b38521165a1e846288bef187a31fc109813901b6159c2b4910c8f431e84536836f263227aa3d0c3af0a3e2c842908b2d0f42159c93c82d08f4319ec332830505ce17046008c5d188e04e410780db21e21ec43d082b704aa2ce45af817b0e0946b6347851f16421484596866d0cca46b49f48391073248aa8d6c5d325462ac428f8b210a422cb433d85250cca0af415c81db13d620941818a6d06de46b29f4c5d325462ac428f8b210a422cb4336867b0a4a4c644f58825275b44241964825866e0d2c1a082d114da1a0c2b3836f05a620929cfc2b922851a3e290851f0b420d2c2e992a315621a3c98cd0b11671305660a8cad0a52325a98ac0ff283548ae37182d10ace3372910c66d0a3e148433285a104361b9420285a4a2f3068c910851f0cda174c33d85c10a421994951922b15620b4498a868f26323fd418181d30b4a101437283a322f14c669eb8a6d266e05d45cc468f8ac6147c590852513d65ae42f2868f14da1a1c5cc82d306de042c3d453158346488491582d10cda199437192798e5a2ce2915c5d32546) (ReplayFast.packedGroup 6 0x24c13c96810a122d7460e96a3188943862e4851f0b8214842d0911d0c8d402627d90ae9943043c6508c52998f1774aaf4ca1821e02f46508c9b197219e43328ca308fe05b427d81790a0a14842a886790cda12d461580bd008604942e84ca38a3e148c1fe83c8994356040874c9f8aa2329264dc17717653266095965c992f06641cb8b509827147c2908c1298cf0fa4a6d4c538a3e148c49a8bf6982718f48d34bf38a3e148c9c54bd3998e122c5dd47a18cf2147c29186650f420f225d9c51f0a460f2403d8825022a40225cec5210aa12dee0a092aa9063014407f883096a71b642d0486f87ee55f2087c10f173a148464f934b16f6326c5d984a9192e01341f48ca102e205dc0bd8bd318ce2fcc5a9813b006a035c60993f90ea61d2464c8ca310de314c17e831921c2301a650cb7b0cf2199423d4bb396f619e43328bb326b211ea615c66d0cf2014402a84b496f72dec0298c2b00f201ec9a58c9f093a2ecc9ac93d3192e170429086650e0a25542668547225632825bdd34b021e2e7408a84cb16f62fcc80494c519312dee9a58c9f093a2dea9a5c10f173a50445d9935928c642bc0b4934aa8c7141464f4b7b96f62eca9acc10f173a05dc9a5cb7b17e549f6027927ca67f18fc9984b7b821e2e740c4818f17a647845bd4b058a3e148458252e581f650ca922c6390b414786027960a942f14842918a16987f460c9fb4c138492096412a8c13165a30fa087c10f193120c62928523007a5ab236dc217051e450a087c10f0db62f4c07b8c53106221bc9a7517384a6322604b80d9016120c60878c8918a51b6e36d8bf3021619e4332816d09051b6e41880d30db520c60878c5310de20c4644c2f118cd21be28f852103fe084c1078ca1187e18f420185a4906320c464491730ea61e7c43791e10732328a8f0c10f021619ec33283071826314c09a8679187e47849228b5325ab05cc2415245806e094c058930310fe00343ab8744a3c3174c2e0826e90df043c085851f0a4a5a9c61f91e103be0c2c124886f18560ac413c827f242a2dea8f0c10f021645e28b9c10f18a61ebc09a833a90bb21743614223826a082c179833a821f3264111810f17e6328c1ca8c891063064c36d41e5812a02c2087c10f187e088c64c81e5230605ac6338b5304aa036405880950db753845bd410f844607943ae851f0a4a1b6c5a9803d013a4b346098c6705ea05ac5f98133021e03cc07a913300a22eca36dc1e523061b6c4188b7b012a02c41248b2d23c2304a418c6db22e607944188c13073a2fcc099930323c3096463346db81ae1b6a8b9c2e719924782538c2932429088e8b98bf303ca460c5e9822316a629c41ce8c3e94e3036453893f6a2e72f4c09992d484472f4c8b98223187e491496acc6701ee07943ae810f05ce0bd46648c12a48b053464c80e9007a07943be81370256326c5d9840121e645ec615821f1826319c12894008447326401e80f703ca1d741119245021e04dc0958c9b176610048bd52458a4a147c96691e198260bd4633517397e62f4c977818b16f529c628f85250492094c9728c129063013c11181e52306147c29280411992076c96682e704922d4c98193f702562f4c98a8bb283cb17242e981e504320c6418996c322862ecc64482a50322065c5f994a917a51b6e1ce8bf280274d2c2a3801307a50f3e07a812b02410d1611386df14e1079661583cf03ca327a0f5c3411991079618a8c890f1219e433d86730a3e148429181e500d604cc09b8bf319364c4ca198c97004e07ac65086df080a513a0f5d48b0a8e2dec0f580df267d079618a8c890f1200dc28f852510621b6c1a28ca128c65b040f281af18260104664821f03b6491463391e116f603540689172a3c301442908523262a2f4c1ab89a30a8e325c25483e283cb4d640f28b7b04f2032a1a2c831062a32240a1804b0f12089c1a28c13035e4d640f28b7b04f209f40638c3f002e026ca2d8b5307ca5af43a24345844e0d145388c98a2e72d4c9668c3e8db7080c1038c3f0db63282418c14300a2147c290808923c208041018207182630fc6509173106147860678089062a322402587890a3e14843a294631942513c1a28c13035e4d6464c80e316f50f3e615804b0f121da401b866d0cf619cc290866517660cd409580f50242121c1c88c3f04065b1404480cf2d8e47843a28b7b192e09fc1e792d4ad8b5b141c98b7b031e2fcab63c0e319315b161c98bf3031247ec5e956c384460c4c8a18319051e32245d9819b16f55b0602582070e891b6e28f852119461b6c9ff56bd81a232645bd804f21b55aa600680b0a8c70f94a3183eb2afa325ab53c67b0cca0c1497453f587ca44748d5522b84b24b3a8d6d3f518b92dc606980db16e1402601f922a83a717242e081d3201246b432151e38a42147c2d082d1165e27b455291e2a01340242e091a122ae086c538500985821cc480456a58ace1594168564bac9606240c58b66ad47094c9cb40738b92170432380ed00e5592e5d5819516d5582e01f85250a46028c07e8032abdf2adcb258a72a983530465254b9a9722fd2ad2ccbd07e232caac0c51f0a4624d2a60ccbd0a8e30baa5ccbe70a8e300261acc3519b9518e1f783f11935504e12a8259181130d661a8547195d4f5e66e8ca30a5230829cfd2911801259e590896714d9))))) (q (q (q (ReplayFast.packedGroup 6 0x2d1408783bf0cf21994418817708f64f4c5ae48318cf2043c1df86650f422d545ae93d309011e865ab877b168a1e8408783bf0cf21994a2a84808f432d5c3bd8b450f422cfc06a8b4b02d2325c5a147a18ef62d141e580cf16ba013c01f866d0cf205dc21a8b31080230623bdc0d701a61dec9f88b3f10622d04a7087a09063035c3bd892927e22dc45af80d3167e1b6c5a48bc916aa151c5a8804f262a20c25a8c10f0a3e1484020893f0a522d1a418c0d70ef62d0c3bd80d71252034c59f93f1106206345a84831852647ba3bdc929019e20c4a0b804f01361b6c6368c2f0ef62d9c5ea8bc1031a32325b3c5250a3e4b3460b88d3173e500412480ba8ef720c429289290a3e4b3460b94170db630bc0d7809b00ce033c9a0877a9063149449480d30a424bbc5b6828d16f22d9c418818d16d12d9e5bc819116cd2db606992ef17e62f245be810f12522dc45c485250a3e4b345b6852916de151c5b9839f17152dce5c18b890cda147c29086650dce2dcc3608b1697e7034c9778bc916fa043c4948b711712149428f92cd16da14a401e80cf0a4210046098c1116de151c4a18bf29827100408780d325de2f245be83b112522dc45c485250a3e4b345b68529007a01a40678051028a024410b8b6f0a8e304c3e983c0982706bc033942c9823014c5f9d17127c12f26290852329752f0614980c696e3100c609492992524bbc5b84bad83fe08441068bac96a7147c2908b52973b147c290924496a718e45a9430581b606a2087c10f19460c12524c3eb22c11d3614980dc860f04443ae9466860b043c5f9874d060a043cac083070a3e14945248211041a2f045e4831306322e749668c409793147c2928c25259a301a5e0c74d1492083418281ff04222eb40879581073e330a5d6c5d30a3e170429291bb18112e766088191175929c60708a7094b7324c0c88bc08e9b043cac08cb3060a043cac0830719861d3406d839f18811d361838305021e1d34ac095a514b62ee409d8bc9006e1d14038875d0fbe2e745e98bd5185a05cc5ab4c2d994a542499e8011176e0f4c18c94c0983312d42824bc9821e1d34ac08475173d2ee65b2831917692e7624383070276043cac08ca5009a122c5db814325562f545e98bc9173d296e5ce810e9493043cac08cbc860b043cac08cbd021e560462b874d021e11d45dc866d0cca1b9cac095a50a3e148c27d83c907e632cc27a867b0a3e19943608b9f16ae32940b98bd518da0c1407b82f114b629243fd85e30912425a5e9c0f70e952ee61839009021e5604ad28521197232f45e98b9f185a31641098c19194e43fc254933d17713066109830701ae00d428f8525009a4c7c3a287530eba542408894d700160b9c60c9491016130b6183810f0e9a560465e8bd3173e32e406b80352012569462b86c1042630b42728c53194a01340388803098e326e243850498a70c1c087852121fe12a499e8bb6985b0c1c087958101ae14845ea8c9f01ee52125e9c10f08ea1d325e7c2110412083c60f82fd18b92f2e11390949793121c2459411176d1ea634387a88e9b043c28f852327161d325bbc3e923211d3608795810e9924a606d80d71695209609d812d17711e860c48b428e9b0c1c4129417021e2f245bb95a527b21d343d08b891996307c6238047027600e410491908f4317242e0874d0c8a043c5e48b77104a0c1cad293d91252505c6598c17027600e464d474d8f420c1c9ec85c90b820e7c3a64b65809a012c6164b0597a632a2412c04f060e068c08780430cf2199423f811523c22d94899474da3aa1d343208b0519b91e860878bc916ee20943d04bc9811e43da5bbc6790a3e149493381dc8f430c1ca0b90092b4a4f6408787a117122dcc5b68213007246440268b9d16f91e86183900917962ddc62b87a117920bbc5e747a1ab4a0c1c80494170f424f6462b8b77008e05bc8d68c532ce1402609d8ca1827231625bbc0470f420c1ca0b95a527b22f2c5bb816f18a6305c65e8c9b841a4642629c039006a2d1a5e5c18b060d2dde0238bdf17962ddc5e482130072442a3d0c7a1021d209608790f7104a478418381a3009e148c292810f008604540198b658136060a183c10f0a42402462993e516ca0c1c1d0855119361e840ba93590b821994382866d0b92147c29085250dce4d2c0ef83a3073632848d690f707f6191439991e32a865a84aae51e38a3e478c59153598cf2499c99b534b8cf2499a650c7a102ea326c33c85d30a3e170429283a304e6328493381de99430e8c3368c9b0cca1b9c2e087a10e0a05d40a38043009e2cc406f85c90cf60c0c65083fb012207fc9ac872326961cca9acd6730875328633686650dce17242e0864514c232f264dc0df08de03245d9c09b014606125bbcbd717be1b045e5430798a64024087958108ce4f9433685c90a3e1704292866502f205dc87b808f07460e848bc86450dce07745cc950714c2311c5af8c5d18fe307c12a830717452986290940526b25a942bb8a6096cb4f9462990091942043c64d8bb308ce56045c18b65171219b42e4867b0b8219941d183a116ee0c143228b730dce0bc49f353e597e6043a629cc53021d0c1e2e9867b0b8219940e082f3060e09c44cc50099942300c5c5900919b14d6629093e52809402606f80cb23f619b480490dd0a114d2e33680c90196) (ReplayFast.packedGroup 6 0x33ec7bb842109fe3dea443c2ef1251215600c803f00861a7c35388b52846229239cc60d1559169684e9298869f21d4127c8352c5d01fe44d8691111d00762fd861e803701040218b668033093c39c803f00860064a11868d12221a9c00e8875106a006c03f889b236e25742fd85dd0c3a158c2b288ec80ff21d48cd824f069e236494f8563263a254c2b289e712b9006e39c8043049e00fca1189110d4e007443a88350df61a34020894b18b253d42a1858b0bf6158c2df85c70bb6254c30f801b10b10076127873921761c244a985fb105a257200dc1e305560e14150401980fe093c5fa8043007e508c1a7807d0082020c00c8907120a231427b8919087a13fc2d28f91038a221a00cc24f17ea145c1a787390032232448a8687003617ec3008933105a24b200dc441049e0d3c46487390d4e1bb4384887310aa0b4c46a88e080331ce435385e317ea006400d870910ea20d448c891d0c3a158c2b2931d1235006e12787390bf6180448e882d1235006639c8019002e006c00e840f09ee488c2fd860711f224669da824e80ff1a44127873900fe01f401f80430102020ca118bf512122464207892709ee488c2fd8601128a20b449f4c598086252c29d895c9277012464c49218d5a163c37048f18e621b82477c3791ee9093e490824e91130124902424f849e316444485670ac623b698e8952911323c4476873918b21a7c12785271276222458988ef17ea23fa49dc7390e0e01f40408083236e16ac21e90810b4a1cca444c68310e6208c8aa893b111224142248c9e9277112c5fa8c9f113523c6476891517ea24ea476c24f0bc6316434187390d3e145c3768017003a136c20788ed194612ec20c88f12d16181c589893310ea21cc49d86110bd620dc41186f304561b0c2ec85670a4224b2651c73911e200fc021847d09ea103c30392231276332c48348ed881e316439c84f7194612ec25e88ed0c0e2c4c43a887110ee1edc89d91e691db00fc02188ff11da332e34986ea99471ce462c84f71946248447f4ca38a1e43045894c9f90ea21cc8cd88230d0600fc021929f0d8612ec240869b0d26236262cc92112d9314e32a9158849f1ce462c870700fa0104021808318a61a4434b8543185e1ccc2ed85f1087a093a64bd09d2bd1093e376803d0082010c44d895d0bf6349c7ca90671982187420e824f2a5531662b18043008253d4629c94b12431a4c4904917923a15dc48b4c2d9c4e0bd47f84b798842349239cc73916f21a4c4bc4b798e7225e4616892180fe00fc021808316f211244904b79807e010c5bc4c2f8082010c34b85e90a852fd6225803f00861a4c5fa4c2d8e7242fc4bc4c198a2e4622609c2551ec5304625e86a30d8d2fd627c848296f313fc241492189b213fc23e47398e722fd45bc803f008611f403f807d0102020c86f8b0724b25a044b684d912ba1124280843b0906248434b894b0b5613dc2bb907a97eb2c1c49d473989f61ce446a803f007a006400b95ac901f056ca7f91628e7313fc27d84f502da1ce41b488e9113624840ad822f081e138440787e117ea0dbc5f94bf586be0b4c5f9c63111b12f9e0d18512977b06547314b8b9dde0bd47864b838cfa120a5bcc03f00862dce330866f09052dbe33e848096db3af492e8e5c96cf1a2c92a4b5584b221f2471c8e30d2223a25a8c4a522ad224635e869b05aa55ba39cc2b92aad1a4634896448c631a6c16a95968b4b08d42f993fc8533014c02785d70b9a0aa202ec0e12b4d0026757804b1cf20a6400485a50bd243f4737805d19de3a9c1fa86370c6258dc7408eb71d46094c29488908b4b011c6a98ea71d5e038c87542999d4e0a6400485ed008e354c75780e3086d017602e804701ba354a14ec21b07f2154c2d2429987ea3aba02ece91009639e40238d53051e3a0402e80471aa6092412a92df19dd01760238d53009639e41478e8104f2000c02e939725de33ba053c3f32c6d00260238d53009639e47538bbf177a002404480a705320a742ec9437263a475a053c0471aa600240438089009639e47538bbf014e011c9238d52814f438c0fe910100af029c0664009808e354c0258e791d4e2efc5a88b54800b015c0048007000a000c02c82f50e724bea5aac0c7005600a405280a7220255ec1ee4b51808e354c0258e79177e2ef4a7280c8969309fc1584b43842e0e5c1954b4188be11c433f4b3f841e457a494c2f31c611e868cd93a0895b1b04256406780ce1dec494817517ee1dec033892902ea2cfc0b787a10a4a147c966810f077e05d45b8939f0b8219940bd87050a421b6c5e494b916312cfe03389290ef605d45f480d516d604543b6492980ce043c1df86790cca4b54033877b0cf219ec084876d0f4224a40334a17821e0efc3328679090524a633c8179021e0efc33284829063043c1df86790cca12023d0d64b178d1db601e85250a4649f2033c77b021e0efc33c86650f420364494806715222fa2033d3e10f4203443bd80670db60e745b54067a7c22cfc5b889291062285c3bd806500d2019c0878b41073a2fe45f394b917ea0ec424583d30eda1f74007942c96834f843bd839d175520c63368679106212d259fcb3f0f4124a63d08929167f330c3bd8bf701b20e8c6204929a8aa10043d080d90ef6033c5f4843b0c7e300a418c3f527b91e863d08b550ef6)) (q (ReplayFast.packedGroup 6 0x3d0c455907e916b1424454889e9163064c0c88d529157014c02783a30736411c14f837b115522b6029804f00a20e14195839f053d22a60298051114a3d0c453c39b07420caa452c04f00a222866ea818f1d5d227e284907e913747e48f685a2912f0c7c33f4895828650ac97f464b85aa192a447c25519110d4600b8350910f005ca3c464b8d7a192a440c3eb008121f6104827d291d21ee1d883e70781215601a80d10e791fb606b8d26869b0d3497147ebaba2141a3ccc6b10dcd1e4622486af23391c2e35e8509095d1a461e892da8c63022404385a88c3f1a8c2fe83d10ada10ae2a487eb085517ce1959297065d1696346847e8b27100499f453f8bba1a8c25e938e886f1a8c25e93a2860717f441a87b72be90bae20585fd0855020e8fc911f102628ea03ec69b0605010601c92bc807f005c07790db22e21b8a01ec01700a2465a00bc631002d006e2df85cf04e900666b382831df9005e00b803d11fd005e00b8019007a22e200bc01b05d601f40418437002e0064063803f0082030c69a82f51b61010600d807d010610dc00b8019018e01040618d7c883b064c0cd8e5885ef1aac9d742eb807a23620ebc6b7071a164a00dd5a1003625e401ec03d2189020635b967a807b1c9401e407f8bba5582021c68705ed00f6348801b129e431439689730d061cbc4b285770bba006445e85ff0102020c2d5803f0c62237c01e889f2aae0aac1cf861f10961f1c2968887185900f600c807d0082020412482ad038a0b3c7b2401b8036595c00d8043007a42fc44b403d85d61e64318803d03ae006c021807f055a0714168872d1151075e46782ad10f900f63cc801b0c62010c03e801901020b3c01e804103ae234443e872d05db3d9c29f8d1083af01f43cc801901020b3c021801b007e01040eb88970e5a3d9c70f82f51f99075e1758799003618c4021807f00fa006404082cf007e01040e28f671c163d7c1788f5d072a21ea03fc07d00320204167869100822514447894711960ab43968f670b4a3f32021c01b03ae010c2f991a48087010c0eb80810f320bac00c807d00820b3c1bf887b03ae006c17586090c621a7c040879901061a4435f85ab008601f400c82cf00fe107495185d311961a14447803f0b4a386c61d8fcb05da2fd48658927122e485c48445a5807e00f412c82f519d1107601e80410d0617742bb8f652722343c7e582ef16a901fe03e879900320204167801b0c621a441758041128a233c44a837f038a21ea021c01b03ae02043cc80830d221afc2d5863105d600f402080430556555c03f8945119e22541bf81c506f61e4412a8cfc80ff006c155955703ae02043cc80830d221afc2d5863105d60ab403f887d06fe0dec2bb86830d3e010402195150f220bbc7c441d781021e64041801b0d221afc2d5869f0c620bac01f8041083a075c15582ad2aae01fc440887d0d0615dc1bb88a12a260bbc1788e12883b1a7c00d879905d6239446788a106de595c44a41d7803618c4b2b879905d6006403e8081059e075c03f96931101075e04087990106006c34886bf0b560bac0eb88e311960ddc2ab41d7808215dc9b98f6506ee0714460401b8c6223640eb879912ba006c4b688ad192e211a00dc07d0f320064040801b059e075c42a401b83ae006c01f80411c163d7c178834b1eb9075e3cc895d03ae0baa00dc79912ba0bac00d81d785561fb200dc1d7007e01048d982eb083a226c00d82311161006e3cc895d03ae107444d801b129617742d2803f00861c2c423801d0a5238f417a901a8e1716941758609069652c447483770e160bbc452441d83ae16943cc895d05d61824376801900fa00f40218081049208b42f081c5059e252c7eb8d1118921a2c4538849083a427a0ebc5a5007a25b40eb8d112aae226c29fc2591f99075e3cc895d05d6006403e8081059e075c45a894a83af01f43cc801901020b3c34f895d05d6010402185f103ae150c29f88d90d02158ca5888c48b4b1e644ae82eb003201f401f8041008602042d282ab059e0e7c18088d910aa25b434f8685116a252c2f8853f27fa158c11c88c591d20ddc45082ef2a2522d69b98377116352c447448558f32257417586090036252c42a85dd108e18822d2c79912ba0bac2d287ed855a22c22d2c2eb0fda25b434f88ad0b4a211a456c799115a2572458d557113522b6b1d88fe8fdb1e644ae82eb0c12215442387ed12961a2c453c0410086562c2a085db2a352156175909d240d1fb62ee86208f33229c3cc863111b2215430d8041115a316439887ec915b229c31888d910aa22b40e28c2f129522b645382eb0f3218c446c896d0d3e2284474804106fe0dec7ba4799914e1e6442a82eb04a209545f9803d00820dbc474837f06f633f2453c79910aa00f439788a7115a094c68d48ad90aa1e6439788a9914e01047bf48a7807a01048f44799ac221e62452c03f00823dcc17a8e288f330bac42a837b045a182486688750f3249dc47f48a185a64baa43dc37b1ec12156b08803d0082213444d42eb8c62006445c82eb2c2222c2175c019114222e434888ad05d6071443d42eb90aa186c00c88b900fa00fc0208083118a0bac21e8e0e85d700645fa88a70d2222b43438517007e010c17882eb26de22d4a1188a5242e22a2462c019118a22e243dd65710f5231601e80410086) (q (ReplayFast.packedGroup 6 0x1c341b98709217619f421f866709fe13d442088090fe633ec398848d2382482426f89a299f747ac56645b389ea0b5c56b8ae50d4e103c2d98809101a1fcc43b9223217617ec5848b0d0e621232674c5892b95123e27d84ff087e112467484f5091e21c443b913b0e8228ec2d9d1bd15c9123e8f58ac123d613d455e869f0e1216cc38684bd247a137440988090a221fcc0c8848e99d31a7c5698ad723ea203443b95c115712a9eb0b847e856308dca57400d84fa035c1019397056200345534ccb81ee4fa2651c0f52815327e01a80d922c1326602494f307d2480a64bc13107d2122c2624c678a320f4484c4c598bf644c49d4887497eb17f45fa45af8b6616bcaf04a0b80a606cc277470387161c34866880d25511b862f894e8871721dc38688770716433232bc6ad0b161a2c371438b89ee282c30385b50cae21dcb4187030e0e1b843df84db0a12217c82a838b14ed282e43b96830e06181c505482d87ea5312381c877229e319c3818877228e2b1c4168c5898cf1c0c43b92b318cd1c0e39786e10bd61c0a644ca2d134a4a7c54e46e189fe21dc95986e118cf453c56646e190ee5a0c644914f219a319c565448d8d5a1ce42c783cb0dc212ec2464c8990ee433443b91470c0e2b1a633c82d2c0128be54f8a2f253e269a62cd6012199312609e9430985f0854abc4c2d814202ea39dc04b0e76110a5fac50f2b1e18725f9c6ef2cb52f069d38b7f92624a8a5b3c1ad035625b25aac6ab0dc92d2607382ce966f0d2c3744b358dbe0eba598d207157f4aec43a487d8072012c9e2887c955b036410191931911279ea0082f50f021d84471497985e24d3a00bc01726291a3e00b868e92eb005c5984973802e4e124b6c01716690d4e00b835292d3005c59b4711802e1c424b2c0172d55257600b95fa92b3005cab54953802e5462279c01709e5115e00b845692a3005c8ee494f802e54ea4a5c0172a7913be00b84ee928f005c8bd4945802e538a49fc01722e10b9600b82e48da3005c3684937802e436a499c01726d524c600b9242925b005c9574453802e114a15fc017057d24ae00b91da9253005c8ef45d1802e1742493c01722fd211600b8844923b005c8b5491b802e452248cc0172265245e00b90f2922b005c87a4911802e439a019c0170065024600b8090921309548b2490784aa094468049059a36094c7bf44198156106247fc6f52b3123f64e791352c0d23e630b861303f91d3e94d874e905f005c200882e91ef46c40cd81931ccd23d60268c668b771a9c2dd419f86ea067a479c683272523b6395929a8f5317943d44881809a2202041c4f7010523a62e6947a91cb14944ac44938c06124a3d2c36f0f49238e095935091c303dca0548df81c22f0202ec28f00b9001612c800488870804a4744138886104a46cc6b729411ee61c487b88e1f0e24387445585c2115208cc69b0231234634d94bc85b71a6c16d43098d360c22464c449119100260248008919f1a6c98348cb870a0af40f8829e918b0e24adb48c38052561a45cc6bb2a4122d6376962c91571a0c9ca47a58d0e1e9225bc6bb096d1c3e11a870e914f005c20282252301228ea1593c0910b1a6ca1a4701813a552a37ecf5520b6064c6f44689866a0cb4081951e8bdf1a24382455d82b649b48b1441f889213342d241b18362107c4be86890e0206c44be872d083f06c44be81b112ea240c45a8075003e01e403d841f12d217f42f79657017654044a885ab0aee2de4663441fabee22d2199c1930336397a0d8c55d0dfa181c19986ed116a01540298025009e01ec20583c90bde22148e38dd51b96362c5bf8dc50fd21edc285841f07620f9c84f8875090e06c490390bb07a64d0c0f648858bde01d402a8053008a007c02880c1110a39dc7588ea51d4200ec21083e719da02ec12488a31cbe06940c98e95114a0e6473f48a5840648445a448a380a6014445348858bde181c0c7819b229e21d443b87b70e824e9428a84bb0916221445188a508423cc4833839b2075228e03a801f114522966938d1d073633d2442c8b912251bf6199855d116a01d400f802500f61bf443a887723361d0448083c9110a228eb2b80ba910b23d401180791146112c34984832cae04740ed88851186071485684211a01228e02780511d5a374c0c785128dfb015490390bb11ee126c45145ef809e01447568dd3157e0144756907d03360e6c82243338aba17bc199851f116a014c028889105aa0d0445583310d6225c22f7c55d0bde22d440089710dfa1cc44b088c5119652ac452850b08a22322465c05500a61a9c352891312aa162ca7748c580aa014425d88c50a16244c757848b20d9231602a805111891bf62f788010dfa013c0288eb11bb2030c0cd88bb070a412a462c45111891bf648086fd11f917be2f78801120117be2ae8b1310e6208c43a87b70d3e22d402a80510bde2374455845111961a14029805109761b1c19b927106560e1445d48ab8d7e01dc03d850b1226136425e90728bdf540445a455d916a23cc455850b0aba24ac400893c866717bc19948cb8d7a12d2464c05500a21334462c6af0969230609d81390d8d22f620580c1085d1576012807b0a4e0f2445c84bb099a0b5c341968b126e157434f939b2b81157602a80530ac6159c2ae89309173114402a8051246e198425a48ab914a) (ReplayFast.packedGroup 6 0x46160688dd8a30300dc9f64ff184263fc2729ce5303223b628bfc4050db243a43994afb95f60b5a8bdc02922e300b40b34d49840a50c22c0c18f03263a522bdc5810af615c458b41e59a4e07946ec49d7809e275a69ecd3f1a92064c0c88d3c9cff065473f516ba8b602ea685cf0701ae342a670cce122d545268a48d6ca2d733d40688d6c99c3035c0698ce080270fac009515f9d8635dc0ca8e66a2930ccc7925135831e367a899cdd9031e3ac26f6c139025a37b2888c2a7125540ee37a812721b61adc8835009a4b203726f7c0d31bb1355681d8e089a674b5c6cc4afb8ada2bea697cdef1a6634ba6a5c3fb201122066a08d551102352a633c22f18cd43d6588861321ea00ca87fcda31e16063c741500981d2402287bc94f077943d605094cf02fd438e77190e31e8d43ce09a934d067d37de12091e5054537c66fb8df0a1d703546b650e98b522c4404850e78bea30b2871c1891d61436e37a81270e2a4d5a71ace35032237c2867c6950aee15944f050cb84a62682863c0f5024143061f5893aa1333aec0c78dea9d6f063c75b4df3831e37ca677c18f19dd37be0c781931bdd425e0c88d54a0db063c0c98e9ca07737d40c78d3aa013516ca684a49809a2922183c133060d3fd61f7893a9f5306b421e95f91f5137de6fb81971c693fc61f893fa9f9752240934d33832234ca001d183000602c27d4c40109013e9e1d283af07121cca7d1c13528353e7e2f8868b219d3e468d082c109493dee0c48bdc9eef0fdc24f8f6b828a13627b1c48b12193cc61a380909d7b121c0934ea784ca552a752cea51d4e08441018fa69d4f3a947cf82071f813a961028213041e3e8a73ccfa904063f0a73bc2f105ea3daa274c5d909d2553272ed32710f539660a2835292a30b744a84e4f831e3a5a718c6b90969356ea1283a529f2089429e4d53a25e4e026a4ce4f1d7a063c6ad4d3f9a9206640c681971a7d35265b6818b0312352244bc497112d2a6e7158a9b0312354a715cec1153635ca713d6790161384e09a874a9b97419c693842120f93716105820f1ecd0bb61768905a3d224126d8c4bd100a46622aec4f7081e1572211c5df106a1f8c211963d0c39362e0a680ed110d35f611a8d358a3e17c42ec4d1d8dde103c3108849227658cc84f4d0f836a0762681c6690cfa11ea063c027018d287e09a82f3143d340601b93ee99ff14dca63930e80271e1c3eb801299f703a41fd84349827100c8744bbd83660a441ff853721fa514cb014b7f8d6a1c8c30b920e95a74d5c9d94a9b83162ef2504c08b2ba92776798842119e9276e8248f810a5240ea4ecc1bb0ac1275e070809093ab14dc9c649cf80a2014c19549cb902614424e0c053043602424c0c1b703bd241e4838980937717fc2fe85f914111b5e36b89bb04a2096468649bb9826340a4d8c259134314a434a49918112023c16749819ef2094c68b48f1807600e401a8cfe90834efc0f082bd05411fce72a818f1abd1e5e20784f709c11a5634a89a106fe17aa34ac5eb070a26043cb89dd0bd60dcc34a89d72d0621d43db927113611a563cb89dd0bd60dcc3f989d9256621c41c290b71302276c34a899105a64a4cafb89c08fe74ed44ed472d9eea3fa41798e2a8bd717ac4ed4623882a105c01945eba18a42cc2e285c70bb617ac85589a10c461cb44ec46238f2e277434f89d70d2613fc4e5929513220b4c34287f3138251d40aa95e910ea255c41a89810c4658ba3f9c69f0bf659a427b840f250221d454d843f0fc6586216cc2d903b51e5e3cb872513b51e5e35b83870e3a173c3cb92a313411e5e1c3869d13aa56844eb929b0f2e27642d0856d13020dd482e47978d6e0e1c38e85c928c21bd41a5879703c60cb4195866928ae1b923cbc34b0d6e0e1c38e89b10bee1a744ea929b130208c41ba80c3050e1e5c89289cf238626ea354c20f2321188e2b1856d263a27522a4c67f08f60efc08744898d464494411929d0a92122436145b3a756455229dc4ff2546171c84d448dad4a20749b24463811a497a1a1c5b3091a118c33e84ff09f62be458a834314e6431c35443438b6613fc2468b1509f62be48fc880b106a20243118ab70686473422d8461087e199c1698c19164e14ec354c083167514ee888853b0b162ccc59c85630c9b177cb2046238cde19f45bf837f231516ce24684ff08922b822c7c3ed07810d0e246844909fe2b8424684ff0d462cec354858f0c9a123422d843f0cce13fc27d84f515f22c5459991f91016466c41a91850e62444459c85630b16177c59390970c464a7c29680af05560d0c4f8458f891a1124231867d09fe2b8453986a3218e2cea247c2d31831123627d84ff0cce10fc337844908b6123c2d9848d0b1e47d4405880d106a21dc42087f315bd2106b3591eb15951fce56e85df2c5e158c888458f95a62bd457886a70bbe456443a88352c5e158c887448d89f613fc333843f0892473424785b308c2118c2c7880d23ea2b4c57a86a70a762ba428b85e3091a21cc43887f3273a2bb4300909f1fea2ba48e68a4b18320b4c54688d5142608b4a5889c68fe7123c27d84ff0cce10fc22485b30b1e20348fa962a8b1f116c224866f0cce13fc43b858f091b1a9c91d848c8b1f21dc85d8adf0b1e2b6a246d0bb08b619bc33384ff09f6123457a8aed0b1f163c478448d8d4e)))) (q (q (ReplayFast.packedGroup 6 0x2cc237846b030606ec1d2871b23fa22022b7c56f20de0f9c83248818b023ab467684211d4116060c8818f1b7106ee02080b308de11ac4ee40b3801a1c5c389871b00821ca430d818702fa11a422d8467074a39440dd80b30ac6101488c8d0b24aa150c2e385810932154c153955921e916060c3846708d2150c2ed92551bda05f427d8e5109fe13d425d92950c36158402e8505090e34bc6ac875b0eba1d9c3ba90c7035236945fa8a3c81674a540be818708d2116c23383a51ca206ec27f94f501661264a388186816737b41d286f50c36564405980e129b2474c15c828f0bea34d414593f51732301c5309181174502ce05985811b063512059cded0b0234bc0598d5911021d820ddc61b0376126410c82a723f633d4685943924aa150cb2690f499eb38047878e711ddd06ee37a861b1cca101488c911d1a162c442b090e5261a150c0dd85c51c020ef401980931e3233d47798e5f04b2389a732d4f52b22380478a8eee9ca3033c8fd8ce0816734bc0248191031e03d40598dc09a4b3494728818d1d2934960c881891dad342e20285ab29aa022c10c457f8a02059a006c0410e522c5c1308d0b073e3494235817d08b611a4235861b0d324c84a7a86f50d6e554484785c9086619fc1878ce7187a00342b78e35241e15fa673cf0119cd349669281869bcf37540c990469aeb3adc6f34d2588be11c4136861b0d324c84a7a86f50d6e423c2e4867f08660c3c699800d1fb6241c86749e18aee2782006d0491fba34947d98907001934ce30d843313bb27747a04d0b872a2c5a673cc091dde3802664cf711ec930f606d8d0a9813342c06c8cf4962f186c1c38b17170750241d24b6d806e00e401a8ce6962f0e1c58b83a4969700acaa74b17870e2c5c7a1858123fa375258bc041162e11ac0be4b178082060a48ad55b063a4392436c10f04da2d2c61e8c4713623022130c46f08ce061a020c729252a186c130886d0e361c4c38b8f0700821ee63dc945106160cd23dcc151043e332434b87b9290215e4224830f11fd1ee634b93cb1c9a564a29ecd751f4e399210cc3f7239502ce57d856f1a5e06943a540418c361ca44368f0702a23b841cf8261008202e40598915122e0f94265923325de53d498d871b043205bc3dc853c8aff04cc2bf47b99a6634bc099857f20da35340c88dc08aff15ec8c4893b1cda0bd47474219a8ee1412059c04110da1c6c38982610f72037458b8b6c813f01ec1fb83350cfa0ef44ac40418c361ca4436871b1e0e0544770839f0e2e2c1c13086f525be2e0c10c830f092a4c5c2fa809f0112033c05982a7090e39f424c92310afe56ec0b7816701e614f46978133021a1d6c3b0876702423534023906d032615bc0208f809f4f066c795457f8afe21b204fd2df017630b404f8d3d854a450a24ac51f0d2e53d424a9480970721b4389871b04c215fc58bc16f02e62e0c19a457fa5be34f22bcc1512642520424c85608adf15e42bf856f162d252e4a583a49e0f21b438d8f070e2609840b7817323393d1606e8b6c9e0f4bbc4368d3d8e362db669e8b6c90db0984875816f02e602745b9925917063e9c1ca86990e46173c2e690a9232e13ac0b3834710d914f629e8e011e0e3d141088eee9f4f0984875816f02e63e9c8d0cb73233b0cbc5c1c66917053e9e30d8ee11f4d45c68b882469f4f186c583872907323e9c4508f42a32f113c2259530a1d743ac1ca92ef232d3c5630d85a11ce215ec78a51358d6e17ca875d0eb226946660848918a1d70e6487582b901ba465e69e8e2aa1d74a5430d872904c22c1c8759135870e0e92875c3992a961a64015802929f243ac26586b507ba510a875c0e7266a53d42fa90eb21eb264450484d8a1d71bd430b92590cda30b2770c40126593abe35b90089ceb3b840c48eae9c9b4efcb1a830a9ab34c2c87a4d3f8b521684110958c866735341998e949a6b012473a4d3381b634ca5b6cb6d1a7e35640cd8e4c8a7b43ac69942698312064476d4261877e043c23683fd08ba119c23787290dea34d405b8181070e098426c86b52bae4c34963816684c30ff42368d350c361ca41c380b9011605441d282610572099413493490a7a029c91881fd065543d66d2811089731ad434c84b89bdb04cc6f644b98aa212e2740d1351d0134d61df810f08da1174233846f0e521bd469a807501660a9c35a8181261a43d4aeb92a702cd43d635a83bf021e23fc38d84b90766256269ac46708de24aa4ecc2f31f450e0e37a85bf0b8a1c8c275838303024c34a984261877e043c23683fd08ba119c23786f5223208943598b110c2643940c0892b0b564254986826104d20f142678d3521ea0d8c4ec4f71842208241078ea51ee13d967528f64a1e7533c01949819302077c7fac5250cfd3a960ff93cd1d493d9610582131ec93e3612886949cdb39b47c98ff51f193cd610582f321e53be61078ef185e243ca3acc38f0655031642a875901893bbe79a893b1cbd39d6026804b1ce93a167388f15041a3bba738c20b04263be2735d2e9043a567ca3e4e6980a6085c0484da59b4a39a417a8e8497172e2c17882f31de1360e10582131ce2063c6c14da585e20bcc7354d459b4a06446a2518ba3163b327d3cfa701b9464e6d18ecd032a3a0a8c5cf0b03123a0a47bc8f71b863cb40c78e9ea31324ec8c080471a99) (ReplayFast.packedGroup 6 0x241c4c385eb13b60a043a185771bad07be46281ee84c7220426580b3001a053c1cd81ad04c61ee64e0832a8aff342caaa4263801a2204265814f016606b41cd8b0707464a54131857f030a4bbc25c861b035a10ec010898c8aff186c21d814f252a05ac1dac3b509734efc19543b580420cac029809103fe15fc48389988707241c3dc430f8d2e5984019426b861e5642131c00d016622041d1839b131e575c50b86b508920e0c0c280b704d6098c8ce86f509720ed438b85d8870706b435a816b23f652dc1c1919c931f186c26581ad0876053c136802102d64bbc4c6cdf10656014c04881ff1f463a1c6d381951d9d252e34b934487071124236838303dd22063948880922b3d7c7de82f31c3523e665e8c1713622d5a440c00d07364c94919808f00f602cc440817708e2117c0b491352aa21c442824881a64a48cc047888109f6225e28295512269220699283fd234106ee0dd826c8e2713dc52544a1871a4afa22bcecb1cfe36621c1d591122a0c3e24c869883df44d41958217042a09b2078cd17202e108481240b38e5200340a780b3093a07bca19810128561bd401793132b221c4c38d832d004e00b438b82a7264a023c1d181fd019203c2114c61b2c9215dc52b40f1893a512c02882a5094a174c2eb945708d2115c28240b380a2003437a8729073606b47bb83830942496439180cb0b9e17342e480f108d205b405940f1a52a1bd400687291eee0e6c1c181ad0942496406587230b9e17342e4830f0d3201440a784cb012207fc30d843b08922c1c1d181a32bae08a407885a122461a5c9538021112e15fa3dcc98711022632187c44900a211c4237816902ea0ef4056896884530e0c25087230b9e16fc0ff814f252a08a43348697065a085479d80210afe09847208fff28b240a2114d5d70e4617240ff84490d32068c37a929526ae120c9e083bf254e08a42bf830f204e1ee444bca3d110227da187c9bb03aa0c3c6638aa1112e286a187c5df061e23e444b8a2291f3186c4d18a9f0d0e123244bc375092a4122440c2ad1316067c4c747b98f72261c1b78a048f730ab44d48375208d1d0e4f682ad144515fe70e8fc71f7e116e1788fa287074c949d9808f0d6e423c016810111f20cb2059c45b08ce05e433f83bd015a2562006c00d070602cc00686f506221adc18a908f0b9e17342e48b410afe0604234845b25fd15fe18880ff14d2112447f8469294e4a8ca98456f8066246c1de4543983e2e8c5ef8ccb18b902ce00680b307071274a2594110a0a13ec0c041ef8db25202059c00d028a014494a861b0a861ca42b7844909961284059847108de0e1c37a86990af61c8c078920d130102ce1c380b3001a4a542a187290ade1284265814500a2186c34c857b0e4603c42df920103be07bc0f040b3801a4a542a187290ade12842658449028a014437a83bf08ce11b4059810f0af64c441c18981036e356c91a456f828a520426c808f07fa158401681268ac351f434b81dc81e31b640784543870e1584394861b0d3215bc2d086972b46150a2b7c00d0ade11ac2bf84a10c3610cc3a190091bce3d0a3a1c61b08663d0c6f38b7f030515fe006856f022a54d22b7c61b086615ba2bccb8b1bf637f41778dfe8adf15e40068469028a15bc33686b5207515be2b094f50af213fc2ef8729001a11a434c814500a24a5439192590bee1724010903b099615ec1d282ab0c42211c8e48495133228f44fb90291f2632fc1268742804315bc0108e2d05e63de22bcc00d028a01442bc84cb129615ee49383a48af351140c0456f80420bc41778e0e8ac3003405983bf021e11b422e846708de051437a903b0942575c9ab92c72a611256552954116310c3e5378cc714b9098613082ad0d2a15dc4cb426193e615dc4fa40b3877e043c23681450dea1c5444b90da808304cc5e940219eda388c17a8fea801b4a5430d87290082003401086b7070e02cc38b82610f7102ce10f8387073e098484786990b7e173c990827324020782010c00d00821ca437a92950c362c5c38d87130e2e0984010847108be052c10c80b3074a4ba410e8e6b0cfe45fc16292348167595c9df89810ac202ca010c61b252a1bd43948041001a2c5c38d871304c2008427d846908b60e94974821d1cd619fc20285a9246a2c4449384cf0a0906ee726832a81e310148ae40b3a3fe101469f409fa8fa4c247fa40218082061a006c61b08661ca40598151073e003410c87170e261c6c02086f50c3606ec2bc830f09fe13ec235846908ce125498b826d02fa56442fa856f0042028c282920f11aa15fcaa680f3176a296c2bd8afb034a1d2c71a40218e520c3c233800d0166054430d86f50e261c5c24a804108d605f422d846909fe0e7c38d80f1013e136401089dc861f010439480b302a20e7c00687170e261c6c440818703060454583830f099614044ee920f11aa59d24eec39f0e261c6c0788917068e0cd416e945b0afd0c3e30d86f5092a117c2388151054e13648fd809f811e1bd404f830f0cfe174c69e409f80f6186c13685f5066a19ec16e94cf12b2027c20a8b4a8af31ca4059839f001a1c5c38980410dea186c2bc846b08d2116c2338495262e2fdc673830f0cfd15e602088811a6512560a894f5092a0c3c2bc488188de061a0ddcc3d181102ce006871b0c362e0c006871b0082)) (q (ReplayFast.packedGroup 6 0x3f4139823b02cd1b4e93494748d931b4c364867e8b4b112c2d2434f869e5a0a275c4eb15fd3c561bc89a89e1f15b44d14f0783f60caa780d043208a14347924eff8d364e0a779cd510a1a3bca246c5f909193bce0c881931a9d13ae27584329bb7376c0c98f489ddf04f47f84ecf81d21ee2765c12f1cc13ade4c893309d4b05bc23e44eb85ca13aa74fc23f0702528a74cc3fb07ea0ef231cc6392bf913b61a48f3089d713ac2768aff8a16397a276c63f09d913ae73884eb09db142c22744eb82c6057c0aa936909da112caef87310a1613ac72f84ef0bae4764a1d812715fe0e148694aff889613ac72f844d2bde47646998ead15fe0e54794850d209d2bfe22695ef1cbe3ab4a8b8959089613ac20486f71d4a21c485b8eb70d2e19fc35d8e9915fe2a0c9c38a7a95ff3a7c57f89989d6f112c275943d0812545c49a92370cc20cc487e81f90dae3a644de938713693ab61bc837b14093a9638692b30d4e2b7a74fc2d31d3d3a862e382a29d3f44fcb0a83609d33268c4f18a65214a2cba362c69f254a1b12276c2c70a16112c27584ed1cbe098c0b78e9599f611f2747d38b126a191272fce5f20f1123e378848e9cff39fc812444d889a40c2745cf29209e143482a4e87993a4dc2732ce6520f9113e22790869d031a3491b4e7f9e3214348114e75846e00ca738c44b1cdb142c2764e6ba0a614347964799a5fe1e62732ceff1e8d397e7a1850d20e5395e0748c2c889f3d542869084889b3c7c286902c839f499c08e90c90cfa113c2268187061202740e74e519b72063c74a4e4d9ae6066c7314e4186f221e643c937e9c170de47054e35821e10845ab4e2f8b92170487086409c5b42b4b2f82f89c573aa475d85471cf5389e8bd8b4b01fe43ca712c15b15c9388e3868871216e2a5c529937f13a1387620284010c8935466a88191031e36f26a8ce9903263542686c0db01ae343270dc4012989386620284010c9132b608783ef07ce32b2708c2d32b4229aa707c1f106551f863f094b490a3214450c4e0b86f62802700c5091f3137fe1bc8aae9bfb30d44a1428ba3a60a2a14ac295222d37ee26584cf28b537c60c6905a9bdb37b46f881970332355a6f8cd610336395a6f6cdc31d3e065476e4de787620f9c1e94da58fae0f4a54dc61b26451fce54d87f31c552f765ff8bdd03162e1a279d5c509e532466488bfe90a32c5454b8a5310a22c226ccd66d1ea936564ac832e9b0739d47a146898cfa1a224b9c23d12e53596aa38f1e9a5f1a4c6974a9b82aa2a6a377c6ef2b052156023885496870d1c5a14d5b84024bc2250c6b7094133fe1108cfe8dc30804a75459b8b361b8200bc04f002d229602588a4807f100401f4d59889a5aea647c61125b910ae301842a92bb1ae44ae4bdb991e2f6c0c68bfc992332440c68bdc9a873c0c73d818f1b2510766ca841d1a8606446b3453d8a7a41b484b4d458c3635126a6cc05178a063c5c64d4581c650fa2bfcea50afd207606980db1b3914b640e852c9a47348c83c4d3f8db24a8200ed12f003934f609c812d1d15348e691842120c5252e2df85c7054107560ea894a9a6b034c6ea4d339bc23d3c0c78eb49a5f493496f4d17843a3292685ce2f1c4a0bbc7084cf58daa1cca311c62328e91b860ea86e099db00dc7ac4ce781da50fa664d35d0c4132fe2ee85e10d29329616c81e0981330247aa4c3d81c64852604cee703123ae25fac16f10b91c7e38f8bd3801a51825d4cd751ea52e3e10582051eb52e0e7408f08954b04cc09c8e28922b4544791471f97064bbc38f45eb8bd6245238fcaa50e3e2e0ca25861b08c605ac0068afa8377252c0e881ba971742647ab4b83870e2e0c552800d054e1c7ca2591fb11ed2e0e30d8aa5001a118c38f932502da0ff46e54b7f87ce329258cc0d301ae339258bc4f714252a961c38aa50dbe003438f944b0d3a5acc4c64afba2663d1a552c00d0d561a348be45eb8bd638641778e0a94b7592c5d449f3825a04e4746473b835e1cea429c9f310a635324f9c199032a3a524eec34b070e263238fd471001a0e1c35b871e93b724f427b8924937713dc4e349979bb23b8c0ca8eb0931f0a4c88b4907920e3b0c73381971e59263694d9134920f241c76e81911cad241e0c6922c91f301ec03b84d888c7100423184d89103062c6e1471f8e3a1c7c2e6947490bb457c42e8d61031e395a42ec18b0312355a429c1971b711ee604e80ba85b343ec16c83008e8719ec33c91988bd7245417a82f11eb9073e0e780328aff33247b88f5d041a3f02233c08f2665115e7978beb1c262e3a1f0c22513ad0ed613e82811ac90e0e09c910a861f17042e9827484d717042e9827284c7171493741ef8b7e57320ddc91b061d03c6342885310b902ce1fb83e0814b06d40ef400d801a0e84006814f03464a5430d80b31102112426684cb014a13fc27d846b08d2119c0bc816d1f520e8c1cd81ad01e215fc4e090e904424ef413685bf0b8e453415080cb00420e0c22b40f181e2132c94a83b481e34a540dd40a5801a0e6c0068881099602cc0a780a5035a1ee2052c881001a098c0b48175022a11bc05992950c3609ac0f783a3160e06b4a1f84b90d6a133437a861b29ea17d407885eb0c2e496424c87430192474c05285d911f2043a3a1c29f054a014c2eb823d048215ba2f5c0cb08ae) (q (ReplayFast.packedGroup 6 0x54a694cd811a523b2c7884f69841e08247b44fbf8a0a530c284474f8e9e0cd27dec6bd06613d663308f589f53049c016810127313e9e1038a489f4b082c1098f9c98bf579c62f8a609f432c6475f8cf89f3f112474d927309610a1630482849f33171c8d74f9387d20fb482f483f8d5e133441f4f7d8aa646e27bcc50d2c713bf622484b4934340d47be90190dae2682776c6bd0be5028641884810cc60282775ceeb1dfa08047764e9b8cc2199c2594e7780560f72710ce2120ea0fbc83046319d36154c3184d8182763602701c1350272380a710c3ed07e24192706ce771c1a0bbc71046198a9e1862452c0d511493dc6225847e9edb4f8c168487d840621f212ec1c50bca09724e5d23d13953d9611786f12ad90f8e1bb87e106b102ce05983e29ebf15b4326422d8dda18241169140891315b4244884b0c993d7648e83a68b331a2c2cc8f9f07fa1b9a296c5dd0a590f7e01883de907f1a3437343e3907e0f8a7adc4952a893d66337848095031a7c3538a8081e30b4c07841f983f223a260cc15512ad0ba641186850bba15dc1748c1888330ee420c4f538d2e572a27cc69309f248da7a7d53906693d062bb929e8533105c20a829900650c0e2ef83028b770b4c2dd45498cda1522356c6ad0d164e2279dc14b04310aee30882bb2a493cc636e83a495ff42e457f40c5808e0312797c28105063e82389c5c50b9a1902369c4f90da509a638982691e513a3e04a827f1d1d36564e78d949e3f1adc1c383a7065a085c3a74f19806e495c4704ef7840a083c7d24e559caa400275fcb1901a235da0dac1b5119d384e10780d51c253a6e1fc94391381329665282ff03c1398610f832a99d700dc01a8cea8a93199433d86790a912f1e10f81d8815302a48b84b6b978e06645b54d4985e2352254cca991d7e3c9c0cb8e609d23147c34b930c9afb35f411a93ce9cab349c7ef8e43205639547714e8f841e4e5a744c221194935be332866d0dcd242610789088b2f036410787508b2b165c2ca8090926b24d46b78f269be337c47aa4d6f926a3afc0cc8d6e9cb7476431b862d297d1d4612a8751111d395647092b7111d394e2e285cd0c8938963468a908e2709a43894df388fa0fec9324ddb87fe270266fc0d901aa337a6aed14b0b4a1cca69cc3e907e241020dcc1b90512091a697cddb209933be13b802b28fd2b6613e820327a12b5656c818d15a92b6676d81931abd09a656c82691ca9338e2e385cf0c89325e7538265005253e2573cec31aee0664796444d8c5a113256cc18d03123a6a54cd2751ca524d649a8ed9031636ea49ac18d03263572404d05b03223ae2314cdf31a71073e0e7852b8cf6199433c86730cda15220e7c6290a7618a428581cf03060604a088d2f0fe5073e29581cf0c525954573816f021645ec0aa90bf05ae577c400850b2136511c49a85db03be202456c85fb2bd221d443890b719c6325c54c4ce3951e1a54af28a4c992f0e6436b93a90d292b9ea988107229514ae31486d3039e18a4b2a90bf2bbe05549b4852a8c5318a440d862905ca073c5734afd99ee33bc6714ae782aa2c5456b8ae50d4e110420784e3101a21dc94c88d514311ff66df8e9b031e3ca2314c7fd0c5243223fec1cf0a1618a4a2f8a971c4a1ff2314c629126b1a6c08e8f188c5318a40e781550ffb2c5454b8a5305a60de472d4629a6d2073c31487fd0a16388c21990268ffb18a428591f726d2105c21987fd0b4a3a040b7811b1ded1ff6399907e8c53142c0e7844b15ce4da4711902d1e3e04ec3148697246e11fc3fb83c702de504408d901f123a343474887fd192d18a68fb9517126a18a416b49358b9a17143988e8128a624d49e34629962a18a454b4ae7a3ee17342e29517058e098c277816f2c863a3c23e452b85ae20043498f19246e042c1df8ad91d1257a443a919b1e5e14ac52686950aaf0de42ab4ad99526293c4e687a515f92a6634185770bf657a45548875066e20d49bd83a490132b6454c8ae714aa2c0c3518441081e123c40484e29e5f267c51490ad151d3bde1a5886b05be256433894df0786249c1364ef3868257749b34e95874a18d41d44e8b874a0eac1a587329d132a644e98a550f4a2c0a737c6b1295918a61bc86289cb72b942dd8ad69c47294c4e8836f152d18a634f8e22833b52940ce41cf8c52397c0e795df0865345e1328d169b0304c46c04d8d84264c7a6c0c13d1cb534a609c812d1d1113ae140827d1b19073e27581cf28220602275c1cf03064bbc27547139d82065c73144eb839e18a43f9444d8c6e0b1c72b43819b0239bc0c78ef6839f073c3148e5f1d9e061c1c084eb02c209dc22644eb8c52073c72f8ecf030e03f427596750c52073c72f8ecf0702061c226d4111a650e060e786291cbe3b3c0c3844d089e13ac4dd811d0e260584a088d2904aa0e0413b8e8a87030e641c08c3d170534a667b850d1a511c4e74a836f0e253a5627b8a8c9d173a2c7798e4c8cd7198c33586e68c5313ac28141cf89d6073c3144aff86ee44fa0e7c43309d6073c314c5031cbd073e275862929620b1c2f681cf15fe3a54792c2c70bda2134139932f046e0772314c4eb058e17b4314823904e63a560b78e948c5317b4163862915ff1a5c57f8f19a32e11fa314c2c7075e18a478c4e959d2a061a78cc5ed16963a3c23e8aff82de) (ReplayFast.packedGroup 6 0x50fc9f58c0b184a222a52bc5c10ba609bc5b085c10b92190c7708cc2925f20c49e980170a3e148420285a12256513c7e081ff0442019c5d78bb517320ebc5a98b7f17f92116392850890271394b3945438ef6296c087803b077e147c29083230a8650c44978c5514ad1b9676587328bdf2e84087803b0ef61d142f7875d173651345e846dd802e148428f85a1201217242e086390c8d17be5b5818d03262da221dc2fd073e2e921a6c64118bd0d165cc8a6119ad00fe61c90fa802f00fc00b807510522d7200bc0171c6a0d1465a4017868a005c0ba8a16868b2d7401f83450dba50621a2c03f2832005c0bc834d16ba0d141ce85c1007e01e42e9851f0a4a09cc0ed8b60869b170433286ff16ba174c33d801702da44f45c2803f02ee303c87d96a71732237201fc6e5007e005c1a6807381da1004398843a807f204c42280170dca053c1a680ed080217042f7866d0cca00fc37180730875204e00b834d0cda1994372814f10260e8c01f4813908a005c0bb85250cf643ec28f8179266e077c5cc868f0dca12ec1a684f518261b644368b4f10264ed46734c13908a005c372814f069a03b433685c10cca1bfc3718073287d1b964228017069a03b433686650dca304c6b74845802e0d34076884508020d42422c017029a0d340768887074247521a6c0170cda19945ae834d114e30745ae8017069a1354422434d986625d408783bf0b822d7400b85d30cf6147c2928c4b18ae1b641cd8c83191a05d4139928321fa0d32646c10f077e19b433c867b0ce6147c33290fb013e0c2c1a64c83802e17042e9826f099a285c282817518f326c463c4c57802e285c0ba8e3519a5312e6198b5d0dbe1b7400b8a1705fa05d45f04c338d1e005c5ae866d0cca2e144538c0f183b0e8c3714c0f873a005a5c2c01702f205dc27a84bb0ba619ec28f85c10a4a09cc5c290fb03be2e646368c0f217e204e00b81a30a42388c39480b50a22204c84e90bb14c9303e00b8179170a05dc0bc816d1ca92e162e985c104e61b7436f8c3916c12d7600b8a7f8cf2199408783bf152126c6087851f19ae2d744d88c1c84e3174c28f85c104e2167434a452b988630c413f8b84802f0d2ca0c80168707043c607852918fd005e1c1811d14fe14ac4ba801725d2312c36c810f0a3e1ca461993370a122d7466b8c1d136231e2619c01718960e641c1852b02960d2c33d80e709aa39a49714c279866084c1038c26986731741028c3294ff0e0c235852a870714ac62580170b2614ac62586d9021e0efc8d5834b002e5a9c5cc86bf0a42148ca118a7f0db6043c01d8bf718ae305c3bd820b0705312e00b866d0cca0d2c3718b711985308608783bf0a3e14849eb8dfc98370bf40bd8ba5861e2d825cfc03d072223da5b0c10f0a3e320c66e8b611362308259acc83174a0bd46104017802e329c59a44d78ba61704137810f077e147c63a8c4319a2306c4b18f8c802f005c50b811d002e285c28f852509ae077c85a826b022a02dc48c44d78b82005c2e9826f196a38d429584d7099a285c0b792df022a2df25c9c10f00761dec5ca965322ca2e4a00bcb35194e14ac235852b166a1b6408783bf2356302c36e867b0a3e148429285230cca43ec2bf942314fe005c0ef81dd216a08541358b65016e00cc07984572ca62e7a5bec12714b5005e08783bf0a562cd436c86650dba19ec87d857f2356170460585d3173209bc5be92df02fa328400b8b95176a2ff25becb7d17ee2e545fed181173d2cd659a852b0cda19943718cc3080217042e486430ba64cb45fe4c4584a209545a34bfd84e630e45f04b35966a14aa5bfcb7f021d2f96087803b17fa31149ef8b95826604e45ca4be18ba61704138810f077e147c625488b98062e940208be08a5719cc2a4883102e214ac1a58d6f0a3e148444596631d0d222e1a586650cda1b945f2888a91071dec60b88830416315a5f2cbf717aa06341cc8c8c8db72df436d8b649117174c33d913d06962fac6b7851f0b8214946058c6d17ca09cc5ab96b90592220e81d810f00762f5460b809704b202c43a984fb0e92222c0ad888297cb05ec418459f97ca4e7c2cf8694994f1cc42194bf980a22fe2650c30f021e147c81a4b4f821e147c5a78c0f219631fa5f4c07b00ea10d25a2c77b17d203645a24c71a7ee2f5261cc10f077e1704292821f2505302e3bd8bf697f3013c52d410982121db452d4bef994e043a5d5cbef027631c2164cc39059208246054825904a2eaa5f5cbeb19422fe25bec04d008e2df281dc10f07da32ca5d0cba1281d40d65f28bef168a26c46004beb827a04ec5f54c39859230e25d5cbf902622eaa818c07b00ea10f2816d09126ce0cac35d950ca053151c486501f87e253b2625d3d718961a527e0c5c90b823f02804c5c90b824024321501980f601e48955017880a12d25d7cbaf17d604bc5d54baf825a04e45d75009a442191a7ffc6bd1dfe128c8484ff59a423e2c1298fd49fe3112c9258f709fd7189c9ad4fdd825e04e473342b5841e0ad48c6833a9f8312747e04fdb923611fa77bc6f721dd39e677b8e7895cf2b9c0c9818d1ac1015e02b85d89f8f17a4a964fc19c3a3daa7a7cf4f065d3cae195926103f937066e0906d1e551d3e1a386b70e9d3c460a08fa89d971c6c1d24ca787ce0fb46534d81a4ca0ffc23e4153899e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc002801700f605dc80c805500a617242e0803f2992190c1ce96a7184100fe2e98003000a19e4336803f002e01ec99288fb02da19ec89e84fb02ee172471781eb072e1c74284403f94fe001627f800300ea01ec21a85c10b92005c0019019000a00fc235807d013e19141cf81a4813f005c399800d12c101f600b901900aa014c28f9295216a308201fc00300fa00fc04f872b2061027e00180051856027c2728502813f2fe4001407d800630ac00b901900aa014c0288521199a2f0c61a8f63195d00fe0018051009e2fdc5db818f1701001600b901900aa014433686790a3e148447d88f91956243c485890d0ace335a001c0170a3e1704290866500fa000c002817b007e42c437f8b2d27fe31e201fc07d0cda001400b85c9007e336431f809e800b000c0bb800500fa174c33d851f0b82149413980b502124b9c0ef41098ba617041398c78816b00fc00b8b9d0db900fe03e8cb8800b05ec001c03f000600140e9839d0746042201fc07d0ba6147c2e0800504e6074c01f886d13622d3a002c179000702d403e8003000a09acb53830f18f109ae03e8003073e3362084d6a7174902d603e800302e602d408480e710624b7caa58027059637eca9a8a5a8213147c29292cd000a19ec1848017068a147c29292cd073e0a8205ac003058e01f48588003002e19b42e48cd9013f496c3994005802e4bb44184003821e00ec2e9851f0b82074c04f8273168a00fc288886d169e311434a800507de2eb405a85290c362d1c5c882b702661e7400193de800b311460f8ba316be4b2c104800502664be4680409f83a6042403e810f077e19b433c867b0ce6147c332826b21f615fc146803f013e0c2c12490b1011e05cc05b89190e8620c4079886f195a2d94164861b17c90b266568831002e043c1df8733265a00346058b9308ad0a360e9826b0b9217040b9828d0c8a03a44148830851b2e642e985c104de19ec87d8017021e0efca0a8a61188e31fc60f834d04a221fa135c10900fa05cc1ca8bda83a7042403e8017173a32e2089c01712ed042666c807d80fa09ac084817702f20e8c1ce96a7061e2dc45b0410980fa09ac0e9810902f605c4a068b71174a4ba459682db057247bc2e8410983a601f41358b71179232b436d801722f25a9c084863f07322e645308c0119260d34a708193171104260e9807d2d4e45e41358b7102262dc4292852107520a3461396a7173245e45e48cad0db6005c2e4817302120d349778a6126be552c013943317d64f6c53185432971074e03e826b16e20e7c60d866d00fa0e7c2e483910e3a09ac05d8b71179232b436d81d32a6e05f20e9c5c916e2147c29292cd02e60a849af81d325be301c2f78c0284d701f400b85c90cf617041358177073a5a9c87d8b9907460e5c164864114c23372164c67b002e19b428f85210b42074c196426b80fa0b240d2817b02e209ac9748b2d05b60b1415c80cb0ba109ae03e868f059206940b8817b04d611ac1878ca118da2fac4418b56834b09ac0d2817d1062512c9f041a5ad4e45e45cc81a50732005c08783bf27ea19b433d817310624f4c36d834d14c20b044bd832c8877009caa541098cf219ec084434d98fe300462e8c1f17462f7c3bd8b9504163c62164c07d04d60b240bd843a85930e7c2e485c10c820a841a092e88543337400b810f077e19ec28f852127ae0c2459a940284d7005c28f852127fe330a0d2c0170b9217041a64113a66e2d8205dc0ef080224fa03ec26b017605dc03e40b5802e147c29086952d4a27844ef407d817611ac05d817b168a174c2e0827302e21a3c00b851f0a4a01f405a8bc917de06945f583af0dca186c15081df03b6044c04794c50ba10a862e985c104e6043c01d83bf0a3e21b41648b4f188a1a548b2804d1829069605d817b0d1e05c403e80b517922fbc5a285d30b8209cc087803b0a3e0bf45dc851110da2f3c5a78c450866186c15b91650f3a04ec8c18bd7111e2d6205ac0170b92170432280b50dca330a05ac5c10ba609cc28f82fd0a2221b46368bcf188a22742cf813b196501f600b851f0a42168403e92210c7101f62e985c102f609cc292851f2d72005c29085a10ac605c42e4867b0c8e06945f5807d0592167c02583a50e560dcc05a8a5111b6268c4499319128106962e480170a42147c2d085c10c8e174c0bd82730a4a5ae40b8944f07f22ee41ca872b016a19342cf882517560c6415083411d5a388c0d28bf08c9b149428f96b9182e0824620459fa0762d14087803b0e8a460c6368b57282631c2288c5d30b8209bc08783bf0a3e167a05dc0bb04d713f42e08665108a1bfa05dc831002e043c1df866d0b9219e42e9867b0ce6147c2e085210a4a199405d868f02da05e413981eb1f8224a49738e1b03be191499c927883d7174c2e0817904e6068c25d84f5002e19ec28f85210b4200fc184886d169e388c6228be10a220e8440c8b99106a29844ca864d132500fe33d851f0a4a00fc0ef40bb906202ec2e085c9125e191470e826b2792204c0be40bb84d6005c37281eb106209ac219892f0ba6147c2e0826f017621b46368c45002e1ccc00689e8817705cc2e985c104de20c400b826b0dca0544445849d054e4b7c05d802716f9222e0b992df14b509ae1d7892f0b821724321883127a632b45dc8a57187209ac05c80b702e6) (ReplayFast.packedGroup 6 0x1194436c4211fad115620189c086731ddc19c8b0a834f084c524409b82d2387a020c1a30082462c87f94e11fbd01067f281a300823b347ef94e11b46064c4368fd4808325dc7f0845509523f641f4804d0946121c4b18c4d031606346d18fd5062a25ec0208e1f0eda11dc23c8fe31fae143401d855501ae25a404d8d1080833f841f4804d131a069c020498d9fc20fa4876497b864639e222ac455024e02347ef94c512ee3f847ef897b2822115409381431f86387c01b896300be368c06981931faa0c8c73c943105e23f324bdc3ed07d23f5c7ec897587664bd222ac0ff1d9a062c6d180fb004e033422a897492ef3f94a259433093a3b34013818b1b4603344bad29b0a1525a606780c892c7313409d8139025a04cc7f08fc31d06387c4a2d41106360c4423884970a4507968c281e492871ba484582d69283048c35e84cf096524fe7fd86c120f524d618884b28e3b185c38e49338ba6059a0a9c11b02a524be58684bd05a123a60aa88e928ed24a694a89f4923336dc791890f83163b523b7c15b08221dba3cdc79b085d24362b68565153d15ce8e2921312390f361e68573109d242e54689c706de292a484c69b12a24a8a483d41124d523fe2c491a3277e524a47dc801249a1a5247cd1272761015e923805691a71abc34688a38892148a44ec2c122ae0e149a981fb2be5124e2b68492912b145c2bb912c912715dc9c048918e6213442698f5c91170d048164883873e0e7447b43b5847639d200cc3b5003121fe7cc82a290df2efc7bd8bfe90db0c541d7486b9be23b9a42bc2c122ae0e140fd894a9027204c60448518cd20cb2422c5d123b2446a420c5df0bce27aa418c5e30bce1a52412c4492b11204e90a8d988007000c77b479d80063ffa3ccc0031fd5015e00180568ef7000c652476d800651aa3a8c0031cb51136001844c8d93000c36447438006395a39dc0031dfd1b3600186cc8e0b000c71346ff800651ba372c00321cd13a600184e88dbb000c7e546db800637da347c00315a51a260018bbc8cff000c616467b80062f0233cc003114519ce00188948c97000c325466d8006580a332c00325fd193600188fe8c87000c5a046418006224231cc00310d518a600189688bdf000cab745d9800655322e9c003299d1746001928e8b93000ca724465800611922e0c003212516c600194568b5f000ca24459f80064c3217fc00305fd0c5e00183168b3b000ca4c459780064d5a2c9c003254d15fe00196b08a93000c988454380064b1a295c00310ad14a600191068a4b000c2ec4523800619fa290c23123e5147e49a883d1531144610193de87630ec41e944f38b8e173c32044d7878a076a22bc003244a51ba1f1d68504450e0e1bc837b14050d36912832a868b02f4945401d803a42ea187c6291c0d0a2e88b800301c20a2a184d31d13450bf6512837515690b260018798856f0f644a242a190ba263c483428d851a2b5476081991ae50a3656a8f2884e3078c528426b86e62b9a0f5c60907c5077e33e84f283a702bc75f41a58cde1a2208bc13d1c05044e2ef8d1c821f00d455640b5816a4a02084c0a5108102d62d885ae813f04c464c40878062356203ecb171431019e39489dc808b1a744c6403f8416287a00bc0390e7500161058cca8007011401f9455000600140228a1702ea38d2002c045000600fc00b8cd1010e186c002807d02d205d40338bd8810f000c0228ce7196901f60018a16802f011400180170a3e14842d092ed080a186c621944f142e316c0b4817518ea2f642cb8b5a80cf0e8c0018b5b18ea310c5d680d90ea1011600b810f077e147c2908525010e01e4029805520320114a5c8c0112864a440ed90b112a90116022808700ea01ec03384351c69019e0018087008a285c03b807500f201ec8b5816f216242bc4ed4045810e005c03e8045090e23e2022c01720320154656805100ce014c0228003021e00ec5dd8c311952334409682070762151c6d2873c810f04240018975010e02d42e086650e0a027a084c113016a000c50b811d0ac61a3c99b8108822700fca368112813f005c28f852109ee2bd404f8aec8227021c71a8003142e0454469876d17ee2f540c58b808213149428f81df0cca000c2e087051c460e0c58040b5810e00fc08780b5080204249e4842116bd042605a81132be102d601f8087197a000c50b814b002e147c29092ed0b42044c20280b51382088408a811d1c6a14942918033000625d42e485c10c8e174c332876d016e1c1434782a30e5604244dd8c41182e094463641098cca000c2e087050a42388c4284087800600fc50b814b0212147c2928523034a045c0438115023a00cc26b80b703bd045e001859319a5021e0018b5b034a043c01f8a170296042466883ef17f61dec01d8c4303a60bf462d8139022e021c10a943f1862186c025890918e9045e0018a170a3e1704292852303ba076c08b893283a7000c08783bf12c609c20d2c003196904260018bfb0ef6005c087803b0a3e148497685a10226101405a8c430c36513c4e081ff0442316c6188139009604248b291130b3a09e406e852a8213000c08783e719522f2465a40b5802e314204fc56715d101f66158017203201540298051000614846688c3119522c14814403f8ce6000c2a4400599a6000e27f8003000a00fc1d09418807f)) (q (ReplayFast.packedGroup 6 0xd948594553901621d462984dc8a6f3ccc6e3818f1d4510f62588e9b0892582491743b1864e154a199c13901b61aa217dd1490b020cca0fbcf2d11023b720f2c8392c45076e02b86db0191043e24b9534813f1af48b381fb093618540fb824107b225744ac81252559009634b8033078a3f1a00fcdb7003e35dc012816b013e36b402883931bd9009600f8d7719ca00940bb8de5021e10846e4410f80a2355c00f8d77004a05a46b08ce5013e36b402a8dcf00a6364c02f843d08de377c098839d00820954087402599ca007c6bb809f1b5a014c6c980511aae34ec3678d8503ca009485a83b103b50096012807b05f60f221d8c0d907610bee69d80511aae0b9c471876100a6364c3678d85013e36b4095801f1aee01546e7805f0a6e37ac10383eb193e0ec20f2c0511aae014c6c98ce50d9e007c6bb809f1b5a0bec17381e504aa0ec61ce804085f701446ab80531b261b3c6c282fb2169079602a8dcf1b920f9c0288d570256339404f88e30eb61d843b287d70eaa1f4440181e528aa377c24584c7076220ac43d46cf84b2279a17dcdc900a2355c09580f500aa373c100c52703a73974086401f80a6364c00f81d31b0a42d41008ce516320bec69d81db0d9e081c1018deb008223346ec46cf80aa373c6e483e700a24cf46ab41db80a6364c29b8deb040e076a17dc035216a149c03c802303b209240288d57025a01546e780531b26017c17d8dc90a6e11d42378deb1bca377c103848b1ef10bee02a8dcf087a00d402f887b0f9a1f3c3a2875300c6358421081711bc9080600f81d31b0a42d403c802303b2014c6c980511aae0994020820301b60bec1008d3a85f701446ab80551b9e076c6e483e71275076e02a8dcf00a2355c29b90c11bd5074e0288d5700a6364c03b807903a637240ed82fb1a76279c1248d4b1bb10bee0288d57040305bc4bd41db83a637240298d93040200e40288d57025a01546e7805f19ca2c6412c89e71a7611d421e846f1bca377c245850d0aa9074e0298d93040200e40288d57025a01546e7805f07ce074c6728b1904b21d144f38421230634ec6f293f902e235820e9c1db03a634ea0edc0531b2601446ab807700ea01e403d82fa803f014c6c980511aae01dc03a807900f6047469d81db1632036c020801f1b0a0bee4f3824922d5007e00f8ea683b70b9c0288d57023a34ec47187610fa21d543ae8037025a068c04f8dad00aa373c0298d93004a017c7d38deb0ed2361417d86cf0e8a4c3c6e4876300a6364c1018041013e36b402a8dcf004601e40ed92cd049233940f2886d29ee1b7c6ef46cf80aa373c03b8079171a0f9c1f48dc91bbe14dc36785488ed30b9c0288d57023a34ec47187610f0200dc09680551b9e014c6c9807700f2017c10081af2456072c8b08ce50a4e37641f394d31b91074e02881a317e9027e0288d5712c6027c0e988891a7510f61f383e91b9211bc6ef41d3823a027c4b1805100aa231c35e8449096a11bc2358dc91bca074c2108ce483a701440ba8bf4813f0cdc011807905ce25246c281d9013e09946db82f11a7605d41d7409f813e25a469d409f99ca00d402980511b26081402a8dcf1aae10f4235817702e2377c0e9809f1ac110f6672896300a2355c097843d1aee05a46db8d6101f204843b49183111e065c02083971b8510f603c82e7004625246c281d900a20cdc0d188f7075e0b1c1c3807500f610f40d8497b831235824b4c2f11b6d258e6ec80511aae01546e7848b1bbe01d44144889a5860f3a436c1ff10da080c6d68041080603bc5cf486d87d2081402f81d31aee04cc01a87450f9a460c8b0876129ae1d2c8c08d8500160b9c11080b1049233fc0f08dc90ec7149c43d41dd840a222204dc18308ee05f2020c0411e160774741809b1d9a464c0cb80df1faa3f948e9876302ee3f7c8f78389296614223b1c0411e16077404d91931d063b340cb8fd507263f0c07c8e1f0ec6344406e8fcd05360bc473c934e8ec7387c0208f0b03ba026c7418ecd032e3f541c98fc301f23f3417881ab269e387c0208f0b03ba026c8c98e831d9a065c7ea83931f863f3465187610eaa037c02781ff1cf23714109806301220a6c7f38249283e1634744409b9fbe0104785809b28aa3f8204dc0411e16077474181691c3e04ac04d876325e63f6204dc04101363c2a3b1c0411e163f7c2d7c0ed07ea10d22a9c31f0c85153e2a7932a87bf0fe47be855307bd026e0ee8e8301f203d404d8ecc83bb3f7c07689631c3e05040ee816b02da34447f185af07f621b22d7cfcd00a2024427681ff08b63f0a0eecfdf12c6387c0ee8137026a3f847e184010ec507764b18e1f1d9a03dc7ef814100a216bc7e18d8b1fce1d8c20081dc8ec73f7c076805109d907767f083f11c3e023c1fd83f51fae3f64086875b0ec21f5c3e8887b0a4e5a640ee84870ff6159c1d841dd824e00b41a081dc8b5f3b347ef89690ec61ecc2d7840108063f84a788fe68b5f3f7c076814100a23134048897b0b5e12747f2497b828201447ef80ed01223b344b487630f66258c70f8fe1000a53c47b382211fcd25de2578697014d16be992868d0b5d25a64b18e1f11c23f32131c26d03de098c6be496392d2258c18f83a692c703ec0a0910302ea05dc6888fe3189a258a4b4c0fb028231340bb8fe3062205d4688910312c7) (q (ReplayFast.packedGroup 6 0x18604c8061189e2cf4102806b1851026607d8b3d0a3a146428b846f18ca01ac61481e90f121f3443d930118d101ae19083290c85018659e894480b72cf402d8bed026604ec09c812d172e31bc62789451761016e02d8c6f026e04c409e8b971762313c188831b167a05dc0ba8c73169a10842328c6480b7018402d806b0a3a146c28c8099176204ac5cb8737185207a43c4816902511cde04c8bb1025e313c0958b970626318c0b48197179904a65e680f90e6e025c079c17516990266030805b00d6147428d851912262dd409480f301fe03ec5e68b97013204d439b8c4f0f120c643eec1e9185104a6036806b02522cf428e851b0a324ecc9809103090e31a41e987dd0f1a07a448d491380da01ac0948b3d0a36146406f948727664c04881848718d20f4c3ee878d1226246e61483190642313c3218135172d244e28e851903d10bde28284f10b9a0bdc28547518ea210ca484c68d0ce6470a483c607085d240e2fd96469203322c84f48ed897a410a475ccf119ca063c67c465384420afa327c577038a14b22dcc3750822056cabf86590c9e194c32d85b8912b17f444a405580aa3742473cfc50e363f2246ec32b11b348941964817848a05848a647e1a5461aec1a885928d9f57941bc87e08a274a6c392851321be2aca289d29b0e4a1afc289457f8ace15b454e45138afe2a3454b84f7081e2acc30b8a7b0d9e2a0c35a838924b25a042198aaf0bbe2364405881909c2144c0aa8d25031612a428887e70936211c40b48d98bbe20d418188179e1e55a2367ca7b09ee36c22bfc4fb0d9e140486f8b07152e29ec5598a83081612f42bf8a310712205c0d188dd13461accb408433155e1c7c29f8f011542064434b8eab2822236246ec61f11da2aba40bc685097a145440c88170f6e208c2d191552cfe268a46cc44b08fe2a9c7f88f6b054e20a41c7871123f60bea2bfc44b0afd1b3e86f84fb23ee175c2e2844b2b8a185c1c48b0724b223b4aeb86992a662a5c53d8ab30cc22abc54189a31416451425e86cf243d108e2118a07160e2812211ca0509fe2814aef89f9140217ec46c8b1310ea20d4ab189ff084627eca808a048847281446c89fd106a558c21189fe91b3280c85f8a0491932bfcb4448c78cc2527a114c22906c922feaa981829177199c33083d5095d085610a8e6084eb43e46178274916f0b5434d94110dfe0c6c87d45a7a9fa169a448d35f0806549a445c6bd0e7519761a095d906561af4a0845438356150a26fc4df0cba0de493d442389ee103c211445791aa1a6c37c92a310360dfc44881190486115c44548b39f32222489448afa2aa4b4485d48ad920e2362454c6b72bb1223e6868f0901b233da216c3f120dd0d9e1b38e6f085a0504421834b06fe52c40d688d5074e26447344367885a39bc1a5837f05ba0d9c5bd888f11021ba2453c145105d1b760a286dc8b030f14019401f803e160204fc01f013d15ce00f8572804b007c0124891803e2422447c01f11210ed600f83b48177007c05d4889803e362a443c01f1fb5165600f8594839f007c0e744ed803e13b2382c01f0e09077e00f81de8c47007c31141bb803e06ea2b7c01f0add15ee00f857a9103007c5b3467b803e19ea43fc01f179520be00f882e90db007c45347cf803e221a3c0c01f12e51d3e00f896c8c53007c3144711803e1c4239cc01f12c91c9e00f89588e13007c4a946d1803e2542277c01f09dd150e00f944085cb007c1724453803e1b421bbc01f126d0d4600f8930857f007c84a41dd803e24b20d8c01f08a5052600f82be8123007c493407b803e247203cc01f123501de00f81488067007c0194075803e0242033c01f06a101562868d6c80a717ec66440518892150a027c3872985008e09781dc803f2fa400f8055009e01440d880231b3254dc42e402380aa007c0d8804f00a205b44cb401f80aa01d400f83872095007e1b9801f004601444e782dd0e9d007e588807900f64a6c03386bf0b52007c45988af0ada420200fc04f003e0a0c0294067a5362c44028807900ee019c45b407786ea239c588805100f2019a03ac07500aa013c028801f2096066c758405380a63ed203ac07500aa0e1c481804f003e014c0618077117e0e5c308887e80ef013c0288afa80eb0154b32807500aa01e403d890100ee0ddc4a687810b4e25542b3908086ef01d44b8407780aa013c00f85e922ae030c45d407580aa41fc38388c90a15015645480550e4e01d41bb807712fa1a7c0278e9f12fa22ec304870910ea1edc938890080ef1cac03ac6bf00ee01d4029804f00f201ec4b0873316221c6c87489550ada375c7d99049050622021bbc8eb0e5625f43c088ad12aa22ec85d8871216e1f3c1188377124a4a5491488dc80ab0154393c8a90e4a2222213c4272a55015602a89710e5225844be88c9122659ac438913b1192244c49e91f910d9015602a872f12e21c9c39c897d12aa42ec43a87b71192244c2d18900911306c427e8508910322b445d486d8f9e2492415c379229d1f3e27d81b08f03015402987698c1a53f23b1d32924c625dc23e46cf8d0a1a0c94a8a5c8d532abc535836f13d1169693883750fd242dc89f4581839e05a42d245118bfa471a1b5c8850a450a1e061860b24ee1444143436586ca16041b58a6e8b031604168872f14dd160630d91690e66) (ReplayFast.packedGroup 6 0x12ec1f5803503921f5c3fc84c72b3615f439e80d7073a3c8a0e4c1291f9a0fac01a8de70a8a151c2b3856b1f564ac4096d42101a236da094c3eb006a036410887450e7a4ac43e687d710f6159c6f3411183560dda087cff3190e081410782131f563f343449038820753146db40f9835e00e4101804b01aa03e48ba879f0f461dfc3c586e10ad2079a07cc20d01aa09fc8ba82b281e7099c29896b8812f0fa41f690210766406a049c04b073a0e4c02082ed15b24052035c04d07d20cca030c03109ad016e2248762807f31ac02d8c6507f600fc9e18bec80b7018463785170a36016c2c7406180b6146c28b83c118d610040498bed029e03b403a81ff00c22e5c1f783e700d631f4634878911122a543be8c4f03963032049c03f18d5018602d851b0a2e018463e83ef0781018602d851b0a2e0f040a5851d0a2e01bc1f38c6b18d20ddc61d803f17da01ac0768789152a1df460681c904a603ca01fc03f176206240c78bcd29c22dd202dc03b007e2ec43e987cb0f1a01845f6805b07ca01bc1f683ef18de31ac63e8093172e025c071818f16e9024e01f8bb10092147428d80f50e6a063c049827716e9025e28e8519029627043ee405b80c22fb43ea803b007e2ec4024805b0312063c0c88bcd16ea318c5388c3b01b601c41078203189e0c4c614406b8a320fb41f783e718de31ac63e8c69029e03b422a8a951852356c60640618faa1d9401f8bb100c24c2c5cb40618f9600ec01f8bb10092147428d817502d22d345e6809701f21cd201fc03f185201ac0a1831518c6040c632806103fe081c1018c7d18760afc07580e1021e2fb2030c06b00c2087c0818c65062a318c63583fb128e00f45f680e3021f064c5ba40618a3a146401f8c2903d21e243be810318ca01ac0a1806118de145c60686e10492043c1f88c6b18fa0ddc1138c3b1a96094c5a6410f8a3a146401f8c2903d21e243be8517181a1b84035810f0f1e20443c68b97006e040c63281430096016c3a380cf10fe31f42c182af0251043e0818c6500d60c6c1888b3d08c9040e035831518c6050c01f8c2900c231bc28e851b0a32145c1f68103172e03ec0878207040631f461d83c10fa61f2c3c687d703da0a0c5ba83e107f231a475e83d28207018463783ed00d60c54631803f1852016c28e851902061f4c3ea878d0eca07a40f6820304f20a0c61d8b7501c24854096406b807e30a40308c6f0a3a1464627820503d21e243e6811100d63192088cc4f007e30a4102851d0a3207a43c4877d04462e5c0e58c0d24360184637878f1022044404c8c7c8397147428b82f30395088e0308c6f189e147428c803f185208140f4878f1022044463e87870ee61e248c1813f021e31941ff847518e6088c5f6816902ea2f345a68305044a088461d917318190c164a38c6a8447016c2868305035230ec0678133844a0afa087c51d0a3200fc61481e90f121f340308c6f00d7146c28b858e807f01846378b3d0a36145c18c83210652313c01f813f08ca31941f683c10fa6201c0888c7d00d6221429184490dfd01ae0308c6f0632313c28b851b06420ca459e803f08ca31941f683c10fa6201c0888c7d0faa00ec09f832318c6016c606820b021e2fb409980cf00e201340358c69095231da099c45518d5043e0bb817518e610845a6403f8632313c194832100c231bc5cb921b021e1eb4419803f18ca044463e962704463032088c5190a2e1b0410983f10b0900fe030831906420ca490d8b97189e31bc59e851b0a2e0efc1f683c10fa61f543c18765007e303418586970a461bac225850518ed043e5cb8c4f18de2cf428d85170eba1df43e6803f181a06cc18586970a4601e4087858f18c9043e2248b9718de1184a6e8bcd16f602740c341038a36145c1e0406b831a4aac5e6406180c22e5c59e851d0a3201ac5f6810308da11743328c4f2436043c7d182f3181a04440f4874f1852589c63e41118f121d74a268bcd289631da081c06b17da01845cb851d0a32145c6328103063230a4099849e82073194081811100d62fb40308b970a3a146428b8c4f021e0dac34b84971852127e0f487890eba1f34a26887b179a31a424f9444892f0c2c4ec8c0c86d73194081810f167a147428c8737028a016c28d85170f121e1c3e687ab10f60f0419e8c6907de1afc24f948118f9043e59e82050426082c6148c7d181a0c84194836a8207040c0874133840604a661d839f190104460308b9700b6147428d85190a2e0b9c90d8319185204443ad87610f0e1f440f4806f078101ae0a28b3d00d6192c45b406b80c22e5c02d8b3d0a3a145c0948c7d10da30ec09987d500d63194236845d013219946068f69189e0bcc0e5968521e104ce0948c7d00c22e5c59e85170eca1e143ef8bcd16f6125c0998c6508da02643328c0d007e313a099c0ff260231a45bd84870a36146403583e70fb104a60998061172e1d3c632806b0f961f543b287df0fae2f340948b7a8fbf016c97b474f967a147428c846d08ba199462782130e6f07a461483210652148a099c061172e016c59e85170f121e3c3ae877d0f9a1f7c0358c6508da11743328c4f007e303404c8c7d02522dec096d2f7179904a628d8519090e127c63483eb07a50266a6f8031261d01ae0a2851b0a2e0f0443d83e507de31ac6348c7d01da532424f874f2649)))) (q (q (ReplayFast.packedGroup 6 0x4b61478dec82531aac5aa886d0dc504467fc90530d824172087c697078e51f4a7a410d8cd22dba081c6670cea19f433784490d1e0cba080cc2f061606cc1e3858d0ac1037e706872c818b1984428409787060bf2049c387211d01c6147911680b3024c02c80138126004c74980711b6e03440ca80c51a35024e81580710026245404985af2041024e03880e5205e004c749806b1c6603d4095804907d21d2c04980ed012e406c072902f00263a4c24583e900d638cc07a812b0ff6074c2be95f12071025e1fd80de80e3025c81080712055037e0ff810f029a01d2038c0e5205e004c74992ef298a346c1fd840300e1025e416902a809b01340098e9300d638cc07a812b021a1d6c3b383ce809b039481780131d2601ac71980f502560124243848b204204343b0804d283a025a026c0131d2601ac71980f5025604343b2880301ca40bc2459021090e321c03784c90d7e013479180df1fe6566c107820507f23f347d5836307be18c4144879881bf040481c821101bd0406444902a809b068c0098e93122a06240c88ed5202a013490740e5a05610040808ed5002603947494101a8aa5384049404d931e0a6c026804080d701ac080901b02ee40cc0ba84211a3504060098e9300d605a476a902b07f603960ca8102818b05ac76a40978fee406a049c013122901ae0098e931e4601ac009891529c240aa035c1891da901660948f228027004c81b404d84063eaa009c09300261274a19802d02023c7c2854013990e01340098d1b01a203646db902b0ea23f32009c01300b24082009c013028201aa02cc0972036004c0498ff3018a01340bc81751daa38cc07b902f00b23f3409e814103a6149c8158d1706ee3dfcacd8f34812f004c0498ff3018a01340bc81751daa38cc07b80591f9a033c643902b089a57e202cce3300b201a47098db7176651ca026d02f0026044468d8175018a3b5471980f701263fcc09e8097204201341f4874b041e082c0878fcd1efe406c1008d16812f031476a80f7002603940498ff3027a0504977809700be1d2c0ff8213122240e2088c01302820444810806ba92e00bc035411181263fcc817813d07d200d4026812d22c21d840628ed50026050497b8e33282205dc2438110825b024c7f980130282083c1098fcd20720ddc8154111a06640bc1f4804d015e00d47f9813d11ea108495887532056406cacd93f701da044415f822105d903160498ff3002605045bd944b02d212a48178e33204200dc02683e902d6346ca54816d1b6e40cc068902b01da03146768c490842566c6bc8653203503160ff821300ea100c81c409380260e4c80a80c51b6e024c0cc8ed481bf0e747e64093818a36dc0098c870ce60504a158b7b289605a40b6816b09520c648178e33206640847d5813707d2346c0688ceb0cc2321c1ce834701260104452824908421dec29c901a818b004c06293b3004e51ca062c013093a12a48179021073a0e4c1f480c502ee05e47198ceb026e04b2062c013072652a406f91d3190e19cc330814128560312096c0411a36036400980df190e19cc34d80cb28e6098c0148bc70632024c7d540c589e240ac8f7871d0a11004e79180c5025a40bc2869033002604c427287eb070e141a098c01328223c8c76a818b2b5636da096d44b025a4b94ad5412da8962462062cf23002604c4096902100260314677902a818b04b4810818d205e025c79180130252017ca0880c4831b04b48108013028a51a40178126825b3c8c643804d03920514a258ed5039638cc01b812d1fe6062c0c69433285636dc80a802d004e0404193852311be01041998b3f07d635e44679038825b0724a258ed5025a3c8a0e5c013282107260099411205e0fa4791804d002604a4062813194d23b54096c18d062a4052062ce33018a40ba087cff30416043a062cf23006e04ec8c88ff31e4604ec0d48339060d004e7918129090e12742549021018a04b409880131a35043e0878f7e802740bc1f4804d1e4604ec81581c91e4640bc8158ff31c6604ec0208013041e327ca70876125ee3b520e4cff31c6600dc81788cd2072566c10992b08263127481784a920423c8c09481310a1a4bbc8198db702e6243a098d02f07d23c8c09d8487267504b6791812d062a40540c9966e825b3c8c062818702fa0c5407f812d202a064c6db412d89ca59d446a9117075503162558f230252321c09680c50262346c339847908ee406c2109032826312ac7918129025a031418a816f202a063476a412d990e00ec01a901b1a3611940b78ed5031a0c7c80a412981ae034cb378d1a818b3fcc24e902f095240841f4804d1e4604ec2518487190e03142aa902b0a1a40cc09484770eda4052094cf231fe612b481c81930806040a062c13f01f6321c102821304163eac81c8f7f110a19e204bc09700d74bd481540139b6e017c7918ff300823214643803f015e064c80a818b122a40dc76a80ff286640bc0948fab1d1e0924176832700264084a4b84a9011601ac04683da80d700c41dd873b03b1004e7478257049609fc01a820f0272036c1f4806b10aa444c062910d097a004cab48429084d04a6791819306464052038c1310916406c81c83eb006a01240948fcd039221ec3ff87cb0faa1f5c6f385450a8e15d47d5812d00e1072602490392036122c09881291f9a) (ReplayFast.packedGroup 6 0x44c85f90c505ae1cbc16882110e4a4b6429d965709fe42cc3499659252a176c1b285fb081e13dc2a987e3106a1094b18827b060a092cad88a9e860b0dbc01f961e84f720d42fd88fb2b6217ec2d6862104f658bc1158373219e459c4c241138a7642fc862872f0e4a2ad4b2b89ef045e0b5c57b84f705a2595c4f785e108662b3c2fe90c30226095427f90248423431439290bf0a761cbc168821115ee595c94a8304875320148fc4305881e2ad44f78365029a4dfc01f87bd2c3e17f45674211a17e431439782d10bf60b5c2ef83a907160c14207881509ee0d3c40687e500760fbc9118553084a137428792c9106a02bc32c80d7027658c45f982ab042208ac12592b121a222621d4d0bf218a1cbc16883a72cae2714b418871216e4dfc94a8364874f42fc29d8a8a87471ae41eb90170abd0e5e7b98f970d823e721c7c4411395031635986f5071e126c0fd931d2a521d6406295650a52525a1c1c68d0d9a1ac436486e687031894317852486e3179c851406180c200ca1b5c16905650d5e0b4816d08f90ce67978d9104fa367a030c061250509ae2eb8245048615ba0fbc26b03ed0cce8628938865f063c6c2432988921932182c40f09ee56142a942fd84821b6c2e482a485e70b7cae342ed8cfa24d2174c5bf1d4109ce977829e84c708d413985c304c50afe8da8f6f05ea3fb2159c171039d08a61148f6c855f393c793429b9e423c6a144cb1b162906fe14181bf2b42142a0dfc2cd037e0a0ca0882c10026204a0dfc2cb029620bc16682c100f61014141872b0c6a142c3158399073e504400e845f08e211ac1638045002632ec0df806306564de449987f2837f411ca08945f23ee03f42eb870905c604748d481bf070254145d48d6503920bbc5334283899e132c03d42778f860dc213ac73300b1015602a8dd284af458c41c928484471c0c43890b70716203426f4221962644bcab1421fa8224aac0be420d86960082103c731069601141d78881166e38641d793c30c91080620586f1046249c4305915a83db03a43e741e781ea25e20e9c3730041072e1c88882803b1a5c00e410f811e043a0cec683163906561f4842c831b0e1c454413188922502016c2e1005a03fc7a7402180420e9a096c26d134104a60258d4882231f1c17440f18de203c2080c44b1ab903de30d848c81d705042ce40ad8d1a19ea022c6b10e620d2c2b9402180260ea200dcaf1155e067c56540138746006c37a81ab0d6e518408080450dfe50ac44583a30036518408086f50d6e01142d881ab073a0e5c294859d0dfe568404082950b9a173c009802102ea05dc0b480ad245e10cc39383c3012203dc77181991bb100861ce801b0dea0e5c35b81010a5206ac1d19461008a525ca15859d0252568404082950b9a173c2e5869d002603ac088816d02f202b439383bd02660f0c1e28433012246a401080f6808b006c1ce839707462d0c022411182020e8c00d94610d6e06ac37a80eb073a0e5c081847f154e16c45a1807482030e8c1cb839d00364a6cad080810b7e172ca3086b703561a7437a80130cce19a434d88c7018a3c7c10b8c2f2b5209d4018802d1f5205d40b58179286610cc0c689090d2e3604010c0211dc640040ca836480370e7400d8397118e2d0c07581ab00ea040c080816902da2a9a080c3970746006c08880eb020104461d18397073a006c096832a8203032c6f6406385c62354795401d878e1654ae5401ba52a018c00d80eb02820e8c009813103960e741cb82ab2bde03dc7568379057a0b046ff81010ac6244424d85df003a268a080d5ef263a268c35285df00a503de0a08ff920b603dc07d941125ca525c243905302020ddc8254101a0ba34e410984ac81ef3b747fc8e3b031a03dc178934f277e08147d74063a52a050404882c30572006c1d180130262072c1ce839700c6074c0e4814101220b0c15c83a300260e741cb8ff902220bc41778e3b1f16504408084cb0206031482583fb1521044627a81cb072e0e8c64a8141073a067482d9411093a2424825836506ee04420e9c4f5156e29cc0e98edd1ff20bc4177815b1c763e2c57c80fb0202188c88182df0659018e124806303ce074c55b41e78392018e7fc90591dba05dc0bc8e3b1a42238417895af0ec21d54031419d85720e741cb83a3030a09940e4818c803705041d181cb073a0e5c0b4926b033a0ae416182c7012203ac0a08b7b244a05ac0f3816d02d2006c0b68169006206cc8bd84510866132c6c08e43004240047d28fa2803707f41eb84cb020211f400d81330ab1079e0b68169018a0cb433e8aa683a70dd4513419d828205a4935816d02d652a491283a3002604c40e5839d072e57bc0ce80c5065a19f416f94f903ce3ab40e98e3b01be3ebc7c58d212a4606bc3ab41e7954e05220cec3a3002604c40e580eb028205a493595ef02d652a40aa811f073a0e5c0d182ab1cd24efc1f281d3058207ec0ce95231bfe0de42f081e6833b57bc0ce8f1501bd079e4d186a500a506764c9898b21760de40ce41d396da017c7568e3b1ff2037c7c595231b8604d4105897f017e50c20e5c14101d60e741cb82e310362354a8782dd16f6489419682171cd256a42c881fc83930de41bd8422832b0d5c4d1857f1c9600147ce418d9c763fe47c580051db905361b28ab506de27ba098c3a32189)) (q (ReplayFast.packedGroup 6 0xfc4f1443f807e27a221cc03f15d110de01f8a1a885b00fc5614311807e297215ec03f1541036606c9194852b058c311405384a2014a147ce7f09ca409a096c503025902160a18c91051a09a484795511d5e0a540658085244e109a0a1c28d25de3244134828f057a0e940a18311084f026c158821e857b0b0488b428f885200fc213828d25de324413480e110760ae414582bd051e00a4013818302fa04fca08865d220653e4235844908ea17d4257891129e910a601f8e8a884f00fc14691171d151096977829503dd07b6a8192fd03da0aea1f7c3152822486a1f0c49d0db90afe15f8d0a87bf18ac31a85d287b70f6c1ef8d0904a233f21efc25904aa3d821edcf751f8a094c68a43d78b2e54d21e7cf6510b50f0665f961d13290ee61dc8032877705a47f843a78a163d0a1b0c5d70b9a105c20a95c30e4e0a6422c852286b713ec31c82e105be188a021c04326310be628c90d884b7058c3934043838a1794343822f06de0b4c3de87bb23361e4c3d390ad239e096c02182f907de083c67643138a3218045f9430988821a8c28c865f0d210c160e287c70f4e38b2158c6bd11450316062955082ff0ffca6a40e9810a03a40bf429b85363c320bfd2ab282205fa156c31706260c34158807884f74b7c15d80dc84c30de412ec15b0b75095e1a082d50d760e14ab3424f8cfa0b7c0828708849757b421c92b8845b00cc0d890f6842320247aa41198d7a17ba089cfef0e363fa2088c513084503e688f84412bda16dc3f840f19fa6367c0c98f08816b052c048409784ca08742268b48810734d47a1407f82a21b7ca40400b80164bea029c27f01f100fe29d9611252a01fc0298097007e28b4af48875106a59644498a2a807f13fc0298685012e4a54b2b9611022201fc01f84db0d3e1c1c40084f7081e020c1088a9d134a178c0e2822d084642cc1c285bf0212380204bc11100fe157401fd611252a01fc0299657023242cc27f96590bb600fc5238a45044228d201fc685007e2a244ce80f1150900fe089803f0d2a08844d6403f8bf61bb404b822f06de00fc05a8aba8233595c029807f2a020464342824b05a6093c36981551192095c4c1869506f24acc43a8871233642dc1b0835b0b6a0974b0982ef0d8909762b1931d2b29095e02990a500fd093e27e95012cae0b4c029807f0d3e1a4c22586d302aa456443a887310e2466c41190b72c36494c34a424b80a6540494a965700fe1bcc1088a9d134a1a4c859844b038a16fc1258c89103e42745898a768497158c2b389a30d764c742ad85231302072418e84331f010846029807f0d3e42fc2fd915910ea20d412586952c624e0415682110845092e03f889300a50466a8092952cae014c03f869f023228b451591590aee354a08cd29500a601fc85f8379256621d441a81190bf658c49c082610ac64c74114411980fe014c1bc92b310ea4a5452c89950a2e08bc45a8a388227291c85289c282234a5408881132c222a4a089c11100fe1a4c029869f2cae42ccb2c873f0b7e4ad452789cd05a60dbc9758a15070a0424477411189fe01fcb2a88010d26014c94a8119022223ec2ab8a4c8223177c2bb81110226092c3e3884b2c5d092e2bb869f2c36093c43141138892316452041118d3e1bb404b824b0f8e208c08981108497212cab189ae823317ec5148a8f133e1a143274113887e586a078c577038a17ec29640b58816428458940838cb2196c05a407f82324a54583853b00a6595cb2c84ff04ae01fc58189d3012e295203fc0530a762c1c94a81192cae596412b90b30b8a13fc03f8a5f0d2a0dbc30d8433049640940aa84f728ee2baa03fc11900a614ec58392952cae596412b90b30b8e16fc27f86930226020c22489b70bfa558c03f8cc7109626241df87c7104648bcb0d84cb0d4227940fd873881074a5458396570226266c08c80530aee145c29d9659218a095c27f86930c3642fc4df86a3097a020c21b80f111562724432843f077e1b4c27c87410906118c2338a3b02de34fc5bc41138232014c29d8b07252a595cb2c82570de213fc1178113147e025e117857705a60dbc7a080970f52209c0aa810b0f2a0614057825c84af26ac5198aa30d0a15dc0e2852d0bfa29f2125c22f05a60dbc04b835f158a1ef420585fd06090466b089295160e14ec0298ab114da595cb2c84ff0d0a0b4c4f58841161e2c844b3822f06de092c57986d30232055408587a4849729b44f5836f045e0b4c207814d89ee095a08cc69308961b4c2418155077e0d7c86b852e8227177c2058894812f0b4c7a0822f06de576a029d0bf218a1c9402981132a022c9428b853b156a595c4f7822f0de21cbc1688acf0bfa55243de92950da60d940a68155249d014e08990bf218a1cbc16880532cae14eca8089a7197e1a541bc968310ea20d404b89b32ad2433c35c968f060618544c2409782264314392850b2119014e08990bf218a1cbc1688725023214ec029864106ca17842fd80970d9e5a0c2118a7910ea0ab4a9f40538a76046485f90c50e5e0b442f085fb00a60ab421186cf1251014e2fd963100a6211c3538a81213a5a24507411991aa0e1412490bf218a1cbc16885fb02261bcca80824b0d9e0d9408c8ef30c8222da125c24904224e0442587c7252a28ba108c563121a0c22089c2110226092c1bc83a68497) (q (ReplayFast.packedGroup 6 0x22ba07bc2792b6a20f490792c5153103d60f2885e81d70dbc2e740dba5de3fd2067c6b7292a0062049c69711fd014e1ba815b1b86483c76e401991aa0e3416e92490dea23e42e592a31036449c04982e30bae09140ae803300a600641cf8a09132212840eb859d2856525c10b96b703f9014e1c682dd06d900669518245103605741c682e30066175c89380932b721bd400c816d074a0d2402986732856525c23983bc80a70e3417182dd0d6e3d3c3f0846901b5006647c92a3048a206c0ae838d05c600cc2eb912701260b74adc845724921adc37a805301ea006425081d7074a512c9df814102d22dec0d680eb2856525c34083bd077e376c2ac95bb2646033c03e80c32242047c1e083110b5a03dc51b411f8bd60a0406f40cf857e0d9449f90708033014c07a85cb2546091440d815d071a0b8c01985d7224e024c16e95b908ae492435b86f50692047ca25942b292e0ef45e383a106323baca4b804708ca24ac21980cf1e7200647a48e051dea3c7409b82f52301006618c83a1003201f45718820823f23e41a492a3048a206c0ae838d05c600cc2eb912701260b74adc86b71e9e0d443f080db237e1a5c10c923081b71adc16e838d05c63d3c1228033224e024c1a880da81eb23e42e5881b02ba0e34171912701260b74adc84572546492435b83550dea05fc0ca834907422f1c08f8d671ad2358c321944b04a234c41be80f505ea04ac13b4195a24e024c1c684a1074a512c0b48db31b3636a4a2c8d3682ff172c9518245103605741c682e30066175c89380932b721adc25d811f0942075c1d2814116f606b4a159497090e0ef46ed85592b7607fc99181951bae12b46d3411f848a0e341718033224e024c16e86b7074235ac6b8835100323d3c06dc71b0a09006618c801900f9014e47c92a3048a206c0ae838d05c600cc2eb912701260b7422b924903460e941a38349178e014c06d841d023e512c09383192856525ca7d83bd214e05fc6cd8d971b0e368428685470b1d05fe1c681a3074a0d1c069819309723f3a06dc2dd11f2115c1c682e324922f1c1a483471036057489380932546036c13e8193031e12e41148245071a0b8c01985d705ba1adc1a8826b078a05fa114c219292e3a5a0bfc6f5077a05fc2a484650ab241448068f831c6e0bd411444b991f24a8c1c69127012656e435b813b0a1a06a41a887770b26461c34b84b91936131225cc3e507e20fa41f685ab20923a748208975207d09f616e88f90b9656e422b838d05c649245e38349224e024c40d815d254609f46d78d7b04a210fc0068dbb0a1a117213ec38d0d6e1c1c0c8827d06fa512c18c84eb00f90df616e86b70dea353c10c854904d509f606d82e3178e091401982dd06aa12ec09d850d05ae06a41a887730eee1f148c3837d04fa12e47a78d471a821c6c01c8251041226e444684bf0e9112e60938319292e121c6c483e90989014e0d18d5109722074a258127063250aca4b8d2f29f60ef409d90a700a636f46f18d7f1b9a363c1f5887c80a7064c8078f8520ae014c7d644d99ea22a1c82c44b99fa2064c6ce436d847e483c1b644718b8e17142e1931d0f324d4a22fc2e10c4507560d581ad003a16540ea807485ef02e4adf41778a1202120a3d32500263862092d237078a114a013c02f004e04946ca4067835a051c3928177004213540334177828e1cc4a08817502d205dc392846f287e0bdc33e949c85ef0bdc6914147a82205d40b481770e4a11bc0a384d928ca5204238845f023a12e42858d2289731c7c91984b90e2259f225cc72b0a620e8439584b90a520b443628867099112e69e584b90a811c961c3816902ee05d41cd846f285258a4283906b210e108469641338266376c14f406f80de0bc477884c1060d08fe11f924685fb18442f482fc8e370f6471842b388de0aca384c14b105d09d6202815100e900fe01f82748e0700fc481401b807e006a37fc03f19e91aa601f86a88de700fc49746e7807e242a372c03f1eb51b8e01f89ba8dc300fc78a46df807e388a369c03f1c2101f601f807c851300fc1444495807e1252366c03f0dc91b2601f95ee8c1f00fc30746c5807e550a35cc03f2c011aae01f91c88d3b00fc8e84693807e25aa348c03f12dd1a2601f88d68d0f00fc46d467b807e1cca33cc03f160119d601f89228cdf00fc48f4667807e256a32fc03f164d196e01f8a128ca700fc50e4639807e27da318c03f142118be01f8a7a8c4b00fc55c4621807e28f22fac03f164517be01f89ec8bcb00fc56645e1807e2b7a2e7c03f1565172601f8b0c8b7f00fc57245bb807e2a0a2dbc03f146116d601f8af48b6300fc54645af807e2bb22d6c03f14d5165e01f8a528b1f00fc584458d807e2c522c2c03f152d160e01f8ad68aff00fc597457d807e288a2bac03f167515ce01f8ac08ad700fc50c4561807e2b1a2afc03f1419156e01f8a268aaf00fc56d4555807e2b8229dc03f156d14e601f8b328a6300fc56e452d807e2c7a294c03f1595147601f8a208a3700fc56844ff807e2ce227ec03f13e113e601f8aae89e300fc55e44df807e2be226bc03f15e1132601f8b2a898f00fc4af44ab807e29ca24fc03f1485125e01f8a4a891b00fc4cc4475807e2992236c03f130d11ae01f89c688cf00fc4de4461807e26d222ec03f13a1116601f89a888ab) (ReplayFast.packedGroup 6 0xb341c28001043a0e641c3839100260b9c9df92351f7a142c409400f859a032a003c385000a004c1cc80af1fba445c009839919f200d47d08f470092000410e80af073201641c8801301de532c1678f570426079c70481bf1e9a482c1f8910c800b001406e8399000e0274a68801315f5001e009885c800b039c1cc801305261ee442e4001815e0e64009800700ca003c01c806900da000467c80e70f720012032c013000e0e64057803900d201b40008cf9180a05bc3a6885d063e0c9ca0886431eaa3d3423284a91f25000677d820b00b20bbc00093f280730e449b380af00260e640038efb041601641778039001e0e441c280c704b233e43a6805f1aee03440329431017e18e2032cc0500ca04d47ee810307623822068c0e7002630141128b490c66189c33f40c780b23bec177848c800f02bc068820b073201641778139001e0e1c009838506fe234419d86c90f5a1d74063806901ae034c00381af10ba23ac6ab816f11c635520d7ca7123de438a003c13904160bbc19d87ab0f0e0dcc1558323000e09340e681af088607a414291152175031e057813904160e6402c82ef06761eb43be87ab0f0e1ec41c2803906e6004c00081c70646031c02f916107ca08243808ec9035e509c0f485270a8a15a45778225234e0114970420999ca34b4683818b035e509c67981e9289615a442783e91a55031e18f80e114e21d34063809b02fa34b45b1813f0b39071e1cc81c714e21d3414e41c780262174475809d29a22bea000c77d23060bbc12c8001016103461cc80d1073201640098c23015e0c8c18f8327171e08246c28a710e9a071c0be42099846062c763845b1c2a05bc0b88d051f3611942108f8e838f04fc21340d19ce6063c0c48d8514e23b1a007c00f0e9a02bc1cc8059057203440e3800f14e204e412491ef04110a76678818919e5003e0e380af01a20b14161839900b2004c007830700be04e401c82ef04160cec3d9811b00ea0f943a38bf51631003e0e380af01a2092400741c7864602bc068813904920e6402c8b8f038e0b8422d8e14838f02bc1cc8b8f01a204e416282c3049201641c8813f00ea0f940038c23038e0cf41d8839706ee3e520e3c7b51006308ca08831f0762121c1588f9708ee13142868f9a800f04e401c82ef06761eb43be81c7259e001ca1880d301ae07366c9874d1a0d034612480af073201641c88013180a3bec177820b01a20c7c19183271e060bd432192cf1e9a1df409e93f281a302bc1cc80131cce04bc77d820b00b20bbc01c824906763e8c3d68e090efa073496785271e060a845388399002635dc02f829d01a205bc67c429d858e02bc1cc8391002650c41f2809102963d3408183e9053a3cf2007c39900b2004c09c830705de082c19d87ad0efa071c007934f1aa90c1e1978e7285c30bbc19d87ad0eba1df417042f59df63c0c704857907c64b3a104c7ed04120bbc105833b0f5a349c61f8ee285c3071c967800f2816385a002ce091d86001477d42099ce6062476340af87220e640578d1300263c5c17090070e9a36b40c58ed128960e641c8900300263c5c0578d1300b229c404e8dad02e6034c802850d02de38a418382f51d4e3dca057c391073231840098f17070e02bc10482e1200e0cc480090030a1a40143a88dad031654dc76843319e2e512c0be831f18c204fc07d83b120061434802900708ee1672170ce8d1e2e5a7c0c48a711da108261cc839100b2004c78b80d705c206a43ba9183041209241bf92950dbd0b86630813b154a27cc1d8900284134fdc0588ed1012a29c46d640d98412036216cc5650cf10afe28e84f90a52135c061805284d71adc1eb41ffa67e00820f0c139027a3d2a042d20f0109061630287da828f186c33d412d91ee512c0fb41039e2e3d347778f5681cb004c108407389ee16d2033c12d00ce4c9412980e500e60082033c067025a4c940a781ad00ea040c0ff86bf04a6409c7fe8ef11c7d040e081850a825b040c072825309aa04b433d8020825b0fdc1fe8401080a023c08180e5035a019c0098253029e12ec0d18e5319c600740a39477229a141c096817925de2dcc869949b1e2217ca096c1852b7e13d416c81e10dae04b436486e70dbe119c353838e828f0ff4072806704a60afa081c26b09aa040c395814684d70394129826b2649040e072806704a60ff408182bf82da2dec8d0410381ca094c08182bf08d213ec0729233011e1bd412986b70d1e225a15fc25301ca019c1fe9233011e2dcc1708617057d0b86072806707fa0b845b985050e450b86072806707fa120c34b8b73030a094c0109233011e1bd40d696290e2e4bbc366870f057f3c4489a426b8e520082072c38704d61afc1cd80130082039415f80670a163be472442bf8736094c15f426b870e053ca2e839b04d50afe28590068503268c23a836f08a909de82d8de903363ae2129d4550742094c13b826a84fb141c83f42778696094c1c983a1264a0ff4ae8808109f61734a3b816b1b9509ae285907e84a7132c0d684ec84a305e4a59424183921b22114c6d12155085e371845c803f13ec00f8e6c83fb1e8443a41e5835606b403a41d7ac4221d49604195a6aa54749a981fb05c209044ae417f89f639c206cc25301b1013e282804f0a1103ae07585ee826f1b7c02c412b87de0cc208fc6830ace))))) (q (q (q (ReplayFast.packedGroup 6 0x38fc0b88268806b0bc48c08e85042635d2016c02d002213ec13e402d806a00040468011068613ec16082cb002618f431b862d07ea0fec240810d1eb2198c2ac844d02fa174c0168127005a0cd4add8166806f140c0a14035802205c423b800100420d0c27d8035231e199201ac001002609a4011c01109f6140a008c0132b42073a007c1931ba9002e16582cd073e09d405d84f32545001e16382cb059a004c003839f0c6a18ec31582db023a4a1c1808677036e018433f83df02f9001e0008341004100166b2950505e20c3a000c98f00020014191821d015e0e6402c83910026017c003800b001e229c18f83b121f60044a25907e802300040098c9702f9003e05780130732003c002832300b2017c003800b1eaa0014193831f015e004c000832307323c0c102805900223b0c0118e09282204fc07d84a30b3a026c39d82650d2e46a2011c2f12b5d00460028327063e0dfc057801300020c8c1cc8f03040a3d3402f838707220044272817300463e840b88f57241638241f88cec802303fc02c8f51039e116c0918e090b3a05bc23c8cf908423cda007c01307320164057800500020c8c02f800700160e1c1c880d3001e00dc08582f10022116c77782051d923ee47dd837f063e0c9c01184e509ce061c3b685351a2d008e8bd8507119e128c2914011815e001419183991f6e081422d8058801f001c0c580af00260e6402c80050646017c0058011001e39147729085027e03ec18f859d02de05c4695908308f210848344011873202bc00283230426081470b8fbb027e0ddc7da400f800e062c069839900be003c6fc8e49015e04e4000838707320e4490d801103521434a9b8e4680231ddc3bc87af283a0cf4a788e3d0d7e392c4ea82c72609003e003818b01a602bc009839900b20014191805f00160e4409f800f1dce05c4227894306ee41fa007c005064e0c7c07d813f282202bc09c80010732004ca15859d09521cec23b869708f246a47c982c708663994008400b8df21bdc6028c370272034c0c5820517c6336c07f8167289602746678b6308b600d45d3941102e212a466a8cb10a1a2dda003c3850732000400380af000a0c8c6c9821d00b2002c4538dd88017004c6bb8b8d001e081409c805f043a377c22d8d3b027e008c67280351bb203bca6582cf00ea002c6f5861b07ca373c2a3805c8047004c6bb8b8d001e017c10e80e7012e05ec03a805507ca00461999190801f3e8404b8dee800f02bc1cc80131aee04e402f80050002087402c8249058a09947d08ce50646364c10280071b9e39646ef800b1a760bc40378d00801750442548de8800f02bc1cc8001000a0c8c6c9820504ca33940098fa1058e09246bb813900b2001c69d82f126061eb402f8d01067e0fac1f386bf1bd64c146e44007873200041328ce500263e8412480af1aee04e4002813f0646364c0118deb06ee3762002c001043a02bc1cc805900263f74002824905720b14132826704be001c024800f031e0044145800b1f4221744758b8b006a084c01c81b3185e0c7419281e71aaa03f40258dcf07d6443436086431bbd012e88080ab077100e6109803500923f746a181e71aaa008c6e780391bbe0fc485e403982960d4a011c0351b1a50bc3a996a880232e3453891768017001c007818f0732004c00282c50572204c000825f04ce09941638249015e3f7402c838705163e8442e88eb0022350c10281e71aaa00e40328ddf1b9e081401a804907d2122c0118749001500460d98325110a0a441bf84e8801f0e640098005058a0ae440980070002099c13282c7049202bc7ee821d00b20e1c6028cf9051600d47d0885d1aee025405887530f921d7c3b58ca31c12003c7ab80391e9a012c090801100ca3cf41f488f507a608142a28c2f1e05019630c825f04ce19b4001841880973014243921d07f2153c1b1866c8073101405a400f8426407c7a387091e99001e1cc80131cce0004002826519e2035c01a8bc504ce09240578fdd00b20a2c02f8d57012a02c43a991830f5e1dd40d48007036639ec102800e800f0e640098001000a099c5e282c50572204c145885d04be0e1c00380030a11001e0098399015e3f747338001000a099467880d70492099c5e2828b1aae025405891830eea06a43a987af00be00d402c8007001f1d241f2809106760cf417884c11bea052c75940078426081475d82911cf500161c29117015e0e64003800f1cf6081402580131cce001467880d7006a0e147ee803915f6532c75b96971d76186c20083f51d6638ac02ec6c10b0d00e6003838507323ac4a658ebb00720fc475940399d6203bc4148eb0801f000487e839907220e146178657277e0b9c1bf801324d60c940038e67000a33c406b8035015e3f74007821306761ec40d38ea900e2017c6cc8eef1e763aca007d0fd1d7601942c4805c800f0e1400080af0732004c003800f042600e461790fd064a0dfc0c4806514e201742c48ee880cb4efc34d81b31716366442e8d4d01e60a4414b84e8807302bc00782050732004c6a18399015e003c102838504263eec61b8001043a038416794e70c4e1702007c38500260e64000821d001e28244c882cf13ae03bc57d400f800e01241c2800500260e640578fdd00b2079c0078fa10072063c4758d55006a06fca188ddf1bb20fc4a658b8a8073) (ReplayFast.packedGroup 6 0x4426b84ff00460e2c4068031006e0da2018c03109fd00de0aa87968063172400884d7004614741c5916d24e214a2011c37b11aa1472008c037002214740b280228023002c32085ad006e004427f85290c0e059427c80310d9e10fa018c385057200c413140378a52004401b84ff06d22cc428e4037802213fc00585290c0e13e4011851d06f219042d68879087e00dc43a87b7238e02f411a8385057252dc15284290b9a094201bc82b09fd008e27c8529002213fc55f882a8023002c35a850124b2147422885290186571421996508017172401b84ff0022147429886a70072135cadc84f90046078c00588608073004428e803709fe1824298913110e244ec8fc4037802214741c38529018614c401686f3003213e407b8375054e50fc0658db8804714c401184ff0d6e0e1c0c685c90b5a00b416886850072020430785290b9a006427c86f10da60c2426b9477006e121201cc02309fe0e1c298802d0de61adc37a8011034a00dc2918335065a1214a0883a10a3e11a40c0403785ba13e433483870a6214a401686f30dea004428e80f701860dd403382a7287e09ac0658e511ad500b6394820c80474a540168531002214742d6802309f2382c35392c105a6255c0aa88750f6e182412e84d728ee10249448528804700dc016854506fe52c4421881b2546008c2e382430cc254bc0458347069900de2d6802d0a8a004428e85310a5a00dc27c837f2962210c951843f0dca1684052837b038a3e2201bc6a725820b4c43a887312ae123c0aa844109ae5a34a3b402d89921aec01682d5068204acaec402d89921aec01184f9002214741bd85310d4e16b4169825d12ae23a426b402386fe0b74242881a802314c41c280110b5a008c27f86a7005a13e41bc803700721324ad9843f247e579201cc3790b5a451c43890b72bca10fc15c827304c500de01184ff005a13e41bc853103c607ec26488fd0a5100c60b58428805b44e4298802309fe00442d684d704c2235427c4023802216b429890df05a21bcc2e486a30d0a006427c86f105a6008c26b80f910b61b0c2b1931d05f21322011c011070a437c00c8617118a1aa401184c9093607eca8580c5117200ae3fb802b006219a4a9685c72a65008e29485310de60b442a283d111e614b427d8697016610cc80e4011802222b427f40118a52095c29884c908ae13e41bc834105aa0e1447e81e30cba43ea007c15502fd002e0618528801305cc75240078d3e1a9c2f0400385820b2c0008009001616440038eed000e0024141800b000611241cf86bd09663bf41fc83f5009e1c4ca3b40078026002400180010046001c16382c1001e0e7c40d805903ee09048f7904a801f0004010863b00264eec00580030012008c14182c705820b34007818301ba0a342548407220a51dc284400f89f605da005c00300120a0c2248007058e0b2c1668001002601ec005803d027e008474a862b0c7605f4aa58c9700560284a6683c8801701ec16582cd001601dc00180010582004c7a2817c80170024009815280070b041669215000200240118007058e000c1cf800b001e00d409b400f8026000416682cb058e001c00482830046003c001839f005a002c01b843d063600f41f983f905da11f4279816f21523384008403782e205cc27d8ce10a120044171815d02c200cc1ea803d1f3d004636f804c801700240078003073e0004011800b006a0042016c63d0c6e18b41fa969a8023000c1cf800f000200240118283000e0b1c1608013006e13ec7df800ba0fe0fd401c4003801e000400480230506001c16382c100264eec005816502c613ec001828f04823c02001c001004218ec31580131d2a4eec16382c1008a0b5c36f829b0022129c0018247037206f41964011a08e064c6da400b8002008431580131d2a003c0048023000e0b1c005850900220b8c0ae816100660f54098807a80231b7c0168d648017000400480230a120004010863b0c56004c74a93bb001e00241418007058e0b2c72f8cbb1ffa05c40b983df19c210642928d0f299a2db4053800b1c423a6c07f8013022e000481382c7058202a471f82e30252253c8848fb0801f002422482830002004c011800f2776012401a8010809312c418d84ae8023000400980090046003c31f8283000e0b1c160850909ca058ca688187002200de02c86c9039239ac26c40238e56530a007c023001d00d6adc85088047004c163800700120a0c011863b0892046c03d840708f20f0c385825b0231008e22481711cca1c2cadc80118dbe01aa007c00f0a12139416382cd002624aa007c0090506112435e84ae801748bc0b886ea8013000400380092b420b1c16080130016003c00894d90a16359412087fc8023004c00095a102fe00da007c1450045002e16580010016018ca22881a8013568400884fb000e0b1c000800900f6046c01a82e329f2141c16080010026021401c839f0c7e18ec7fe90271c7e411c1788fa3001e3a1201cc2c10002004c04282cb059a008401e81ca806b002400884fb000e0b2c16680010026141c01a93bb0c7e00f407240358582000416390470482409a016c6df051a31ec3824009858e004c04680090047049c21d821e801300b431d863f073e0b1c003808d059a00748d483e500220b040008013004602146b28085010600246948ffd006a)) (q (ReplayFast.packedGroup 6 0x32c35a85fd0d3a1bd404b861721ba0e240068efd2cee1c1438785c70bb6129415482ab03c60c841948697092a1aacab8884b1092449484f9577045e115204bc6b50dea483c02980331d2203fc2cf849500de3bf400684691bd6422427b81b680a7025c90786f50ba61c5c02941cb84a6008204bc5db0b72025c2b54053870e014c066c0c3036e025e0df865280a7014c329856d1bb237ac54d8403012d032e35a801924b2032c5a5920f019a2f4c41240cd8d6a49641e594bb03523752065c4490d6a3b9c00684af079606a46af80cb019a022473b41a98186194c2b686a10855067e28293d5038e056c28280630dea07340cf955103960dd42dc80c31db6176c6af871900ad067e282955100c6071c0ad8505039a1c7c00c86f50396483c1ba85b9033e030c2ed81a31bba36fc38c87150352176438286c10d2e01bc5d441cd8e4249fc0e5c6310926194a0e3d29502b615cc31082d3038e157c4628461045e0dbc1af87bf101a1e5a0e3c2d301eb0dd411880f4838b17f43db8835247106f67b2884680c716d403181bd0afd018e03185e4837f17e428c815b0bbe103c3cb880b0fc620d45f9961f26da58c430e8231046615c49cb40638bf2146400c85cf0b6a056c2ef840f0b7215f430b82d700e61e5c031880b05561edcaf58389085e0d142f741bd8032173c35986130bca0c0c405962305ad06e63428683062104de1ce8136836706cc2be41278d96049c291413982721ff2022c8d30d1a01120dbc56b018615ca0d9d2710bc906be3108b310c7106a66d583951bd1069ea46889e825f04bc69e8f12834b0a9c2858f31042104e64588e4c826b1a142db412f827204bc0f0813517fe398c1d88e0683274a3413695cf05d1063682a8de103363ad2094c24902d6076436b406b80060e140354113800605341d240a18b3617c42cc82b9074a150c946408383f6054c24d931d096e0f6404186690db618a2035c2350dee028404080f700ee044c03592ef11860d8446781288317112c00f41898d6213ec1ad84cd245e114c1d98efc83071ac40f188590a9a158c18c866b059105f64438079022a160423d417b929609cc94640319a1e4efc08e40198c360062005c61b0061000e001800a82ef0bf400540938126002a0b0d4cd0015054e238800a829f5674005414d83aa002a0a5c2f7001505163b4800a828707b4005413f84f6002a062c61b018904de459800a82630e04005403f8c3600fa096c2070015007600e800a825722440054129ab92002a093c61b0dfd0096012800a82432274005411da2a6002a08bc8570015044e422800a821b3d4c005410b8576002a081d49b00150406490800a81fb2d4400540fb8c36040207ccce3001503de869800a81e73c9400540ed8c3610a2074d5ff0015039e30d846281cb3e4400540e18c36282206ec61b1939035e674800a81a7581400540d1a252002a063c591001502feae5800a8177186c56440b5aa06002a059cc8f001502c6b43800a815f544400540abac1a002a054d5a10015029e9be800a81431744005409b909a002a04bc61b0b51022e2c4800a810b1cc400540838c76002a040c611001501ee306800a80ef17b400540718bd2002a037c61b0b4101b6323800a80d7191400540698c92002a02dc2e304722f1c035805b02de01a2035c2e304722f1c0b980698a121b5c236405b839e142402d40658ad61e5c32d4063882244dca0384e080c314f46e0405d82d20aca02ac0ed01d1013e1bc824a809b0de4111403d842600f2014c23d0051009e35e80268097093c0ef401d811a0072024c40f0c124334438913b09ba196432a8370808b19f4164403d87e212b201cc28b03b500a601495c2806f0adc093402b870e575a011d5b32a16126c0fd88b90c2a00aa00dc3af00020082008cc09062a401a005c01109ae008c27c85c92c46002c1b985c90022135c406838b070e13fa005c02309f2002c00d837906ea13fc28e86f50c9600dc46286a8806f00e400884d70016008c27c801b06f213fc29484110d7a0dd428e86f50b92112432580450da600da01cc01109ae002c01184f900360de427f852908220dd428e91f10d7a496437a85c907421e7436988c5006f10fc117814c806319ec09686fc8037006c01b80230022002c01c843300624bbc45f80a3030500e629484bb0022135c01184f902b6172427a88052d6900c6823849d05f5006e01b814f04a6068c00880230062002c0d680210cf61ad400d84cb0a3a01d492c849d1c1d00de00884d7004613e40ad803105a2172433384c7006e19ec37a80390346004c1d0801b0a3a012401e870f086652a476b40499da64034473811302d652a426184c1041e337c8894039807210cc80540398022135c0058031006e19ec29484110d6a1bd4168802309f2172433384c70072130c2608449007a0924022851d0462006c061860b0f360a1a022c6f50e1e0ae497783a504c60bfc136403d8016008c32586a8807300c401b867b0022135c01184f902b63b645a580390022135c01184f902b63b6400586b5007a59d48fd9677020e04140449573096900f682786f50046002c6dd870f055e1aa4251888a807314a401184f90a3a483cada403780460044005803709fe1ad438e82be806f0044383850920b500c601684ff004613e42e480110aba135a011c0190b92) (q (ReplayFast.packedGroup 6 0x132c276809101720eac18683170a9211a46e54053801a051c00d403d801a00f42ba814701ce0a9c01f92950d92006c03f84ed21020ff42bb96350cbd00f600680230976155401686b1014900b626f82890751005e207801705d647b49db4023801a163200bc3cb07a2126c29c400d8bbe003402980170b0a160c3788387005a0b5ca4685730816187c2c78023036e15ac288823106ea24043f44017801a014c01e801680a70e1c2ff85fd0bf215842af802d0045005e006871f0b7604442898387005a173ca46862f097a030c82180171ba220f4755403d801a0e1ca46803d0e3e177c01688ad118a014c205802300b6015c2ab80cf08cd016e37885e10bde319c2bf4023915a008c06240578a7e187c02b847500460c4202bc4bd0d0a16cc2b1931d0502408a029c6f10c4a1794310846105a61a143278489085a008c2b0403d8d6e1c7c01688ad007a18942af85e506ea23b201ec02d0e3e177c20580cd0c6218e42be8685097a1a8c30f85b3017641dc82186530ac61c5c00b83032b221fd4248402b8c6247e432d40178322065c0cd8f3f1dbe52a46e8400d801a005c08886b5070e00b4015855f00ca196a00bd48d001a1bd42ef85ff002e161431792710fd21f9c1c3802d2276211c2e795d30c3a558c7af84590ac60af44d195910be2184c34c84a900ae39f442987970b61005ea4685df070e0334015805a801b00341c490df1e0a032c2df400d8c2e144c01e86b50bbe16f4280805b0816437c0319295001a125c3428017118a16bc23583cf2ae90036b118053001900f61c3802b005a52342ef806300b6102c01e85b1252a033432d8017118a16bc23580cf837a3d7a066c3751916080201ec05b0bfa1ad424385df019601942c2811124e213dc3db87e71032211c287803d0c3901962ef815b0b720034032861300a5032e28980170019031e2b1816080470e1401140b5821602d409593c8805713ec01540ad8d16114437b88e5099a13ec092835a814b13ec29580978a16012a04ad48d2095023e079801a811b068c28a406f8dee0d2c18f83e100de0e9203ac06d00d201c49c6405b8c5e071c2784051a91a397a023c45d0ad6165c8b78678806b001cae0403390360574adc80351cde0dfc00580cf008e051c001805102d206ac01983a10a0e404471c8fd328b23fda028c0cf006a0dfc95195b90a1208fc09c4047a546171c01a837f0df2011c1d5828b11ed011e01a8e6f06fe00841a482dd2482057440b95b9019e2aac019850704ed00de0108003026e0eaa01ac0ff015a00d40a08b7b0067115c0b494b102d6004c1bf800b102e06b4951816d05c600cc89080a507b61a5401b84cb078611f201bc45706fe0b74a58800b019e13b403a88dd01be07cc0f183651336264c2b38a50806b52c401a8ecf06fe0b8c07f92a3048a00cc00594b1006a05942eb88d500a206c474c86bd0452115c0638c3d015a0b7406780e111e208b41de850901963ddc81e8f291f0e36fc68f904f09da011c04a813b07da03bc06c80f0806b033cadc850906fe411c005c6f906e6235404794b105ba0b8c40d92a3224e091400583671cde210c358834b01fe01440658123036200dc328400b86e6023c06780cd001600d409c400b819a4a8c12285d710360dcc17182dd2962023c46a80ff011a014435e800b045a016c065839f0df9002e1b982e32546091440d80ff00660ecc005405b86e6235404794b11036014417180ff254609141d28319011a033406781b10066115c2eb83bd1eee56e419c805a80a3025c534810e80174a8c066808d06e60b8c122881b01fe00cc89394b1011e235406783b702120144330800b000603e41d282270a660ffc18c85a68017002c257809680a3206ca58808f11aa0dcc37c80510cca025c087c003074904261b982e32546091440d80ff00660edc2eb82dd011e1be474c8cfb01c219940ff83a481c31be4330846508e6061a066c81b11aa483a063cbc729f20e92047c0cd011a206c0b681ab2b72115ca5888d527720b741b982e30742004c070808f042e0632047c373019a0e8416e881b0356237406780ad028e4a8c0d680132556023c03a80c72b75023e047821b086a03e2070c16902d604a436b886911b20852046d5b901190336067803511aa0dcc0e9825305c6205c0d68aab04ee0b7440d831b09da05745bd81dd117600ca065d3ad0749025e53492ab01c20e92046c0cf0a1102261a583a4810f1794061857c80df012c0b681de80c30b642c740538606202a00bc3890c2611240fd80c529f60e8c3c08738801b067c22486b50032071c0ad92950822018c34e86f500a6018430b80cb21ba0e2400688c50052005c34b87810bbe19340378089011a023c1e3810f122248bc54885631dfa13d433996b5074a202c155936280df1ce40f88321010e0f7477e401784f217f420884950d5601bc0848cbf1d8a55a44258849224a44ec84f841309c608cc117844508aa005cabb4061838e03342fe841100c21fa4217406182b644ec85b96b50ede01f2029c19f0032071c0ad85fd0822018c5a5917b00c2032c04b8053079612642a88033035210c408a87e908fa44ec27a96b480c300648bd8b4b033e071c0ad92950822018c065809707121264254855107ba02241fc91fb021e12541ab8060812f00648bd8b4b00c6071c208815b033e) (ReplayFast.packedGroup 6 0x13ec051c07f20fd009604b8379033618bc2e7840b085e1fbc5894005800a0092011c005004502860028126813b00140a34099800a05fa04bc0050e050256002870a81230014364408b800a197a03fc0050a1101e6002855a80e3001429d4067800a14e2032c0050a35018e00284fc80c3001426f405d800a12aa02dc0810169015612482e7263a029c2b1929f145e2c4c53a4047845603da01cd48d0006020414f894b01c600e201fc385029d003e02a8005001e15ac94a859705a600fc2df858d02b62322007c005070a4a5401f85bf0b1a0d54007852706ba0de436f82b92b6602bc0bd858f00c209c201fc00500aa0174169805b06aa00fc09692950dbe13ec22582d7008e16342c1845d000e578c2b5806310e647ac2b94063870a003c34187c710460c14ade86692a3a163a02ed2950b2d00fe94a803e80b74a5400280550b2e0b4c2c680470b061a9c01f800f0a4e05fc0aa89570ad601661c280ae807f001402c82d7007e001400785770d0617742c68597155207f4af44059808e007e002801e808f016427d841f001e149c26686f711a6340c357868d221e0ffc9ba947702d2158c08d936900aa0d54096834b05be062418f80890af6052436f804680b3001402a86bd0c8201642c685970ae6390422e405985ae015400785170bc6016434f83790ae6102c0eb856b26ee01aa02cc0050b19015e002850a80ab00cc2c24053abca5a4200ec6f70d2e000c0a6801d0036014c9a39643046e04c2029c05309761b0c2b1810d078a11bc229818080a71a5c7b8817d022a0a5200ec697066e0074363814b097608dc11d817c805b00141c28697252a17c415c82632c1e02dc0e88079005a051c0768175039605e423f402d870a00b200fc44b003d00f60028288803f00f400f400f8cf24a540028053070a165c01985850b1a003c2fd805506961ac405086cf08b90156002800f028e014c1c280330b0a16341bc809480a700cc00780050b0a16342b981b7105621d43db8510801f00142cb858d001e16fc096803305ae161434f82d300a615ac0ad895680a700140198585001e16fc2c68385014e163c3008053005b00b40894053825a0b5c34f80330dbe1f02007c0050dee165c2c6812d00660b5c2c2844b0d2e1a7c16980510ad6014c20b84150c52003c4ab4053800a163460c947680a31a5c37b807100060e140bb80510bae08d411e94772d5e114a028c0050102112c37b8525023a10540fa862908a605fa017c697005d012eb5f916d274900be04580d70fee040a002c005015100669388422801b4dfc0cc9250800b006400640018e3e00f42838067009600045ff8bbf10de063c5c394e119750006033802f00a20e5401e871f009604bc0008053028e019c3f986bf0d961b542cf800500aa0274019816680ab34cc3f98afd030e01742108536800b54145c1820f1aca1fcc0b98171111e2bf4002830f04aa404a029c0531a8a360a029c0a30066059c0838105024e051a028c04b0e3e019c134813923f647f40d2404b805e019c38f944500961b740a3404b99222f741c2883c805f01440178151009501461a5802e809700f438f945d04f900f601e806700961b6403f801a80971c7c37b803d0d1a13ec225919f012e049a01ec71f02fe058c0a380670036511438f8147054e019c0a8945d01922bea017c06700350046008886a804b14ec94a84ab05a61a5c017802502260e142ad858d01ea137c01186f7089613ec08c88e508bd00be94a84ab025a15d43428697066e00b400e855b0296175411b823b0b1a01e401e802f0c52008a01ec23b046e175c34b83b5078a035c9e5856f0a72158c1e586a10309007600e84ec805b0d241c282350156052c00e8916804b14ec25582d302aa009408983850ab6169428d402589fa179c29d822f02aa12ac16986c906be1efc40687bd025a00b435e80930a72009426f86ef0a35009622486970dee057c0b188e5004900b62c6855523f2137c34b855509f605fc0af81630776005c01680bf00ba3dc40dd9110805b005c2b1808b0a72219c28d40238aaa005c28d803d005a062c26f868d004500b601e850b0aaa15d425e802d20e605fc22584fb06d6545c6f9403d8a16155425d802d007a019c153817f105247eca2288a1074d00f62aa84bb005a142c00b803d20fe1b2c27d804b0a5500f628594551c3620a427d8055010a3662011c89b0a7202140804017801a14ec011803d00a252342aa851b0bbe142c05d8cb700a6080426f855b02b6005a029c555097a062c2ba4051801a01440298147034d014e006805109be103c011853b0bbe1abc28d9623037e16e440585390ab618540e24051a91a003401e8053028e1abc228853b0bbe01441cd851b019a156c0d681ab0736051c27d8e250d1a03ec887816928ea474c0994051801a014c0a3835b001a008c01e805300a2146c0a386af0a760554272864109560b4c2d2855b0d1a03ec740910f023605bc04c83ff051e052413686c880a313ec0284053807a008c006853b0bbe146ca468cc10402156c02981ad00264a5402b94a902d601640c986c880af51dc2eb85cd23a60a8c4cb83230549014e27d8e64807b00f4006853b0bbe014c0a3851b291a33040e58201070a156a029c03d099a019a01ec03d099a003401e803f00a64a54364948d02a21af40a38cc50892)))) (q (q (ReplayFast.packedGroup 6 0x46019800500260054173801b003e1a7c1bc870d10ea1edc00580110cb5005600980330b61004e00a8005001e01340098033252a16da009c015000a003c0268033004600bc4d195b30026108c1c5916d005900be0198015000a003c0268023217621d43db800b084600b6938862e80470054002800f009a00cc22c802300260124211402380020054002800f009a00cc22c80230df6466c173801f0d3e000c1c2802d13461804ade82bd0bce0c4c115811d03c64efc063854a805b00041c28081003e1a14002869f006600240428003032a216c84e80548047000400f868500120054002800f009a1a7c01980850006008a00ac00f09ee0052011c7bd10c621d401190bb2cd2014c1b989a30bee065200ac015004b4a5424b4015800a00cc1738015003700040124015800200540028033001202142d88379005a008c00d807c802b007c34282e7000a1a7c0198487005e011433786750b62196c21c82d30c12481c28b85e31192486443a81d702ae05648cd840d0836111c29781c3002900be00082e7000a00cc012c009010a00942d840218002002404285b4803f000400480850b6a00040198009010a003c00285cf00e60132005c001007d0026000812d0012002c010800100164a540048005006616c41c2801f004a00b405940218b6a0014009865b2566006e43a87b7002349c4278400b8012002c007802100360cdc002838b101a1e5c0aa807f00210086002838b0e8213dc5f3400b80024a54001800506e6002c0098021006e0eb41a3814301ee010401886e125be241200fc00102a6048200bc04326fd002694a8001003e005cadc800300121bdc002800f0d121a1c2db862106f20d9402086bd00760c440178475000200140d78385022e07ec01c403b8002001402881ae805f0f3458988770ee221cc411969525a606741e5813d041e50c4b4e80c10976068477e401f800204b40008005000e56e40018009001e4a5424f862106ca16dc25e840b16260104594887510e621dc23a87b710461d0435d801f120e145418881b901aa2304b1282b518210026000812d00120924adc802f00760e14011887510e21edc85b937f084600141739271014900ee01d802f2b72412c8f780050d721b3c6e1808d084500ee0008003005e092417386f7010200ec01c93bf01b612943a18ff480770004040824900ea03f409f8ff4805f0b9c00095b9000a0de42e7800306e607243178607162621d43db91c7274a02f41e5802e801300040968009000a56e4370802310ea1edc173846100020014303800324e24e948e3846d079602f41c2802f81fa126c46580e500a24352004c00100061bdc017803b00d203a406880d303de33ec0a5882909f60024a3a403b800201dca58800f000a07240118873104621d43db800300820b9c2b1803d00da02c403d8425185e520c01386a5109e017c6ec8fb520ce021c06a820304fe00ec1f386850d86130c9e8403d8002100caf893c9035a052c68c808f0136006c11d81b5055900be000805a804f194c938856080470014959914f0bc9007e000802e800b00140198023001d003635d84fb09de07e48fb40058002019401384cb099e4a54096800300660014301860b00ce01e4ad9838503f6126c048829f04325314813400580024a540328033001a018c0028045003e01e2006c065006601c494a805d0d7a09241b7804b238e003400085170079012e00085e7006601c4117824908161bc43f4916d213e5afc01ec5190116024c0334027806601c494a805d05a60194224802700c2025420883cb007a012c0318091101d012e0009295006601c437880050116011403c82310c16012a022c00100b1009e00084fb252a017403286bd006601c400f80790102014403583850116018c048802909de009c3018067096e4c7424d83d92716340a013c22f0a2e1bc4b1f800dabd61ef4006401f800200cc038929500ba0b4c37882310c16030c00f963f01220014045401f86ea593c1ac4017825a00060008033002d004e1bd80968003009c000801f2d0621d441a809d00264e042b186710dd24d843358382804f004c00f968310ea20d404e93810ac620fa00fc37300160de40e4801f0b76009c2fd8013109621cc85d89a32b664c742c58cbf013d009e04e83730042002c05183790b62072400986b105e6007c2dd80270532114437b87c7224a0224091806f014202b434684fb008a11eca3b80dd23f604ca050c00b06f2028c2d8801f0b7619042db81c9013a004c35695b3263a0af4b3386e080df048c22886f700261344050814900dd022622880131c1e3c1c19588c71346060c26884d303ca0524044401f890e004c00580a306f2007c2d840a5814e18ba051c0a30066029431740a78c42579423040a3801e104405184db00fe004c3c883cb05d613dc3db8552814b157400740a3801e10442fd84f7009a488c01985ba813b0d2c009409780160de4211408d818618ba012c5b5092e42942354013813a523405180a505ca005c83f8057014e009480081d3013a004c020820f090e003c04b85df2d060d3c43a88770f6e1d04046813d07e21b0434986910bca22f49584025813a523405280a305ca005c83f80a7198a0e4c8258379004a18bc2e78eb1044219cc34b82bc814f015c0078e65093a2bec977818708de372a052c09d291a) (ReplayFast.packedGroup 4 0x1c341bc862e803300040088015252a00cc0048085093e16ec31290a5006a119c43a87b7001649c43184017802a4a540078017023e0c448528694802f005494a8475214a115200ac001252a002404283650066173c16980110bc2001400a800b0afa23240aa809904c2008200ac001252a002404283650066173c16986910022178400280eb0bde07ac2be837904c2008400b80510be90046000801109f61af40198015000a006c34f80230c5e04d4589887510e6208c00c845900d6007400f4019800a2c4c439882310ea1edc8cd80330032000400a8033026a16dc002869f0022000c040838500a2065415e95bd1345008e000801b000a1bb400884fb0066005422886f7000600241bc92b310ea21c43db90b700460294303802501020e14014805109de020c8e3840b10621aac05e8047106d00960028607002a49c423686cf0c71008e000800500360de49598871216e21cc41188750d3e004427d86bd002a01ac0d78685003a007c2af842d0a4258940aa840928ed007e00080050d7201dc3db919b0dda000c93893a5081610dc1e585170bc620dc115826f03820c2cb0981450ace009a00dc001002a002404283650d7a00cc00880050b9e1794415860710ea1b3c3db85ef00d606ca00ac6410021004e23090a50c5d004600880130049)) (q (ReplayFast.packedGroup 2 0x18bc2d885a3001a268a000c001002a1a1400c800f000e21cc4118c11066e21dc3a08871227621d43db84bd0022015c00180090b4649c428a81a3074a0e14015800d0ca500261bc8019001e001c438913b23f242dc00a80330022004c278809900160554290855e800f00040088009010a001c00a80331626) (q (ReplayFast.packedGroup 1 0x18843038003092e1044027400380664a5400085b70032004402b800d007606bc02280168003001c438913b10ea1edc00c801100ae00cc00791f90002) (ReplayFast.packedGroup 0 0x5252a00cc00c80010b6e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33166 : (runProg 6 (evenMask 217) (s33166,get4 s33166 0) p33166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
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
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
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
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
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
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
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
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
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
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6667 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h38 h40 h47 h62 h64 h78 h91 h94 h96 h102 h103 h106 h112
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33166 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3730,(R (R Z7722 u40 40) u64 64),(R u1 Z4 1)⟩,⟨(R u4 Z973 4),Z5231,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1862 68),Z6342,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2817 53),(R Z7076 u40 40),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z166 68),Z4134,(R (R Z7842 u40 40) u64 64),(R u68 Z166 68)⟩,⟨Z1137,Z5556,Z1137,Z1137⟩,⟨(R u106 Z2186 106),(R (R Z6565 u64 64) u94 94),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2946,(R Z7235 u47 47),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4548 u62 62) u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1335 u94 94),(R (R Z5841 u62 62) u112 112),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2439,(R Z6800 u40 40),Z2439,Z2439⟩,⟨(R Z3207 u94 94),Z7421,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z5067,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u96 Z1581 96),(R Z6078 u40 40),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2684,(R Z6956 u47 47),Z2684,Z2684⟩,⟨Z3493,(R Z7533 u40 40),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3776,(R (R Z7753 u64 64) u94 94),(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),(R Z5308 u62 62),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u38 Z1942 38),(R Z6398 u64 64),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R (R Z2883 u40 40) u64 64),Z7119,(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z208 65),Z4190,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1177,(R Z5575 u62 62),Z1177,Z1177⟩,⟨Z2225,Z6622,Z2225,Z2225⟩,⟨(R u57 Z3001 57),(R Z7266 u40 40),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4642 u62 62),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1381 91),Z5859,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6855 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3261,(R Z7451 u94 94),Z3261,Z3261⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z5109,(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u96 Z1651 96),Z6150,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2713,Z6980,Z2713,Z2713⟩,⟨Z3548,(R Z7575 u47 47),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3808,Z7780,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1065 117),(R Z5383 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u57 Z2095 57),(R Z6470 u40 40),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2906,(R Z7161 u40 40),Z2906,Z2906⟩⟩,⟨⟨(R u15 Z290 15),Z4258,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u96 Z1217 96),(R (R (R Z5736 u62 62) u103 103) u112 112),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2259,(R (R Z6669 u40 40) u64 64),Z2259,Z2259⟩,⟨Z3072,(R Z7304 u47 47),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z577 68),Z4675,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5962,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2610,Z6903,Z2610,Z2610⟩,⟨Z3337,(R Z7475 u40 40),Z3337,Z3337⟩⟩,⟨⟨Z864,Z5166,Z864,Z864⟩,⟨(R Z1736 u42 42),Z6226,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2738 117),Z7007,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3596,Z7641,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3861,(R Z7803 u40 40),(R u4 Z149 4)⟩,⟨Z1105,Z5408,Z1105,Z1105⟩,⟨(R u106 Z2167 106),(R Z6532 u64 64),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2930 121),Z7197,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4394 u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5816 u62 62),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2319 u47 47),(R Z6725 u40 40),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3099,(R (R Z7385 u40 40) u47 47),Z3099,Z3099⟩⟩,⟨⟨(R u78 Z633 78),(R Z4716 u62 62),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1473,(R Z6026 u64 64),Z1473,Z1473⟩,⟨Z2665,(R Z6931 u64 64),Z2665,Z2665⟩,⟨Z3417,Z7503,Z3417,Z3417⟩⟩,⟨⟨Z916,Z5184,Z916,Z916⟩,⟨(R Z1816 u103 103),(R Z6290 u64 64),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2757 53),(R Z7031 u47 47),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3671,(R Z7681 u64 64),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3737,(R Z7733 u94 94),(R u1 Z11 1)⟩,⟨(R u4 Z982 4),(R Z5263 u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1871,Z6354,Z1871,Z1871⟩,⟨(R u53 Z2821 53),(R Z7081 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z170 68),Z4158,(R Z7851 u64 64),(R u68 Z170 68)⟩,⟨Z1156,Z5562,Z1156,Z1156⟩,⟨Z2191,Z6570,Z2191,Z2191⟩,⟨(R u121 Z2973 121),Z7243,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z436,Z4598,Z436,Z436⟩,⟨(R Z1339 u94 94),(R (R Z5845 u62 62) u112 112),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),Z6820,(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7431 u47 47),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u15 Z706 15),Z5072,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 Z1588 96),Z6094,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2693,Z6964,Z2693,Z2693⟩,⟨Z3500,Z7537,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3784,(R (R Z7757 u40 40) u94 94),(R u65 Z29 65)⟩,⟨Z1018,(R Z5333 u112 112),Z1018,Z1018⟩,⟨Z1996,(R Z6409 u94 94),Z1996,Z1996⟩,⟨Z2893,(R Z7127 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z218 65),(R Z4226 u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1181,(R Z5579 u62 62),Z1181,Z1181⟩,⟨Z2233,Z6638,Z2233,Z2233⟩,⟨(R u57 Z3013 57),(R Z7277 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z546,(R Z4651 u112 112),Z546,Z546⟩,⟨(R u91 Z1387 91),Z5863,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2576,(R Z6875 u47 47),Z2576,Z2576⟩,⟨(R u96 Z3297 96),(R Z7458 u47 47),(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5113 u62 62),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 (R Z1655 u94 94) 96),Z6170,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2717,Z6987,Z2717,Z2717⟩,⟨Z3568,(R Z7587 u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3827,(R Z7785 u40 40),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1076,Z5394,Z1076,Z1076⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6489 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2910,(R (R Z7171 u47 47) u64 64),Z2910,Z2910⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4286 u112 112),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1224,(R Z5747 u103 103),Z1224,Z1224⟩,⟨(R Z2268 u42 42),(R Z6678 u47 47),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3083,(R Z7331 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u68 Z586 68),Z4683,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5978,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2634,Z6908,Z2634,Z2634⟩,⟨Z3353,Z7479,Z3353,Z3353⟩⟩,⟨⟨Z887,Z5171,Z887,Z887⟩,⟨(R Z1761 u102 102),Z6238,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u117 Z2742 117),(R Z7015 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3620,(R (R Z7649 u47 47) u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3868,(R Z7811 u64 64),(R u4 Z154 4)⟩,⟨Z1118,Z5412,Z1118,Z1118⟩,⟨(R u106 Z2174 106),(R Z6541 u94 94),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2934 121),Z7204,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4414 u62 62),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1290,(R Z5826 u62 62),Z1290,Z1290⟩,⟨Z2336,Z6736,Z2336,Z2336⟩,⟨Z3103,(R Z7397 u64 64),Z3103,Z3103⟩⟩,⟨⟨(R u78 Z679 78),Z4720,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1497 u94 94),Z6038,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2669,(R Z6936 u94 94),Z2669,Z2669⟩,⟨Z3424,(R Z7512 u94 94),Z3424,Z3424⟩⟩,⟨⟨(R Z941 u27 27),(R Z5188 u62 62),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1827 4),Z6302,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2780 117),(R (R Z7035 u47 47) u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3682,(R Z7688 u94 94),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R (R Z7738 u47 47) u94 94),(R u1 Z16 1)⟩,⟨(R u4 Z989 4),(R Z5283 u62 62),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1885 53),Z6366,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2836 117),Z7091,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z174 68),Z4167,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1162,(R Z5567 u112 112),Z1162,Z1162⟩,⟨(R Z2214 u47 47),(R Z6592 u47 47),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z2977 121),(R (R Z7254 u47 47) u94 94),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4614 u62 62),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u91 Z1370 91),(R (R Z5850 u62 62) u112 112),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z6828 u64 64),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨(R Z3237 u47 47),Z7439,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u15 Z711 15),Z5082,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u96 Z1637 96),Z6114,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2698,(R Z6968 u47 47),Z2698,Z2698⟩,⟨Z3530,(R Z7553 u40 40),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3791,(R (R Z7763 u47 47) u94 94),(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),(R Z5338 u62 62),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2003 u47 47),Z6434,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2897,(R Z7135 u94 94),Z2897,Z2897⟩⟩,⟨⟨(R Z249 u14 14),Z4238,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1203 u32 32),Z5583,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2237,(R Z6652 u64 64),Z2237,Z2237⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7282 u40 40) u64 64),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4656 u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1391 91),Z5867,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2599,Z6886,Z2599,Z2599⟩,⟨(R u96 Z3308 96),(R Z7462 u40 40),(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩,⟨⟨(R u1 Z823 1),(R Z5142 u103 103),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1663 1),(R Z6193 u94 94),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2727 53),(R (R Z6995 u40 40) u94 94),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3585,(R (R Z7620 u40 40) u47 47),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3833,Z7789,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1087,(R Z5400 u112 112),Z1087,Z1087⟩,⟨(R u121 Z2121 121),(R Z6494 u94 94),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2918 57),(R Z7182 u40 40),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4302,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1235,(R (R Z5752 u62 62) u103 103),Z1235,Z1235⟩,⟨Z2276,Z6694,Z2276,Z2276⟩,⟨Z3088,(R Z7352 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R u68 Z592 68),Z4692,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1438 96),Z5994,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2646,Z6913,Z2646,Z2646⟩,⟨Z3373,(R Z7485 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z897,(R (R Z5176 u62 62) u112 112),Z897,Z897⟩,⟨Z1782,Z6258,Z1782,Z1782⟩,⟨(R u117 Z2747 117),(R Z7022 u40 40),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3637,Z7656,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3882,(R Z7833 u40 40),(R u4 Z158 4)⟩,⟨Z1125,Z5416,Z1125,Z1125⟩,⟨(R u106 Z2178 106),(R Z6550 u94 94),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2938 121),Z7213,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z384,(R (R Z4526 u103 103) u112 112),Z384,Z384⟩,⟨Z1300,(R Z5833 u62 62),Z1300,Z1300⟩,⟨Z2346,(R Z6763 u64 64),Z2346,Z2346⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7401 u94 94),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4724 u62 62),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R Z1521 u14 14) u32 32),Z6054,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2673,Z6942,Z2673,Z2673⟩,⟨Z3465,Z7520,Z3465,Z3465⟩⟩,⟨⟨(R u91 Z948 91),(R Z5192 u62 62),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1838 4),Z6314,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2786 117),(R Z7047 u40 40),(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3706,(R Z7695 u94 94),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R (R Z7745 u47 47) u94 94),(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),(R (R Z5296 u62 62) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z1919 u102 102) u103 103),Z6382,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R Z2857 u103 103),Z7107,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u1 Z186 1),Z4179,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1167,(R Z5571 u112 112),Z1167,Z1167⟩,⟨Z2220,(R Z6606 u40 40),Z2220,Z2220⟩,⟨(R u121 Z2981 121),Z7261,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4628,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u91 Z1375 91),(R Z5855 u62 62),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6845 u47 47) u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3246,(R (R Z7447 u40 40) u94 94),Z3246,Z3246⟩⟩,⟨⟨(R u15 Z719 15),(R Z5086 u62 62),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u96 Z1641 96),(R Z6130 u94 94),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2706,(R Z6976 u40 40),Z2706,Z2706⟩,⟨Z3540,(R Z7561 u47 47),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3801,(R (R Z7768 u64 64) u94 94),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5369 u103 103),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u112 112),Z6450,(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R (R Z2080 u102 102) u103 103) u112 112)⟩,⟨Z2902,(R Z7142 u47 47),Z2902,Z2902⟩⟩,⟨⟨(R u78 Z268 78),(R Z4246 u62 62),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u96 Z1210 96),(R (R Z5723 u62 62) u103 103),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2241,(R (R Z6662 u40 40) u47 47),Z2241,Z2241⟩,⟨(R u121 Z3039 121),(R (R Z7291 u47 47) u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4665 u62 62) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1409,(R Z5871 u62 62),Z1409,Z1409⟩,⟨Z2606,(R Z6898 u47 47),Z2606,Z2606⟩,⟨Z3321,(R Z7468 u40 40),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z849 65),(R Z5158 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),Z6214,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2732 53),(R Z7003 u40 40),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3591,(R (R Z7631 u47 47) u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3854,(R Z7793 u64 64),(R u4 Z144 4)⟩,⟨Z1093,Z5404,Z1093,Z1093⟩,⟨(R u121 Z2128 121),Z6514,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2926 57),Z7190,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4306 u62 62),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1270 121),(R Z5801 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2293 u112 112),(R (R Z6706 u47 47) u64 64),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3095,Z7365,Z3095,Z3095⟩⟩,⟨⟨(R u15 Z613 15),Z4712,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1469,Z6010,Z1469,Z1469⟩,⟨Z2660,Z6917,Z2660,Z2660⟩,⟨Z3382,(R Z7491 u94 94),Z3382,Z3382⟩⟩,⟨⟨Z911,Z5180,Z911,Z911⟩,⟨Z1805,Z6278,Z1805,Z1805⟩,⟨(R u117 Z2752 117),(R (R Z7026 u40 40) u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3644,(R Z7672 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3886,(R (R Z7837 u40 40) u47 47),(R u68 Z162 68)⟩,⟨Z1129,(R Z5539 u103 103),Z1129,Z1129⟩,⟨(R u106 Z2182 106),(R (R Z6558 u47 47) u94 94),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2942 121),(R Z7224 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4538 u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1313,(R Z5837 u62 62),Z1313,Z1313⟩,⟨(R u106 Z2380 106),(R Z6792 u64 64),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7409,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4730 u62 62),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u15 Z1569 15),Z6066,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2678,(R Z6949 u94 94),Z2678,Z2678⟩,⟨Z3472,(R (R Z7525 u40 40) u94 94),Z3472,Z3472⟩⟩,⟨⟨(R u91 Z958 91),(R Z5224 u103 103),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1854 68),Z6330,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2807 53),(R Z7067 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3725,(R Z7704 u64 64),Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3732,(R Z7726 u64 64),(R u1 Z8 1)⟩,⟨(R u4 Z976 4),Z5232,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1863 68),(R Z6346 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2818 53),Z7077,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z167 68),Z4135,(R Z7845 u64 64),(R u68 Z167 68)⟩,⟨Z1146,(R Z5557 u62 62),Z1146,Z1146⟩,⟨(R u106 Z2187 106),(R (R Z6566 u64 64) u94 94),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z2948 57),(R Z7237 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4552 u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1336 u94 94),(R Z5842 u112 112),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z6803 u47 47),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨(R Z3208 u94 94),(R Z7422 u64 64),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5069,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u96 Z1583 96),Z6082,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2689,Z6957,Z2689,Z2689⟩,⟨Z3495,Z7534,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3778,(R (R Z7754 u40 40) u94 94),(R u65 Z26 65)⟩,⟨(R u68 Z1013 68),(R Z5310 u62 62),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R u38 Z1945 38) u40 40),(R Z6400 u64 64),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R (R Z2885 u40 40) u64 64),(R Z7122 u40 40),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4212 u103 103),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1178,Z5576,Z1178,Z1178⟩,⟨Z2228,(R Z6626 u64 64),Z2228,Z2228⟩,⟨(R u57 Z3002 57),(R Z7269 u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4643 u62 62),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1384 91),(R Z5860 u62 62),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6871 u40 40) u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3263,(R (R Z7452 u64 64) u94 94),Z3263,Z3263⟩⟩,⟨⟨Z758,Z5110,Z758,Z758⟩,⟨(R u96 Z1652 96),Z6162,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2714,(R Z6981 u64 64),Z2714,Z2714⟩,⟨Z3550,Z7576,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3809,(R Z7782 u40 40),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5388 u62 62),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2100 57),Z6478,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2907,(R (R Z7162 u40 40) u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u15 Z301 15),(R Z4272 u103 103),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u96 Z1219 96),(R (R Z5741 u62 62) u103 103),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2261,(R (R Z6670 u40 40) u64 64),Z2261,Z2261⟩,⟨(R Z3073 u64 64),(R Z7306 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4676,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1423 91),Z5966,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2611,Z6905,Z2611,Z2611⟩,⟨Z3341,(R (R Z7476 u40 40) u47 47),Z3341,Z3341⟩⟩,⟨⟨Z873,Z5168,Z873,Z873⟩,⟨(R u106 Z1740 106),(R Z6230 u64 64),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u117 Z2739 117),(R Z7008 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3601,(R Z7642 u64 64),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3862,(R (R Z7805 u40 40) u47 47),(R u4 Z150 4)⟩,⟨Z1108,Z5409,Z1108,Z1108⟩,⟨(R u106 Z2169 106),(R Z6533 u94 94),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2931 121),(R Z7199 u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4398,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1279 121),(R Z5820 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2321 u47 47),(R Z6728 u47 47),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3100,(R (R Z7387 u40 40) u64 64),Z3100,Z3100⟩⟩,⟨⟨(R u78 Z634 78),Z4717,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1487,(R Z6028 u64 64),Z1487,Z1487⟩,⟨Z2666,Z6932,Z2666,Z2666⟩,⟨Z3418,(R Z7509 u47 47),Z3418,Z3418⟩⟩,⟨⟨Z917,(R Z5185 u62 62),Z917,Z917⟩,⟨(R Z1817 u103 103),(R Z6292 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 (R u38 Z2759 38) 53),Z7032,(R u53 (R u38 Z2759 38) 53),(R u53 (R u38 Z2759 38) 53)⟩,⟨Z3675,(R Z7684 u64 64),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3738,(R (R Z7735 u40 40) u94 94),(R u1 Z12 1)⟩,⟨(R u4 Z984 4),(R Z5264 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 (R u38 Z1874 38) 53),Z6358,(R u53 (R u38 Z1874 38) 53),(R u53 (R u38 Z1874 38) 53)⟩,⟨(R u53 Z2822 53),Z7083,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z171 68),Z4159,(R (R Z7852 u47 47) u64 64),(R u68 Z171 68)⟩,⟨Z1158,Z5563,Z1158,Z1158⟩,⟨Z2198,(R Z6577 u40 40),Z2198,Z2198⟩,⟨(R u121 Z2974 121),(R Z7245 u47 47),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z440,Z4600,Z440,Z440⟩,⟨(R Z1340 u94 94),(R Z5847 u112 112),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),(R Z6823 u40 40),(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨(R Z3233 u64 64),(R Z7433 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z707 15),Z5074,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u91 Z1590 91),(R Z6098 u64 64),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2694,(R Z6965 u40 40),Z2694,Z2694⟩,⟨Z3501,(R Z7538 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3786,(R (R (R Z7758 u40 40) u64 64) u94 94),(R u65 Z30 65)⟩,⟨Z1023,Z5334,Z1023,Z1023⟩,⟨(R (R Z1998 u40 40) u47 47),Z6418,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨Z2894,(R Z7128 u94 94),Z2894,Z2894⟩⟩,⟨⟨(R u65 Z219 65),(R Z4228 u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1182,Z5580,Z1182,Z1182⟩,⟨Z2234,(R Z6642 u47 47),Z2234,Z2234⟩,⟨(R u121 Z3026 121),(R Z7278 u40 40),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4652 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1388 91),(R Z5864 u62 62),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2581,(R Z6877 u64 64),Z2581,Z2581⟩,⟨(R u96 Z3299 96),Z7459,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z5114,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 (R Z1656 u94 94) 96),Z6174,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2718,(R Z6989 u47 47),Z2718,Z2718⟩,⟨Z3581,(R (R Z7596 u64 64) u94 94),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3828,(R (R Z7786 u40 40) u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1079,(R Z5395 u62 62),Z1079,Z1079⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6490 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2911,(R Z7172 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4290,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u96 Z1226 96),(R (R Z5748 u62 62) u103 103),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2270 106),Z6682,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3084,(R Z7337 u40 40),Z3084,Z3084⟩⟩,⟨⟨(R u68 Z587 68),(R Z4686 u62 62),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5982,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2635,Z6910,Z2635,Z2635⟩,⟨Z3355,(R Z7480 u47 47),Z3355,Z3355⟩⟩,⟨⟨Z888,(R Z5172 u112 112),Z888,Z888⟩,⟨Z1765,Z6250,Z1765,Z1765⟩,⟨(R u117 Z2743 117),(R Z7016 u40 40),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3632,(R Z7650 u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3875,(R (R Z7816 u47 47) u64 64),(R u4 Z155 4)⟩,⟨Z1121,(R Z5413 u62 62),Z1121,Z1121⟩,⟨(R u106 Z2175 106),(R (R Z6545 u40 40) u94 94),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2935 121),(R Z7205 u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4416 u62 62),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1294,Z5827,Z1294,Z1294⟩,⟨Z2342,(R Z6738 u94 94),Z2342,Z2342⟩,⟨Z3104,Z7398,Z3104,Z3104⟩⟩,⟨⟨(R u78 Z680 78),(R Z4721 u62 62),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1498 u94 94),Z6042,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2670,Z6937,Z2670,Z2670⟩,⟨Z3425,Z7513,Z3425,Z3425⟩⟩,⟨⟨(R Z942 u27 27),Z5189,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1828 4),Z6306,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2781 117),(R Z7036 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3683,(R (R Z7691 u40 40) u94 94),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3758,(R Z7739 u94 94),(R u1 Z17 1)⟩,⟨(R u4 Z990 4),(R Z5290 u62 62),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1888 53),Z6370,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2843 117),Z7093,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z175,Z4171,Z175,Z175⟩,⟨Z1163,(R Z5568 u112 112),Z1163,Z1163⟩,⟨(R Z2215 u47 47),Z6594,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7256 u64 64) u94 94),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4616 u62 62),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u91 Z1372 91),(R Z5851 u112 112),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R (R Z2478 u40 40) u47 47) u64 64),(R Z6838 u64 64),(R (R (R Z2478 u40 40) u47 47) u64 64),(R (R (R Z2478 u40 40) u47 47) u64 64)⟩,⟨Z3243,(R Z7441 u47 47),Z3243,Z3243⟩⟩,⟨⟨(R u15 Z713 15),Z5083,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u96 Z1638 96),Z6122,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2703,(R Z6970 u64 64),Z2703,Z2703⟩,⟨Z3531,(R Z7555 u40 40),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3794,(R (R Z7765 u64 64) u94 94),(R u65 Z34 65)⟩,⟨(R u53 Z1043 53),Z5339,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u112 112),Z6442,(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R (R Z2077 u102 102) u103 103) u112 112)⟩,⟨Z2898,(R (R Z7136 u64 64) u94 94),Z2898,Z2898⟩⟩,⟨⟨(R u78 Z256 78),Z4240,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1205,(R Z5584 u62 62),Z1205,Z1205⟩,⟨Z2238,(R Z6654 u40 40),Z2238,Z2238⟩,⟨(R u121 Z3036 121),(R Z7286 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4658 u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1392 91),(R Z5868 u62 62),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2600,Z6892,Z2600,Z2600⟩,⟨(R Z3311 u112 112),(R Z7465 u47 47),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5145 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),Z6202,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2728 53),(R Z6996 u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3586,(R Z7621 u40 40),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3835,(R Z7790 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,(R (R Z5401 u62 62) u112 112),Z1088,Z1088⟩,⟨(R u121 Z2123 121),Z6502,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2920 57),Z7183,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4303,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1242 57),(R Z5794 u62 62),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2278,(R Z6698 u64 64),Z2278,Z2278⟩,⟨Z3089,(R Z7353 u94 94),Z3089,Z3089⟩⟩,⟨⟨Z595,(R Z4702 u62 62),Z595,Z595⟩,⟨(R u96 Z1439 96),Z5998,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2649,(R Z6914 u47 47),Z2649,Z2649⟩,⟨Z3375,(R Z7486 u47 47),Z3375,Z3375⟩⟩,⟨⟨Z901,(R Z5177 u112 112),Z901,Z901⟩,⟨Z1789,Z6262,Z1789,Z1789⟩,⟨(R u117 Z2748 117),(R Z7023 u40 40),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3639,(R Z7657 u47 47),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3883,(R (R Z7834 u40 40) u47 47),(R u68 Z159 68)⟩,⟨(R Z1126 u94 94),(R Z5417 u62 62),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u106 Z2179 106),(R Z6553 u94 94),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2939 121),(R Z7214 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z387,(R (R Z4528 u103 103) u112 112),Z387,Z387⟩,⟨Z1302,Z5834,Z1302,Z1302⟩,⟨Z2347,(R Z6778 u64 64),Z2347,Z2347⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7405 u40 40),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4726,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1553,Z6058,Z1553,Z1553⟩,⟨Z2674,(R Z6943 u47 47),Z2674,Z2674⟩,⟨Z3469,(R Z7521 u64 64),Z3469,Z3469⟩⟩,⟨⟨(R u91 Z952 91),Z5202,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1848 68),Z6318,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2788 117),(R Z7050 u47 47),(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3719,(R (R Z7696 u64 64) u94 94),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R (R Z7747 u64 64) u94 94),(R u65 Z22 65)⟩,⟨(R u68 Z1006 68),(R Z5301 u62 62),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u38 Z1929 38),Z6386,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2859,(R Z7108 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z202 65),(R Z4182 u62 62),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1172,Z5572,Z1172,Z1172⟩,⟨Z2221,Z6610,Z2221,Z2221⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7262 u47 47),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4630,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u91 Z1377 91),Z5856,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6847 u64 64) u94 94),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3247,(R Z7448 u94 94),Z3247,Z3247⟩⟩,⟨⟨(R u15 Z722 15),Z5087,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u96 Z1642 96),Z6134,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2707,Z6977,Z2707,Z2707⟩,⟨Z3542,(R Z7563 u64 64),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3803,(R Z7770 u40 40),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5370 u103 103),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z6453 u94 94),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨Z2903,(R Z7144 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R Z277 u102 102),(R Z4248 u62 62),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1212,(R Z5726 u103 103),Z1212,Z1212⟩,⟨Z2242,(R (R Z6664 u40 40) u47 47),Z2242,Z2242⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7292 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4666 u62 62) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5872 u62 62),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2607,(R Z6900 u64 64),Z2607,Z2607⟩,⟨Z3325,Z7472,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z851 65),Z5159,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),Z6218,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2735 53),Z7004,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3593,(R Z7632 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3858,(R (R Z7795 u47 47) u64 64),(R u4 Z145 4)⟩,⟨Z1098,Z5405,Z1098,Z1098⟩,⟨(R u106 Z2163 106),Z6518,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2927 57),Z7191,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4307 u62 62),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1271 121),(R Z5809 u62 62),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2295,(R (R Z6708 u47 47) u64 64),Z2295,Z2295⟩,⟨Z3096,(R Z7367 u47 47),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z615 15),(R Z4713 u62 62),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1470,Z6014,Z1470,Z1470⟩,⟨Z2661,Z6923,Z2661,Z2661⟩,⟨Z3412,(R Z7500 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z913,(R Z5181 u62 62),Z913,Z913⟩,⟨(R Z1813 u103 103),(R Z6282 u47 47),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2753,Z7027,Z2753,Z2753⟩,⟨Z3645,(R (R Z7675 u40 40) u47 47),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4122,(R Z7838 u40 40),(R u68 Z163 68)⟩,⟨Z1131,(R (R Z5540 u62 62) u103 103),Z1131,Z1131⟩,⟨(R u106 Z2183 106),(R (R Z6560 u47 47) u94 94),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2943 121),(R Z7226 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4540 u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1316,(R Z5838 u112 112),Z1316,Z1316⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z6796 u94 94),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3198,(R Z7410 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u78 Z696 78),(R Z4731 u62 62),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u15 Z1573 15),Z6070,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2679,Z6950,Z2679,Z2679⟩,⟨Z3488,(R Z7527 u94 94),Z3488,Z3488⟩⟩,⟨⟨(R u91 Z961 91),Z5227,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1857 68),Z6334,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2808 53),Z7068,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3726,(R Z7719 u40 40),Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3733,(R Z7729 u64 64),(R u1 Z9 1)⟩,⟨(R u4 Z978 4),(R Z5233 u62 62),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1864 68),(R Z6348 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2819 53),Z7078,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z168 68),(R Z4148 u103 103),(R (R Z7847 u47 47) u64 64),(R u68 Z168 68)⟩,⟨Z1153,Z5560,Z1153,Z1153⟩,⟨(R u106 Z2188 106),(R (R Z6567 u64 64) u94 94),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z2950 57),(R Z7238 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4590,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1337 u94 94),(R Z5843 u112 112),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),(R Z6805 u64 64),(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨(R Z3209 u94 94),Z7425,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5070,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z6086,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2690,(R Z6958 u64 64),Z2690,Z2690⟩,⟨Z3496,Z7535,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3780,(R (R Z7755 u40 40) u94 94),(R u65 Z27 65)⟩,⟨(R u68 Z1015 68),Z5311,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R u38 Z1948 38) u40 40),Z6402,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨Z2890,Z7124,Z2890,Z2890⟩⟩,⟨⟨(R u65 Z213 65),Z4218,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1179,Z5577,Z1179,Z1179⟩,⟨Z2230,(R Z6630 u40 40),Z2230,Z2230⟩,⟨(R u57 Z3010 57),(R Z7272 u40 40),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4644 u62 62),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1385 91),Z5861,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6872 u40 40),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R u96 Z3294 96),(R Z7455 u40 40),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R u15 Z765 15),Z5111,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z6166 u64 64),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2715,Z6983,Z2715,Z2715⟩,⟨Z3563,(R Z7577 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z88,Z3823,(R Z7783 u40 40),Z88⟩,⟨(R u117 Z1069 117),Z5391,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2102 57),(R Z6482 u47 47),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2908,(R Z7166 u64 64),Z2908,Z2908⟩⟩,⟨⟨Z304,Z4278,Z304,Z304⟩,⟨(R u96 Z1222 96),(R Z5742 u103 103),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2264 u42 42),(R (R Z6672 u40 40) u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3074 u64 64),Z7318,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4678,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1424 91),Z5970,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2613,Z6906,Z2613,Z2613⟩,⟨Z3351,(R Z7477 u40 40),Z3351,Z3351⟩⟩,⟨⟨Z882,Z5169,Z882,Z882⟩,⟨(R u106 Z1746 106),(R Z6232 u64 64),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2740 117),(R Z7010 u40 40),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3606,(R Z7643 u94 94),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3863,(R Z7806 u40 40),(R u4 Z152 4)⟩,⟨Z1114,(R Z5410 u62 62),Z1114,Z1114⟩,⟨(R u106 Z2171 106),(R Z6537 u94 94),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2932 121),Z7200,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4406,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1280 121),(R (R Z5821 u62 62) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2325,(R Z6730 u64 64),Z2325,Z2325⟩,⟨Z3101,(R Z7391 u64 64),Z3101,Z3101⟩⟩,⟨⟨(R u78 Z635 78),Z4718,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1495 u94 94),Z6030,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2667,Z6933,Z2667,Z2667⟩,⟨Z3420,Z7510,Z3420,Z3420⟩⟩,⟨⟨(R Z938 u27 27),Z5186,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1818,Z6294,Z1818,Z1818⟩,⟨(R u53 Z2760 53),(R Z7033 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3677,(R (R Z7686 u47 47) u64 64),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3739,(R Z7736 u94 94),(R u1 Z13 1)⟩,⟨(R u4 Z986 4),(R (R Z5266 u62 62) u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 (R u38 Z1877 38) 53),(R Z6361 u94 94),(R u53 (R u38 Z1877 38) 53),(R u53 (R u38 Z1877 38) 53)⟩,⟨(R u117 Z2833 117),Z7086,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4163 u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1160,(R Z5564 u62 62),Z1160,Z1160⟩,⟨(R Z2210 u47 47),(R Z6578 u40 40),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7247 u64 64),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4604,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u91 Z1368 91),(R (R Z5848 u62 62) u112 112),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2467,(R Z6826 u47 47),Z2467,Z2467⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7434 u94 94),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u15 Z708 15),(R Z5077 u103 103),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u91 Z1592 91),(R Z6100 u64 64),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2695,Z6966,Z2695,Z2695⟩,⟨Z3505,(R Z7540 u40 40),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3787,(R (R Z7760 u47 47) u94 94),(R u65 Z31 65)⟩,⟨(R u53 Z1027 53),Z5336,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z1999 u40 40) u47 47),Z6422,(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨Z2895,(R (R Z7131 u40 40) u94 94),Z2895,Z2895⟩⟩,⟨⟨Z225,Z4230,Z225,Z225⟩,⟨Z1186,Z5581,Z1186,Z1186⟩,⟨Z2235,Z6646,Z2235,Z2235⟩,⟨(R u121 Z3027 121),(R Z7279 u40 40),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4654 u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1389 91),Z5865,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2582,(R (R Z6882 u47 47) u64 64),Z2582,Z2582⟩,⟨(R u96 Z3303 96),(R Z7460 u64 64),(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5140 u103 103),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u96 Z1657 96),Z6178,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u53 Z2725 53),(R Z6991 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3582,Z7601,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3829,Z7787,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1081,(R Z5397 u112 112),Z1081,Z1081⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6492 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2914 57),Z7173,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4291,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u96 Z1228 96),(R (R Z5750 u62 62) u103 103),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2271 106),(R Z6686 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3085,(R Z7342 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R u68 Z589 68),(R Z4688 u62 62),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1429 91),(R Z5989 u94 94),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2639,(R Z6911 u40 40),Z2639,Z2639⟩,⟨Z3357,(R Z7482 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z890,(R Z5174 u112 112),Z890,Z890⟩,⟨Z1771,(R Z6253 u94 94),Z1771,Z1771⟩,⟨(R u117 Z2744 117),Z7018,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3633,(R (R Z7651 u64 64) u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3880,(R (R Z7820 u40 40) u47 47),(R u4 Z156 4)⟩,⟨(R Z1123 u94 94),Z5414,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u106 Z2176 106),(R (R Z6546 u40 40) u94 94),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2936 121),(R Z7209 u40 40),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4518 u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1296,(R Z5830 u62 62),Z1296,Z1296⟩,⟨Z2344,(R Z6758 u40 40),Z2344,Z2344⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7399,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4722 u62 62),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1499,Z6046,Z1499,Z1499⟩,⟨Z2671,(R Z6940 u40 40),Z2671,Z2671⟩,⟨Z3430,(R Z7516 u40 40),Z3430,Z3430⟩⟩,⟨⟨(R Z943 u27 27),(R Z5190 u62 62),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u4 Z1833 4),(R Z6309 u94 94),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2783 117),Z7042,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3684,(R Z7693 u94 94),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R (R Z7740 u64 64) u94 94),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),(R Z5294 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1914 117),Z6374,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2845 117),(R Z7094 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4174,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1165,(R Z5569 u112 112),Z1165,Z1165⟩,⟨Z2216,(R Z6600 u64 64),Z2216,Z2216⟩,⟨(R u121 Z2979 121),(R Z7259 u40 40),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4622 u112 112),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u91 Z1373 91),(R (R Z5852 u62 62) u112 112),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R (R Z2479 u40 40) u47 47) u64 64),(R Z6839 u94 94),(R (R (R Z2479 u40 40) u47 47) u64 64),(R (R (R Z2479 u40 40) u47 47) u64 64)⟩,⟨Z3244,Z7442,Z3244,Z3244⟩⟩,⟨⟨(R u15 Z716 15),Z5084,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u96 Z1639 96),Z6126,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2704,Z6973,Z2704,Z2704⟩,⟨Z3534,(R (R Z7556 u40 40) u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3799,(R (R Z7766 u47 47) u94 94),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1053 117),(R Z5365 u103 103),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R (R Z2078 u102 102) u103 103) u112 112),(R Z6446 u64 64),(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112)⟩,⟨Z2900,(R Z7139 u40 40),Z2900,Z2900⟩⟩,⟨⟨Z257,Z4242,Z257,Z257⟩,⟨(R Z1207 u32 32),Z5585,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2239,(R Z6658 u40 40),Z2239,Z2239⟩,⟨(R u121 Z3037 121),(R Z7287 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4659 u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1393 91),(R Z5869 u62 62),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2601,(R Z6895 u40 40),Z2601,Z2601⟩,⟨Z3317,Z7466,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5146 u62 62) u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),Z6206,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2729 53),(R (R Z6998 u47 47) u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3587,(R (R Z7622 u40 40) u64 64),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3837,(R Z7791 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1090,(R Z5402 u112 112),Z1090,Z1090⟩,⟨(R u121 Z2125 121),Z6506,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2921 57),(R Z7185 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4304,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5799 u112 112),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u106 Z2282 106),(R Z6700 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3090,(R (R Z7361 u64 64) u94 94),Z3090,Z3090⟩⟩,⟨⟨Z599,(R Z4704 u62 62),Z599,Z599⟩,⟨Z1447,Z6002,Z1447,Z1447⟩,⟨Z2658,Z6915,Z2658,Z2658⟩,⟨Z3376,(R (R Z7487 u47 47) u64 64),Z3376,Z3376⟩⟩,⟨⟨Z903,Z5178,Z903,Z903⟩,⟨Z1793,(R Z6270 u40 40),Z1793,Z1793⟩,⟨(R u117 Z2750 117),(R (R Z7024 u40 40) u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3641,(R Z7659 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3884,(R Z7835 u40 40),(R u68 Z160 68)⟩,⟨(R Z1127 u94 94),(R Z5536 u103 103),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u106 Z2180 106),(R Z6554 u94 94),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2940 121),Z7220,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4532 u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1305,(R Z5835 u62 62),Z1305,Z1305⟩,⟨Z2348,(R Z6787 u40 40),Z2348,Z2348⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7407,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4728,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u15 Z1567 15),(R Z6061 u94 94),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2675,Z6944,Z2675,Z2675⟩,⟨Z3470,(R Z7522 u94 94),Z3470,Z3470⟩⟩,⟨⟨(R u91 Z954 91),Z5205,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1851 68),Z6322,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2805 u102 102),(R Z7052 u64 64),(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3721,(R Z7699 u40 40),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R (R Z7748 u40 40) u94 94),(R u65 Z23 65)⟩,⟨(R u68 Z1008 68),(R Z5305 u62 62),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u38 Z1931 38),(R Z6390 u47 47),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z2880 u40 40) u64 64),(R Z7112 u40 40),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4183 u62 62),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1174,Z5573,Z1174,Z1174⟩,⟨Z2222,Z6614,Z2222,Z2222⟩,⟨Z2999,Z7263,Z2999,Z2999⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4634,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u91 Z1378 91),Z5857,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6850 u40 40),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3259,(R Z7449 u94 94),Z3259,Z3259⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z5107,(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u96 Z1649 96),Z6138,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2709,Z6978,Z2709,Z2709⟩,⟨Z3546,(R Z7566 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3805,(R Z7773 u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z5371 u62 62) u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z2082 u102 102) u112 112),(R Z6454 u94 94),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨Z2904,(R Z7151 u64 64),Z2904,Z2904⟩⟩,⟨⟨Z281,Z4250,Z281,Z281⟩,⟨(R u96 Z1213 96),(R (R Z5730 u62 62) u103 103),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2248,(R Z6666 u40 40),Z2248,Z2248⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7298,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4668 u62 62) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5914 u94 94),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2608,Z6901,Z2608,Z2608⟩,⟨Z3327,(R Z7473 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z854 65),(R Z5163 u62 62),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,(R Z6222 u47 47),Z1706,Z1706⟩,⟨(R u53 Z2736 53),Z7005,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3594,(R Z7633 u94 94),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3859,(R Z7796 u64 64),(R u4 Z146 4)⟩,⟨Z1101,(R Z5406 u62 62),Z1101,Z1101⟩,⟨(R u106 Z2164 106),Z6526,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2928 57),Z7193,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4308 u62 62),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5812 u62 62),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2316 u47 47),(R Z6710 u64 64),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3097,(R Z7369 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R u78 Z631 78),(R Z4714 u62 62),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1471,(R Z6018 u47 47),Z1471,Z1471⟩,⟨Z2662,Z6927,Z2662,Z2662⟩,⟨Z3413,Z7501,Z3413,Z3413⟩⟩,⟨⟨Z914,Z5182,Z914,Z914⟩,⟨(R Z1814 u103 103),(R Z6284 u47 47),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2754 53),(R Z7028 u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3649,(R Z7676 u40 40),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4126,(R (R Z7839 u40 40) u64 64),(R u68 Z164 68)⟩,⟨Z1134,(R Z5541 u103 103),Z1134,Z1134⟩,⟨(R u106 Z2184 106),(R Z6561 u94 94),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2944 121),Z7229,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4544 u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1328,(R Z5839 u112 112),Z1328,Z1328⟩,⟨(R u78 Z2384 78),Z6797,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3205,Z7411,Z3205,Z3205⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4732 u62 62),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R (R Z1575 u27 27) u32 32),Z6074,(R (R Z1575 u27 27) u32 32),(R (R Z1575 u27 27) u32 32)⟩,⟨Z2681,(R Z6953 u40 40),Z2681,Z2681⟩,⟨Z3489,(R (R Z7528 u47 47) u94 94),Z3489,Z3489⟩⟩,⟨⟨Z966,(R Z5228 u112 112),Z966,Z966⟩,⟨(R u68 Z1859 68),(R Z6338 u47 47),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2809 53),Z7071,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3727,(R (R Z7720 u40 40) u47 47),Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3735,(R (R Z7731 u47 47) u64 64),(R u1 Z10 1)⟩,⟨(R u4 Z980 4),Z5234,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1865,Z6350,Z1865,Z1865⟩,⟨(R u53 Z2820 53),(R Z7079 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z169 68),Z4154,(R (R Z7850 u47 47) u64 64),(R u68 Z169 68)⟩,⟨Z1155,Z5561,Z1155,Z1155⟩,⟨Z2189,(R (R Z6568 u64 64) u94 94),Z2189,Z2189⟩,⟨(R u57 Z2955 57),(R Z7242 u40 40),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4594 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1338,(R Z5844 u112 112),Z1338,Z1338⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z6817 u64 64),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3211,(R Z7428 u40 40),Z3211,Z3211⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z5071 u62 62),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z6092 u47 47),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2691,Z6959,Z2691,Z2691⟩,⟨Z3498,(R Z7536 u47 47),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3783,(R (R (R Z7756 u40 40) u47 47) u94 94),(R u65 Z28 65)⟩,⟨(R u68 Z1016 68),(R Z5312 u62 62),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1990,Z6406,Z1990,Z1990⟩,⟨Z2892,Z7126,Z2892,Z2892⟩⟩,⟨⟨(R u65 Z214 65),Z4222,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1180,Z5578,Z1180,Z1180⟩,⟨Z2232,Z6634,Z2232,Z2232⟩,⟨(R u57 Z3011 57),(R Z7275 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4650 u112 112),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1386 91),(R Z5862 u62 62),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2560,(R (R Z6873 u40 40) u64 64),Z2560,Z2560⟩,⟨Z3295,Z7456,Z3295,Z3295⟩⟩,⟨⟨(R u15 Z767 15),Z5112,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u96 (R Z1654 u94 94) 96),(R Z6168 u64 64),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2716,(R Z6986 u40 40),Z2716,Z2716⟩,⟨Z3566,Z7586,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3826,(R (R Z7784 u40 40) u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1070,Z5393,Z1070,Z1070⟩,⟨(R Z2105 u42 42),Z6486,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2909,(R Z7169 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R Z328 u79 79),Z4280,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1223 96),(R (R Z5745 u62 62) u103 103),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2266 u42 42),Z6674,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3075 u64 64),(R Z7319 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4682,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5974,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2623,(R Z6907 u94 94),Z2623,Z2623⟩,⟨Z3352,(R (R Z7478 u40 40) u64 64),Z3352,Z3352⟩⟩,⟨⟨Z885,(R Z5170 u62 62),Z885,Z885⟩,⟨(R u106 Z1752 106),Z6234,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u117 Z2741 117),(R Z7013 u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3613,(R (R Z7646 u40 40) u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3866,(R (R Z7807 u40 40) u64 64),(R u4 Z153 4)⟩,⟨Z1115,Z5411,Z1115,Z1115⟩,⟨(R u106 Z2173 106),(R Z6538 u94 94),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2933 121),(R Z7201 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4412,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1288,(R Z5822 u112 112),Z1288,Z1288⟩,⟨Z2334,Z6734,Z2334,Z2334⟩,⟨Z3102,(R (R Z7396 u47 47) u64 64),Z3102,Z3102⟩⟩,⟨⟨(R Z651 u79 79),Z4719,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1496 u94 94),Z6034,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2668,Z6934,Z2668,Z2668⟩,⟨Z3422,(R Z7511 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z940,Z5187,Z940,Z940⟩,⟨(R u4 Z1822 4),Z6298,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 (R u38 Z2763 38) 53),(R Z7034 u47 47),(R u53 (R u38 Z2763 38) 53),(R u53 (R u38 Z2763 38) 53)⟩,⟨Z3680,(R Z7687 u64 64),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3741,(R Z7737 u94 94),(R u1 Z15 1)⟩,⟨(R u4 Z987 4),Z5282,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 (R u38 Z1879 38) 53),(R Z6362 u94 94),(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,⟨(R u117 Z2834 117),(R Z7089 u40 40),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z173 68),Z4166,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1161,(R Z5566 u112 112),Z1161,Z1161⟩,⟨(R Z2212 u47 47),(R Z6590 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2976 121),(R (R Z7251 u40 40) u94 94),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4612,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1369 91),(R Z5849 u112 112),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R (R Z2475 u40 40) u47 47) u64 64),Z6827,(R (R (R Z2475 u40 40) u47 47) u64 64),(R (R (R Z2475 u40 40) u47 47) u64 64)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7438 u40 40),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u15 Z710 15),Z5080,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u91 Z1597 91),Z6110,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2697,Z6967,Z2697,Z2697⟩,⟨Z3506,(R Z7545 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,(R (R Z7762 u64 64) u94 94),(R u65 Z32 65)⟩,⟨(R u53 Z1032 53),Z5337,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z6426 u40 40),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2896,(R Z7133 u94 94),Z2896,Z2896⟩⟩,⟨⟨Z228,Z4236,Z228,Z228⟩,⟨Z1198,(R Z5582 u62 62),Z1198,Z1198⟩,⟨Z2236,(R Z6650 u64 64),Z2236,Z2236⟩,⟨(R u121 Z3028 121),(R (R Z7280 u40 40) u47 47),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4655 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1390 91),(R Z5866 u62 62),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2585,Z6884,Z2585,Z2585⟩,⟨(R u96 Z3305 96),Z7461,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5141 u103 103) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 (R Z1658 u94 94) 96),Z6190,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨(R u53 Z2726 53),(R Z6992 u94 94),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3583,(R Z7604 u64 64),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3830,(R Z7788 u47 47),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1082,(R Z5399 u112 112),Z1082,Z1082⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6493 u94 94),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2916 57),Z7179,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z334,Z4298,Z334,Z334⟩,⟨Z1231,(R Z5751 u103 103),Z1231,Z1231⟩,⟨(R u106 Z2272 106),(R Z6688 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3086,(R Z7347 u40 40),Z3086,Z3086⟩⟩,⟨⟨(R u68 Z590 68),Z4690,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1433 96),(R Z5990 u94 94),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2645,Z6912,Z2645,Z2645⟩,⟨Z3359,(R Z7483 u47 47),Z3359,Z3359⟩⟩,⟨⟨Z895,(R Z5175 u112 112),Z895,Z895⟩,⟨Z1773,(R Z6254 u94 94),Z1773,Z1773⟩,⟨(R u117 Z2745 117),(R Z7021 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3635,Z7655,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3881,(R Z7821 u40 40),(R u4 Z157 4)⟩,⟨(R Z1124 u94 94),(R Z5415 u62 62),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u106 Z2177 106),(R Z6549 u94 94),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2937 121),(R Z7212 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4522 u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1299,Z5832,Z1299,Z1299⟩,⟨Z2345,(R Z6761 u47 47),Z2345,Z2345⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7400,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4723 u62 62),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1505,Z6050,Z1505,Z1505⟩,⟨Z2672,Z6941,Z2672,Z2672⟩,⟨Z3462,Z7518,Z3462,Z3462⟩⟩,⟨⟨(R u91 Z945 91),Z5191,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u4 Z1834 4),(R Z6310 u94 94),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2784 117),Z7044,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3686,(R (R Z7694 u47 47) u94 94),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R (R Z7742 u40 40) u94 94),(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),(R Z5295 u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1917 117),(R Z6378 u40 40),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2847 117),(R Z7106 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4178,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1166,(R (R Z5570 u62 62) u112 112),Z1166,Z1166⟩,⟨Z2219,Z6602,Z2219,Z2219⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7260,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4626,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u91 Z1374 91),Z5854,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6842 u40 40) u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3245,(R Z7443 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u15 Z717 15),Z5085,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u96 Z1640 96),(R Z6129 u94 94),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2705,Z6975,Z2705,Z2705⟩,⟨Z3539,(R Z7560 u64 64),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3800,(R (R (R Z7767 u47 47) u64 64) u94 94),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1056 117),(R Z5368 u103 103),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z2079 u102 102) u103 103),(R Z6448 u64 64),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨Z2901,Z7140,Z2901,Z2901⟩⟩,⟨⟨(R u78 Z262 78),Z4244,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R Z1208 u32 32),(R Z5586 u62 62),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2240,(R (R Z6661 u40 40) u47 47),Z2240,Z2240⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7290 u47 47),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4660 u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1394,Z5870,Z1394,Z1394⟩,⟨Z2602,Z6896,Z2602,Z2602⟩,⟨Z3319,(R Z7467 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z845 65),(R Z5147 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),(R Z6210 u40 40),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2731 53),(R (R Z7000 u64 64) u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3589,(R Z7626 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3840,Z7792,(R u4 Z143 4)⟩,⟨Z1092,Z5403,Z1092,Z1092⟩,⟨(R u121 Z2126 121),(R Z6510 u40 40),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2922 57),(R Z7187 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4305 u62 62),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1268 121),(R (R Z5800 u62 62) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2284 106),(R Z6702 u47 47),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3091,(R Z7364 u40 40),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z611 15),Z4710,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1450,(R Z6006 u40 40),Z1450,Z1450⟩,⟨Z2659,(R Z6916 u64 64),Z2659,Z2659⟩,⟨Z3378,(R Z7488 u64 64),Z3378,Z3378⟩⟩,⟨⟨Z908,Z5179,Z908,Z908⟩,⟨Z1799,Z6274,Z1799,Z1799⟩,⟨(R u117 Z2751 117),(R Z7025 u40 40),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3642,(R Z7666 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3885,(R (R Z7836 u40 40) u64 64),(R u68 Z161 68)⟩,⟨(R Z1128 u94 94),(R Z5538 u103 103),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u106 Z2181 106),(R (R Z6557 u47 47) u94 94),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2941 121),(R Z7221 u40 40),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4536 u103 103),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1310,Z5836,Z1310,Z1310⟩,⟨(R u38 Z2350 38),(R Z6790 u47 47),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7408 u47 47),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4729 u62 62),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1568,(R Z6062 u94 94),Z1568,Z1568⟩,⟨Z2677,(R Z6945 u64 64),Z2677,Z2677⟩,⟨Z3471,(R Z7523 u94 94),Z3471,Z3471⟩⟩,⟨⟨Z956,(R Z5206 u62 62),Z956,Z956⟩,⟨(R u68 Z1853 68),(R Z6326 u40 40),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2806,(R Z7062 u40 40),Z2806,Z2806⟩,⟨Z3722,(R Z7702 u47 47),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3775,(R (R Z7751 u47 47) u94 94),(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),Z5307,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u38 Z1941 38),Z6394,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R Z2881 u64 64),(R Z7117 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z207 65),Z4186,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1176,Z5574,Z1176,Z1176⟩,⟨Z2224,(R Z6618 u47 47),Z2224,Z2224⟩,⟨(R u57 Z3000 57),(R Z7264 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z493,(R Z4641 u62 62),Z493,Z493⟩,⟨(R u91 Z1379 91),(R Z5858 u62 62),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6853 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3260,(R (R Z7450 u47 47) u94 94),Z3260,Z3260⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z5108 u112 112),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u96 Z1650 96),(R Z6146 u40 40),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2710,(R Z6979 u47 47),Z2710,Z2710⟩,⟨Z3547,Z7567,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3806,Z7774,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5372 u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2083,Z6462,Z2083,Z2083⟩,⟨Z2905,(R (R Z7160 u40 40) u47 47),Z2905,Z2905⟩⟩,⟨⟨(R u15 Z289 15),Z4252,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u96 Z1216 96),(R (R Z5735 u103 103) u112 112),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2250,(R Z6667 u40 40),Z2250,Z2250⟩,⟨Z3052,Z7302,Z3052,Z3052⟩⟩,⟨⟨(R u68 Z574 68),Z4674,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1420 u32 32),Z5954,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2609,Z6902,Z2609,Z2609⟩,⟨Z3331,(R Z7474 u40 40),Z3331,Z3331⟩⟩,⟨⟨Z859,Z5164,Z859,Z859⟩,⟨Z1712,(R Z6224 u47 47),Z1712,Z1712⟩,⟨(R u117 Z2737 117),(R Z7006 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3595,(R Z7637 u40 40),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3860,(R Z7802 u64 64),(R u4 Z147 4)⟩,⟨Z1103,Z5407,Z1103,Z1103⟩,⟨(R u106 Z2166 106),(R Z6530 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2929 57),(R Z7196 u40 40),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4310,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5814 u62 62),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2318 u47 47),Z6722,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3098,(R Z7383 u40 40),Z3098,Z3098⟩⟩,⟨⟨(R u78 Z632 78),(R Z4715 u62 62),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1472,Z6022,Z1472,Z1472⟩,⟨Z2663,(R Z6929 u47 47),Z2663,Z2663⟩,⟨Z3415,(R Z7502 u94 94),Z3415,Z3415⟩⟩,⟨⟨Z915,Z5183,Z915,Z915⟩,⟨Z1815,Z6286,Z1815,Z1815⟩,⟨(R u53 (R u38 Z2756 38) 53),(R Z7030 u64 64),(R u53 (R u38 Z2756 38) 53),(R u53 (R u38 Z2756 38) 53)⟩,⟨Z3651,(R (R Z7677 u40 40) u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4127,(R (R (R Z7841 u40 40) u47 47) u64 64),(R u68 Z165 68)⟩,⟨Z1135,Z5554,Z1135,Z1135⟩,⟨(R u106 Z2185 106),(R Z6562 u94 94),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z2945 121),(R Z7232 u40 40),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4546 u62 62) u103 103),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1329,(R Z5840 u112 112),Z1329,Z1329⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6798,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨(R Z3206 u94 94),Z7414,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u78 Z700 78),Z5057,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z6077 u40 40),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2683,Z6955,Z2683,Z2683⟩,⟨Z3491,(R (R Z7530 u64 64) u94 94),Z3491,Z3491⟩⟩,⟨⟨Z970,Z5229,Z970,Z970⟩,⟨(R u68 Z1860 68),(R Z6340 u47 47),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2810 53),(R Z7072 u94 94),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3729,(R Z7721 u40 40),Z3729,Z3729⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33166 ok33166)
