import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s27357 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1089590) (lf 90117) (lf 90117)) (node (lf 12416524453) (lf 837765192095285294) (lf 12416524453) (lf 12416524453)) (node (lf 12396644407632502292496) (lf 1022413881831981068) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1007707) (lf 990895282047123476) (lf 1007707) (lf 1007707))) (node (node (lf 1155211) (lf 11543085084) (lf 1155211) (lf 1155211)) (node (lf 1369121227842879504) (lf 981883680853704756) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430036119) (lf 1022425978204897318) (lf 14430036119) (lf 14430036119)) (node (lf 3490079) (lf 846764695037116448) (lf 3490079) (lf 3490079))) (node (node (lf 12013723795) (lf 14630469660) (lf 12013723795) (lf 12013723795)) (node (lf 1548349) (lf 1884214) (lf 1548349) (lf 1548349)) (node (lf 193520556769312) (lf 6789077436038792790028) (lf 193520556769312) (lf 193520556769312)) (node (lf 3391829) (lf 990910677894496316) (lf 3391829) (lf 3391829))) (node (node (lf 18143888187405) (lf 138549069316126) (lf 18143888187405) (lf 18143888187405)) (node (lf 954875284410613892) (lf 1144031961552699470) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 138554371571884) (lf 7674566188674247294990) (lf 138554371571884) (lf 138554371571884)) (lf 94560953008135))) (node (node (node (lf 1138823) (lf 1105998) (lf 1138823) (lf 1138823)) (node (lf 26941055131661) (lf 963865983540903982) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 1022424877082640398) (lf 14295916691) (lf 14295916691)) (node (lf 16980353213) (lf 7674584207470803320854) (lf 16980353213) (lf 16980353213))) (node (node (lf 774698310208405636) (lf 1135006070465789980) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550824083) (lf 9371909858729212428340) (lf 12550824083) (lf 12550824083)) (node (lf 123709622493337) (lf 1022431476971077688) (lf 123709622493337) (lf 123709622493337)) (node (lf 3457327) (lf 7969786163542802956324) (lf 3457327) (lf 3457327))) (node (node (lf 30238650327059) (lf 783713200205316126) (lf 30238650327059) (lf 30238650327059)) (node (lf 139100906021045) (lf 8265096210403906191418) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101304993) (lf 6936768482219049484300) (lf 15101304993) (lf 15101304993)) (lf 3539291)) (node (node (lf 10805829775) (lf 981879282806997036) (lf 10805829775) (lf 10805829775)) (node (lf 14564270277) (lf 119860995244116) (lf 14564270277) (lf 14564270277)) (node (lf 958547) (lf 846754799432466446) (lf 958547) (lf 958547)) (lf 139646432673797))) (node (node (node (lf 1220741) (lf 15033475168) (lf 1220741) (lf 1220741)) (node (lf 103915460010125) (lf 123156980039726) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510330785989) (lf 120956211978260) (lf 121510330785989) (lf 121510330785989)) (node (lf 3514795) (lf 7231970436092025864214) (lf 3514795) (lf 3514795))) (node (node (lf 783705509597364358) (lf 963872580610506780) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103915996881045) (lf 981886979388424246) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709890978005) (lf 1022425980218163268) (lf 123709890978005) (lf 123709890978005)) (node (lf 3440955) (lf 936839987327385638) (lf 3440955) (lf 3440955))) (node (node (lf 3825410071) (lf 1144001175226859550) (lf 3825410071) (lf 3825410071)) (node (lf 69823216607263) (lf 15436562490) (lf 69823216607263) (lf 69823216607263)) (node (lf 893003) (lf 120955674804236) (lf 893003) (lf 893003)) (lf 3482023)) (node (node (lf 1008894837821472912) (lf 11543363628) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 114912724082885) (lf 9371954913417183887446) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056419) (lf 6051252713483388846100) (lf 2056419) (lf 2056419)) (lf 810742499852582956))) (node (node (node (lf 1384583) (lf 86865042718748) (lf 1384583) (lf 1384583)) (node (lf 34637770711055) (lf 12080037940) (lf 34637770711055) (lf 34637770711055)) (node (lf 9002984002601856041108) (lf 1022424878290599968) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293455) (lf 990882088712699936) (lf 3293455) (lf 3293455))) (node (node (lf 11879456911) (lf 123151745400860) (lf 11879456911) (lf 11879456911)) (node (lf 3825655861) (lf 963886874261880886) (lf 3825655861) (lf 3825655861)) (node (lf 17114603735) (lf 6493893502061884063756) (lf 17114603735) (lf 17114603735)) (node (lf 3162439) (lf 990906279042613296) (lf 3162439) (lf 3162439))) (node (node (lf 14563942553) (lf 1144001175227056158) (lf 14563942553) (lf 14563942553)) (node (lf 13356277955) (lf 9371927886321861476428) (lf 13356277955) (lf 13356277955)) (node (lf 1958059) (lf 5903633721598635327502) (lf 1958059) (lf 1958059)) (lf 3391869)) (node (node (lf 810742502000967812) (lf 9298167914032467279916) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8707854109071898132676) (lf 9372081016405773746266) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443416757) (lf 6936768486617095995412) (lf 16443416757) (lf 16443416757)) (lf 954858787440328750)))) (node (node (node (node (lf 155655) (lf 954865384510095418) (lf 155655) (lf 155655)) (node (lf 3959791659) (lf 981880382318624814) (lf 3959791659) (lf 3959791659)) (node (lf 1008921229187940496) (lf 1022424876948422668) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056411) (lf 990900779605344276) (lf 2056411) (lf 2056411))) (node (node (lf 11476787339) (lf 95661135872028) (lf 11476787339) (lf 11476787339)) (node (lf 11879686313) (lf 1135006070466002996) (lf 11879686313) (lf 11879686313)) (node (lf 53332287348821) (lf 1022418282294476848) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277089) (lf 7969840204539308245024) (lf 3277089) (lf 3277089))) (node (node (lf 1220629) (lf 15033171996) (lf 1220629) (lf 1220629)) (node (lf 33539064438813) (lf 918836583800078394) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843421) (lf 6789122472035066576908) (lf 1843421) (lf 1843421)) (node (lf 3408215) (lf 120960238354494) (lf 3408215) (lf 3408215))) (node (node (lf 1279055281468375052) (lf 783720896786710572) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1468220762288046086) (lf 126458870366286) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 909359) (lf 6936723447322287325198) (lf 909359) (lf 909359)) (lf 98959536390151))) (node (node (node (lf 1204363) (lf 981901276059746388) (lf 1204363) (lf 1204363)) (node (lf 33538124849165) (lf 1135002771931119662) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698569923) (lf 124809334865934) (lf 14698569923) (lf 14698569923)) (node (lf 14093884496544902529086) (lf 990883187553255446) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1171471) (lf 5234933788) (lf 1171471) (lf 1171471)) (node (lf 33538930286613) (lf 9298140896832749518900) (lf 33538930286613) (lf 33538930286613)) (node (lf 977398781112287384) (lf 120958628094008) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3309873) (lf 7674692301558441803812) (lf 3309873) (lf 3309873))) (node (node (lf 84023517546404981246148614) (lf 8264925058224903012382) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16980091053) (lf 8265105217603160948794) (lf 16980091053) (lf 16980091053)) (node (lf 15101206689) (lf 7969786150348663422988) (lf 15101206689) (lf 15101206689)) (lf 3440993)) (node (node (lf 1318945) (lf 837764093925867564) (lf 1318945) (lf 1318945)) (node (lf 6107537483) (lf 9371954912317672259668) (lf 6107537483) (lf 6107537483)) (node (lf 974899) (lf 972855590743687182) (lf 974899) (lf 974899)) (lf 918821194462494750))) (node (node (node (lf 122887) (lf 1884293) (lf 122887) (lf 122887)) (node (lf 6936768500368374268044) (lf 15436464174) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 134705007239381) (lf 1022420479572934678) (lf 134705007239381) (lf 134705007239381)) (node (lf 3227913) (lf 972859988790198294) (lf 3227913) (lf 3227913))) (node (node (lf 1140973581) (lf 1135009369000722460) (lf 1140973581) (lf 1140973581)) (node (lf 9002839869819446395028) (lf 1144016568389681206) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 139103053766869) (lf 1022431477910601798) (lf 139103053766869) (lf 139103053766869)) (node (lf 3244349) (lf 6936804530807277813808) (lf 3244349) (lf 3244349))) (node (node (lf 5972893717) (lf 8043618172535514284062) (lf 5972893717) (lf 5972893717)) (node (lf 12685090993) (lf 954875276826361932) (lf 12685090993) (lf 12685090993)) (node (lf 909355) (lf 7969930265536739541004) (lf 909355) (lf 909355)) (lf 3424627)) (node (node (lf 12013838499) (lf 9371900847131911159852) (lf 12013838499) (lf 12013838499)) (node (lf 112713566560397) (lf 1135033564296872022) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 720657308400746516) (lf 1859763) (lf 1859763)) (lf 918828890909671468))) (node (node (node (lf 1384581) (lf 981871586225405980) (lf 1384581) (lf 1384581)) (node (lf 97318524510351) (lf 7896044232040197341236) (lf 97318524510351) (lf 97318524510351)) (node (lf 48934106488855) (lf 1022435873407041568) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277077) (lf 6789194540624220913696) (lf 3277077) (lf 3277077))) (node (node (lf 14026940557) (lf 1008922871206674460) (lf 14026940557) (lf 14026940557)) (node (lf 12416622745) (lf 981902372551442486) (lf 12416622745) (lf 12416622745)) (node (lf 14698602655) (lf 990869992742436876) (lf 14698602655) (lf 14698602655)) (node (lf 3293511) (lf 990895284463042616) (lf 3293511) (lf 3293511))) (node (node (lf 14698143891) (lf 1035944473131647006) (lf 14698143891) (lf 14698143891)) (node (lf 8338874188302428700867) (lf 15436709964) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1663147) (lf 6936651389728249266190) (lf 1663147) (lf 1663147)) (lf 3506557)) (node (node (lf 1324087979878400006) (lf 1144040760733057068) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 8707854107422429315212) (lf 1135033564967960672) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974935) (lf 7969786154746709934100) (lf 974935) (lf 974935)) (lf 954862085975212084)))) (node (node (node (node (lf 548875) (lf 1135009369739460666) (lf 548875) (lf 548875)) (node (lf 11611234467) (lf 1144009971319881774) (lf 11611234467) (lf 11611234467)) (node (lf 1008921229187940496) (lf 124809334849548) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 14020088513050675347516) (lf 6789122477532624715798) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1155085) (lf 1144009971319816220) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 8265096207105371308084) (lf 3691421747) (lf 3691421747)) (node (lf 6510288981) (lf 1022431476434206768) (lf 6510288981) (lf 6510288981)) (node (lf 3260709) (lf 7674728328156437577760) (lf 3260709) (lf 3260709))) (node (node (lf 83418980840614172431630340) (lf 1884188) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 68723570810925) (lf 954865381221711930) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101272225) (lf 990879888347234316) (lf 15101272225) (lf 15101272225)) (lf 3227993)) (node (node (lf 34636831121423) (lf 6862999537914772619308) (lf 34636831121423) (lf 34636831121423)) (node (lf 1035937878814244998) (lf 16912449614) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 17114718439) (lf 792711603903922190) (lf 17114718439) (lf 17114718439)) (lf 3624108039))) (node (node (node (lf 1597587) (lf 1135023663256404052) (lf 1597587) (lf 1597587)) (node (lf 103915460059301) (lf 116559910174766) (lf 103915460059301) (lf 103915460059301)) (node (lf 46734814781461) (lf 1022413882368851988) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089207) (lf 7231916392896497319958) (lf 2089207) (lf 2089207))) (node (node (lf 81604190059559036492267526) (lf 123151745204252) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 101716973740197) (lf 9298167918430513791028) (lf 101716973740197) (lf 101716973740197)) (node (lf 1558312547387064394) (lf 124809335242812) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3359031) (lf 990906278237306916) (lf 3359031) (lf 3359031))) (node (node (lf 711652314142883974) (lf 98966650126366) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638576148511) (lf 8265123232001670463546) (lf 34638576148511) (lf 34638576148511)) (node (lf 1859747) (lf 7231952416195958210572) (lf 1859747) (lf 1859747)) (lf 3359083)) (node (node (lf 53328528777241) (lf 102266124582956) (lf 53328528777241) (lf 53328528777241)) (node (lf 13758980235) (lf 9372081013107238862932) (lf 13758980235) (lf 13758980235)) (node (lf 111830139851395718072385586) (lf 5903633724897170210836) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 10604290078))) (node (node (node (lf 1171591) (lf 16912449543) (lf 1171591) (lf 1171591)) (node (lf 8707709974640019669132) (lf 9372080992216517935150) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134704738771093) (lf 1022435872735952918) (lf 134704738771093) (lf 134704738771093)) (node (lf 3178765) (lf 990900779739562006) (lf 3178765) (lf 3178765))) (node (node (lf 2214731789) (lf 1008918473160097820) (lf 2214731789) (lf 2214731789)) (node (lf 34638441930791) (lf 13690830902) (lf 34638441930791) (lf 34638441930791)) (node (lf 139103053717709) (lf 1022435876628267088) (lf 139103053717709) (lf 139103053717709)) (node (lf 3277119) (lf 7231970450385677025328) (lf 3277119) (lf 3277119))) (node (node (lf 10268893333) (lf 112160789856286) (lf 10268893333) (lf 10268893333)) (node (lf 1548449) (lf 126457528041548) (lf 1548449) (lf 1548449)) (node (lf 109412288176133264657432618) (lf 6124985643284297842702) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3408249)) (node (node (lf 10773132750418740527108) (lf 9298122878036193493036) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 114912724033677) (lf 1035951074228043866) (lf 114912724033677) (lf 114912724033677)) (node (lf 1024117) (lf 990879888884105236) (lf 1024117) (lf 1024117)) (lf 11543814188))) (node (node (node (lf 1646737) (lf 1144001175226662940) (lf 1646737) (lf 1646737)) (node (lf 792729753094504590) (lf 9371783757939645825076) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14564384979) (lf 1022418281489170468) (lf 14564384979) (lf 14564384979)) (node (lf 3211543) (lf 7674638256163890004000) (lf 3211543) (lf 3211543))) (node (node (lf 7674638256168252850316) (lf 1144030862041055260) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11585104751533025091634) (lf 1008926169741606966) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 123159933796510) (lf 6789068428839538032652) (lf 123159933796510) (lf 123159933796510)) (node (lf 3457357) (lf 990906279579484216) (lf 3457357) (lf 3457357))) (node (node (lf 14698373267) (lf 117658348077086) (lf 14698373267) (lf 14698373267)) (node (lf 1459208065340948484) (lf 1144040762880540748) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 893005) (lf 7969669057857863204878) (lf 893005) (lf 893005)) (lf 3408255)) (node (node (lf 8486285992611741450374) (lf 810743595673223214) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12322920481182758551566) (lf 17047535742) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7986667575) (lf 7305739396888977145876) (lf 7986667575) (lf 7986667575)) (lf 12080021511)))) (node (node (node (node (lf 1138821) (lf 13691297868) (lf 1138821) (lf 1138821)) (node (lf 11745452171) (lf 9371783754641110941742) (lf 11745452171) (lf 11745452171)) (node (lf 6107619411) (lf 1022407284896333838) (lf 6107619411) (lf 6107619411)) (node (lf 16980549853) (lf 990879889018322966) (lf 16980549853) (lf 16980549853))) (node (node (lf 81000834017446539126980612) (lf 98961281417244) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550840499) (lf 8265105214304626065460) (lf 12550840499) (lf 12550840499)) (node (lf 123709622509781) (lf 846777891659677752) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260711) (lf 990906277968871456) (lf 3260711) (lf 3260711))) (node (node (lf 810731505810817156) (lf 139653412798492) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11658900734476825231388) (lf 12482887738) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 123709890961617) (lf 7969732107153134878732) (lf 123709890961617) (lf 123709890961617)) (lf 3391835)) (node (node (lf 10805829783) (lf 9297969755648862617644) (lf 10805829783) (lf 10805829783)) (node (lf 13490512069) (lf 117661971955796) (lf 13490512069) (lf 13490512069)) (node (lf 663601) (lf 7969786151448175050766) (lf 663601) (lf 663601)) (lf 1089564))) (node (node (node (lf 172037) (lf 1008926172358901850) (lf 172037) (lf 172037)) (node (lf 97318390243469) (lf 9298122879135705120814) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308434414017740820) (lf 1022424877485293588) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2072801) (lf 828744798969462806) (lf 2072801) (lf 2072801))) (node (node (lf 96216999387275) (lf 139646432886812) (lf 96216999387275) (lf 96216999387275)) (node (lf 103916265447589) (lf 139650057355316) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832853203) (lf 118753900298302) (lf 14832853203) (lf 14832853203)) (node (lf 3277113) (lf 7674674288259443916838) (lf 3277113) (lf 3277113))) (node (node (lf 963857191810515078) (lf 86866653528094) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 69823216705567) (lf 123157785346106) (lf 69823216705567) (lf 69823216705567)) (node (lf 1108012517094375590) (lf 7674692288364302270476) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3285391)) (node (node (lf 10625756950164884619280) (lf 112161729380396) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 44535388921869) (lf 9371927891819419615318) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007219) (lf 675621312126959636) (lf 2007219) (lf 2007219)) (lf 1134993976576671774))) (node (node (node (lf 204817) (lf 17046683655) (lf 204817) (lf 204817)) (node (lf 34637904994343) (lf 954862082686631988) (lf 34637904994343) (lf 34637904994343)) (node (lf 134704470204565) (lf 1022413883174158368) (lf 134704470204565) (lf 134704470204565)) (node (lf 3162383) (lf 6789140497428692369440) (lf 3162383) (lf 3162383))) (node (node (lf 5436088337) (lf 1144026463994478620) (lf 5436088337) (lf 5436088337)) (node (lf 93696104730989123407855654) (lf 119852807864374) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1135030266232471756) (lf 120960775381080) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3195205) (lf 990895283926171696) (lf 3195205) (lf 3195205))) (node (node (lf 10805780629) (lf 981871586225799198) (lf 10805780629) (lf 10805780629)) (node (lf 1450145) (lf 9371900864724097204300) (lf 1450145) (lf 1450145)) (node (lf 1941675) (lf 7231790287708884205582) (lf 1941675) (lf 1941675)) (lf 3539321)) (node (node (lf 99517413531813) (lf 9298140892434703007788) (lf 99517413531813) (lf 99517413531813)) (node (lf 130306960629957) (lf 138553095848026) (lf 130306960629957) (lf 130306960629957)) (node (lf 8389566517) (lf 990882087907393556) (lf 8389566517) (lf 8389566517)) (lf 810743599364210734))) (node (node (node (lf 7379454317793767374980) (lf 94563234840604) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1071953480082833550) (lf 1035940076561465396) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14564384919) (lf 1022431475628900388) (lf 14564384919) (lf 14564384919)) (node (lf 3326231) (lf 828750296527601696) (lf 3326231) (lf 3326231))) (node (node (lf 1220755) (lf 126458199195676) (lf 1220755) (lf 1220755)) (node (lf 12685107379) (lf 15033172022) (lf 12685107379) (lf 12685107379)) (node (lf 139652608213150) (lf 7674512144379207122956) (lf 139652608213150) (lf 139652608213150)) (node (lf 3490127) (lf 120958896029756) (lf 3490127) (lf 3490127))) (node (node (lf 119859250970770) (lf 123155906297886) (lf 119859250970770) (lf 119859250970770)) (node (lf 117111747322053) (lf 1144030862041055310) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315497005) (lf 6493974567954688507918) (lf 7315497005) (lf 7315497005)) (lf 3539327)) (node (node (lf 11342766245) (lf 98967723868206) (lf 11342766245) (lf 11342766245)) (node (lf 5436465229) (lf 1022398488668962828) (lf 5436465229) (lf 5436465229)) (node (lf 729145) (lf 846758097967349780) (lf 729145) (lf 729145)) (lf 102263507337270))))) (node (node (node (node (node (lf 155653) (lf 138547391594550) (lf 155653) (lf 155653)) (node (lf 12416589993) (lf 918829986595913774) (lf 12416589993) (lf 12416589993)) (node (lf 123709085556937) (lf 828739303894351884) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007675) (lf 936830091722735636) (lf 1007675) (lf 1007675))) (node (node (lf 11476770955) (lf 126455380279324) (lf 11476770955) (lf 11476770955)) (node (lf 11879702701) (lf 1008905279020580916) (lf 11879702701) (lf 11879702701)) (node (lf 16577650839) (lf 1022431475763118118) (lf 16577650839) (lf 16577650839)) (node (lf 3178785) (lf 7231970441589584003104) (lf 3178785) (lf 3178785))) (node (node (lf 14161207443) (lf 126458467663900) (lf 14161207443) (lf 14161207443)) (node (lf 33539064504365) (lf 16912449590) (lf 33539064504365) (lf 33539064504365)) (node (lf 193520556703776) (lf 7674521151578461880332) (lf 193520556703776) (lf 193520556703776)) (node (lf 3424597) (lf 936857579513495614) (lf 3424597) (lf 3424597))) (node (node (lf 33537319477269) (lf 139648580960286) (lf 33537319477269) (lf 33537319477269)) (node (lf 1630279) (lf 14630469710) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 7969714093854136991758) (lf 1957999) (lf 1957999)) (lf 95666437472284))) (node (node (node (lf 1204359) (lf 15436144718) (lf 1204359) (lf 1204359)) (node (lf 33538393350181) (lf 981880382318821422) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698602707) (lf 1022425976594284558) (lf 14698602707) (lf 14698602707)) (node (lf 9335178535360133824700) (lf 6936723451720333836310) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 918813498284261508) (lf 1144013269854748700) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 837768498751226002) (lf 8265123228703135580212) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1008925627905638600) (lf 1022435875017654328) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3506479) (lf 990888686051000356) (lf 3506479) (lf 3506479))) (node (node (lf 47832447049751) (lf 6862972508620426952734) (lf 47832447049751) (lf 47832447049751)) (node (lf 139100906021037) (lf 116560715481146) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101272273) (lf 792710504392294412) (lf 15101272273) (lf 15101272273)) (lf 3318163)) (node (node (lf 10671546511) (lf 11543167020) (lf 10671546511) (lf 10671546511)) (node (lf 14564335817) (lf 9371927890719907987540) (lf 14564335817) (lf 14564335817)) (node (lf 958515) (lf 7674692289463813898254) (lf 958515) (lf 958515)) (lf 139646903238684))) (node (node (node (lf 1351813) (lf 15033491552) (lf 1351813) (lf 1351813)) (node (lf 130304812884133) (lf 1035951071275253806) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510330785941) (lf 124809334915092) (lf 121510330785941) (lf 121510330785941)) (node (lf 3383707) (lf 7674692293861860409366) (lf 3383707) (lf 3383707))) (node (node (lf 783713206245908614) (lf 981886979388424220) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 6936804533563976614036) (lf 1008908577555300406) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709890977997) (lf 1022431477776384068) (lf 123709890977997) (lf 123709890977997)) (node (lf 3473723) (lf 120957419634726) (lf 3473723) (lf 3473723))) (node (node (lf 5972893719) (lf 837756397344473118) (lf 5972893719) (lf 5972893719)) (node (lf 11732412989545260630046) (lf 138550948364346) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 892971) (lf 7674728317161321299980) (lf 892971) (lf 892971)) (lf 3539313)) (node (node (lf 2617548835) (lf 1135001672419491884) (lf 2617548835) (lf 2617548835)) (node (lf 121510062301387) (lf 15436791894) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056403) (lf 6493974571253223391252) (lf 2056403) (lf 2056403)) (lf 94566925910060))) (node (node (node (lf 1646727) (lf 837756396002066460) (lf 1646727) (lf 1646727)) (node (lf 91277957943850287122169894) (lf 1135006070465806388) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9003002017000365523092) (lf 1022425977802244128) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178773) (lf 6789149504627947126816) (lf 3178773) (lf 3178773))) (node (node (lf 14026940559) (lf 639004) (lf 14026940559) (lf 14026940559)) (node (lf 3825655833) (lf 1008922871206674486) (lf 3825655833) (lf 3825655833)) (node (lf 15101255839) (lf 639588117061419020) (lf 15101255839) (lf 15101255839)) (node (lf 3211591) (lf 990910677089189936) (lf 3211591) (lf 3211591))) (node (node (lf 14564139161) (lf 7896161313535881281566) (lf 14564139161) (lf 14564139161)) (node (lf 14161584323) (lf 123158993305676) (lf 14161584323) (lf 14161584323)) (node (lf 1859787) (lf 6124994650483552600078) (lf 1859787) (lf 1859787)) (lf 3416479)) (node (node (lf 810742502202318980) (lf 9371954890327439704108) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8117504253868195217548) (lf 15436873824) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 138554908508340) (lf 792714902438805524) (lf 138554908508340) (lf 138554908508340)) (lf 11678031918)))) (node (node (node (node (lf 548871) (lf 981886982274367546) (lf 548871) (lf 548871)) (node (lf 3959808043) (lf 1008901980485500974) (lf 3959808043) (lf 3959808043)) (node (lf 114912656949392) (lf 1022425976460066828) (lf 114912656949392) (lf 114912656949392)) (node (lf 2056379) (lf 990906277163565076) (lf 2056379) (lf 2056379))) (node (node (lf 13624270987) (lf 1008901980485435420) (lf 13624270987) (lf 13624270987)) (node (lf 11879686289) (lf 1144013269854961716) (lf 11879686289) (lf 11879686289)) (node (lf 5973401685) (lf 1022420481317765168) (lf 5973401685) (lf 5973401685)) (node (lf 3293473) (lf 990895282852429856) (lf 3293473) (lf 3293473))) (node (node (lf 46732801187861) (lf 126458870366236) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723570860077) (lf 7896125300132025040954) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101304993) (lf 6936696424625011425292) (lf 15101304993) (lf 15101304993)) (node (lf 3424599) (lf 120960775290942) (lf 3424599) (lf 3424599))) (node (node (lf 1302559) (lf 6862972516317008347180) (lf 1302559) (lf 1302559)) (node (lf 1468220762757849094) (lf 1135030259721961550) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 8523735119) (lf 990883187016384526) (lf 8523735119) (lf 8523735119)) (lf 98965106622492))) (node (node (node (lf 1335435) (lf 1008922871206674437) (lf 1335435) (lf 1335435)) (node (lf 90673421184014633310388236) (lf 1144009971320078382) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8043744303020015894674) (lf 1022399588717477908) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1720444884832141374) (lf 6789194535126662774806) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 43432789811215) (lf 116553870131228) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339638464533) (lf 9371927873127721943092) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008925627905540248) (lf 1022424880169648188) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3375413) (lf 7969840206738331500580) (lf 3375413) (lf 3375413))) (node (node (lf 84023517546408279848181766) (lf 9297942726354516951070) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 139100905971885) (lf 117660227125306) (lf 139100905971885) (lf 139100905971885)) (node (lf 811075) (lf 990888684440387596) (lf 811075) (lf 811075)) (lf 3473761)) (node (node (lf 53328528793629) (lf 7822257251347178405932) (lf 53328528793629) (lf 53328528793629)) (node (lf 6107553867) (lf 15436775508) (lf 6107553867) (lf 6107553867)) (node (lf 811091) (lf 120955809021966) (lf 811091) (lf 811091)) (lf 86870478929950))) (node (node (node (lf 188423) (lf 1884295) (lf 188423) (lf 188423)) (node (lf 8707709976289488486564) (lf 138550143057966) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510599237781) (lf 1022424877619511318) (lf 121510599237781) (lf 121510599237781)) (node (lf 3260681) (lf 120956345892886) (lf 3260681) (lf 3260681))) (node (node (lf 2214731791) (lf 1144016568389681180) (lf 2214731791) (lf 2214731791)) (node (lf 9002857884217955877012) (lf 112155421147190) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 139103053766861) (lf 1022435875957178438) (lf 139103053766861) (lf 139103053766861)) (node (lf 3309885) (lf 828759092620623920) (lf 3309885) (lf 3309885))) (node (node (lf 3825475609) (lf 9297996769550045495326) (lf 3825475609) (lf 3825475609)) (node (lf 12685090977) (lf 963882476215320652) (lf 12685090977) (lf 12685090977)) (node (lf 811083) (lf 990906276626694156) (lf 811083) (lf 811083)) (lf 3506547)) (node (node (lf 12013854883) (lf 8043744281021662281772) (lf 12013854883) (lf 12013854883)) (node (lf 121509793849485) (lf 1144040763551629398) (lf 121509793849485) (lf 121509793849485)) (node (lf 1728691) (lf 7231844334202947633172) (lf 1728691) (lf 1728691)) (lf 94566926106668))) (node (node (node (lf 1646725) (lf 1008893184392282140) (lf 1646725) (lf 1646725)) (node (lf 97318524477583) (lf 8043618184630142189620) (lf 97318524477583) (lf 97318524477583)) (node (lf 12618104419557713788998) (lf 120957017284640) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3293461) (lf 6936768493214165762080) (lf 3293461) (lf 3293461))) (node (node (lf 11879587985) (lf 14227767324) (lf 11879587985) (lf 11879587985)) (node (lf 101716906541208) (lf 1008923970718318646) (lf 101716906541208) (lf 101716906541208)) (node (lf 17114554527) (lf 5903624713299868942348) (lf 17114554527) (lf 17114554527)) (node (lf 3342663) (lf 936849882932035640) (lf 3342663) (lf 3342663))) (node (node (lf 12550660235) (lf 9298113863140357341214) (lf 12550660235) (lf 12550660235)) (node (lf 1613893) (lf 138552156323916) (lf 1613893) (lf 1613893)) (node (lf 9224444023323630321834) (lf 675618013592076302) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3539325)) (node (node (lf 1324087980348203014) (lf 9372080991117006307372) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 8707854109071898083468) (lf 1144040764222718048) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974903) (lf 990888684977258516) (lf 974903) (lf 974903)) (lf 981883683873701940)))) (node (node (node (node (lf 286739) (lf 112155421147141) (lf 286739) (lf 286739)) (node (lf 12550774955) (lf 8264979110216524578862) (lf 12550774955) (lf 12550774955)) (node (lf 1728595) (lf 1022398488803180558) (lf 1728595) (lf 1728595)) (node (lf 1711436586065756220) (lf 6936696430122569564182) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 42334217805837) (lf 98959670804508) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959857203) (lf 116560312827956) (lf 3959857203) (lf 3959857203)) (node (lf 5973385241) (lf 1022435874480783408) (lf 5973385241) (lf 5973385241)) (node (lf 3309861) (lf 990899680899006496) (lf 3309861) (lf 3309861))) (node (node (lf 83418980840616371656237060) (lf 16912449564) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 68723570810909) (lf 963872580610670650) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843409) (lf 6936714439023520940044) (lf 1843409) (lf 1843409)) (lf 3277145)) (node (node (lf 34636696838159) (lf 810742496161595436) (lf 34636696838159) (lf 34636696838159)) (node (lf 8486466154191170060422) (lf 17046683726) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911023) (lf 7231916388498450808846) (lf 16040911023) (lf 16040911023)) (lf 116557158711324))) (node (node (node (lf 1597603) (lf 1144030862511161428) (lf 1597603) (lf 1597603)) (node (lf 95119232770189) (lf 9371900848231422787630) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972254741) (lf 1022418280415428628) (lf 48933972254741) (lf 48933972254741)) (node (lf 2089199) (lf 7305703369191469744150) (lf 2089199) (lf 2089199))) (node (node (lf 81605370651179753903570950) (lf 442396) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 101716973740181) (lf 9371954894725486215220) (lf 101716973740181) (lf 101716973740181)) (node (lf 190223699632210) (lf 124807723647038) (lf 190223699632210) (lf 190223699632210)) (node (lf 3408183) (lf 6936768496512700645414) (lf 3408183) (lf 3408183))) (node (node (lf 7895918115861830975622) (lf 9371756724247253647390) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 69823216705591) (lf 119859250413626) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407143297191) (lf 7674674273965792755724) (lf 131407143297191) (lf 131407143297191)) (lf 3391851)) (node (node (lf 53328528777233) (lf 9297996777246626889772) (lf 53328528777233) (lf 53328528777233)) (node (lf 14698504387) (lf 8265123247394833252438) (lf 14698504387) (lf 14698504387)) (node (lf 2023669) (lf 6493929535256949604372) (lf 2023669) (lf 2023669)) (lf 10603446279))) (node (node (node (lf 1237127) (lf 16912539772) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488437388) (lf 837768490630168628) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 134705007206597) (lf 124809334931478) (lf 134705007206597) (lf 134705007206597)) (node (lf 3195149) (lf 990906277297782806) (lf 3195149) (lf 3195149))) (node (node (lf 3288473613) (lf 13690830876) (lf 3288473613) (lf 3288473613)) (node (lf 34638441930775) (lf 1144026463994478646) (lf 34638441930775) (lf 34638441930775)) (node (lf 1008927827197329612) (lf 120960238510160) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3309887) (lf 7305757426680649449520) (lf 3309887) (lf 3309887))) (node (node (lf 10805780631) (lf 9371864810638310735902) (lf 10805780631) (lf 10805780631)) (node (lf 12416589985) (lf 1135019264605536332) (lf 12416589985) (lf 12416589985)) (node (lf 1958125) (lf 6493920524759159963662) (lf 1958125) (lf 1958125)) (lf 3424633)) (node (node (lf 1315079680977813508) (lf 9371909854331165917228) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 130306960662733) (lf 9298167939321234718810) (lf 130306960662733) (lf 130306960662733)) (node (lf 958549) (lf 6936714443421567451156) (lf 958549) (lf 958549)) (lf 1135001673158066220))) (node (node (node (lf 1384601) (lf 810742494416699420) (lf 1384601) (lf 1384601)) (node (lf 1071953480082866342) (lf 918833285265195060) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 119311441748119) (lf 1022420480512458788) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227927) (lf 7969786161343779700768) (lf 3227927) (lf 3227927))) (node (node (lf 1204243) (lf 981902372551442460) (lf 1204243) (lf 1204243)) (node (lf 11585104751533025091626) (lf 14630469686) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 1144037465285902494) (lf 6936642381429482881036) (lf 1144037465285902494) (lf 1144037465285902494)) (node (lf 3359055) (lf 990910677626060856) (lf 3359055) (lf 3359055))) (node (node (lf 14698373259) (lf 9298122870339612098590) (lf 14698373259) (lf 14698373259)) (node (lf 1459212463387459588) (lf 963886874261880910) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 892973) (lf 990874390923231246) (lf 892973) (lf 892973)) (lf 3441023)) (node (node (lf 1035920284480454790) (lf 7822230230848925761582) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12322920481182758518798) (lf 139654889193596) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 17114783975) (lf 7674674278363839266836) (lf 17114783975) (lf 17114783975)) (lf 1135006071070359604)))) (node (node (node (node (lf 1204357) (lf 117656804573262) (lf 1204357) (lf 1204357)) (node (lf 12550758563) (lf 918829986730311726) (lf 12550758563) (lf 12550758563)) (node (lf 14430150867) (lf 1022408384407977998) (lf 14430150867) (lf 14430150867)) (node (lf 16980549821) (lf 6789140491931134230550) (lf 16980549821) (lf 16980549821))) (node (node (lf 81000834017453136398098436) (lf 1008905279020367900) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12148170915) (lf 117659824472116) (lf 12148170915) (lf 12148170915)) (node (lf 119311441764553) (lf 1022420481854636088) (lf 119311441764553) (lf 119311441764553)) (node (lf 3309863) (lf 990910676015448096) (lf 3309863) (lf 3309863))) (node (node (lf 954846693886673028) (lf 1144052852273938460) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12685107381) (lf 1135009369000886330) (lf 12685107381) (lf 12685107381)) (node (lf 15101305049) (lf 6789149493632830849036) (lf 15101305049) (lf 15101305049)) (lf 3440987)) (node (node (lf 10805829775) (lf 9371756731943835041836) (lf 10805829775) (lf 10805829775)) (node (lf 14027399367) (lf 1035945576267169876) (lf 14027399367) (lf 14027399367)) (node (lf 1657385143260282928) (lf 990888684574605326) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 229383))) (node (node (node (lf 303109) (lf 14630821978) (lf 303109) (lf 303109)) (node (lf 130304007577765) (lf 9371909855430677545006) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510599237843) (lf 1022425976996937748) (lf 121510599237843) (lf 121510599237843)) (node (lf 17047716064) (lf 7674674279463350894614) (lf 17047716064) (lf 17047716064))) (node (node (lf 96217938911371) (lf 918836583665713180) (lf 96217938911371) (lf 96217938911371)) (node (lf 103916265447573) (lf 1144040761269927988) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810651) (lf 124809065988158) (lf 1810651) (lf 1810651)) (node (lf 3309881) (lf 990893084231794726) (lf 3309881) (lf 3309881))) (node (node (lf 1253401) (lf 954849988058726430) (lf 1253401) (lf 1253401)) (node (lf 34638307647519) (lf 1035951072080560186) (lf 34638307647519) (lf 34638307647519)) (node (lf 9076870067985174806694) (lf 7969840193544191967244) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375473)) (node (node (lf 10625756950164750401552) (lf 963864884029276204) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 44535388872717) (lf 123159664394326) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023651) (lf 7674521155976508391444) (lf 2023651) (lf 2023651)) (lf 1144001175697211422))) (node (node (node (lf 1188963496839135236) (lf 17046757502) (lf 1188963496839135236) (lf 1188963496839135236)) (node (lf 26941189316623) (lf 963869282075590708) (lf 26941189316623) (lf 26941189316623)) (node (lf 9003002018649834406084) (lf 1022418281220735008) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3211535) (lf 6936714450018637217824) (lf 3211535) (lf 3211535))) (node (node (lf 5436219409) (lf 116553870327836) (lf 5436219409) (lf 5436219409)) (node (lf 93696104730989123407855638) (lf 123151745400886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101288663) (lf 124809335472216) (lf 15101288663) (lf 15101288663)) (node (lf 3227973) (lf 936845484885524528) (lf 3227973) (lf 3227973))) (node (node (lf 12416393365) (lf 1008893184392675358) (lf 12416393365) (lf 12416393365)) (node (lf 103366442483872) (lf 117661435084876) (lf 103366442483872) (lf 103366442483872)) (node (lf 1958115) (lf 7674512145478718750734) (lf 1958115) (lf 1958115)) (lf 3187075)) (node (node (lf 6641602578041397330052) (lf 9371927868729675431980) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 121509793800333) (lf 139652607492186) (lf 121509793800333) (lf 121509793800333)) (node (lf 7852433461) (lf 6494001592850987663380) (lf 7852433461) (lf 7852433461)) (lf 95666437537838))) (node (node (node (lf 1138699) (lf 963864884028997660) (lf 1138699) (lf 1138699)) (node (lf 1071952929991475342) (lf 9371864822732938641460) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430134471) (lf 1022435873675477028) (lf 14430134471) (lf 14430134471)) (node (lf 3391773) (lf 7674674284960909033504) (lf 3391773) (lf 3391773))) (node (node (lf 12013707411) (lf 1135024762163740700) (lf 12013707411) (lf 12013707411)) (node (lf 12685107371) (lf 126458870366262) (lf 12685107371) (lf 12685107371)) (node (lf 1843297) (lf 7969660049559096819724) (lf 1843297) (lf 1843297)) (node (lf 3244369) (lf 7969876248729490063420) (lf 3244369) (lf 3244369))) (node (node (lf 119859250970762) (lf 9298167906335885885470) (lf 119859250970762) (lf 119859250970762)) (node (lf 7822338331541218279556) (lf 1008923970718318670) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16980484301) (lf 6789122473134578204686) (lf 16980484301) (lf 16980484301)) (lf 86870344319004)) (node (node (lf 11879653543) (lf 1035926882019082286) (lf 11879653543) (lf 11879653543)) (node (lf 6510223439) (lf 1022399588180606988) (lf 6510223439) (lf 6510223439)) (node (lf 1693418338862694456) (lf 7231970434992514236436) (lf 1693418338862694456) (lf 1693418338862694456)) (lf 8926117942))))) (node (node (node (node (node (lf 548869) (lf 139646903238710) (lf 548869) (lf 548869)) (node (lf 1400875) (lf 95662746550318) (lf 1400875) (lf 1400875)) (node (lf 123709085556881) (lf 1022418279878557708) (lf 123709085556881) (lf 123709085556881)) (node (lf 2072827) (lf 120956211675156) (lf 2072827) (lf 2072827))) (node (node (lf 13624254603) (lf 1135001672419213340) (lf 13624254603) (lf 13624254603)) (node (lf 11879702697) (lf 12080234548) (lf 11879702697) (lf 11879702697)) (node (lf 9076770979996205891734) (lf 1022435873809694758) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211553) (lf 7305757417884556427296) (lf 3211553) (lf 3211553))) (node (node (lf 1466515) (lf 1135026961187029020) (lf 1466515) (lf 1466515)) (node (lf 33539064504349) (lf 17046683702) (lf 33539064504349) (lf 33539064504349)) (node (lf 1585320401054597152) (lf 990874390789013516) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3490133) (lf 120959567183934) (lf 3490133) (lf 3490133))) (node (node (lf 33537319477261) (lf 9372080983420424912926) (lf 33537319477261) (lf 33537319477261)) (node (lf 12027664488512300269574) (lf 1135026961187029070) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1040495) (lf 990879888481452046) (lf 1040495) (lf 1040495)) (lf 95666571690012))) (node (node (node (lf 1335431) (lf 139647037456462) (lf 1335431) (lf 1335431)) (node (lf 26941055082509) (lf 1008901980485697582) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134467) (lf 1022431474152505358) (lf 14430134467) (lf 14430134467)) (node (lf 2089087) (lf 7305658333195195957270) (lf 2089087) (lf 2089087))) (node (node (lf 918828891447050372) (lf 102258474139676) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1482805) (lf 119858847760436) (lf 1482805) (lf 1482805)) (node (lf 8265118743802991411352) (lf 120958627897400) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3244337) (lf 7674674287159932289060) (lf 3244337) (lf 3244337))) (node (node (lf 84022336846697872777953286) (lf 7527055295275178770462) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12685058221) (lf 9371900854828492554298) (lf 12685058221) (lf 12685058221)) (node (lf 123709622460577) (lf 7231916387398939181068) (lf 123709622460577) (lf 123709622460577)) (lf 3375457)) (node (node (lf 1302679) (lf 1135001672419295276) (lf 1302679) (lf 1302679)) (node (lf 972891882211819716) (lf 123159530176596) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 974947) (lf 990895281644470286) (lf 974947) (lf 974947)) (lf 139646432673799))) (node (node (node (lf 1613957) (lf 1144037459580928096) (lf 1613957) (lf 1613957)) (node (lf 130303739076749) (lf 9298167915131978907694) (lf 130303739076749) (lf 130303739076749)) (node (lf 117112149942421) (lf 1022405086409916438) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178761) (lf 990895282181341206) (lf 3178761) (lf 3178761))) (node (node (lf 783713206178758790) (lf 1008908577555300380) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424759972) (lf 12482723894) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 139103322218715) (lf 1022435875822960708) (lf 139103322218715) (lf 139103322218715)) (node (lf 3506491) (lf 990906278371524646) (lf 3506491) (lf 3506491))) (node (node (lf 2214797333) (lf 7822257243650597011486) (lf 2214797333) (lf 2214797333)) (node (lf 11732696719070832476190) (lf 139650460008506) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 909411) (lf 7969876222341210996748) (lf 909411) (lf 909411)) (lf 3359091)) (node (node (lf 11208532131) (lf 1144008871808450604) (lf 11208532131) (lf 11208532131)) (node (lf 114912724082829) (lf 138552827412566) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056371) (lf 6789122476433113088020) (lf 2056371) (lf 2056371)) (lf 94567060127788))) (node (node (node (lf 1187973) (lf 86866653331484) (lf 1187973) (lf 1187973)) (node (lf 91277957943850287122169870) (lf 1144013269854765108) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9003002018649834291348) (lf 1022431475360464928) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195157) (lf 7969741125347505913888) (lf 3195157) (lf 3195157))) (node (node (lf 10805715085) (lf 138546787237916) (lf 10805715085) (lf 10805715085)) (node (lf 1405154423445291032) (lf 14227767350) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 17114603679) (lf 7674485122781442850828) (lf 17114603679) (lf 17114603679)) (node (lf 3227975) (lf 846777889176649784) (lf 3227975) (lf 3227975))) (node (node (lf 7969822190145161576596) (lf 8265096195010743402526) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 13624729795) (lf 9298167931624653324364) (lf 13624729795) (lf 13624729795)) (node (lf 1859755) (lf 6493929531958414721038) (lf 1859755) (lf 1859755)) (lf 3441021)) (node (node (lf 1368103) (lf 138550008840236) (lf 1368103) (lf 1368103)) (node (lf 8707800064226900869260) (lf 138553498501216) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023543) (lf 7231916391796985692180) (lf 2023543) (lf 2023543)) (lf 837768495663366196)))) (node (node (node (node (lf 155659) (lf 12483338298) (lf 155659) (lf 155659)) (node (lf 3959775267) (lf 11677384750) (lf 3959775267) (lf 3959775267)) (node (lf 123159329734800) (lf 1022431474018287628) (lf 123159329734800) (lf 123159329734800)) (node (lf 2072701) (lf 990910675210141716) (lf 2072701) (lf 2072701))) (node (node (lf 1400971) (lf 11677319196) (lf 1400971) (lf 1400971)) (node (lf 797232803100295312) (lf 7896161325630509187124) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6510288983) (lf 1130506872374657072) (lf 6510288983) (lf 6510288983)) (node (lf 3178789) (lf 936836688792502304) (lf 3178789) (lf 3178789))) (node (node (lf 83417800140907063963435012) (lf 1135030259721961500) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 68723570860061) (lf 8265060181606887161914) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101272273) (lf 720652910354235404) (lf 15101272273) (lf 15101272273)) (node (lf 3490135) (lf 990910679236673616) (lf 3490135) (lf 3490135))) (node (node (lf 18144022421519) (lf 1035923583349932076) (lf 18144022421519) (lf 18144022421519)) (node (lf 127008023044291) (lf 1144037459110920270) (lf 127008023044291) (lf 127008023044291)) (node (lf 8523735087) (lf 6789194530728616263694) (lf 8523735087) (lf 8523735087)) (lf 3624108037))) (node (node (node (lf 1597579) (lf 1008922871206674439) (lf 1597579) (lf 1597579)) (node (lf 97318390292645) (lf 7896161322331974303790) (lf 97318390292645) (lf 97318390292645)) (node (lf 1744981) (lf 1022405086275698708) (lf 1744981) (lf 1744981)) (node (lf 1720444884832075838) (lf 6936768487716607623190) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 43432789794827) (lf 117653515976732) (lf 43432789794827) (lf 43432789794827)) (node (lf 33538661720085) (lf 123157382692916) (lf 33538661720085) (lf 33538661720085)) (node (lf 1008925627771322520) (lf 1022431477239513148) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3424565) (lf 990895283120865316) (lf 3424565) (lf 3424565))) (node (node (lf 118208171548823) (lf 9371729702649489375262) (lf 118208171548823) (lf 118208171548823)) (node (lf 1135011022429913260) (lf 9298122885732774887482) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1892579) (lf 6936804511016068513804) (lf 1892579) (lf 1892579)) (lf 3490145)) (node (node (lf 53328528793625) (lf 8043618180232095678508) (lf 53328528793625) (lf 53328528793625)) (node (lf 13758980291) (lf 138552693194836) (lf 13758980291) (lf 13758980291)) (node (lf 811059) (lf 990906276760911886) (lf 811059) (lf 811059)) (lf 963857190736281630))) (node (node (node (lf 319495) (lf 16912449541) (lf 319495) (lf 319495)) (node (lf 8707655931444491223180) (lf 139649654702126) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 134704738771141) (lf 1022425977131155478) (lf 134704738771141) (lf 134704738771141)) (node (lf 3293449) (lf 7674728322658879438870) (lf 3293449) (lf 3293449))) (node (node (lf 3288473615) (lf 112155421147164) (lf 3288473615) (lf 3288473615)) (node (lf 9002857885867424645268) (lf 981896874993221686) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709890928845) (lf 124809335324742) (lf 123709890928845) (lf 123709890928845)) (node (lf 3162431) (lf 7674674293757002055728) (lf 3162431) (lf 3162431))) (node (node (lf 5972959257) (lf 9371783745845017919518) (lf 5972959257) (lf 5972959257)) (node (lf 1548473) (lf 981896874993238092) (lf 1548473) (lf 1548473)) (node (lf 811051) (lf 990910674673270796) (lf 811051) (lf 811051)) (lf 3252619)) (node (node (lf 8338730055520019054755) (lf 8265105209906579554348) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121510062301381) (lf 9372081014206750490710) (lf 121510062301381) (lf 121510062301381)) (node (lf 9224480056518695862450) (lf 7674566191972782178324) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 954857687928700972))) (node (node (node (lf 1253521) (lf 10603446300) (lf 1253521) (lf 1253521)) (node (lf 131403519221903) (lf 8264979113515059462196) (lf 131403519221903) (lf 131403519221903)) (node (lf 12618104419557713788950) (lf 124809335013408) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3326229) (lf 792721499508572192) (lf 3326229) (lf 3326229))) (node (node (lf 14027071633) (lf 126458064961564) (lf 14027071633) (lf 14027071633)) (node (lf 1531963) (lf 14362001462) (lf 1531963) (lf 1531963)) (node (lf 17114521759) (lf 6051198665889813790732) (lf 17114521759) (lf 17114521759)) (node (lf 3375437) (lf 120958627594296) (lf 3375437) (lf 3375437))) (node (node (lf 14698143883) (lf 9371900839435329765406) (lf 14698143883) (lf 14698143883)) (node (lf 46734412128323) (lf 139651667968076) (lf 46734412128323) (lf 46734412128323)) (node (lf 1941613) (lf 7305586271203111387150) (lf 1941613) (lf 1941613)) (lf 3359103)) (node (node (lf 127005338427555) (lf 810743594062610478) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535523106831) (lf 9372081019704308629600) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523800663) (lf 6936804515414115024916) (lf 8523800663) (lf 8523800663)) (lf 1008905281637974068)))) (node (node (node (node (lf 548883) (lf 112155421147143) (lf 548883) (lf 548883)) (node (lf 11611234443) (lf 102266258800686) (lf 11611234443) (lf 11611234443)) (node (lf 5839167571) (lf 1022399588314824718) (lf 5839167571) (lf 5839167571)) (node (lf 1711436586065690684) (lf 7674566193072293806102) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 80999653353768227677749252) (lf 837768490630152220) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3959873587) (lf 9371900851529957670964) (lf 3959873587) (lf 3959873587)) (node (lf 6510288921) (lf 124809335144496) (lf 6510288921) (lf 6510288921)) (node (lf 3162407) (lf 990900780410650656) (lf 3162407) (lf 3162407))) (node (node (lf 117110136283283) (lf 17046683676) (lf 117110136283283) (lf 117110136283283)) (node (lf 68723570745373) (lf 981886979388588090) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101206689) (lf 7231862344203410636812) (lf 15101206689) (lf 15101206689)) (lf 3342681)) (node (node (lf 1288063580436160534) (lf 8043591158634331406380) (lf 1288063580436160534) (lf 1288063580436160534)) (node (lf 1035945575462789254) (lf 1144052852273938510) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 17114718383) (lf 7305703364793423233038) (lf 17114718383) (lf 17114718383)) (lf 123154362794012))) (node (node (node (lf 7158066364012550996100) (lf 14362386518) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460059277) (lf 8043744282121173909550) (lf 103915460059277) (lf 103915460059277)) (node (lf 12544308436063486623812) (lf 846758100450377748) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2089213) (lf 7674638250666331865110) (lf 2089213) (lf 2089213))) (node (node (lf 81605370723237347941498886) (lf 15435481116) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103915996995749) (lf 15436513332) (lf 103915996995749) (lf 103915996995749)) (node (lf 190223699632202) (lf 124807857881150) (lf 190223699632202) (lf 190223699632202)) (node (lf 3424567) (lf 990888686185218086) (lf 3424567) (lf 3424567))) (node (node (lf 963853893275631750) (lf 837756396002263070) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638576082975) (lf 9298140900131284402234) (lf 34638576082975) (lf 34638576082975)) (node (lf 1108016365720846534) (lf 990893082486964236) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3457387)) (node (node (lf 10625473221738958618640) (lf 9371783753541599313964) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 981896882577490058) (lf 119861129461846) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007267) (lf 6789077440436839301140) (lf 2007267) (lf 2007267)) (lf 10604306462))) (node (node (node (lf 1368199) (lf 17046683653) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 918833285130797108) (lf 1433647) (lf 1433647)) (node (lf 121510330671253) (lf 1022407286104293408) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244301) (lf 990910675344359446) (lf 3244301) (lf 3244301))) (node (node (lf 5435957261) (lf 126457528025116) (lf 5435957261) (lf 5435957261)) (node (lf 31339772698647) (lf 116553870327862) (lf 31339772698647) (lf 31339772698647)) (node (lf 1135030266232520916) (lf 124809335406672) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3350935) (lf 7674692308155511570480) (lf 3350935) (lf 3350935))) (node (node (lf 12416393367) (lf 954849988058923038) (lf 12416393367) (lf 12416393367)) (node (lf 1515697) (lf 1144026463994495052) (lf 1515697) (lf 1515697)) (node (lf 1941731) (lf 6936642382528994508814) (lf 1941731) (lf 1941731)) (lf 3449251)) (node (node (lf 1315079681447600132) (lf 8265123224305089069100) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 121510062301325) (lf 9371954915616207143002) (lf 121510062301325) (lf 121510062301325)) (node (lf 958517) (lf 7231862348601457147924) (lf 958517) (lf 958517)) (lf 1144008872278605868))) (node (node (node (lf 1646745) (lf 94561624227868) (lf 1646745) (lf 1646745)) (node (lf 8781442908838841073806) (lf 8043699249423435006004) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564384967) (lf 1022424878559035428) (lf 14564384967) (lf 14564384967)) (node (lf 3277079) (lf 990888685782564896) (lf 3277079) (lf 3277079))) (node (node (lf 1543675923) (lf 1008923970718318620) (lf 1543675923) (lf 1543675923)) (node (lf 11585104750433446281258) (lf 1135026961187029046) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 139653010899102) (lf 666609714825691148) (lf 139653010899102) (lf 139653010899102)) (node (lf 3408207) (lf 936852081955291196) (lf 3408207) (lf 3408207))) (node (node (lf 102265185779850) (lf 8265123216608507674654) (lf 102265185779850) (lf 102265185779850)) (node (lf 1459212463857246212) (lf 14227767374) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 8389501005) (lf 6051252710184853962766) (lf 8389501005) (lf 8389501005)) (lf 3473791)) (node (node (lf 1035923583082487942) (lf 8043591159733843034158) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1712209) (lf 1144052859253276796) (lf 1712209) (lf 1712209)) (node (lf 17114783959) (lf 7969822183543728963604) (lf 17114783959) (lf 17114783959)) (lf 1144013270325116980)))) (node (node (node (node (lf 1335429) (lf 1089614) (lf 1335429) (lf 1335429)) (node (lf 12550758539) (lf 8043699246124900122670) (lf 12550758539) (lf 12550758539)) (node (lf 14698586323) (lf 1022413881966198798) (lf 14698586323) (lf 14698586323)) (node (lf 16980484317) (lf 6936714444521079078934) (lf 16980484317) (lf 16980484317))) (node (node (lf 112711552835723) (lf 12080021532) (lf 112711552835723) (lf 112711552835723)) (node (lf 12148170899) (lf 1035945574119686196) (lf 12148170899) (lf 12148170899)) (node (lf 119311441764505) (lf 1022424879901212728) (lf 119311441764505) (lf 119311441764505)) (node (lf 3457325) (lf 6789194542823244169252) (lf 3457325) (lf 3457325))) (node (node (lf 954862087049461892) (lf 94568603549726) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12685107373) (lf 1144016568389845050) (lf 12685107373) (lf 12685107373)) (node (lf 15101305041) (lf 747674508118507532) (lf 15101305041) (lf 15101305041)) (lf 3473755)) (node (node (lf 1319071) (lf 837764092583657516) (lf 1319071) (lf 1319071)) (node (lf 14564270279) (lf 9298122900026426048596) (lf 14564270279) (lf 14564270279)) (node (lf 974965) (lf 828740400922951694) (lf 974965) (lf 974965)) (lf 1105948))) (node (node (node (lf 565253) (lf 14630838362) (lf 565253) (lf 565253)) (node (lf 103915728511117) (lf 119858445107246) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311307530437) (lf 1022431474555158548) (lf 119311307530437) (lf 119311307530437)) (node (lf 3162371) (lf 990893083158052886) (lf 3162371) (lf 3162371))) (node (node (lf 6420178585566483398790) (lf 102259816349724) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101716973625493) (lf 9372080995515052818484) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794259) (lf 14764761150) (lf 1794259) (lf 1794259)) (node (lf 3359035) (lf 846767993571999782) (lf 3359035) (lf 3359035))) (node (node (lf 1677910037) (lf 10603642910) (lf 1677910037) (lf 1677910037)) (node (lf 69823216672815) (lf 9298167921729048674362) (lf 69823216672815) (lf 69823216672815)) (node (lf 909421) (lf 990895281510252556) (lf 909421) (lf 909421)) (lf 3408241)) (node (node (lf 15100813471) (lf 981879282807193644) (lf 15100813471) (lf 15100813471)) (node (lf 12249124497688531386436) (lf 1035951073959608406) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2023635) (lf 7969669061156398088212) (lf 2023635) (lf 2023635)) (lf 1144001175831429150))) (node (node (node (lf 1187975) (lf 1144052852743716988) (lf 1187975) (lf 1187975)) (node (lf 34637904994319) (lf 981883680853508148) (lf 34637904994319) (lf 34637904994319)) (node (lf 8117540287063797563540) (lf 1022420480244023328) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3244303) (lf 738678303980027936) (lf 3244303) (lf 3244303))) (node (node (lf 9731956877) (lf 117653516173340) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730988573316399126) (lf 639030) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 17114603739) (lf 5903597691702104670220) (lf 17114603739) (lf 17114603739)) (node (lf 3293509) (lf 120958090723376) (lf 3293509) (lf 3293509))) (node (node (lf 14563877013) (lf 10603839518) (lf 14563877013) (lf 14563877013)) (node (lf 1597507) (lf 9371909871923351961676) (lf 1597507) (lf 1597507)) (node (lf 2056431) (lf 7969660050658608447502) (lf 2056431) (lf 2056431)) (lf 3219847)) (node (node (lf 774711505958748292) (lf 123156845821996) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 130305886822541) (lf 1135033564565307482) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980549845) (lf 747678906165018644) (lf 16980549845) (lf 16980549845)) (lf 95666571755566))) (node (node (node (lf 1006739467) (lf 981879282806915100) (lf 1006739467) (lf 1006739467)) (node (lf 1450033) (lf 954862082686828596) (lf 1450033) (lf 1450033)) (node (lf 14430134423) (lf 124809335046180) (lf 14430134423) (lf 14430134423)) (node (lf 3359007) (lf 7969822190140798730272) (lf 3359007) (lf 3359007))) (node (node (lf 14161191059) (lf 1144031961552699420) (lf 14161191059) (lf 14161191059)) (node (lf 12550824107) (lf 1135030259721961526) (lf 12550824107) (lf 12550824107)) (node (lf 53332287299617) (lf 990873291277369356) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342673) (lf 7969930291925018607676) (lf 3342673) (lf 3342673))) (node (node (lf 119859250872458) (lf 9371954882630858309662) (lf 119859250872458) (lf 119859250872458)) (node (lf 918844288368394372) (lf 14362001486) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16980484269) (lf 6936696425724523053070) (lf 16980484269) (lf 16980484269)) (lf 94560953008133)) (node (node (lf 12416524455) (lf 9297969756748374245422) (lf 12416524455) (lf 12416524455)) (node (lf 6510223437) (lf 1022405085738827788) (lf 6510223437) (lf 6510223437)) (node (lf 1024123) (lf 7674692292762348781588) (lf 1024123) (lf 1024123)) (lf 116557158711350))))) (node (node (node (node (node (lf 90119) (lf 102263507501114) (lf 90119) (lf 90119)) (node (lf 3154485291) (lf 963865983540707374) (lf 3154485291) (lf 3154485291)) (node (lf 123159329734856) (lf 1022420478901846028) (lf 123159329734856) (lf 123159329734856)) (node (lf 2089211) (lf 7674728321559367811092) (lf 2089211) (lf 2089211))) (node (node (lf 1171595) (lf 1144008871808172060) (lf 1171595) (lf 1171595)) (node (lf 11879702673) (lf 126455917428788) (lf 11879702673) (lf 11879702673)) (node (lf 1777753) (lf 124809335062566) (lf 1777753) (lf 1777753)) (node (lf 3244321) (lf 7674692299359418548256) (lf 3244321) (lf 3244321))) (node (node (lf 1728659) (lf 1144034160575987740) (lf 1728659) (lf 1728659)) (node (lf 68723570860085) (lf 1144052852273938486) (lf 68723570860085) (lf 68723570860085)) (node (lf 1585320401054597152) (lf 6493974566855176880140) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3359063) (lf 972891874627551294) (lf 3359063) (lf 3359063))) (node (node (lf 33537050976269) (lf 6641611587432091074604) (lf 33537050976269) (lf 33537050976269)) (node (lf 1468216364241534982) (lf 1144034160575987790) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 909391) (lf 738668408375377934) (lf 909391) (lf 909391)) (lf 98964972404764))) (node (node (node (lf 1597575) (lf 963886877550231636) (lf 1597575) (lf 1597575)) (node (lf 33538393350157) (lf 126455514775598) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430134419) (lf 1022435872199081998) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884832141422) (lf 7674593214670058078230) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 918828891648401540) (lf 112155286749212) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 33538930286629) (lf 1035947773142974516) (lf 33538930286629) (lf 33538930286629)) (node (lf 1008925627905638552) (lf 124809335210040) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3260721) (lf 990893084097576996) (lf 3260721) (lf 3260721))) (node (node (lf 84023517438318590189256710) (lf 7822203200455068467230) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16980091061) (lf 8043744288718243676218) (lf 16980091061) (lf 16980091061)) (node (lf 15101272225) (lf 7674638245168773726220) (lf 15101272225) (lf 15101272225)) (lf 3408225)) (node (node (lf 1302671) (lf 1144008871808253996) (lf 1302671) (lf 1302671)) (node (lf 5302231115) (lf 1035951073825390676) (lf 5302231115) (lf 5302231115)) (node (lf 974931) (lf 936826793187852302) (lf 974931) (lf 974931)) (lf 783713205641134110))) (node (node (node (lf 1105927) (lf 1144037459715145824) (lf 1105927) (lf 1105927)) (node (lf 130304812884109) (lf 9371954891426951331886) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510599237829) (lf 1022418280549646358) (lf 121510599237829) (lf 121510599237829)) (node (lf 3211529) (lf 936831191234363414) (lf 3211529) (lf 3211529))) (node (node (lf 1187857) (lf 12482723868) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759956) (lf 1135009369000722486) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510733455565) (lf 124809335308356) (lf 121510733455565) (lf 121510733455565)) (node (lf 3522875) (lf 990910676418101286) (lf 3522875) (lf 3522875))) (node (node (lf 3825410069) (lf 7896044219945569435678) (lf 3825410069) (lf 3825410069)) (node (lf 11732696719070564040734) (lf 9372080998813587701818) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 909387) (lf 990900779068473356) (lf 909387) (lf 909387)) (lf 3391859)) (node (node (lf 11476967587) (lf 116559775957036) (lf 11476967587) (lf 11476967587)) (node (lf 121509793849541) (lf 139652339056726) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859795) (lf 6936696429023057936404) (lf 1859795) (lf 1859795)) (lf 837764097751072812))) (node (node (node (lf 1253509) (lf 963857187447488540) (lf 1253509) (lf 1253509)) (node (lf 91277957943850287122137102) (lf 837768491972378676) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1761367) (lf 972865487086747680) (lf 1761367) (lf 1761367)) (node (lf 3227925) (lf 990883188224344096) (lf 3227925) (lf 3227925))) (node (node (lf 11879456909) (lf 139646433083420) (lf 11879456909) (lf 11879456909)) (node (lf 12416622761) (lf 1144030862041055286) (lf 12416622761) (lf 12416622761)) (node (lf 17114554583) (lf 7969633027961332547596) (lf 17114554583) (lf 17114554583)) (node (lf 3260743) (lf 7674692312553558081592) (lf 3260743) (lf 3260743))) (node (node (lf 12550660243) (lf 116558836432926) (lf 12550660243) (lf 12550660243)) (node (lf 14161600707) (lf 9371954907919625748556) (lf 14161600707) (lf 14161600707)) (node (lf 2056363) (lf 6789077437138304417806) (lf 2056363) (lf 2056363)) (lf 3473789)) (node (node (lf 10846928735012479320070) (lf 139649520484396) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8707854109071898132620) (lf 139653010145376) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1040503) (lf 7674638249566820237332) (lf 1040503) (lf 1040503)) (lf 98964972617780)))) (node (node (node (node (lf 286731) (lf 1135009369605242938) (lf 286731) (lf 286731)) (node (lf 11745468587) (lf 1135002771930923054) (lf 11745468587) (lf 11745468587)) (node (lf 123159329702032) (lf 1022435872064864268) (lf 123159329702032) (lf 123159329702032)) (node (lf 1711436586065756268) (lf 6493974572352735019030) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1663115) (lf 1135002771930857500) (lf 1663115) (lf 1663115)) (node (lf 1466419) (lf 8043735278220454035508) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 1022424879364341808) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195173) (lf 120957016981536) (lf 3195173) (lf 3195173))) (node (node (lf 83418980732527781374738436) (lf 1144037459110920220) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33538661785629) (lf 112162668904506) (lf 33538661785629) (lf 33538661785629)) (node (lf 1843417) (lf 7674566187574735667212) (lf 1843417) (lf 1843417)) (lf 3178841)) (node (node (lf 34636831121431) (lf 9371729710346070769708) (lf 34636831121431) (lf 34636831121431)) (node (lf 963880284776317062) (lf 1884238) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449731119) (lf 6936768483318561112078) (lf 7449731119) (lf 7449731119)) (lf 8925921308))) (node (node (node (lf 1335443) (lf 14228168788) (lf 1335443) (lf 1335443)) (node (lf 97318390292621) (lf 8265096203806836424750) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972369429) (lf 1022407285298987028) (lf 48933972369429) (lf 48933972369429)) (node (lf 14093884496544902529086) (lf 792716001950433302) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 43433863667727) (lf 119852807667740) (lf 43433863667727) (lf 43433863667727)) (node (lf 93091568025198314593337364) (lf 1035951071677906996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1794139) (lf 1022435875286089788) (lf 1794139) (lf 1794139)) (node (lf 3522869) (lf 936838887815757860) (lf 3522869) (lf 3522869))) (node (node (lf 118208171532435) (lf 810734797969588254) (lf 118208171532435) (lf 118208171532435)) (node (lf 34638576148527) (lf 9371909862027747311674) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859779) (lf 828739301411323916) (lf 1859779) (lf 1859779)) (lf 3514795)) (node (node (lf 53328528793617) (lf 8264979109117012951084) (lf 53328528793617) (lf 53328528793617)) (node (lf 14698520779) (lf 139652204838996) (lf 14698520779) (lf 14698520779)) (node (lf 679987) (lf 990910674807488526) (lf 679987) (lf 679987)) (lf 981871589245796382))) (node (node (node (lf 581639) (lf 16912523388) (lf 581639) (lf 581639)) (node (lf 8707709976289488486540) (lf 1144040760867274798) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119311307415701) (lf 1022431474689376278) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326217) (lf 7674737329858134196246) (lf 3326217) (lf 3326217))) (node (node (lf 5435957263) (lf 981896874993221660) (lf 5435957263) (lf 5435957263)) (node (lf 31339772796951) (lf 1008918473160097846) (lf 31339772796951) (lf 31339772796951)) (node (lf 139103322218701) (lf 972891875365814352) (lf 139103322218701) (lf 139103322218701)) (node (lf 3244351) (lf 846773491130138672) (lf 3244351) (lf 3244351))) (node (node (lf 5973155865) (lf 918821190637289502) (lf 5973155865) (lf 5973155865)) (node (lf 1548465) (lf 13690847308) (lf 1548465) (lf 1548465)) (node (lf 614443) (lf 5534689832924518449166) (lf 614443) (lf 614443)) (lf 3375481)) (node (node (lf 1351717) (lf 117659287601196) (lf 1351717) (lf 1351717)) (node (lf 130306155323589) (lf 123159932829786) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007157) (lf 7969714097152671875092) (lf 2007157) (lf 2007157)) (lf 1008900883457245228))) (node (node (node (lf 1384593) (lf 1134993975837704220) (lf 1384593) (lf 1384593)) (node (lf 131403384938639) (lf 9297996781644673400884) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511405016791359471638) (lf 1022413883442593828) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162391) (lf 7231916398394055458848) (lf 3162391) (lf 3162391))) (node (node (lf 14027202705) (lf 1135023662652096540) (lf 14027202705) (lf 14027202705)) (node (lf 94905178124558541550665770) (lf 1135024762163740726) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139653010899158) (lf 6493920523659648335884) (lf 139653010899158) (lf 139653010899158)) (node (lf 3391821) (lf 990899682509619256) (lf 3391821) (lf 3391821))) (node (node (lf 14698373279) (lf 8265105202209998159902) (lf 14698373279) (lf 14698373279)) (node (lf 11953868503918561476612) (lf 1135033563625783372) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1024109) (lf 7674521152677973508110) (lf 1024109) (lf 1024109)) (lf 3383707)) (node (node (lf 783718705347707014) (lf 6862999539014284247086) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12322920481182758551622) (lf 16913318012) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8523800631) (lf 7231952420594004721684) (lf 8523800631) (lf 8523800631)) (lf 12080685108)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112159246368844) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550791339) (lf 9297996778346138517550) (lf 12550791339) (lf 12550791339)) (node (lf 6107603027) (lf 1022405085873045518) (lf 6107603027) (lf 6107603027)) (node (lf 14020088513050675347516) (lf 7969714098252183502870) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 81000833945388945089052676) (lf 918833285130780700) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959840787) (lf 8043744285419708792884) (lf 3959840787) (lf 3959840787)) (node (lf 12691792317210438565912) (lf 138003474677808) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3227943) (lf 7969930276531855818784) (lf 3227943) (lf 3227943))) (node (node (lf 117110136316053) (lf 138553901154332) (lf 117110136316053) (lf 117110136316053)) (node (lf 11658617006051033448476) (lf 1008908577555464250) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1843361) (lf 7674584201973245181964) (lf 1843361) (lf 1843361)) (lf 3359067)) (node (node (lf 1288063580436160526) (lf 8264952087519248678956) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 1035945575395639430) (lf 8043744303011894837332) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139654017630382) (lf 7674638246268285353998) (lf 139654017630382) (lf 139654017630382)) (lf 229381))) (node (node (node (lf 106501) (lf 126458199597142) (lf 106501) (lf 106501)) (node (lf 103915728511141) (lf 8265105211006091182126) (lf 103915728511141) (lf 103915728511141)) (node (lf 12544308436063486623764) (lf 1022420479438716948) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2089185) (lf 6936804516513626652694) (lf 2089185) (lf 2089185))) (node (node (lf 81605370723245044590043142) (lf 138546787041308) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 103915996995733) (lf 138550545711156) (lf 103915996995733) (lf 103915996995733)) (node (lf 1558312547387064394) (lf 124808529051710) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3227961) (lf 6936804525309719674918) (lf 3227961) (lf 3227961))) (node (node (lf 963857191877664902) (lf 918821190502891550) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 69823216705583) (lf 9371927876426256826426) (lf 69823216705583) (lf 69823216705583)) (node (lf 1108016365720846502) (lf 846753699920838668) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3539307)) (node (node (lf 87046200935750735069642768) (lf 7896125292435443646508) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1679437) (lf 1035947775424675926) (lf 1679437) (lf 1679437)) (node (lf 2007251) (lf 6936651393026784149524) (lf 2007251) (lf 2007251)) (lf 126454441500702))) (node (node (node (lf 1630343) (lf 17046741118) (lf 1630343) (lf 1630343)) (node (lf 26941189349391) (lf 98961281433652) (lf 26941189349391) (lf 26941189349391)) (node (lf 134705007206549) (lf 1022408385615937568) (lf 134705007206549) (lf 134705007206549)) (node (lf 3260685) (lf 6493992592248802672672) (lf 3260685) (lf 3260685))) (node (node (lf 3288604689) (lf 1135019264605519900) (lf 3288604689) (lf 3288604689)) (node (lf 34638307581975) (lf 117653516173366) (lf 34638307581975) (lf 34638307581975)) (node (lf 1135030266232520908) (lf 138003474939984) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3547567) (lf 7969840213335401267248) (lf 3547567) (lf 3547567))) (node (node (lf 14563877015) (lf 963857187447881758) (lf 14563877015) (lf 14563877015)) (node (lf 1515681) (lf 116561923440716) (lf 1515681) (lf 1515681)) (node (lf 1941707) (lf 666610814337318926) (lf 1941707) (lf 1941707)) (lf 3473785)) (node (node (lf 99517413499043) (lf 119858310889516) (lf 99517413499043) (lf 99517413499043)) (node (lf 130306155323533) (lf 15436824666) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389566549) (lf 7674584206371291693076) (lf 8389566549) (lf 8389566549)) (lf 1144008872412823596))) (node (node (node (lf 1646761) (lf 837764092583575580) (lf 1646761) (lf 1646761)) (node (lf 1071953480082866318) (lf 8265060178308352278580) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 16577667287) (lf 1022425978070679588) (lf 16577667287) (lf 16577667287)) (node (lf 3293463) (lf 6936804522011184791584) (lf 3293463) (lf 3293463))) (node (node (lf 10134659219) (lf 14362001436) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957909034) (lf 1144034160575987766) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 139653010866334) (lf 7231790286609372577804) (lf 139653010866334) (lf 139653010866334)) (node (lf 3457359) (lf 972880879511126076) (lf 3457359) (lf 3457359))) (node (node (lf 119857371824266) (lf 119857371365406) (lf 119857371824266) (lf 119857371824266)) (node (lf 117111747289283) (lf 1135023662652096590) (lf 117111747289283) (lf 117111747289283)) (node (lf 8389500973) (lf 6125039686479826386958) (lf 8389500973) (lf 8389500973)) (lf 3506559)) (node (node (lf 1035923583015338118) (lf 8264952088618760306734) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 53331750412365) (lf 1022395190134030348) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577781975) (lf 990893083023835156) (lf 16577781975) (lf 16577781975)) (lf 1144013270459334708)))) (node (node (node (node (lf 1597573) (lf 638983) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 8265060175009817395246) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 1022418280012775438) (lf 14295916739) (lf 14295916739)) (node (lf 16980484285) (lf 738672806421889046) (lf 16980484285) (lf 16980484285))) (node (node (lf 112711552868493) (lf 126455917215772) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550824099) (lf 9298122882434240004148) (lf 12550824099) (lf 12550824099)) (node (lf 123709622493385) (lf 1022425979412856888) (lf 123709622493385) (lf 123709622493385)) (node (lf 3522861) (lf 6936768495413189017636) (lf 3522861) (lf 3522861))) (node (node (lf 954862087250813060) (lf 6641611579735509680158) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16980091067) (lf 7896161328929044070458) (lf 16980091067) (lf 16980091067)) (node (lf 123709890896033) (lf 6789194529629104635916) (lf 123709890896033) (lf 123709890896033)) (lf 3490139)) (node (node (lf 10805829783) (lf 918828887084285996) (lf 10805829783) (lf 10805829783)) (node (lf 14027399365) (lf 9371909876321398472788) (lf 14027399365) (lf 14027399365)) (node (lf 958563) (lf 7674674275065304383502) (lf 958563) (lf 958563)) (lf 138547391594524))) (node (node (node (lf 1155205) (lf 126458468032602) (lf 1155205) (lf 1155205)) (node (lf 130304007577741) (lf 9371927869829187059758) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311307530389) (lf 1022435872601735188) (lf 119311307530389) (lf 119311307530389)) (node (lf 3416479) (lf 846759197478977558) (lf 3416479) (lf 3416479))) (node (node (lf 711647915559436422) (lf 954865381221548060) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702591025301) (lf 102259816349750) (lf 134702591025301) (lf 134702591025301)) (node (lf 1794251) (lf 15235514430) (lf 1794251) (lf 1794251)) (node (lf 3391803) (lf 990895283255083046) (lf 3391803) (lf 3391803))) (node (node (lf 2214797335) (lf 1134993975837900830) (lf 2214797335) (lf 2214797335)) (node (lf 69823216672799) (lf 9371954898024021098554) (lf 69823216672799) (lf 69823216672799)) (node (lf 893027) (lf 936825693676224524) (lf 893027) (lf 893027)) (lf 3457393)) (node (node (lf 15100813457) (lf 1008900880974069804) (lf 15100813457) (lf 15100813457)) (node (lf 12249124497688531386380) (lf 9298167937122211463254) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2023603) (lf 990874391325884436) (lf 2023603) (lf 2023603)) (lf 783720902088310828))) (node (node (node (lf 1253511) (lf 1144052852877934716) (lf 1253511) (lf 1253511)) (node (lf 34637770743823) (lf 1008905279020384308) (lf 34637770743823) (lf 34637770743823)) (node (lf 9003002018649834406036) (lf 124805307678752) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3260687) (lf 7674584212968361459744) (lf 3260687) (lf 3260687))) (node (node (lf 10805715087) (lf 119852807864348) (lf 10805715087) (lf 10805715087)) (node (lf 1515577) (lf 138546787237942) (lf 1515577) (lf 1515577)) (node (lf 15101288607) (lf 6124958620587021942796) (lf 15101288607) (lf 15101288607)) (node (lf 3342661) (lf 990899681972748336) (lf 3342661) (lf 3342661))) (node (node (lf 12416458905) (lf 1134993975838097438) (lf 12416458905) (lf 12416458905)) (node (lf 4765294659) (lf 9298140910026889052236) (lf 4765294659) (lf 4765294659)) (node (lf 1958091) (lf 990873291411587086) (lf 1958091) (lf 1958091)) (lf 3375485)) (node (node (lf 810740302977712260) (lf 1035951071141036076) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 130306960629901) (lf 1144040763820064858) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980549813) (lf 6789194534027151147028) (lf 16980549813) (lf 16980549813)) (lf 837765197128482862))) (node (node (node (lf 9597722763) (lf 1008900880973791260) (lf 9597722763) (lf 9597722763)) (node (lf 3288719405) (lf 963869282075787316) (lf 3288719405) (lf 3288719405)) (node (lf 16577650887) (lf 1022424878693253158) (lf 16577650887) (lf 16577650887)) (node (lf 3408159) (lf 990893083829141536) (lf 3408159) (lf 3408159))) (node (node (lf 1237139) (lf 1008926169741606940) (lf 1237139) (lf 1237139)) (node (lf 1126003273486450858) (lf 1144037459110920246) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 193520556769360) (lf 6493929530858903093260) (lf 193520556769360) (lf 193520556769360)) (node (lf 3375445) (lf 990906279847919676) (lf 3375445) (lf 3375445))) (node (node (lf 981886983952547978) (lf 15436333086) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 954873085387358340) (lf 1135024762163740750) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906480301) (lf 7231844330904412749838) (lf 15906480301) (lf 15906480301)) (lf 94566925828124)) (node (node (lf 11879653541) (lf 9371756733043346669614) (lf 11879653541) (lf 11879653541)) (node (lf 6510223377) (lf 1022407284762116108) (lf 6510223377) (lf 6510223377)) (node (lf 1040507) (lf 7969840197942238478356) (lf 1040507) (lf 1040507)) (lf 119855693643830))))))
set_option maxRecDepth 524288 in
private def p27357 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dda050c0e701413c463028f109ee7015c7b94fb180a63ec2800c58b1f2d3dc63058f709ed707e47b54f5f80823d7a7b0c0411ec107be02a81ee83e701540f941f780aa07da1c9c05707250e5e02b83968723015c1c8438f80ae0e3a1cac057072907d602a81f483bb010c0ee4f1780aa3c5a052c03f0149028e01f80a2839b14c40e643698a5e0da208ec0410239046e020811a8233010408c40c180a20302062c051018914ee296853a8267014c099413580a604d209cc053027104de02981368187014406140bd80a202f205fc051017d029e01f80a68263014c098411f8082047a29cc52d0a7114de29685368a6b14b429a41db8086076a0f1c04303c5077e02181de83c3010c0f0437d808a0df21bdc04506f50e06022838086ff01141bf42ff8c160bfa794c5fd1e51188e30286229fff17f48004f698bfa3ffa0f8c05503e118f60228f68802f18f400b5007897605e2802c565043a086c2e68f0f884a109c01a46f99d663b2416a8e2c8c5f17fc2c583f10c5e3c3c37c5003811602fa800c6010c062cd27ffc6010bfe2f827fec5310aca077c1264ffb874e0fdc1f84ff9883611827fbcd411c0a06047474ff5873a0e841b44ff38042008c0bb4fc98a0e1d867e487608c5317f431446118bfa184234ec7410d393fc61d58f148c2717f43094f2384163c8a7bcc419096518a63088f790c511bde3a086f69fdf0a8c2e64fed8c06082c19782ee9e9b3d342d84fe79fce016a7f5c05b1fce026a3cfc10b0f3d1c5e38b876f0e4a13fa324c74d0c92016a7f4c15500f119be3ad866e8e8f1d8c3a385b090370fb4234881a8ccb1d743324fe78ca6191a7f2c68703753f8e07a812694c70a4c14a8a628d6b1d5435a47498eaa1d242d84fe18d0619663ad86588ca71d743294fdf81da01e241ec83d107601e242dc6ff086d192e02d864b0e251c46388874d0df5183e42b885b00f105ee0b1807882f305ec014817888cb3c542eb85410c1d117622e85b708c93f760d585029fb70d9c1b0845a9fb30a8414f83b09faf1b1c36b87209fab180c199862a9fa7140c7a0cf410e2d0b762f882dc8e171d543854fd18e5e1be27a7c6031e9d3f3e36b86c69f0f0a0c13b476d8c060ccc7c346bd8c060a5419882ee8c531db435e85ff0c5216a41774fcd9e921d7a7e5c60309693f263b187268de71d7c3b786f29f37038405f42dd82460b72396c72d1f353f1e2dc829f08b60ddc01a4f3f8af2024c79f4fc59c0a060c74744b1883212c27e1c6891f83192c02d46b78e9a1ada35dc7230d753efe2c286429f7b161431347358e6a154231fc63f0ec13eee1fc859a9f73085c2b546438c021cb43218f9a9efb16e42e5845e8c871c5c31386430b3a3df27dbc76f0e2d3e6e30084b50966151c7cd462d8bfe18b27dac07100ea0702315c5ef0c551cb62fe876d0ee2190c31f875f0e323ed2320c6410e593ed625a84b30a8216843074fb381fe05da7d8c0ff02713ebe2c285ef0c4d3eb6312863a9f57177422f44a7891211b2251c4a300ea129a210c41f084200d27d4c58d0bfe17bc19e862883e314b429881f08e63190c39885508e3f190438f4fa78aea3e962ff8fa10c1e3e8e3af86430e2e1db47984fa18756162c2ff859d0b42189c20684b09f3f1d8c38c43b187620eb401a440d881a1c627cec03102ed3e6e2d386269f3314bc29880349f2f17b431346f18e821bc27cac57307f20e9c04983be8e773c4c39d4f938afe3d8a7c8c5851f1f17fc3144f8d842e09da7c5cf790ed915762b0855d063e0bfa399c7330aa13e262a8871d0e821cd27c3c29505dd3e162a1854f0b36095c1f84f8384160a5417b4f818ade3dfe2fe860e8c4f17fc3134f7d8ebe183a7bdc7171ef31dbc3af46a18e821a827bbc1ef0b2607ca7bac05503de164c7a8464b8e72192a7b9c36107210b3602181f9038a077a161c2c30b720b32050c03f047a028207ec6650eba1a1207dc0fd01f617327b8c29905fd3dbe23884770b993db6020815b00f114ce29685330ad53dae0e281dc9ecf015c7b34f698a5e0df20bfcf630ad618240bf4f6786ca0e3a7b2c39907360f827b1c60b042615aa7b0c0f902313d7e07c815b02313d76107857f075e15aa7adc47f08f617327acc39b081d3d5e7a980a30afe092a7aac3551cd93d4e01f80a08d1f1d743474f5183f23d421a5c35306963b3a7a8c055038a07ca370c011000e000402d83850c8a1afe3ad86e08807100c03c467f8d7e1d8c33f46178bfa1af436286430c821d7c38f84b3096a16842a08616832f0cd405781969e9f0bd42d784b69e9b1d243aa86c09e8b17fc19c8f451e5d3d2e0b4816d00693d263b786bc9e8f17fc14a85ef05ee3d1679386289e873cb427f4f418ede1c92206c63f0ee1101e203807108193cfe1fb83a7077d3cf61fb85029e7717fc35f86c50c7e19043b8871f0c4e151c25a4f398afa0ca41274f3785320b2a79ac48909fd3cce339874d0cb93cc62ff858b0756189c2d384b09e5f17fc19c830904120bca796cf130e493cae09181949e5317642bb83110c213c9e3b88f258ec61afa791c29305dd3c861fb84fe9e3f17fc38b87190c8618fc3af87710c1e14f43134f1d841612cc2d782f69e3706ac28047338ec61cca78cc29505e93c5e14f81f29e2b180420b84b09e271dbc3b64f118bba188a787c6410eed) (ReplayFast.packedGroup 6 0x199c32e5157820a17328aac031071d454e07a810ea2a307240ef514f83f207ba8a6c5190959452e086800d0129452623384a4a28f03e408d51458102028a8a1c08d02ed450616a81c303d144fe03e80b3012e196e329865aa27b148c204513b86c20dfa89cc44b023544de207913580da12aa899c07f01ba02fa898c5a50b5a44be7c7912d9e4e0bba895c1ff03bd44a610081dca24f3f0402d86750dd604a400a8384a24b17a4246846aa24717842108460a24303340658e70a23f03640678d78a23b19cc0924dd5807200f401d8dd4a2371a4c3265119883210545d151179cea445677184fd1dc1444e2e985d515291c162ec87048edf0e643b751118e061dca887c1c303a1443611c81dca21718642ee837f07c1442618a85770c29441e0ae811ea20b01c40e051039f161852880c489021643fe20a8436a1fb054c09b50fb81be030a87cc10d0cca19c287bc08102ed43d60438176a1e71ab415750f18522438e08582ae894f122487184a6a1df174430950ed862a4092875c415217940962eb9024a1d3195c33450e78bce3e42872c0af1b4d438e28086e70e4909961038264a1c317842e650df867e18aa86ec2910e91436e1a08f90a1b30d0486c5061882e41823a0c3070e8143662c6862ca1af0c7483c50d58bae184a869c33504161c847e782f6a1a3083c13b50cf841e15aa866c4170965401614c90051ee1432e17c85cca1931c043b850c78bee1732862c54b096d430e03f8034a18315dc7bf50bf8ba23dfa81dc5d9207542f609190bb891611b285cc5d91e3f3c7c39650b782a204c285ac5f70a6d42ce0548276a16309f413250af842e4192856c3132157176430950a982463922853c7030bf50996057858f04c9429636486670219428e327875ea1433edc25a4fc39f8606d284fc07700e612b284ec0af0b1e3fea253c415094d426e2e89012a13315a41275097875602bc2c783f0a12b0cc4849c29505e142460ab8136a11f01bc03981c0a11b01c41be508b8836117a844c37708b5421e14c82c6a10b090c2b5508382a604c2840c6650c8d41fe03684aca0fb175c8098f7b0ec541862f39060a0f7107426381730eb941e610982fea0ef0a642e6507584120bd2839c7610a0141c62f385d120ad022604480c4a0df084c832506d84360874210506b81063d4a834c1d70495419e20b9060a0cb0c6c7b850579e3e12dc2a0854720ad41862eb90231e3e12dc3b89060a0c73c4c25b90618a8e189a82fc38308d5417601582a2a0b70e0c29a50598e3e12ca82bc62720ab1dc431f8f7ea0a7107422d50519f161842827c5930a6941360e481da8e0b042c18984390c221c143b4504b8b0215aa824c361071d411e80983f71fd73fac3b450458c221c367e682f08b631c342d850438b2217cc1ce8534a08316442f98534a07f106c22d40b9843202e413b503d86fa116a81dc3130c2140e61b790378daa016a81ac0ff2067055409846a98d521932818c15b023140be10b82fea05b0a4c178502b854600ac0ba5029810e0312813c0fb023140962bb8610a02b06ac80a50239f3e18fc23250218252407e3378644a03b021c7cd501b810e02fa80cc287050a01e280bc29305ed40562598f410a01404e2ba8f7ea0233dec3094f8587563e1478a500f8dee1c72806c49109fd402e07681c0a01311d42554feb8c8213fa7f1c4191f8f0ea425b4f858e3a1bdc1f84f8389a20dfa7bcc1ff03c53d5e1d584b69eab0a2c14480789e9f1b7c38d4f4781fe04c2791c3a909693c7610582f69e330384061476f86c20e4a00bc0170c891d8e1d48f148ebb0a847e3475b806e3faa3aac58f1f091d4e19a8f1c8e9b0ea47a744658bfa11923a5c03f1ead1d161998f468e83180c791473f80963f8a39cc5ff1ef112c630084b08e6f0cbc7c1462b8bfe18aa397c3571ea90bce30182f2821b00e408641d38076074a0e8c03b03a10dc601e837086df00f41b74373807a0dca04cc0370131025601b8094812f00dc04b409b806e026a094c04b0251049e02581268257012c095412580960492088c039022102c602480b0816b012405a40b3809202ca05bc049016d07a602681e883cf01340f341138072044a1bac03d06e9075601d81d483d701340f5410f8072043a383c6031e310e1e02783868713013c1c44385809e0e121c5c04f071519ee3b1867a8ddf1d8c37747018ec61c02327c76f0c9d1b9e3b787068d631dbc358467d8ede19f234cc7390d311a4639c86908caf1ce432b46a78e721a9a32fc7390cbd1b9639c86e68db71d3436d46978e9a1a5a339c74d0ce5199e3a686668daf1d3437246af8dae1aba34fc6d70d3d1c36397870c8e0b1cbc38246818e5e1a0239ac7410e691c8e3a0873e8e071d543a946ad8eaa1ab236fc7550e051b5636a86de8e2b1b5438a46fd8daa1bf2375c6d50dd51b4e39186d28d971c8c36546a98e461aa234dc7230d351a4e39186928db31d7436c40178eb6005a366c75b0d991a563ad86948b631d2c2d8464f8e8a16c22a8c7370aa1016e327805a8c9b193402d46478c8e016a322c64500b51b1e36386d70ef23e3a38cc7710ec61c6425b42ef8c060bba17bc60305ed0bc630182f085eb180c17a46158bfa185225ac601096912ce30084b2896f180425b500380a2400a7fac52f1fe93e6e0288f9a9eeb07e47ba4f7780aa)) (q (ReplayFast.packedGroup 6 0x49062e485b5058a326c92f9214a23732ec10f92411936052c8b98239010245149008c731f320f6c1ea924f24be03fc6568c4901b2012c88d5173a49603e48b95241997606140c187f12482301407c811b0896480e2fc8c0e8fe317242da821f0472451490082c5185e0f6c1ea924f186630f4153814b01b21fc488d4cbb8aca172429885b5049e092c9008cbaa2e7046c225863d8bf232ba0ead23f0afa16d4194863d0c46146c8b985c903aa460c163925106b2480c92bc52d15694946298912aa2e715f42da83290c4618f428d81d52306172491f82c70aca14c4127824b03be01bc03991730959460e0ae844b09590756297857d0b6a0ca4311863d24ca48fc2b285c90a6201c403a807703aa460c127824b0146077c0149139058d460e1d1807700ea01c4298835923064434928844b228d460e2b2914504a1075631e839d00ee14bc2be85b50652188c932923f0aca172429883b724ae0b1c0ef824b06b23184631920318aa0d7c10f81d523060dc292bc52f0afa16d419486230c7a49942b183a307ca01d40389256a4cf036c0668c24a4cb0e847c1cf8306f932ee16381de8c7b0ca42be85b50c4648fc65d863d24c70d64931463d8aca1724298852f0b6a093c12583db249a18f4163807703bd32ee9328359197545ce8dc9144997717242b283290afa092c127923f0b6a188c2989267058e077c166807722e632ec9348ca3195e0aa461f4cbba49e49a46518cd1187e32146498cbb01b6051c02682d123ed49a62fc8c890b323282933c57d0aca0ca412780e50b6a188c0ac9256a4cb48fc931cc5b0bf231a2930c15101ee046a92fd25f186e0a9c617525f85520aac63951738a3a45ca92eccad09fa32ba92dc3d50145446e88d81d4a4b300f401d8c74a4af03e48a284d1023548fe1ab923ea4a7494c323525581a20364606514b8cca452a929c665022549462968c5d17fa30b46328c61030e0eec46a523f8afa0ca42b2923f06aa092a926c45507b60e0291fc57d0b6a0ca4311923f0a3a49341ea8406a49f00e401e8c38a49b15941aa824ea47f0d5491f524ba482301c0c08c36a483060c920523fa4560af41949245247b48f491f9235030616646455249804201740515247857a48aa922cc650b323162921c07f018149060c28bf88f0f0e743c3523f8b3230c291eccad187a060c91a523b987e13f461e4c2b987611a4615523999aa48de2cc8c94a46b14b44885233827e051462891f1187d48c60ac811ea45f03e408e522d9ec2017c90051f182a247c2915c531240948a6296890aa44f329c2fc8cdaa44b04fc0935223809e012c6264b9b8a5a2e6a910c5bb0b8e14b429783910909487e296853103e5487666a84fd19b5486e2a784b69e9f3d3c21b5219883212ca3c5c52f088e0dfa3c3c52d0a5e11d41c947858f0e1e2c03c47838f061e1403c5217879a0e7c1be52018082480236ac15b023d0dd602d86d506e94856296889ea4270e7c07483d10821484602f8f60a41f30440c08c42a41b31b4608818123c2310a8b9c0e922e5482e3548280a4130b34139520781d2102234ac6950c89481610081dea2fb05148be520398b631541558c2ca40303e48ffc0811f3147f62259106a3f70eac25a51f981de103a325c64b092d47de32691f58d760b928f9c5530ab209da8f8c0f7023147be0fe81f2a3db07140ed51eb81ce3d4a8f3d1e704ba47a61308eb2a3cf479c12c81a71b1d479e0d38d88a3cb07ec29c51258832449210dc29f04360bfa50dc3fd07f6286a83dc4c720f5478e2bf8250a0f7007c14c85cb0b7241ec1bb846323c305747b051df892246562f391950a01477631f9012a14f429c3b951db8bde3e3a8ecc5f72009475e29685f721c3106c87051d58e9e17ea82bc5ed0832415a8e9c4b70e3e1ddc80051d1a0a2189a8e7c419239147360c98d7ca397054c09951c99efe3dec7ab4f419e8240328e3d0a70e5147161d5856f1efe470e850875ea38318fc3a151bf85f211328dec155026d3f963248fe4a377415480051b989a23c428dbc4c91e2146d60918e3ea3673c4c8d351b19f1e1524177442f8d5a1c0c3a482af085e17ea8d7c107085546b62fb8534a22344447c751ab8522193a8d4cf570e3e1da430a51a78b0a46962f38626a347092c128828b01453cae19f8f2aa34316fc162519d853246728cfc3af02e60fa41f080e91ea5467679b82c502b6046a3a1c56f217d1a7e34f8742a337094c12781d7042a00d28ccc30d0c29465e2ec83070c2146567968626a3270e0c1b4473b8e76189a8c8c56f0bb23dfa8c7c3fd09fd46360d58926a00b182c802518b8bae3dfa081c1030202173205ec175215e02f28c4d1810c89461e21980f502210fae2a9855f07c90f8e1f5855707c50f7e1ef83cb0ad5461600a83708cd7043417286bb0cd5460e34986dca30319bc34a812503ce062c12a80bca2ff00dc06a8644a2fb034401b804b01ea191c3329178a2f715642b483e6a2f3060408746798dd619e28bbc073095545d60778410a2e70f54208517181d2103a8b7c1250026079a8b6c5530abe0f9a8b5c57f219d45a60b084aaa2cf19bc39f516580ee01bc20751638aae15a412542e785ce0d6a8b0c57d07af177c31143c5878a0f5c2b5515f829203d42348128889b10f422685cca2bb041404082f902f9456e29184aaa2b3) (ReplayFast.packedGroup 6 0x34848bf8ed5073e0f3494146f99fbe348471686f91bc24ac405b8ed71c5a012c09383c5005200bc7bb81ef25463d4a7efc1271c5a02dc76b92b11bc2441406a8ed51fbe057c952510580960f1401c80f3005249e432283190caa19bc216873f1db2062c882928c8df33acc37c82d70695441603e8097076e142c25d84d2878b00e4079803100e2031c07280df24f20c646908d8f0caa094e941807d076e025a093ce2d009602dc76b92b11bc2049c769846904a639ac05b927f1dad0e9694a8ed884a73b5c014818124d2094c6908ed9074a01c494a41279c5a00a4093807107360e6476a8ed125120f14646c0d904de39aa1e2c0b71dae3784219804b256200e41ba41eb81b207aa137c0d5019e34849508d8e824f38b402580b71dae4ac46f0915508ce094c0938e6a84a700e40148031030249a46908ed91daa094c95681eb89fa192a093d15508ce38b402580b71dae4ac46f0803901e6008c00d81eb024e19d47e080c700f2057c2fc8ec883d73b640c58e2d020a401c8178ecf032643ec6c740b7816e3b4c1ce926a816f4a140148de1220a39ac05b8ed524d20e8c95880f30046006c0178c8b191a479c8b080c701a24a9c06580791a4204946c781630cee19c4764869b0cca043415282ab1d3e076c119924304aa0f1413781ea878b0e8c1e2913ca2c3441473580b71daa479c0148de124d245828f3c18b23cd49a60c08d211db2496e074925aa3cf00a49438d8f2293038c05f40b7816e45220f5c1eb1d6502de0c58de100724ac48828e6b01b249e432e802f034e363c76783ed016e09540f791e6a2c3013c9588de1007244147e18e6aa293013c9588de10072441473580d91f8219a493c865501e600c48a4807500da058c76491611da249a418c927b085a4aca934c18124d149ee8828e6b01b24ac46f080f3005e00c408682a505563a7c0ed821f013649a669092691db145866f08039009e4ac406c86470db200a48b051499bc200e402792b1220a39ac06c86470db200a48a4927707423b448b0c35f25120dc28a4d2b11bc200e48828e6b01b249e43438071229213ec07f927b1c5945269428de12562441473580d9009e00e4322866f24f21a1c08291051cd603649588de1007203cc017927b1db2401c81781ef22c204940d59148a2c33acc16b8ecea20b4ac4011801b02c24aac76a80ff1c5a012c95a8ed30a220674882916100f2348406380df22fe363c32c83ed00fa02cc0c98ecea20b058488252b5873a058423a851109554ace1db837aa5570e8c95552b19bc2051c764814525154abe1c78ed2a55b10cc94183db1da1094e06380d9228a0f5476a424984921564129514d88663b5c8a68ed8a55705840769276a4d700c493552a980da0baa891c0290046006c0179122a54f008c00d80c700f2058c952cec905a63b3a33cc1290cf20e22951d0d12543066c899529f83164a1c946529d82c60baa94dc39b071d4a6625d84d4a4f706ec0dc818124f6348294bc50f09554a561ed80a29fbf008c00d839f1fbd4a4e07280a2a523037c05f528f81ca3d4a946c0bf1b1d4a2e1ab8e6aa5130edc1dd80a31a414a1e0c6928581fe38b2941c42d08660dec768528186c20e641bd527f8bf20d5c76446bb8d7619da93ec39d071d49ee0c5818d2266363a3dec07f01ba028a3ddc7bd0f7601e23a5c0810e9544e607c9138a4f3013c32452778036008c03c52758032008403c527381f6046a938c1a52121452e329914aa293012c09e8645063219bc2169149025149be1d1926d81da1022935c475071d49a61ed844706f54996027835f20710ac615881dea4bf041c20e817c810b0aec7af4083810602142b5509188f24242252c3a302ae11e425251ed84c202c20fcc1f923d949661f680b2a49f01cc09b431980720c62920c0dd1ea5458601f80e500f11b8e1d1913c86571b64371426d86564582134c26904da15aa91fc1a5026d02661128098a47b142c0e051ff8d3607a28b9c07100de0dfc01981dea2cf0b4c172513982ba44e2887c1c303a51b963728fc1000a0e12824c399209142962ef81de9f07021c7cc4cbba49247fa638d25f18e2326c1568c329893032c6124c37827a03d409247f1855a443a31ec14d028a30fa18ccfc10cd2043a0eac3290aca15f418c81d504a207fc12741d58afa0ca418c806f00c216d431190a503aa451490083d50c7a07fc91e463d80e601842b2911b1eaa092a18cc57d0b6a0ca4311923f0aca172418c80210046017431e91450996133a31ec05f004600842be85b50652188c2b285c90a6209440ef82c702361324267c2ff02f90c662be85b50652188c0ea923f0aca17242988cbb063201b4073825103be0b1c07c811b089648d490a920322e50c662be8329247e32ec29785b50c4642947c181d50352159488d860d00f204ec31e8081228a48047cc84cf09a203fc0b284a308ce0c648a283d5047249642e485b5058a48043f88c9b24be30da3f8c1830fe130de61b8c49195a2ab402580d90c8a06ac8b3463d8afa0ca491f85b503aa15942e4853104a2077c163815d246a485431e9203830a480a90acc9b030a301288dc043007e0942852c1d5247e15f42da83290c46018c035807100ea01dc88d9234863317242da821f0472020490082c51f3203cc92087f1063231c415692148633051492f90a50631))) (q (q (ReplayFast.packedGroup 6 0x3c32977c7230e554bb602e8034a597105496552eb882a42ea943c3af07cd07b60f69286a5d33fc458e52e782161fd2133c04d0092099a972c58f0e694b8e7db8ff085e73d247db841705e54b8602a80570a754b7e2b4824c8d33079c34c8674885f17ac21752dd87520efa217c291085d32961488ca49fc33f840db50f9a1f2049221cc039007a10e296dc0fb02393fbe01880331fdd4b661fc90a2a5af042421b52d588663a6a969c0931a793296652842ea5a3161c5c942f3896e153c17952ab8ba64aaa741c08102f937ee74181811bf51a7e34f859aa59f041c0be529789be3232946c4b70a961d22912c20f252e4a340e2824aa03f407c91252cd8b2217cc29b52cb891610da964c6030e361c843a48fcf0a9a0bda217c5d3085d0dee1d0837aa58f155c2b48250a58b010c01f8248a587079429b43b98772166a85dc5e9217543762f590dca58307fc0ee52bf9c0234f40c08e8aa57b061c7454fbb82b6451a1eec5871f750f261e483dd0ad54aee391859aa573042c70052b78106028a358c2db0d621d3a8d1d1a30102094295ac0e7014d4ace2a9855f07c14ac61d0837ea55f3694745818d1c893e760168f9ca55b23f4955c5e9091617ea953c057071a00d2952c0e90ced4a8e80d8270995332a4652864ea53f023c04083e69ddf3bcc6fb84331ddd4a5e12787bd04e14a3612787bd21a13e6e1398f9b04f54a2e1f183e7008a0ec23a6c601082e1d1a2a8c3a90aa21cd47e7871d0e991c667cb84190e314a2614c928901f23cdc89482c6a5130a648ce81dd00e6080408d82c6a34316cc8d05069842241a2943c5930a6d4a1610b8f70a37b03dc0994137a37a04dc0a882c6880b0ebc7c94403880a100a35ec6111f9a1af2941c21304954a062bf91e32256093a93fc02b005e05da93dc0810149465e16686a6a0a341447c74741a32e3f343a0471585261c52094c04b02511d762e5875ca0ab15bc82a526f8b72435a372c04f0dc919ae0a3866aa21715ec88550bd8be242f23a9c6030ea5479e2f791e6a2cf04fc8b3526b8bce19b285bc0f7216d44c62a29130a1d717c48754ffd8aaa3ff28bfc29522fd453e0a3914e8133034c04c5259819e496291ec19d247948ce0a69232997700fc65d5179828a45e289fc0c9227d461e0a191869fbf0c847ef5123822a448a158c2010561129628684a4a4d31494937510d83fe4432890c0cf2241447e06d911e8e7f04f439f47378c061cda920c07f2481490e0ac9146a2770e6489d51b981ba490a3c5c3a10f153dd62bd91b8838b07147ba4f7387323dca7b5c0431ed5479e19986c70ed945fe104833305dd415682a91daa26b0a7489a5161830237b28afc4b5081a3e3a29ec53d0a8644ba0bdc20302f5455e0ff81da857f056c08f82bf24e5455607480a6a24f111422c85cc8cb317dc29c4129a24e1b940018675025119461f680cf0caa194436b8659070a004405a40e381c60dbe0d3901a801700f436d864900160dba8a9c0e70ced453e1558112a29b03a41ea91448d4f154c2b0824a8d131a9c344513d811e02342b55135853600d2882c1c5229d41de3059076a1470e9c1de503ba0760a448514b7b87360e424adc45d08b617847b0466f8cb219bc059800d024909e6038913484e309e42b0827089cb13944ad84ed16f5139627284e112ad3f7e7b885df0ab2188a795c20f050647cc12747798ef218b276ac595042e0d6413b4ed386a20b1a768c0af1aad0e961d283e09d6714bc1bf4e9f82a63d1a716c0df20351a0686f8f2b0d021dda646c02d006205d238ac30505e11be6072867781023d4a336c5d123a10f161058744874b15fc7a983e2869704f48a940b7816e4a12129c21f03c102de12980b700ee119c039834b252e3b5a083c10722ad0d2e1298467016e01dc0188469255d09be03e83a484a7094c735826f06963b22137c26f0bf23b5a137c2531cd609bc2929165016d0e96064809686970d2c05b81fd1d66080474f81c305ae0e948ff8676874b03cc1d2812884df3b5413783a5827a0e92137c26f074b03e46f04233846615aa137c2531cd609bc1298e6b009602dc039806f078a1cfc0c583a4878b19d401c8fc0874b48f476c4253809602dc0378029027e03e46f0803904a63b5406c8fc10cea4a7c39f425381f2378409f80f30052479c93492250ce21994087842d074a094c76843a5885a02dc03980772299094e05b807700621be41bd41eb8386079a05bc0f901fe02da093c04f1fc902de05b8ed72562378407980311c5a012c09381eb1da210cc18c825308ce11a4769838f0736323476a4253821e19b438a86630cde1cfc24b85f9035e4a2c76441eb824e38b402580b71dae4ac46f0803901e60e941298e6b078a043c0f586631daa19bc8f3873e878b0f141d2804b220a3f7a1e2c04b00720e7c76a80d90789441676c803900624a0c95683b7079a348476a80d122fe49e435f8655012e00441c44fdf9db210b4025803900623b4c1cc9281255a0f346908ed501a20f1627e8fe4874b00c423384691da60e641c742538052094c69080e50749094e1e28ed30732049c716804b016e3b5c9588de1007203cc01885f91d92057c93b80c701be191c18c8d8f0ca6094a37cc3cd1db10f160938e2d009602dc76b92b11bc203cc0148031078a1be48af86710cde19940878ed9252a) (ReplayFast.packedGroup 6 0x174c2b78f7f0eca2f8c2f9846b139a23d418a931093bf277c8714ebf8aca182c27685f5020e450a4efc1ed215e1d8c31a816f09ce277c5dfcbbf1489277e0f687631ee2139c0b78fb10ab242bc10d84bb233e412482081f713be242c18a8ef91d7e0b5c72251ab8c024cfa8bfc5d31f0244c63af8fb7219a2f3a879c46b17752efe3b1863512f60cec5df50e38ec618d45e784170ba612cc38f87691f022f92768c33b1da11d8e3b18be6955b01b41464a4185320b2c07c919c8ec7438c31d87630afa07b418f926f0c46435c1478213043610b48bf84d3234605bc15881df03fe423c1ad47638c76438c3b1474d9f3e105c25b854b0e991d8e0f6842d063e48bc3b18a41067a43ca3b1c1ed063e40bc2dc828f226245fc19f897902de2f3c4ee85d316c61d8c38d8909155a1ab408582e1061e0aba8bfc5850bd6174c9838bcf082e4c12898c42d245e43ce4848aad13ba042c1878df8a1c707b431d831f043610b42ef906f25110ee62b8827f077208aa654d1ab19521b5462050c785c20a4418990e2a153057c0e04bbf92f610b42518fb121522efa85dd2ab177d416e87987649f2312b4242442fa15a2ab20f6c42f03da18d45f34f278afa2cea217caf916720a5419990e70ee2161421785e70ba62f3c78ec74d1e2b15343a24cbd882e0a543019340885f10bc57c4beb8846431a578c3f915b510be5788b39085e0c14484442f85c20ccc14a85e70c064c0c898842e95e32bc45564bb3861245fa578cb3903da177c193930715e227742be8b3b06660a54873877114823c9478e4b3b8506489257dc333052a3c9c7c84af196720824484830915d716148f3485b8216216a4eac417082a2eca4bec02f02e9193e085864f267525d61fc8b16908f4c248d344e5882a469c57d8772859f0e9c82d83ee83db174c1678b3903da139457e8af10ade3dfc3af92e315b513961678b3906620cbc2728a4517d225ec42384ed177e16540f68bd3082e17cc2358b8b0e363d5a272c2cf16720cc442381ed12ea1394276842d09460a542f586030ba62cec3b28bbd082a122c3a484d519b113962e984ed0b2217cc2b78f7f0eca1d7c23584e492eb174c4ba856f262e3dfa423c1ed108e2bf4578906115fd211e0f685d30bd60ccc5f68bd5108e105c14a86030eca1d7c3a48fb70a963c520f6c5d30c7607b457e8aeb12f907b631d81ed06622754275897a93ab13ac4ea4b3b8ba64c7448549d5866225bc20a89d50eca2bee385870315874aac16990ba93ab174c98e886a92fb4c744584847a63a243a0f6c1ed15fa0cc4199897b09da2fb20f6c4e70ba607b457f88458bce15bc7bf875f0e1b3c4c7de41ed86620ccc197897d148e2fac42388450bee164c8d6838d03da3d2a363c10302710bce36382f6859f0b3c17989d515f6242c5f482950ba60c34386931c93ab180c216863b09ce13ac25189d515fa32f45df49d589d6139c2e98ac3116227543b2931c9587174c14a856f15860c348224ac3885a128c30188f50b6221aa167cb3b24362ca459e85d3059e16442f993211f010b3e216921b09462cf45948ac30bfa2cfc1678b16a4370bcc273863a88db46ac8ea42cf891610542f590010ee61c2c3818cb9059e11b27ffc58520a932e62e98cb8997b16c44bd4aeb8eca2bec4eac5910be6139c2358aea85e73ffc2e9842d09aa32f497d89d5082e0bcc2f587490d821c6c3b2921b1f022cf290dd21b05ed275697d842d09aa2f4c59888ff15e24c6418689d51df20c941a68aa305c23bb297dc5d326864bec179cafd11620bcc561534396620a5457853419faa4c143b985450e914cfe2b7933d9efe43163b2875f0e923edc862531984120c2c98c8fcd05dd4bee2e98295167a15bc7bf875f1f6e4bea167c2cf25554cee35582ae997310542458cb90e913c9e79382f69e9b12dc2a7854b1e9a0bda2d8c295091610542f585d3066242f465c85b0a673163439cc739081a3e5a99bc5851f2d4cd689e817ca60b18043138773260a1dc2949c08125254c1e2bd9306a66717a442d512f866e1634105912ea66344f40ba485b8ba61054245864f10b54cbe3a4871b096d4b961d592e48927174c24985fb029605040ca532d8ac2093a995c75f1e263d248d853299efe184c2bb8997062621fa993c58b0c4d0bce18682f2a573174c2b78f7f0eca11ac54c831325714c9647a887f11363ca448587650b2211aa991c46b0e354c862358764a63f174c5578bbd02164b2a98ec30d0c2511ae2f4848b082a1c2c82d846aa637077c1244da9866a02bc6d453198616409298bcf7b21994c569558bbca61f07ec1464b6596ca0fe45c54a77a61e29da989c1c90b9918ae3b9862aa62310b42518f0109162eea987c3f915054c362fa85cca61701140208eeea37b0ad42e64e2f80860104165415182a246f26c8ce6d1c5e06346c842f38c260bcc3af5309881a3fc2983c4cb0c454c163a48f9f21894c0e3608773236144c62a69130a603103486652ff8c0e16547dc52fd8c0e16547ae50dd9562437457e44e59f6e139297dcb311fe22c5a97cc2fb0ad513965d98ff103161392854c48b21514bde6d58e4b031a3a3a2bacf7f0aea2d8a95dc3fb0b0e4aea87cc0f5027a43e2967d13d259d4bd695385349e830fec7a08ff0a35717ac8d552f38b2214d2867c57d03aa433a978cefd0c42)) (q (ReplayFast.packedGroup 6 0x1dc479286b11766279238ac6b115360ccc873871512252a6e3588ab6823b0ccc08e8beb0d622f4c2e98a9a97a71ac45d6833321ce1dc42c285eb052a3c7208ec3330d6212a4176811d17a62fae2e88ffe97a71ac45d641d78496093c0eb8bbf810200d25a7c45f08c6127c1be4b47815e048c6b542a3820e0a8a54dcbad11d624c6186842e8d6325bc49889010666439c3b88f25176612a43588f751262275c793873714791ac6358896f866617ac4b746b18d6224c45d0496f852a3cec4b746b18c7224c40f684910ba617ac19990e70eee190465e86b1170524c631c84a9066617ac4988f7509923c442be8afb24f608247ea87710eee3c94320909311022a6c48e89dd171626e254dc19d15273a3c0c28d40926318e4254893115362d3c98385df11d62d1c5494b8b87fa3f725a7c33311d62e945a790e70eee19047ee8966968f0ccc87387158ee23c9438a4a9b926212a419990e70ee23c9454d93070bbe2a4c849830511d52a6e19990e70ee23c944988639095217ac14a88eb17662a6c5d2848d168d2d3e1fd83fd16912d1e2748b989537439c3bb86410ee23c943ba86f1174a2d5c4e38f27169e44bc51849318c722a6c0f684a909220ccc87387770c82174c2f587730e0617ec17089310bbe4c1c5a34b4f8ae22e2c2a782f69263227478d8930953712a454d85df260e18e45a781ec97170ff42838185077d2d3e19990e70eee19042488b4789fe2cde1fd83fd169d29ce1fe8a72953718e40f684910ba60ccc2f582950c06439c3b987030bf60b8427484a319722a6a575c7770c82463a550c0d71f8528de3bb86410d6127f6184889c93ab162c8ef48398c06174c20b883892e70e84231496f85ee15242a7915e822f045c03c493386d6118a42dc48d09fd211e1d487f6885f17ac2e8842e8fef16ac25b46b187f613fa315c20915d513962f5842e89530c0419990e70ee23c94849442f852a0ccc29e861110b625ba214c30513f908ee03792a8845b08b411d856a823b189408e842f08522f62217c1ed0c4a047426d8333052a17fc2f585d3085216148738773178a105478a874888530ccc51b43c58b1a0f1208ec11d085210bc59a8847163510be2f59067166510a659b8b470ba615bc7bf875f1f6e4ba2132c27f04c9047621689d50c56086c0b98171171605bc7d884e5085e217c42e891b130a2f3401a833b0246122c21483b314a242bc55e811d05c2042c6da8dbd02c63fd4254442f82de05c40b9821b0bd6174c2b7842f1efe1d9436f86ad0e161c0c35887ed154224cc3fa87f7082a122c0918035086a11bc21483b306d6464a358c5d311460b8495644e582de0cfc4e684e512e518ae0f6862b17162fcc0b785d30ade3dfc3b286ad0e1610bc5df86b0885f15bc2e98f7f0eca1c0c38586df02de17ac14c90af178e1054245842f2556042416f82c3058e44142d9898317e2048c29c838308dd2efe3f68aa121d624ca358c5eb0ba621c447e88a302460b8414886b125592e2e26d81ec8c57136c0b78a37178a18ac4c04a378ba63ffa4eac9d51689277e0c28d4c93ab2d0c4e6c5d3108925ee8d9875e92df14f4828485b8ebe15247a4876c90734b247a647ed8ba6431a3cac7651f011d8e103827f04551d662968bea8d5f164c8d646ab87f22382080c101027118ae875870b0c5515d62c885f3258507b60f68af8885f174c96541ed83da174c21685eb0ec618d42ba8301063610bc558890d05c20a4408582af0d561abc26a8bd30c02105c65446af83da15d418d87630c6a10bc55882e10ba60a44180890d02160abc357875909ce42ea217c1ed0aea1d8c31a842f085a13542fe831d06360c042e9834d26521d943af8fb70f2a433455147958bd60b84652442f83da15d418e831b06021d8c27584e7085e1e543f687650bfa17ac2e9861121c614fc4cb887f139a0a4442d47ed8ba61ab43858aaf177e0b84878479583da15d418e831b0ec6174c2c885f3069e0d34994876508d62a644e6896f146e09fc170833b1d9510be3b181ed0aea0c7418d842f09ce174c99487650e06486a217c7630b2a07b42738575063a0c6c2f9842e8aeb07b43b186350ba610b44ef906f12f615d45e98ab10c02105c91784d5121a042c62090dd0e363fc45c545758ec618cc4bd876321ea13b44ea81ed13be084c86b82a1051e41bc10d85eb0ba643cc2ab911b0f2a0ec42ba47958bfa20e43ca87ed218a42b287ac97b03da1d8c4ef90d7054205dc047863321e53b462a98ed0a1e725ec0f689df21ae17247c985749f0f16547c34f9b834e43d22bac5d3226215d2768d16d07d20e7c207497b83da277c83787630c6a10b40b7922f21e62434558897b1716042c7cd90291da22912879c1ed0ec6277c86b85c90b7e139c2e98633080a15d43b290f317c53e6e0b7817320de084c2ca82831f36434416691330491467e18a92bea1c73ca4876889a977f21ac87588f493bf277c3b18635177e10b491784d521c62784558890d22ff042c1878e00a1c745fc5dfc1ed0ec618d40b790e3233e2efc4ef87630ba64ca43b2870323ce486e98a82e1155d479e216922f0b2217cc25d92b92649467e2738762a1c7277c3b1863509ce16543188be5085f4c9421787650dbe43cc98f49dfa1c607b485787630c6a05bc2738bbf03da3dc42b087630c6a10b44ef84d909ce) (ReplayFast.packedGroup 6 0x10d42328bd70b621d5c2ef85cf02de25fc58083411ffd16c60d68bf088cb06b45f890610bbd10d65f88b410bce163419b8f8f0ee218fc2d88910862f0cf456241ad815a06b400b8b00835b12442ef81ad0b9e41cc7c041ad835a2d045eb816f12fe06ac48841ad882e12442ef82a50b9e408c393900d01b21a2c80a81ad262e41f420b90d52182119418b871b0d921b7c33386db086e10d48c2810c8d174c5c20b90d52182119438d86df086e060c0a281b5062e1b2c345475794922c0400b90af16811b9e23c84a28bbf177c2f08bad0dce319c52546e78bbe17845d6884d17e616cc4288bef0dce260427584ed17b22e445e293231fe11b9e2ef8bef109a2fcc2d985e1175a09544288aeb03da12440c5875709462f144ea86e725560b7c29b8a9b02a22c0c882801705860c6c5a14a9b9c920cec58149d582462c0a3abc4e717222f641fd8ff1201e425a373c7570e9e1bdc37392eb178a139c5c88bd907f6425a428c5df109a18cc5f9484d8bbe31ac525858d0bce17845d68aeb03da12444268851054a173c652898113aa189c3b987710eee1c0c7cf86410bf613fc0a580d91f821ae41728017168605bc54d49d593aa2e42652c5df0bc22eb457581ed18d6292c2c691df0356244a635c5df0bc22eb4633cb03002e42bc5a14aeb8bbe17845d68c670bbe2bac5f98c6b1302137c2718bd9172221645e24c6b8bbe2bac5f985e70bc22eb42dc8b03063640bc52590db0ee61dc43858f9f21d62f1426d8a9b95362f62575c5df0c4a2baa633cb03002e2d0a5f5cb05002e2d125e9c5870b1228aa5b5c8c3002e22ba575c63717e52b0e57591a6956f021c0ba49578ec2140a496c3fb0ade13fc3b08f7e90b30eac2c5871890ab3fc408584171e9d20e619491b68f2b00ac017817c8eb319cc34b916e8ea301f4058423d847a454a3a6c3a1008a0144070817a8e930c8c204474782b23d82390c48d208d1c263b390128e0f039c1f146d988323d5a07ec0fd02251a8e07a83188cff0ea439a45b18bae4c722a6c181257914fe013907a8a5718243ac44b18c0a433a158c1c9056110e60269188882b176481d44098afa3c421b6c3050612266a171c331125908361d18408832f06ac39b867f032d065638d87210e923f3c2a682f4802f0b8c0ca8415041a005c2e9863703da12441b684eb08724c74186875f0ed23d24320909509fe0fec4ab4439802e065420a88f686db005c0ca8415082e2ed2171c195082a005c351820c832b174c2f58295096218341068017085a16c40f684a309221c1c2a6853f0a5633647bf84d90eca1d7c3b483b70dbe1c2c3818f490c8210e421a85fb05c60dc436c836d032a124c323891103660ffc283436d86da23da383c5d30c062ada258c707041a005c21685b1094618d42588bc48e0f17ac1068603052a174c3a38709002e1a8c31a90bd0e921c6c866867d13011a8e31a8bc48b6318dc10644b18a9608343018bef0b2217cc23585b10e362604258867d89d62f62249c5f320be4bca1b6c30d05e908361b68415041911be26583bd8af60f5a1b6c5d30bd60a54301836d0e921e54237436d86da10b40f68491002e128c1de80a916da0ff42038cce877b0db40f68491002e10b4251863b19b2132c2a5820d01520ef45ed8f9f096111be0548bf306da07b424885d30bd6180c14a87490e5202a4237918f16d911be14a85d30c0617ac3a3820d06da07b41dec4910ba617ac3a885fb05c21c2405482951572177c193930717b62b0c41c436d802e02a41b68415178d0db62e980a90bd60a5430186a31f021d943af86df0e061d247a48439041a122c95582e3077a153427d851d0a361484667836d18cd0ef62a6843909f63364291852719a631ac1b6c0d906da1e947f2436d861a1c1a106c0a9002e2f1a0cac04f009611ba00bc01709ce1d32056c63703d9005e00b80ad0c7504867929074815b136c3a6401796d618e40f68beb002e2f4a055c07120fd005e2f583fd0ae2124405482951306215442c83310356141c5c9872b0e521c9c3928587074e1bc437b87031e4a19f47fd83bd09260bdc0ca80ad01560db41068121002d2fae274874c97a7174c3a680a90c7207b42488b6d0152132c2bd8bd307af0c9c1eb4bd38bd62e4c55c83fb05c22ece8e384fe96d702a448a474d8e9a0bb45a7c4ed02f12bee7ca8b868e9b02a45ed8afb0e9927fe19789fe8e9b1a8c0f685eb01520a542e9874d0e4e2e4c1fd900c8d4702a431c8bf287e70fcc7e886a295f7174c2f584170c060a5457d853f26792bee20b8ab78e921e5254dcff1172125be14a8fec90a7082c17743dd8ae20f7238ac36106f91ac61fd859a8d130ff42b8859a8d0313fc24688fa8c5f182429685931eb912a627d863a815302a427d86b11f590bc61fa84fe85bb1a240da41d782c60d6a08ec3331ffd02a635886250c7625bc05441178bc2116c22f8379022d02a61998beb0d62244c54d811d0e2a1ac45ec82950666439c3b88f2505ee0bc41e286b109520bb494b8a4b0506137c2608853258a08144c080a909b615fc5e28fb103ae048c340811504eb060c6df40a98bd6439c3ba87730bc2130420e8b9110a64b142a782050d6a1bdc2c28b6b169e0fe408a862f07de075c05483830aa62fbc13a86af03ca0b745e24a9b8d6217ac54d888504122bea54dc33321ce)))) (q (q (q (ReplayFast.packedGroup 6 0x417a660c349193a1a1c8ac8c7519820a948964cc1869232740a380390a5a14c429781df00ee49e4660512d8692327434386850cca051c01c912ca2b31a1c3428665028e00e4155912d821a00243244349869244b4647835718c205148c2918f22b21a1a8c7c0d7231306d4659819122bf038c6105159a25a323c1ab8c6101ae05148af80390c9144b68969159230b0d240c08c0922df4534663512da25a1994298916f181200fc040910d047a31d465582ad06a631840a2810d01e603d47cc8053189545be896865323124614610807d012a087c84b8c75045245ba8c2d185225a1994028808706a631840a2810d01e603d47cc8c4b2317019c0d18130a31303448ac5185854a48ac63a82ad22dd457e02690bd18fd0d261a49131a262323a1a4d15922be30841a48c0900fa44b434790bd18fe43cc0268cc30ca600e40a2818104de1924343865d230a0644659518581660fdc0db4349869214c48868c75217a31fc896868f195645b63f8821f22a5457e896868f217a31fc879866500a245b463a835318c205148af803f00fe3e6407980a119560ab40c1810ca2bf42f463f912d0d1e43cc8b68c751812457c8b7c349195545b60288203225a14c4021922b03ba443415c82a5043e30246558187229604f47c18c4aa2bf08a43f850f3998614c406d80cf01aa323c6108c09014244348798cab18ea087c3f8512da17a44b28acc35318c133061c88cc0a2631664661512d98fe0d54647804d007244b432380d7220944b60a2910586ae318287fc04d0c8d079e610818b03ce1d448ac810c913f30e42e4852d0b6a0b7c11b8c7505920aac44f50f586b2318211bc5c90b6a08dc1639250a1e701fc8f540a180fe02820f3c55b0aca079c34bc27b21c609da0f3cc21196643c403e80c9031643cc32e8697002614b429881f718fe069462582d703cd43c6296853104aa098487850f38a5a14c405891ed04aa43c60fb8c7e85bb035c16e8280a1db032c06b8c1ca1d7014402a827aa1c714b429881fb03e5437602085310a5e021c07c8034a1ab156c2b282729937326c62d8183242a480461950cfa402017433b50c78aca17241a782fea18314bc90b50bd8a5a14c48f750bb8a5a14bc1c84a7182ce05ac7cc49ff93fe29c2859d2751ea5425e29892c0a12731641118c5ca0ff301c65583bb195941f65fe8c59044a315283dc5310a5e01949765075992a31f41128c10a0e70dac23043d187a20df2838c44f2075418e92e8c5ca0c30aac63d505f864a077282dc0dd00f140ee1d08eb2a04714b45f842378a6208dc960500f801a45e27c1c0ff1f05403615482ab1d594016189926a9fff02ac7f6c3a3081d3f5697387a29fa32af448d810b176138be0568e2f20093f360688145030206d27cac1ed17512bde57b87709f2315bc7d2478586220c543c24f898bce174c42689a523a93d7642685fa9eaf106c7d54f4fa0b618421eec73d0dea161c1ee8ffb04fa42ca7a6c41920e13cee031805f095528de51b858b8b16469279ac5910be64b8278ec1fd03dd3c6e0988f909e2b037c724c23b06b538b618f93070b720bfa702c57d0c45350677c8d41030e38126b5c58d0c513296652871f1e45193e30084170bb6193a667c1811a6d20e62be8838997b042c706439387360e4a65cc75f0c2918a63148cb90b4644b265ccf8f0b3a18a2654c5ef23613296185857704121b143b486110b460bd2635c0ad220a07bc0fe82c498cf07741624beb9b423a040c68e3e87670ecc1b44b23964618425d6c0ad053238bc8ec42bf815a0b1415f82ca96eb3dac29b4b239f9a0bd2253c123094d2c86577801716592c5617a85af09652bde7cf91fa95d7005c57b4ad58ad20f8254dc19b1c59292e19f8a0294632b640548b1493ab0cf482849cd964202a457149a59f6e418a206cff1081a4c9a4b3c0a915c1214658880a915a9213624881ec8eaf0ea438c4753a602469a38dc341067a2182380c30913491b2e05488b68d9315fc1f0462d9f1618b235ec48921fd1a2e38087268b530c3482885a9208917862f690668bbf3e247f843f387f6462c3b08f34835b4c5c8c540ad8bc202b41f98baf0bbe173c2f080ad035a28c4572846b867a3ffa1f9c0ad0bc22b940d68a310bbe16cc2b7846b20de41944e386370ac22e94345896706762eac29a838316ea1624057826507f60fca345c5e10bbe173c0b7868a88d7177c05685e10ade173c235896709d61a2e5d0868b16e911ae2f080ad035a28c4591820b15ca177c2b785cf08d61af2345cf7f0ebe3edc36c84ed1731199e7db8f490ea511ae18688ea835b17840568ae5035a02b42f08ae508d62e848578637164613ac2738ba50946259c5cc8331024616c62468fb11c9106b60d68bae88d71784056846b0ebe3edc21a446b8bbe173c7c04435896a0eac5ba41ad815242bc59140ad8bbe273421a80ad0bbe06b43af856f231506b67db84910bbe06b421a85910b9e16cc7c090cd0eca1da4235864109fe0fec5c184e716f911968828536886b11940d685df0b66199c5a290650ac241bc4f385b1086a2f6a333c2ed17d511965f585df0b9e41bc4f390c10ebe3edc0b7846517b516c648a90ed0ebe3edc232cff1172510d683789e720ca087418d821b130642bc526885702e22c1448a92f506760c545e38fb1236906b60d687570bbe) (ReplayFast.packedGroup 6 0x37e00481f10872143406f8a530a4e066c6554a5386ae489a290c8ad01522302286c1f1087200241a8852106ae0d642da85650b921554298852f0a1a11549268eb32462093c03b8c668a1b17242da82c70a1a144663892568a1b14c40ef819b211d10e60f8850d001230a43c58c2706ae0ae62fc8c1e83e314340048c170a22491415c8c650a5e07c406a8bfd249a31b20f8c1f118aa227c62b81c301c20ae48388c690076014402285310a5e294c5fe807f006a03cc07b8c45028610e2529cc57009a315401d852f18be193434d835518b6294c0488c570ac615541f3845524c245046224c5fa0e231a40a7814318b631141018f6d18be0de49304c5f8a5e294e1c0845518d90ae66328c2d05722ff406a924514a6051c0a48c5b0e9a31a2529c1f118aa227c62b81c30076011444f8c5701c20144298852f010e3e0c01a8c4501e610e621c87f185ae317a331cc5f18aa227c62b81c301e601fc06e8c2d0aca17242da8c4505ae08f48c08c5d05960bfc331868d055a1fc4086830914a50ae666387bc83e307c4288924503ce08da0f8c51118ca14c4100922b248e077415282b9185a3184634814918da07c41ed87bc83e300e462e821f0aca15545fe824f01aa061c8a590ff03e2315a630c051008a158c2aa852f07421e2c0b1837d20b60f9a286c50d246903b6076840e8a2b14546304cc787b631b2351c13d0d4532ae65581c0998b336c2348c5299870c2c3084cc18b8e14bc2da838106fa0e8422f4cab808a171c297807500e6017c03681611d6632ac1be4cb39e661cfa655c1170b8e16d41bc845f02b249dc08c43d18a5e0e7c1e84c4b8a5e02041ed908d25292efe02980ff177d14468608c6c8a1b312c00485c70b6a14441cf90c11d66117c636850d033a03b440dc16103811446625800910361444647c399217514460ce85171f6a3acc74f819d0b76171c29785b5191e0df4288848508be12ec28584f08a23158c2aa878b0a2205841f38c9d81ca0702647c5c70b6a01c403a83a1247a117a40dc00910361e2c636481b98ca31a440d80090b76171c2968f7318c60fb46478bbf01fe1214622846916f9323e6348c4b185a2ff40c38c5d0bf20d3462d4c758a12188426b4c4b801203e4625845518ea323c636481b98ca31a402980571842311440d8c62991f03e462584550ac615542978159033a3d84647837d07ce4a7c867906f02e9323e0ce85171f6931d607c8c4b08aa144c6368c6182b206748054c4b9d6601d408d4c3983e6321a32dc65b012900266638509001130862dd85c700a6015c2424c0980a2430a3c4c15d0d1f0e8c2554009801231843c4863b0d1e48d2004c009187205640ce8c088d1f1a3c66347898f12139c2968009187213ac0a88c4b19663084630818f12fd30863c48009187213ac0ac8c0986b231d40e047898f12308466285f9193a323c91a8cc70c6a0d5c1a684d718c232ac1ea8c08991f30846628cc30bf2327464784fd220930866108cc6991f14b45f14c7f81ee3e6246ac52d11a91e2691a863b198e1a3c630878906b231d607691309843002489c8c38981306146044789801230e40ac923c8d1f07540048c390d1e433c604469187aa4552347c1850c4232aa1c9c5b506a2188a1a4c2d323ed079e02890dc83a714b4297839282a70e8c8c140098f12002434881e71812318466381831956054c64780d7069232743478147097631d46629271189603d40e98111085a308263ac78900121a446308cc7030632ac08485c70b6a121c2308c218c4213523c4c509198d1a463488521198d1a460a9869102a6323c1a48c9d1966079c604868f021217242da8c7f21aa09641688ed313d9079e004818118c2061c0f346918ab615942968531243e423c0cd81d184ee07da0a9c00902a630240c090f482a70d640048c61030608f4655400982a6330c1a48c9d028e002462580f503a23024347810d0cd2074c3488cc08d1f0d2464e8531054a0aac1548c75195609040f041d18012312c07a815319860d2464e8147021203540e9810d0556074463a41d380960d2464e814700724202004c15319860d2464e814700721e24334905f0012308402486470d1e43c463a82ab021a004c0e94bbf8a6214bc01f8bbea1e3054c66183490212074611b8599191d0026029800918ea010c7c140098f1219a48788c8f02a6330c82f8053069232740a380390556043400480131f06191c01f868f181208940e850f180a60d2464e8147021208dc63a82ab021a03cc8c58f82a0bf036c06c90f5191d1e260a98cc30d221e24660c0db019e43cc6478c2118fe227e0fd81f184d607c23c4c039069232740a38fc1009a31fc1a48c9d113e0b3463a82ab0f11227e08485c90a5a16d47a882c882a70d2464e8cc118c2054c15481e786a232aa0a9c349021217242da8153059245bc64e889f18ea30242b28555191e0934112887282a73304630916f181244b41a48c9d028e00e4298815303c20b3410f8c7f229643fa0a9ccc118c245bc604912d069232740a380e31842054c65990f103cd054e0718c210692172408485b5058e33046308c9d02a6312c8ac905f21f1054e076815301fe07048e5831b09b605e28acc193196544b60698359191d330666080cb22bd33061a48c9d028e33048c4505f8a5a14c47a88c7f05aa312c07f813100e6)) (q (ReplayFast.packedGroup 6 0x320406f408580120014838878b1885016e00480050f1641c406f920f047a310c00ac009000a1e2c06f81831961001605d8009010a1b940028c8f1996005406f8009010a430466880d90a5e18f461f803924f21a1c02d842d07020f6c1c38c0e80b700140048085024e001406f8009010a430431e8c3f19a2036405d8c8f021a00e43238665199649e43438015030245f48bc81b718a203cc0c59032802b001400480852182037c29686e1181e00543b7913b090210b422a8c5122fa48ea00ac0bb05be1b8415d8005181e037c00480852182334406c810d199600541db815500b63aca0aac009010a430406f842d08aa18f491d86470302194c04b800d0631016e0048085218200143708c0f01760b7c15d810d199600541db80df19a20364298807500ee0de48a3863d2476191c0c086530136087c0ee8c7b04520d3492e401581be002404290c119a20364297838106fa10b422a80750c7a48ec323805b030245f432986eb063231440068015247e025c23383f70709001600480852182037c12880df000a13f405d8009010a4304647810d029a14bc0ad80390c8e016c32986650dd6094c1c0837d085a01c40aa8497228a303224bccc922f200541c44253801202148608c8f01be13f427d80450b76171c1db83db181a060413784bb184a01447c181a7090a13c20adc0df000a13f405d8009010a430491d845502b6094a002c0bb00120214647810d01be053416f852f000a0edc1c0837d085a115403a84970dc20aec32584670dfa48fc61546fd821a053421682df0576192c03a8467246a06046058469247e2fea370c0851896002224bc0092182037c28687bd24a9001600480852182037c1288085001202ec6478005092e1b843728c3a8dc3430437086e588aa3eea370cc3d07da16646098c3101c20dba24bc085001202ec647810d01be053401c86490d0e0e1c24b83db03e1125e00490c1181a16641aa8c00870f037c0c081ba800b043406f814d05be002486080450a5e00142168eb30702018c03a83db24aa0aec323805b0ca61bf42008cc9181a094c0c0809704de1b8461284691f06313a15dc039007600dc74f8bf8821b42f462d400581be053400490c1008a043415d815508021bec37e8c67000a0e1c24b8455187600e402d804924463e0c61144978a5a2e9a1c3c14d0a5a0e1c2668baa870f204c40a805a800b1b5c93c8005070d05562338009218233242348c4f02aa48fa15dc0092182037c128c0c70a1a495403f9294821b053424b870f0d7e043406c838b1991043624b87130e221b9466440bb8012021405d80df185e4304297810d085a11541288ca31942301461984fd01b20f6c01c837d0732327c027864b08d22efc62342518176021400485f9024f312c607410d8012021405d852f07020f6c07bccc7181d02ee04280df0012043407b8181017630ca07bc009010a043407b80df01a200dc6178251024e327a086c009010a04342fc80bb187d094e8a38c3c821b03dc06f8c2f001202140c082510bf2043466542518a5e0e6489d837d099a48a207bc0df185e002404290c10a5a03dc91d825119460434665876f22761204216917d18a1043606f818101a200dc0048531009e49e432386550cca043421691790226453c00682a518f6094c04a410d806e191c33285310a5e3acc1c08077076e025c3ad800d043e04340ee906084a3037c0048085218213f42fc8ca081ef002404280bb88aa3acc03a9146810b02ec2e385b5001232ac1cf8eb308be037c07b818519b632c404281318bf2329a07bcc7f182102ee06f8251029a14bc0048cab073e0df41db85c70b6a3acc22f8c7f0a5a3dac62f8c851822325405d92210ede488c0f382ba8177037c63f8cab0a5e00241cf837d04a216d46428c110a5a3d44529853103e601cc0fb8f6b18be05341db85c71d66117c02280f718c204c403d80bb012e220c7f34c859ed631fc60880df18fe317c128814d0a5e0024655839f06fa0edc2e385b51d66117c022852d006e3214910876f18b6191c329809704de01ec7b680f91f313db60288c289ed731fc60890e301be09440a6852f001232ac1cf837d076e171c2da8eb308be14b401b80d1190a48843b78c5b0c8e194c13781e71851321606f80d1006e0534004804518c201ec04b865321fe321a441c52d009e01247b98c22857700dc324875b0caa087c112826f1ed63062128c5c70b6a0024655839f1d66117c297837d076e31fc60780df01a20aec32980371eda321412890fe857709bc8054251981e15942aa852d246630bc15d924704a232bc63d822911053db66558c7f181e323c66580df0a5e00241cf837d076e171c2da8eb308be3db4805c1e7184d3db606880370a5a14c4137865503e607f46179278991f323c0044cab99b6037c66a80d9001214bc2aa8c7f0ac60f9c1be8399070210b490e814d1956125c3898c11199a00dc769c04f1f8132ae004852f0aaa31fc2b183e706fa0e6403a8caa9d3f2ffc9238c04998f17e46024cab999a119c234923f18a5320606c8cd498ff48d40048c7f07a2037c66a8c43030632c411e923698ff4804633c52d109531860298c7e8e231004388849698bf035c0688c0098b7013c0268c80989333146664c2f829a052c6514a53807600dc5ff450d81b2312221cc039007630ba0f8c52d16d1) (ReplayFast.packedGroup 6 0x213c7d3881c892f18e400f44398b0a1d5a208c01f07330e6440c43f3809640821eec58b1f16426a1eacf211e5a162a1e8c80701521fea00fc01f0032189403380650082010c034806b1032210420883fd100202a440690af0fde0bac1708ea51be60ab431d831f1dcd007e00c8625003e18ea1ccc041007e0114266845d070f148c1f1401f80ce010401f804500d61774268845d08c60f8c20d915a8033007c00c806700ca01a4035860e803318dc4208635109e174400c83868727174449643878f6213b440e8835070b1234496401b883246a200cc18b0b2a019400c8385042e006c1a780bf04ed006e1c2818b0082006c00c8045205e05dc2dc85cb0976118a0bdc31d02f50e160c58381803600640ba43799f96153c58a43539cb20ab473b42bb8b96118a15cc01b003205da137c56f07e5094e74992d51ba1070e0a58df4803f007c0e141e99006005c40741c3905e06de40080171019007e00f81b682b70c8c0ad41bb8ff60b843f3401f80d242bc31a8595042e182c00d8019003a007c03581c31daa09ec13b81f31f0e18dc1a781bb02ee13b40e9c38f208106ee033806b095a01a42ca81c304f606ec175921f0082011427584bb097e15ac2b681d31dde07a4128c80305c21fca0f4c5d7008a0194035840f007e0f8c7bf863f03d21f2c3e483dd0f9d07a60338065008200fc034806b233e1e14957877a83a7010401f88310f9a467c3c941c380ca00640d380be8377019c00d8019247e06942738176836f201441990af0fea0b84148806900ce0bac2e987a31faa06ec0db8041007e33c403380651bda48f40e141b786020c7c18e81b710b9070e0c28dc4837701047ea8df6836f1f542bb8f4e834301f4064865b0ea105ee14192c482bf0104022849908b9056e107857d2235055602a80510ad2157c13d412781c24c3a092c3990e29044612d8280821b3ddc86881ee81ef441c056927281bf10fc22885cc817707b4474407f845e41aa02cc5550725004e02c807f0a52004c03f80df22aa0f5492080bb01ed037e02c80c7021a05840e080df06b2068407b410d81be01fc002836b0b8e16d422d80a103a6336c6668cc5109a2e6a06fc1d500fe016400980c7000a0dac2e385b507aa028c26c802924d2118406f8159064a046206fc1d5002601fc1ea84d9018e028c01485c90b6a171c3de810d00b200141b5853108c2056408c82c5221a043408880cd01bd044664985f9191104361ab805881ef32540668c2880ff01fc05dc35900b101fe02c80132542499c60e80cf19210166009800900b214c405d8c65019e036c60b8c5900fe079c88686628177004c004914d18d901fe01f85310a5e3022009c07f0026034c0648c1d00123164063819b2035004e004810d0026438c1a98c450fe2315a009c10d00fe03240048013113e0d4c60b4013821a03dc05d80a103a6002402c800502220d4c6348c5718c60d7c23483890cf21ba400991fe8223043400483531889043605d800924c502862dd85c70142121207bc0f700fd02ee03f80bb01ef03540048c6501a60d6464840bb874602ec063840e817701fc00480bb01ee149428c8c6c81ef0354004852718c902ee03f80d5001216ec2e380bb090a016c07b40bb801202ec08681250222311428f8c52824b31a428f8cda82230024296852918c611a45e1410d80fe035400480f798ca142c66a40bb8a5a14bc1cb40a187364882042c159038101fe0048bfd010a01fc608408582be058407b407f80122ff4063923c80130344065800924aa038c5fb400980120364042850d0142014444f8cad190601fc298910d18f248048b68c3c80ff036404285310012443463c850d113e320c0e18051007e01fc7cc80f30d1a2efc6278cb700b2031c16b9180810b032c04280bb00120d5406fc2b9184d02ee0658085001200fc063852d074602ec60a90e31836212c0bd8c1f05aa2c0205dc3a3000a032c042805b18460d7c0048531221a306401f80c700a6055c0bd8079183e07ec60d80bb0dba0dcc21684a48177070c34d869303d20b848874085801201fc06380c10506454a02dc52d0a5e2dea00ac6990249002606b80d921da317c648807f24b63252002c00901be016c00280bb18bd001600480050f1600549388c52802b0024002878b002a3044042903b085a45f406f4015977e002406f8085028a00e4002878b002a19a4629804b1f81005608680df010a051401c8009000a40ec216878b18a6012c07a834b022200540d582a51f8219d461b834d194e0aac16a8c7d059a321a086c0df010a051401c805b001200143c5907119820edc81d842d021a0f4462f920f191e05543428687024e49e4605415581be002400290710f1604341e8920f00b6317c04281450375049e3298665201e025a086c05b001200143c59237024d016e00480050f16323c66680df001200143c5810d182203448388cc1010a051401c805b076e0554614826f24f219520aac009000a1e2c0868c11010a40ec21680df008a01447c1917d18a5043611e80e700120f4402d800507420114042810d0e9a05540bd41278012049c0024155808e014c06f850d0012001481d842d0f161a8c629410d81be02140a28009000a41c4298910d0872016c81d842d0f1631c40898669021a1e1c7698ccc824f1e2c66a410d801202ee1e880050f16))) (q (q (ReplayFast.packedGroup 6 0x129e31a831f0f9e18d43e88a7b16b202b40b7829911b2254c569863916ce06ac2f58b710a56129c5ae47d18c6a11bc55c4653863e05c432947cf9eea13247ef8a7a8f9b15ec2be87cd22aa187477f47cd8c3a34f23e5c97308bd1f264ff8333067a27ba3acc03701a63f022a2c5470a8a4cba372c8c70616244a36ed0590f7d00562ce85a70dc9003e18d86dc801b1d6432e80b1001a003c00a419f88f2067c0a847c3831e0b4c09547c181923f8434d47bf8eee439a3dac47509dd1ec626b8cd28cff180433f47a3875a0da234ac5730d291e7e04081748ec7426c379909c8d2b00dc01d876283d700ec026869503d51e6607c81a702e9006600c8a70822f006408b479380324bd23c7c0191e951e2e00c92a6880700642014785803244d23c1c01923351dfe00c906c8ef70064787476f803240623aec0191ff91d6e00c8f548e9b00647ec471580321d721d8c0190761108600c8420806b006401a4079803201e2389c60b0c1205e2388cd2b1dc20eec76f470f844e088c68b46fd9352270c1868878876b023c1da46eb8b8e24cc00246e98c0e4c32372d01109651b8e13c86e28d8f171c2de85c30b6e1b1a316c62d0c251b8627d8f888a53038478a416182c214a207bc15d01ed1b7614c8e2e8d5307b44e6426b8aee330a093c26b024d1a8e2c28bd28d3703243a84699815a421a349c0ad20ed0b1605682c4859702b416542c7815a0b1a2f1c0ad0bc5066e0cd90fa8773153c1dc468d815a4a2220ac5fd0829157e2af8ed08cf318048624137815a04da331c0ad1481196e30092e48cab00f49324653815a467204bc57125b100461078f86800f0eec0058655012e001c008803e8c8f0c5418888a28c7b0c3484a46298bb64402307c5f725c1175e2eb87b48c1b015c02a86588baf210c2eb88208bff06440c98e1482231aa408845df8b6616dc24245d780a20fec6d6805700a2014c2ef83ed0bae39422efc05700a2014c72985d7832614622bac14d029617ea164c0ad059115464268965091a258a294cfb50955037e0ae80df01ed14962b78b0283d709640f5437386be0dca28fc081097605da28ec60b0532475a28ccf051b560fb4784450d874645d2285c039006e33aa167c5870dee0fe416742d98d6a17ac170857505b1130612e825b1d8512666cd8d8b04b236aa24bc3fd1fc63edc392885a838b0a0c8688271038a1a9a236c0190b8a3f647dc4431805a00c40be441187fa25d21e8c6c51f9e1c7c3b584b70a8218521ccc21704e5071e2be8249049e071c0ef43818032014c7f4406b85a630da034cdad04c23b1201fc03d077640e200ecd531bb609846f14019807e006400e806900d6212215cc56907c909460c881931c1d01ae0f792cc80cf042c2488e0c807f00fc42b40658c021542021c3ab0bbd01066f18d23030239b201fc04100d60e6400c806700ca00fc021806910020bac15c828d04a20c7c3e887ef04fe0b847648e9d0452347a15cc801015201ac2be83292236084c406404180822004128c0a9101906de2bf83e480d701ac427415f855a0aac696411d852644ba035c06b0ba200640af87df023a1f6a0afc38100d70ae41e88019008206dc0af87d9062201aa0afc2b907a201040db841105720f44020815f036f09442b7858500321efc3e187cd0f8217bc19e85d7036e4142208c251105e1044812406b84a2006403587e10fd21764218406b8032019c032806900d6175c30987650d5a10c43ed87d90fda1e0a218c61308231d7c7898fa910010f4601f804304260c748f1439980321f8a1c0c251070220243fc85d708d50e062b7833703760c3412887930b0a175c82a878e83770cdc0dd425184a218347d642b983d22062128c39903d325ec84d41bb841635aa0bdc30b0c5101060208043015a0c6c79b40458b0a0cfc82a401f80961a8a00cc01f12f6006200fc045003e15dc85f415f80ce0194034806b0f09007e00f801902be1f340bd880901521ff20afc04502be42bc0bd87c10efe42b43b286ad0fda1f0a0dbc3130efd057e4068019015220020adc5850ade4742022c84f008a007c40c882f02b61fbc00c806700ca01a40358801036e0b8410b8e2d107a18e420b8f8882b742bc0db4045808a057c0338069100206dc857815b05d61fbc3e882e10f32010401f8093021633c20afc01f105d011600f88310ba600642f383b70bfe019c020803f008a01a440181e9215e1fcc17582510376057c6988cf1180610c4219846c8377007c033806b095a1364985415f803e20c40f490af04a201a403382eb0fe6010402281bb02be01040228eef0776148c77841bb803e20c40f490af04a201a403382eb0fe606ec1dd80410f3e14746f941bb808201140afc79f1bdd007e24b81bb101a007c0af84c107021044652883a82bf0e0420885790932173c05681bb07a21d7c789801f02be0ae21e8cf290c220c2c3f242b980320ae4800883485730f4400c41bb8572006424c80ad0b9e16e420883810af2179c00f8041008a40bc18086110eca1d7c3818f131076130422e84870bf64c9c0dd42b9803e12bc28584e30571129613b8f7704e1126600f8499094a125c41d850b80323d3441a4497892e213a24cc041008a106c24c8460894b0104022841d0982118a1c0c01f094a1f440bd838109be006440580a90ffd129600c84970822) (ReplayFast.packedGroup 6 0xe3c1b384628293052409e8e1690cf04fc0a68dbc90c706340c88db890c314c42e481dd059103f60a280fd1f9921760c78d5690af096412e8d508273120409c48558c0e1824279484f8aaa158c1f246c7809a01246bb46bb88fa1b1a172c1fb03dd01ae09e82d300d61aec17246e1882e1b8219ec84f126e0cf4492484f8682292a425c5f7090921261fd8aca801b096c0064717891a1c5c36c4545882e151498248418532231a3c6c5d1070917ae14c88c7108221243c688410c6e212c27688b309d624242e885eb0b7e0a3c42788df11ba10648d5484f8ba215bc427904f07061bcc42a88f28de70fec2c383ab07de1bcc7c048558ba2473c480484f8ade174448191cf11f1212e459832f1119212631a8912908b3dd431d484191660ccc48a47918ba221123c6c8410f1a1e4419c8843866222e23c8c871066621823c6c8410f221e34421863510dd210e1988635116d1e463c8863710d51e46198863711611e3642082a50f1a17443c8886709ce21a48e288648f231744246892d10c91e36198878d0f22174442188ad0bd212342e88f810eca1da4381864110b617ec28083ff029647da421c4e7115e471445448418532218c452833f119618dc31a88c51192174442088c1091a24b445e484189ce230c8e288bc876705f41d980348fa31f442c5483d87623e4a236c5c908d905ee104817a90773d247898295066632a241ac0ad237920ce2dc85cb08b520c601c814724f120be0a4814d029e3712410c44309a90236043808d04ed0006025866f01660004322481d80e62ab235ed33721921af240cc5f11171202e2c287388fb31f644054815839607ca409c8a711b20ccc45d480f865e22e2406c07502321f2a3ffc3fd0ffd202e3ef89b48fdf041c3f748099f3e3c8a403c1c903c1201608385cd0fdf41740be470f8e1e1fba36ac5890b0e289a262c4c51a1a3a040c38dc8898b1b540c184c490070fe451246ab8d56234217bc29504120bda400c33d11191ffe1fc89be8ffb241c4618333115d1fee02580f505a640823fcc3030612228c19988928feb011418189fc8fe708a402247f180e201dc146441188222c341fd8b088fdf3aa41128d388fdb089469d4065861201923f4c5590aa643aa3f3c7e713da0d0449747e7867a0cfc48f47df93160cf44ce47d98fb21f7a3f2c03d007600dc68a47e3866a2b241a089348fc32864491833f14010b8e19982e2866b0cdc1978335128115e693a927702f90196104857900c91f7e4d3832f131d1f6619b833313111f562a085a1096d1f463bb86411e7913962ec830709c91b566678df8808b220402289e513461f444f380a913620c7c2c286d513ae46943b88f9f1e4626e47ba90cd138d1b5602289e50c7227744d187d113ce1f5448e81ab21be1ddc32086d50a0501164d187d113ce02a42e889b10fb2275c0b7804512391f6e14d81dc8fb3268c3e889e70bde174478f47d593461f444f380a902de26c23e8c7d10c6e27723e8c63513ca17443e889cf1382139c8e289d68fa318d44f285d1091a24b44e047618b32216a211c4230dd11bbe28187610c291b561fd89c0857f173422d836b000908ae15f80ad00e6080493982c6840f0c3c4da41cf8c7208ac31a8ab90fa20edc0e78635215e3f7c83784d3040e28fc5238497147614745274207840e278c4ed849713a614744f442078b1215c413f820717aa241c1fe859b0e7a1bbc57d420787521b5410347d18fa208ac31a8ab88fa30c7c10d863520de2db47ba868c8f9f174c7ae473383563f4c25a46ed8daa2d9c1fd8b548dab0ff41fc8b8c8d3f084c79c4653854a0b84329869f1a5e342416b81831a0247c4678469f830e06146e28e7923e20b5c70846539a360614731464f9a66061473d45078552060c73d44c59b92061467a42cd85c217ac2fd422b854a073c31a9023063e181411582130afa2f6c58282e1098a2db42838baf0c7217741dc8be716760b3452683fd092e2f1c5f8841b0bee1734203915105623ae40ff8ecd1e72096c3de8d9e8a0f18e426281cf085a08ac2be831f09a6141a262c6350baa073c5ed831f1eea18e45d7884d122a21545c943b98afa084c18f8f75234508ae0e7863517b60ee4115829105c217ac31a831f122a0c3c2628915054a2ebc085864f186a1b5464c44c58ae618d418f86391eea2f9c5b683fd0752024c96e90a10dd90ee631a89e6840f15cc30082070b1209fc2cd873d1f3e1fdc39941cf839e18d418f83b9098a20e47ba927b122a279c18792d316d9131618f83b9098a176e2be8507a4de188a262c635175e18d418f83b9039e279c152922f22fe24521dcc4c5099218d41dc84cb039e0c7c30e850702de25b45738b3b14660cec519896d17522d641fe817316f2031420390e48a0f2ea45ac83fd11e22724049830f24f6129e2038d388773132c31a8b6d098a07b442681cf045617ac17085db07fa2eca115c6351609073e3e784a70c6a18e47ca83fd0ae20ee454a90af1466194c47885890fa2073c4e48093040e09fc34f822a877318d448a87d1094e18e43e786351f2a0ff442683b9133613fc39586f11e7e2a2a1dcc4a70c721f3c31a8f9507fa21340b790af0ca6073c4f3809307721cac28381ab13050ee62b886f10d3a1c8c1df8547077229323e8c2130c6a0c7c7b88ab88f9f18d42648fdf1571)) (q (ReplayFast.packedGroup 6 0xaac8b349c99b9a061c687496d80722ad2371c35315691aae0c1818519f106de01484470a3606dc21d8449089618c4319863504f21aac1aa89c90afe1b8c83782c3046e0e72371c57f0c62181c4b692c71fda0f92355c0290a3627b431a8631036e10ec22486070d56153412485cd05621b8c14e835b22d2018c7fa89c90afe1e0a4f6c07722ed272628d875c9187001461d8c33029619520e4cbef17c615bc7e48614836f00a431084470876112428d86070c62072403b83a3064a0d3c37189ed036e1d720e4c0290a3644dc3188029088e181c461857f07ca0d3c21d84490ac617342b4857f0a36093441a81c922ee077a461c0290a3618843aec4bb09ad0ed61da897e8d4b037c15b8a248a4f34140c08dbe8983226c4868307118910fe73a85991d310af6260849885031924352828104b209746bb41618a4e0582159c1811a8d075e04e809f0749020e0fd88148053143c04182791fda18c430381d708a210fc227815d139212ac8208077118600a4159835b02c213ac3ae42b3857a0acc06f85550aca092a014c1190dc600a412491630aad230e28781d702ba272482082791fda0d6446184f11ec203e425f906f0f3e286c51dcbe3122225fc3e081ab1d31230e28780830812075c3e5c4eb02ba272482089e883af143c04188c30f96410c8b481d709551f2e28787cb143f06740b047cb9186143c04182791fda0d6c0b184ab00ee0e8432b8a1f09e210743e580ad05d5287e15d90d709d601dc0408a1f0aae05f43e59163005e02b40ef48c38a1e020c1ac863305060a24461904320824b341c7803303dd230e4e38607118613c425f8657144f08bc11f856a918713ac20489e8916b0e544df88b48ebb38144f446ab8aaa15941274657812a24422abc3a5014515362ab909881f7154c996409581f602546e840fba57e06140c18cfc812b153468840838c0e143c31882791fda020c228844f02ba12ac03b8325023200a407d85550ac60f84051834f0eb9020e04a8247046a271c31985330c62195c0414533a08614ca32bc5dd0e920e72041c9c70c66181c04a82350a1e09e41238083014615ac1d789e88b9f230c32b4095865202521cec607020e44f499a84eb02e90e5635583fd07f6233204ac50f0c6218cc1a8834d069e49c404a4243873a0e5204ac31d04f20dbc00880952086090c2758c8d03a5090e21881d2812b09e41b789c71fda181c1218179097e286c04a82318462421204ac42d043e1f0474c837512fe02541dac1ab17c5090e13c89c71fda0c0430384eb0862173c11882430ad64cd41da8105138311341f145cf84f23fb44f68a1b138e09e47f685cf020e05f401581f71381173e24385cf17de2f8c3e08feb0c2528960ae9026869305041a44a1f8102497a299c607259a41047b38532943715fc1f349ff830233a24fec47520811416395850485af295c1fd8a5e848b38dc77282d71d6d08ce122823293f327c41fd89f693db155c96f4989828a26224f4cbef0ade17445e18bd7239e2e3a4f2d2ef0b3526260a5898884af05140a58df28443088412b81a086a70d4c6e08dc5054e371a01cc9e5007237f41558ea893cf055c91f498f931e37324f2c03905520a9c6eb49dd93f2275e13f8044931f39ec1558e5e80733a946f982ad1dcd00de01c803d006e33da371c1df22a2263a069c5230dc5034606980d0933f063c0c68da690df031c1b788f2809f013c43746578cae36c40a08dc48fff1ffc4cf489f809e012c727436794ee0fec53940dba0860d9a069c0d7113d034644f80db01a6343a04ac8f311260254068403b807200ec01b8cec938327045f149cfa0fa0112360c2491802322c3f98c6e85b30b6436049cd84020baa4e4c39d2011271e2da86ea93832c044df83fb171d26fe4df8eeb1c8e0b5476049bf937e38ec1688e26937f0b4c16b8eb893730b4c16b8eba857716e415d49b58ab22b524d8c52f1fdd0d2e3f8881d0955044e1a5811292e7012c4b949a79ade17fc723497581b23f924a9c04b12e9218e06b88629107220c431411392a6044a461c1451185220e06d88829347201c0f0898f8a6217324a8c95107fa25e24c5c049063126262cc8dde92f7166473443759c7637cc8be8d3281a3052c068431980760dd2068ce211bae345c02580f501a20c6204ac2ab012925d6027804d1c4925ce02680491ac525b692881ff2626077a4a0c04b1281254e4a98e1b055a38da1a9c35305520aac72d495385520aac70e494f9b3a063c6b3481787fa0fec40b4937834a121200fc01f126e25060248d60926f00e492941c3905e070a499c4fd19f524be701818f1b751f0659b8be28caf051c0a2813d1c2102560a581130cd2195c3e0809500fa45f46b747c1803e340a003c7c1000e35623e0c7c107f60ff489f491d9b9a37146d88ceb1b96050400342e385c628421b3c3672081227e44f80d101b2349a44fcd0701aa39c2064c89f1af2032468348f391e6033c48e492587fa0fec4a748e991d23602067c0d5019e337248ecd0f01923602479c0d101b2032c67248e98bfe3a32461c14b027e36d206ec05101ba01e2431d121223e365a42ec86310ba353a44fc0d101963382449cdcd1b7606346ad4149828a0522401ca1b1006287a441c0cd1b01220668182271c8521be0248d6c90d708940224869819a034c66e4367a092) (ReplayFast.packedGroup 6 0x1a1e00c83f50602121c3c986870c6a27f40e4c3b503911e4e39d89fd12211cee00c86878d0e18ea354c0190d0e18ec4fe897e8d2f3d0c7de4687863e05e2316c59904a114ce2c2862c8387059c2994145828a070a17bc33105ed16a609f87c28abf021c3cc45238ab61a5a286c14510cd033e06c80ce8223148c286404d809a044206ac3390b5100fe06a803e88e717647a743a18bee1e4a128cd9104a235940c78d7886f722640bc4019869a00620dac877015221d2096c4ed0c75034e3548f948033069c1a8801902ba13b439d401989d200642768788803300644e3847708362264276863b0c0a0c9c402401988ee006430d85e2803311d444b844d0316034c029812d01fe11cc00c84ad02fa0e8404083e306960e5466b8e9904ae06d4343837b246a17342f587ee86f73c0c70188311dd5034e0558475112e062c276863b0c0a187c18f8329086219dc069837b006e013c2e7844d06963f0c21f40d381a6157c96748b583aa3dba44cc60b2195225e7ff841b080e3fb402e89c709da11dc3c4863b08c6225c30283bd1559006630582f90032173244bc60b05f200647b7488385a60b44714486f84b6347212bc98904ad0ace1598e0890d302a457948638b32352a087c145021d20d64bd8e7a903f052c09f8e3c82c3294c2cc81608dab07fc36a47dba2a602523e5ce011bee0a9c6ec47898c3618ea39dc63b064e3d821a5c0fd0b320d2c21f47059c0e356c4c58dd68dd71cec2cd46db8ae6011206fcc97192a037a36ac7db03c51b364eb8a428d6f03e40be46858d0a34aa352cb3d060a2ac2227c56f0e09032622780c8836f06dc73846859db21fcc75146839b46063472146579e1217fc6d6453382d6146e14f80348933060c705424384863a32228c3af09e1113e06b8868889b218c44141279dc2049c0668dac824f049c77042bd88a21a92130c2bd0932098476e443d831e06446b4443b887a112421d8447109e173221ec9c713810e1e74c834b9c1606046a542b99c32064c6c242439a7e060470141619db2293c73a411382c2044c67781851bc105867358d07030e370a093ce531de23b146d6800d82820032089c1810306348206dc5590571034e81d856280530f8c016837e800f292c31b8007005209e433b400781a6036c0b08007015a0a9401486070a1e18c431984f104f227b42638fed07c645ec938836f089e0e8482486eb143e12ac14d88150276058c0ee827b0696049a069c11302ba18dc255904301b6112c06981611475044e31b811301b612ec27841b9805625f2089c0db0226001c0568463083a13c2089c9ed000e00a41d084ab02c61f6c003831b0742036c646837c81b7036c0dc844f0896044c1f141b981b606e450f82430a360e1a121c0db0372287c2f9852d000e09e47f683e30876131c3499041086249f20dcc63704f23fb406d81b907c6131c53b41b9874245a413c8fed0052001c06d89ed0956058c3ed834f02ae04ec1b58005087a111c12180ad054a181c31886eb106a2054093c91112a6034407e843f007616643268a41137e47d206dc63701b618d43e540db8c6e036a07eca731ce9036e003812701a6062c152842d09d6036c31a84d7012a0e5407e85eb058e058c255904309ae195a07ece031d1a03f469f40db89d618cc3188007024e034c0148c75069a0d3c05680db0636271c27589ed04f202b4938836f073a47cc36a81f5116a10fc7fb8a730a4e0af44dc8803131a28045018a0919a60192093c9ed00520d5c1a887da8227148c3c44007a3c2001a00fc9ed2539001e00388970c6e09e47f686350a6600a4303863109e2131c4e383e3089a287c32b82f90659001e4f388990316225c31b89ed0c6a14cc21680290c6213ac0dc86b7089210ec223929d13da181c13c8fed109e1734826835b069609542e786070c4a244482092cd24fa049c4d888f305da007c0da86830d0a1b343328345022633d40038e02803f23cc2e7891d06a6007a35bc0290a6618d431b88970316226431884eb037209e47f683e306e3287c48841b984f23fb44f683b7085a181c3128095098a112421d844706de21bc01b884f0b9a41344f49043208212ac93e813b02c60d74218835b05da0d2c12a83450d9e1b3435b86db0d0629ec0dc881f00720dd4355837122ce390240fc3fb103e191253dc9410c9129de31a89e8943f412482048998c6218dc13c8fed005218d419685330c0e2264224843b088e213c8654899938e46fc1f148978c6e287a299c6370c6a1d74299863501a600a42438a1f012a0e5453b835b1ef200e444b889b113229ec4504aad8fde113253dc5d1208d29de0b184ab2086195a299c6350eba271c0148635065a18cc30382fb0a6613c425f904a8a670cb417d84eb0b0214cc4f449ff93fe357a539cd2b030237aa2b1c5550ac60f82538c5550ac60fa23edc7db058d1bae37589c08fb71f6c1614a539d323bfc0c28d4a949f061469546978aca1a5a130c2611d69292e31b84a2801b0b5400640298c6e00a2523c15d228d013e025804e805300a42514a419be6060469941b79a4e06046f341a19a9606846d640298052146c0db8279228a131c2688a410a5a27a2520c0290a3609e40db9145098e0f2c2bf86330892181c3188a3f9ec64b3a512c56f00351ae60099223000a3f0432a88c30d7232d463b8c9f189a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bc14491450d3d28ee0b7886e93ab17644ea4a2d95e22b3a301c2930baa06563018194944b0ca420448d18b76234250fd1cf166127fe2c291d093d32fb45128b8c93cf0acc74a49e1a53a0d6a136c26d065219da1dcd0d7077241bc8a84857864638123b5cfcf0ed643ba11ec23d01ce3dd48a240cd9062060442b400d819a003205ccf77017126de2b79102932f12445b949918a1a05246e749658b6a171c8398004909f00141b5884e92a34874634491d9cfe37441558e6091a316d42e485c7057d228e2468b72914308040ed488f891a2a5a43fc35309fa00e20afccf302be344a438c48d163d204e7058ef105523bfa3fcc491091a2a323fac00506d629c2107c20f24111fce02580491ae11fb67578ef50fe634fa3f1c33b0fc51f5612c920a8f1f13bc0b2852f0a621e3c27b46a591ea234421c88fe8a4310848448034896312c435285208e8b0a0c817835b0562092235bc0810d6d05960b2899109dd05960b2886e8dab07b45d246a589620c4c18a899685731f5415c92f689831304352866f89820c341898a6c8cc30d54162452191360c4443f44b193c224341878ab0887f17641498b2284db3dd420480a6845b08b436a414f8da61982001c143029d000633780010c8a1974001911c838f09b40e3414f829e3842065c0cb1ce6360c73e8e17001a3992114c2291d561fb476b4317862e36ba1d9c0fb147d05960b284ee862f36b427e8d8486070eac8e941e5919222841818884839b01d44ff416582ca18ec18b81cd13220ecc1aa892703ca0ef47af843e83cb249c93d81e487674a9404a89651f75073618b863b02ca20e47dd8355039a10fc49341cd90723eec04a826d22ca073218bc991062e18ec0b283b3124e0d5425883bd24f624540da89e7091a1482344c33f06722292258c9270fea231a1d9c3170c7605941d983bd080d0ece95289e9080e15ec1f4839f0476103a18bc63b02ca381413685b906aa435c25f88c7062e25ec27b81a7122a0ecc258919704e10ece19b888c862f059431d835504da45940e381cda2e201d4175416d8f3e09220b2c9910c7605b40b2835b22a6098c49381cd03cb079452942638af64a1a0f2c411123a123418484fd13a626ec3e889b6839b18ec0b6816506b609f44bd8927039a4c1c0f28914839b02b446381cd0ff2287a0f2c585234e1dd440987230d11073646588870606228a0b2c16d097e18ec3048e050afa20e413685b30b7248bc1ad897b21ae09f4145828309ee06940b2875b039a025411791450ad63d942c185970a7207944478317111e098c19b83fb1631073637386a307f61d120b6c63b13d20d6c0b692a5080e47e42bd839f07d105b627b816902da05bc31d835b01de09f44f483f50c1238142be8839050616dc2dc8f59080e47e41cf83e9076608bc11c81cd0ad607942c1826312a23c2c4478317968a0cbc582426384c6223c19b831684c7439c3ba86a10e46166c2a18263111d1d1646387ef234e1dd4391859b0a861d14459471b911a1c6c4384a1f90ee0ccc43a4a178bda17bc4564a0995263be2501c56f0ae62212500c91b0c8e221a4ffc06d081d27a61d7840689330c1458d443fa22e10fc2cc849893cf353411391151ce527062bd837f07d108a64e08d2904523a824e0c22704463462065c9c101ae032c6cc49c19ce603346c147e1831e06446b842e385c61f824d8c491091a28b2438c871067622e248ec91d030a3a6a4c8c16f09ed263601581dc93130e7c1cd836892fb0c544c8489586160c4444a46cb8d9623224bdcf0b1e1213f4747488f949a28340548a148853223c2148a1692cb3dd420344699c323a542348e9a92a712441ea468b8d1613fa4a8c84d091a2e7a493cf011d1613f477f4211842200d2491c0f92661247693d8d4c918b249c4908017124522c600283190caa31da293c5271c31225e4ff8d8490df2f9c59c80a915f11b2e365891a90cf2d9c04989e290cb243c45880a91189215e42b825904ba337a42bc86f19c520c642b8ddd04b6355a3f7c8f11196005c45c47d58faa063c0c68daa8fab392c0c88d728f33179c2ea90df05c2429a3bccfcf0ef11e4e30a87d50c251cee7d08fa30c251ae67898f3088f326943924269a00609a2224c595042e020c13d42578936127493a41c98ade3efa00cc34f089216d400c8621000a00f42dd85c70b9217041a683510392491489c825708f204b431d84e718ea05e426a8475076e0c6c86b842d13461ae20e4c0190c4211242968301090e0fd409681c88d373ccc34d46e791ce22f405488a8809b3b040268da68d7f0604692438986be0e22354ccff030236ca343c6bf071107260e4891088930064310863b09da139c23880190c4218ec2fa84d508920dea32bc5390b2d118e002836b22e229c420342bd81fe43da00cc2bd000a0dac2e385550b6a00641a8868709ce18ec0ea832723c2118c32b468780320af42b28687138e478483281788d0f0af47ff9238857b0af400c84e70c761e24193831f0d0d0a8e23b82a31edd1a1e30484771ede041c815465781561a1c80d8fff0dce195a343d1071ffe02ac27384870f8619dc9438951070e1e6215ec68700320d44354873b0c0e17d43c987ef057a0d2c040913302ee03fc32b47ef81561aa400c83510d0e1b9c80d86578c5a195a3e1c1ed12c91e664388a3710c9) (ReplayFast.packedGroup 6 0x6046a64489891213ec2518cbd16f22c4418293371e021ddc1a786410ec23b8a085c48b0216124a244c4891145042e33e8b551692175408586bc8cfb13ec20384a30cfa0ff43b293370eee190442d4765963a1234385c3051df919f627d84070c420ff427d84a30c52228c78644a982de2e0a249c01b095219f42498a7f153e2a7427585d10e161bcc1c19040892719f4254801b09262a24275885f1551124e00d878d09251c2e4478392892719f4254801b150e13ac54085e90ba2123420c8f810eca1c2c249467d8cfa2f14254867d16fa1fdc856875f1f6e47ea3fbc4eb176919f625487f710a6006c42f867c8c531224314485f87f61c5a429c01b0fee42b43b4864110530fec42d47f7972212a43fb801b215a1d943af8fb70e160c4c2ec84eb170610548928809870641045a047f782de42b43af8fb724322e0a390c5d10e4112a6254801a8ef30cdc3bc88528d1748645c346298d1618a23f5c30516810b362ea82cc8e7329a400b8a5a8e6321a45994719861a25f21b6c6211a95081e1b68206802b005485c46a5862a0112214c42906260c344f745a58c8e16945374647861e0c1418989b28be320243b8459391c2191c189899a8a83097407e44b79bee39fc0c08d3489170c0c31c801a814734b48b08e7680370c0c31b82950606028c0b7801b20ca42bc10285930be212dc18a848b0ade3e942a089d289170c542458f4d138917c68328205215e17c425bc6a5075612dc4e88bcd147215cc8d387750ee2196c7cf87f6896f0eac20c84b70e3e1ddc99b8bf28d4b1fac5bf45f1a15e3da4351856f21de1d7c7db85f107561fdc39845f1a1de1d7c78990af17264cdc2f845938d4a1ce45ec831513b6222c4e5401b86060a540b780a31052006c36c885f0756161c47087190b25238655e830f13d5217e544830f13851b6618a83130ade266c7d2899280370c0c14a80a302de20a400d8bc50db21cec5e346d9a1de1d7c78991a71701006e00d8bf3266e1dc47cf86d91721006e2b790ef00361d7c7899337172520a6352882513b20c3c5544825862a0c4c4ca46a597b61a945ec47eb90162e5239ccb85062a26f22c9ca9f061e2742245cb7f062a26ea227c59304ed028e0de821320de0c7486b893101461d14141835b075b0ac43a540a3837a41bc18e893121ae16e40b5821b02ce05bc284850f0a26028c1d688e11ef90eb60b783ad176a2f142e8856f1efe243c3af8b8125c62e7a1d6d0d7051e05ac0b3816f1ed241bc1d681c3089e1a8c245873910bd122e2e8856f20ae473c412444f90521fac085848a875b41bc18e893121ae1724147821b004e0eb441e83a50b060dac7b4844f0e72444c47f8fd109162ec2227c8f517c22aac88c844f174523d647a8bd891c3484429040a38b7e05ac10d80a3012a48bc7b0883300e641240f7853911c22432498c28b1c91243e5da85f1178924365db8bcb179217c62b785f10ba23e942358ad691ff15bc8e78b9291eb15bc93583131549238635188e1083223d41d48fc70e321c7c3b48abb215a2fd247acb5114f22dc45b783130e75238635188e10ae22f7c553900517b923865af8b6114ea2874566856f0bda0c4c4ea419595d2005c5cb4065875201941848194913710c48d748658e3e1ddc2c5477f802e2b62245c48b266631048838cd8852b0c0c31c82948b3f02a452b41958b3e06522d6cb21173916961828309133106562d585a50b5a065229ec0a9159510be00b8a10852b0c0c31b8303052a137c2178bcd165e2ee42b7830d0ba21842217c53d0ade10bc5938fa5162510be186842f0e7624c4574442f861a10bc56b45f18ade28847d28a348a7b2cb40548aee852b0c0c432829511c22fca14ac53d168a14f42f882950ba20c34309889b0ebe3edc3b285fd08324a3229ec5f10a7a17443bf8b1891c302a45a1489b89be2f6a445d001107747043b8453d852a0c3441d83330a7a32e2432cb03160a219455f90010ee23e7c36c84df1581219618685850e7221944db900090cb137c56c477f8ade46ea352c56f0b0a49aa33cc313061a299a181c3030c6a0ee4470890d060613ac47f856f11ea150620c85d123910ee61dc863506051056308854109690ee60f68ba5082a2fa420a83b902de219220ac303077205bc29685f31e6a152c20a8be48a9741943bf8692882b15bc2e88679215a1d7c7db8bcf1776106425b86d90a962a0c20a8ada87732f9435285d10ade222c18683b8911715bc2e883b90ade17445e786118c221d7c7db84b50966153c2d78b2290cb15bc2e88bd1177a473c5c446a589d60c0a197c1ed15210b6659e8ab1148a2bf45f48a63065e0b644b7467995322a8c8e78a828cdf15fc11983e487732ca450f8b1686070ee4181890f0cf205bc18f80bb1eea1a92181c3b90cde23fc1818679121e23d48579339111519be0b7867886070ee447a866f02de23fc20c890f060623820cac195096d19be1dc890d0ade19ba33cc3b910c919be1dc890f11ea243444d866f0bb217b44ff43b990de0ee40e7886f07722f0433c816f13d22f5220ac5f1082919e61dc886f0cf241bc559467990de0ee45f68bc10bb205bc5ea841915fe17c41488679215927a65f689e3062a27a251dc41f21110ee65dd86d5147618ec4378585063e3dd45e784191f2e1dc47cf8fc716c50c8e1918f750772)) (q (ReplayFast.packedGroup 6 0x85c1ae828f0b7e24dc3c58365010615ac4b98583007e26fc3f683430d9e1b44339865f025635bc3a88d02807f179c31387730ee21ab433d803f061e194c3ff403f8baa0abc0c4803f0bf23bea182c10b0d16106c1aa81a509c610c4182852d0b760e4449b43058f2a106c2038805266a17942fb85831eee165c1418305137e2c02182c6ed08221ce4313829301521dc47cf8f2505ea153c10484b51341047608584e3033a069c0d282a706aa101c479841b085a119c2e784c5055611840518323043607840928353046600ec027870b0f1a192a051c68b0dda179c1aa810b08ce062c3ca841101460c1408e828322ae16a2153c4070d160d6c16f8f5f05561bb42ea85e706d2121c15385fa86d3101c1ad8f5f0556042c20d8461024a212c3e042ab8ce21aac4e440a38dda028c20842a78e1a1d3a051c5e7060a047440140398216138c3458765033a042c271868b0c76181430c8f75007211dc3da8471213e026405183cb22a607541418a27100a165c10d813d83de1962051c10b09c606740d3868b0c76181430c8f7500723ffc238809906aa427c0558477245e0694233818b098a213c7b780a304360bf40ef91e304660a3412a85a881471a2c31d86190c0a213c4024099a13e278201cc10b09c61a2c31d8f75245e186404c835500fe00e41e19165079a47e4031839b0146086c0b3816b006a1dec1b440a3833a1e540ef83530466028c2fc870a80ff1814040915303aa0a0c03f85970bee041c0be821b21ae1e2c2e5893680730d5408584e30d1618ec7ba922f033a00e410d813d225608ce1a98183030a33c41538cec827b0d54051813d03da0b845714039833a042c271868b0c763dd49178355034e1e54069813d060a00e47958289046607bc32983fb157d08ce28386ab1b9900e68ab8739007104f61aa80a322560aaa04cc10b09c61a2c31d8f75245e18740d281a7033a0d6c09e821b02ce05ac11d82330ef60ec401a83eb0cee122404c43eb8d36435a04cc63b06b60edc23384c502261a7c1f288a106c2212c5f1809907670c3c0224099813219c2119c06100be0baa09ec19d06b6042c271813d040f07348b282ea827b1e540ce835b0216138c345863b1eea48bc30c8605034a069c103808107b60f2c0be80d304763d4c0e2813d03aa0c142a68106827b087c082844d0c0a02dc83181071eb617dc027859703ee08cc6ea813d08323bd42868758827b013c29e84fd1d02384c6e3813d0eb1081e0d3819d06b60b7c08584e30d1618ec7ba922f0c32187430284c5109e01f418280d307d60f1c10383b30a9b17dc5a04207861e0c1410389ab0dc226b21f5c30f060a0f9406d83eb0a9a09dc3ef820680fb067408584e30d1618ec7ba922f022613140d3844d034a119c0c580d30ce21e346858d7d1c26371c03e825d196602c204cc78d1a1635f472d8e8500fa026412e86508f1b13f438547658c4218ea39cc305061e1ce23b0cda11c7e003475e4759a4161f5439fc25d1b111ce64d783fb13511ae689d84848ce337f435c84188ccb373470a8e910e7e3a5c3388665230d1a6e15892828b53028c1a9815f030236dc6aa869b0b510aae43f82aa8e53016c427470b9bfe060469d46b9830234e2345c4ed021519d60f68a2e8a8302547fb8897069e1502314d27b12624512301c9f713ea27c47a089f2899f188c04a85b90102133a2f4c21b0f29167e33c8a888a7b166476b42ab9bfe0aac75544a9883a117a249d1e91b1d01fe073807f07bd12264c4840e88333a643108e8685e30fec28187270e4a3e7c35c426d93ca140a085c10b04d909e631a84ee8217124c085863505e1042e085826d892618e41dc410b8216124c13682790ff22a3453f8a37039e1ce213cc4930c6a13ec13684a30216124c13c8b7302de2c4c4cb830508324bc41fe8b4b099648bc033441989f60734203811f0996019a13cc3fb09f609b4251810b092609e4265922f02de019c58f8967173d09e613684fb0216101c13c8491173109e608584fb0946124c78686211dfa0c140b78b0b07aa2cba136c4fb0216124c136827906db0fec1fe8b4a84f313ec249826d080e132441c927b0bba042c20c848906a20d341a78279092a25ec1c3911720a647c4824889f06da3a647788e530eb219d42d442cd951e29ac00b8a5c8217124c31a848b059a042c1fd885b0e4a3c4c2c58ab88913132420c82791e191066264819d14a509e62648278859b124c31a848b059a0bc627d84ee859b124c24584fb0912128c085848d0832073c25484cb245e019c1fd8f0d05e21ca438182cd15cd12a627d840707f618a47868b250c421c2a244c48b09f613bc0b78493099220e424584fb04da49ec203810b091a10641038b6d07ee3bfc786827986a247841c3426d899210742ee8169101a09b4036827902323eaa136c57b0992103c13692868833122c2468a37021504862c885f3059d042e2498635150a042c2498121101617a420c84af163a1a2c18286028243202c0e7410b950a124c08584a9091213447ba8a2506022e4c99b8b19008a1dc414981208913124c08584a90916123427d859f1072132493d8489158614f45844489880e2d544e286ed0911167e5c38ac3169912260498d4a821712a424584fb0912042c27744899516167c533410b8916124c08584cb245e122233ece0d1d36) (ReplayFast.packedGroup 6 0x3652178c9411aea0c646bf42d79cae0c6473742b39b363b7c75187111315003688b831709fa3954763800d1de50a8e0fe810c8503096439f425b9dca1d8476741b19d7a3b3c12d8da0819738c432a8e328007000c0d880ca84eb182c97c4247800a230c32a81811815050e2868142847b37a40c08d28821719e424c859e805f042c274802e846b166407e422f848601062cc8040840308d4123856a825f1b1c14040d984c210a2017c19d005d01ae2038f590af6177c311400185a6000201ccedd1b563bb4725800d1d8500be01780391ec208040e6403980d600bc01c868b0216025495280e909c603647ac91711fda24dc0318425084e3a0c0e190d681b316cc069ce050c7501ae017820100d602660e68f6080d71a2c100863b063e1e5430d8605021600bc035803901324834151409982161a2c017806b0072080431d831f0f2a0ca430d8605069e06940d391650142026406c817d0046034a06cc68b040218ec18f802f021601ac30d861f080e00e48458431011e0fa41cf837e81a7422c07e877b1096034c0f9827113ba019c5d5409988fe11ec402406ba54a0ca4271863a805f026401c82b323c2025403580e7228a1f6c1418289047208fc117835504021a2c085863b047a133c7028031005e03cc09785b3256207bc6ea92b30a6e46e423a804f12da173c01c810b08ce062c371827501b2407a159c06b0132080401c868b02160acc04a91f1245e3d8431d8075083610247ba85dd103a116c1be8125086212142df902e856701ac8a98283051208fc11780e7228a026410080390d16042c31d8623047a16cc2db85b9126e0bfc89d879501a64acc0f789270a6e1fac55a4099869e01ae01c809900d604a604a8f5f06b501ae03591e100d6026410080390d16042c31d861b0c3e0c7c917841b08b63d8407c84310f2a01d402f928b06f901ae04c80d1040200e4345810b070e0b5c3c4920d0c760d343028329063e01ac20d8477100901ae25b87951fee042c233818b213e076c0d381a50f6a225c2e7852700d60acc16983ed02510b5e10080390d16042c31d8f570d16080431d8329069a026401c807d070e03440858467031619f416b84fd034e069403581f904650b5e0f6882b105a192a153ce0503be0a9a157c57d0af649ea0d9c2d307e50266040820100721a2c31d82af013206cc21887950292102470280ab213e4ac42ab90a522c506ce1ad81630365026601c82010d1618ec157808102160b5c204857d1c0a02642d985b70f2a24dc89d835b240a458c498855685af0abc7248676855f0804345863b0c0a00e4085915d069a0ca418f861b248219dc74186b700de0abc05582cd938e3dba157c79503b6042c0978039031601ac01c810b0d16080431d84271f56034c88b812f0f2a18140c5921d020e17dc0f98599024d0a9e8b1910a84eb09d472242339b0a399c70c8e7f001a39d20d9c9cd03650806271810a80d7386448e8e7f1ba201ac747414981023d4c93d8f750155050e0a48991028636c20d9c34d047619dc109874a828b051473d4189869a080410d81de830700dc324415fa05e41e414641478db220920a2c5f91d2d01f60a2882f00f904ae4c78664823b169432387188007053400140838e720d9a03ec07d1cf901fe2cc8d7880fb051c0a58dce807f339c01f8d82809b012c0248d68807f06046ae40398216138c01c819d007e135c1b38c75080e013431482aa809b042c271803f09a6106c26b861d0c0a101c63a803906ce06940ce868b23fa3d7c7b080f906b601cc03e8323043605ac40e902f0b7e24dc3c58083137e013203ec40706ce1e5402689bf21c63ddc99a404d94ba29542f8812a807f067401c810b09c61a2c01f86210c3a18647ba832f023a06c40d9807d0796013410d809900fe454c86387b5213e3d8c14181ef0cb2165a04cc35b04760fac33b404d87960f6c8a680810c0a05f4082804d00fe22d48a9404d810205f43ca8f75245e138c30281a7033a0d6c11d8677043e07540e281070c0617942fb91ef0b2e19bc6ea815f0132013476d40998f920b345328a57081a296203ec10b09c600e401f86211eea48bc197819d00fa086c0b3816b01320aac1fd8a84813307348b283cd05d60d6c8fc8063073600d43bd87a280fb00fc3108f75245e1a2c08584e300720474925819d0c32181403e835b013211dc238880481331e547ba922f0d16042c271811d033a0cbc04c82ab22ca47e41cd8ab50cb21abc0f7409983061e3203ec03f0c423dd40ce810b09c60d5404c83550216138c103868b0216138c01c803f0c423dd408e922f065e067403e82ab0307060c0c2893282bf057c16b8189078a2d020c4c3fb15150476197811d07f6140c39387251f3e3c4c0c48ff105e22a520c4d1a71555057e5598a5f015229b2095ca650b16295a08ec32f151629f42c2884d2329028e3f6870f0fb100fe08584e30d1618ea01cc03918ea067431481a5034e067408584e30072134c21684d70c32101c63a868b11e60a9c1aa803f0f6a47f4223804f0b9e131415580a30646086c0f083530466057c0c08dfb1ba60eec18c403f8216138c01c84d709a631d430c819d034e06941538355080e23cc20d842d0c3a1814233818b023a04247b080f908aa01d4039805f02760c1417681cf0646086c0b590c703c2207401a8255205e))) (q (q (ReplayFast.packedGroup 6 0x27e41fd83131451010670581871a9500e6005801f012a47c47b0922f23c2017c09480390c6a1d247ba85dd02ca207481f82d1068640ba01cc01f001602540948099005e18ec01c901d012a47849178f61103a40bc419825504361894529805f01f247c417688f3089241041b0803500f601244bd83fb00810126017808480830ae418b8345029e02ca01cc01f0016025431d86330132294c10d8f6100be01cc07c8745107a07bc96687c080170d4400f831f005e02dc005922f0072115c221837b0c6218ea01cc00b1ec201cc05b802f01f205dc7cd8f5f23e2042493f801f05f60c7c180860b069e18ec3198277227a07bc2b6804100720984490892b123e220c1488472808347c415c400b805e02dc93f801f05f20c7c18e860b05da019c3ae9299076e10b40f0803b069e0d3431d86310c66189406680d1087601f4278846708361ba422980491f3640a407980ff04aa03a40058041068a1b3c3d98648801701f401d824302560d141ba86cf0282002c72640e981a200ec0748041021616643548e0e8217063c0a0883481d3090c0a2892f031e06046814049a532114c01780d124fe1d740f0842d076e01244ae897907f603a2024d29908a600bc27880d124fe1d740f0842d076e042c2409041009203a41fd8be2821718b408540e980fa0514382818119ca345c4c58d42809301f406880e90b320c3c00586fb080206ac6bc804905ad03a603e8243028a1c140c880e88217090c44985ff11d203a60c08ce4819b0f4c1e1827480cf02dc00f831f063a18ec1a7834d0c660d2c07e801f1fee18ec017927f05f6038c44b827704ba0f6c066845d0cea459430181db123a019c8c640cd803e101c1e783c104e902de00f82f9063e0c7430584bb097a12fc0b9834f0c7618c42738633113209d405b8f61245e449c03681cd074a160205bc34b039a101c34783cf08ba178a042c2b912f1013e246836c803f013c0668367005e3d8491791e1191a401c25e8075003e3dd4212401f805e007c1b380cd23c2401c05b8f6100ea3234042804f0c760474273838f039a03a205bc02f019a0d9c91791e1200e3d840368075191a102400f8085009e20e4207863b14a6139c05b838f01d3249c073d04117c5033600f8359003e0d9c02780cd01ce00bc64684bf097612f40dc879f22a6451401180ff04720d5407484e70c66144411f40e985120a0c07386090c7620e40ea8e05144e16cc0f780e903ae4ac4223878e81d33d6432b40cd89760252027c34f003f00bc02780cd0796007a06cc07500ee0baa05bc10b0981007e066804f06ce182401784bf097606e4040879f069a03a427386350c6218cc899823b0c52007c10386770aae0044151836b209214ec00283c9040a036405b8ef9124e2abc14082d9142615bc21f40e9809e0d3401780cd0f3e03fc0dc8367097608ec31486770c7644cc98382a3240a16cc3538537057225fa066c04f005e3d7c803832280d7139c003404f86ce01ac273802f191a12fc25d81b9009e423c7da8a9b071e033407686350c6603a410c81ef04c210a408640e9805e3ed40768a9b0e8e4104074811d021b0e4476c40e9805e3ed4076908f0022286c0fa826113f6200c40940cd86a2013e1ad802f06ce12ec25f806b0c120334204879f009e18d4319832d040214b41da9244809f03fc2e7802f226645c420392a524260e8c1cd83b70652090422e804f2082178c3188107002622c41da8252819b01ac31a80cd01a200bc0dc8367097612fc646806b09ce1824196821f143618cc1a591f1245e47847b0855f085a234403a8073027608c41c7804f06fa41043f281f301d2034415940e984c2482a066c02f03720d9c25d84bf00d6139c3049165039a101c7b0923f019a18d419640cd81fa173c3fa80e30192087c2bf83e92092013c3198ff7046200ec086920b019a04ba041c0ab103501ae017806b1f6a423c1b38c8d097606e404186f9252603a416682a70c750b36017806b038f3ed40764083805e06e41b384bb00d6423c20c82cd038e076c074863b04c61a1443183910106061c70541c78976071a166c367097612fc0178c8d00d63ed493683510c763dd44e041c7a11e0d440e3863a81d30d44035c367005e13dc20c84bf097618ec03580950c3e3fdc07482cd080e0fa41cf8c8d06fd0b361f383870dda104419c842681d3025400c8f5680d718ec1b384bb097e00bc27b84190c121e7c08280ff059a11347ff80e9254a0ca4035444d805e020431d8c8d06b60ca430f8677014a0f84038837e888f4ac435c42cd8bba0b347ab4427924a1f0a20cc02f06ce478491784bb1ec201d425e8c8d083218ec212c5dd2079106620c83670c7615ec2658099250d10660178408881b09840068928881303e43cf43db8032001a042c0eb01090f3626a896507bd0f2e07290a88723166477f423f847e039c42a92b708a2289a10cc01104ee086494743698c6a13d21b3c02f02f10d960b5803486bb0a0424943538bce44442fd430f9bca1afc737425984ba0964187423d847a39ca1a1c1250b7e1212122c1071d0508ce109906a836708cc1228e3f05aa3af2085c3fb021505060a081b285a316dc2e185bd0b8e106c96d4233848a0b4c1688e22824f3f1477c400d824e0034119432f9372220c71e4323869a0d5c04a430f819a35da182cd930caa) (ReplayFast.packedGroup 6 0xc9c31d834d0006007c18d803f006d000e1a7800106360c94193801f0ab615942968531000600e431d84ed09d60ee41a6804d034e07440c5800506d6069c00684d509ae448c741884e809b14b400985bb0b9214c44f684a303ba07cc430844b18da321c40f8cbf18a6037c6538c7d05aa07aa01cc00106360c9c31d8039007f139c0bc403980020c9c31d801f00060c6c2ad856507b600e42918273243e01bc80d40398a5a14c400080ad03ee401c2dd85c70b92170415f90290daa09844d889508007007c2968001064a0c9c2988407039a459402d83b703ba00e40f9834d0c762184276868f0772069c0c592230026000c8a3842d116100e600f8001064a45940e6831b069a218401f80a100723ffa01fc68f000a0dac2e3900712b6451a01cc3a30896118a01bc151064a172429882c9249e077200fc351003d00ce241847d0d25007e0008037056e0c6c1938301015a157c07c803900ce181c27584ed007e1e540be83b900660d3c3198631011a4cd42e6856d0826226c00f844507c60fd48b281ef04c228f4259871f1f6e1da4392861509fe123451c4033806e03e4000831b0072019c27580330c0e0c9c3198581266900e601b800106360adc05681790e2612f4047403780ce00dc0008039063600fe2758607000202b431882448073019c303803700020c6c056879f0c62041a01bc34d069e019c04c86310c660004193803909d6135421684d7076e13b41dc86070c4a062c03e831b006602b415281a7034a10c43ca839d020e032413b85cf07a60f640be803700f601344b98077056a2dd421d839703063f0432e86cf0cd208bc01f81b701960c3c182823d24b2461c2fc8df0807f032412c8347016226fc03f84fd007d01de05682c90b9602ca026c1ef03ee01dc0e94039813201f400081a7034a00e4276834d069e12dc44b8ff701fa097431983db04ee149c33e82d3009902ce1ed84608133000418d900700020c6c19380ad02f21c4c7fb834f01fa18ec319863109ce041c7d88175010e023444b82b904ba23141ed84a8811f17343188066810b15842b38559124501f6000831b00ce15842ac8001015a18c41ce4067800200e6193863a80670c9400040318842117a00fc4b91041000600f80310b92159417f801f063e00c4002836b0ab61594000801f0c1600cc31d8081245a49ec33b92a520f6158c0b883db079900ce18e801e8063000400f860b005e00c407292930df208cc01980670a3e0f7c150855c8067007c00080310df20c74949857f01ca08cc0178c9d00be020431d9079020a1d34319817e806300bc0198635010a00cc00f831f000201f493d8f750cee01b402e80710af605249528635005e188c0b285b30b6e00e41bf913b00623c6a01cc03907c101f60198635005e01f4042c4bb09e901f6019801f00cf0c7c2ed4039897e13d2019c001003e182c01791330c7618cc033927b22a619dc9528f8d00e201bc036823b1e8e0d6c17d83df00660f6c01c403383de07d4019927f09ce074a033c31d20f218a408280411f250136503848d1415012e9258bfd18ba061c6164041811e12fc0bb403985721032000c01f000217242b282ff06a200042e48565003e0bfc18f860b00721d7442780e30b760edc94c842d069e16d42e390d713460d344e780c90e5207347b08965048e49c42e7403986a24834468922f0017483c6364001805e00e425d8369003e002c01c84bb0002012c017927f0eba010407581c1009a207476a84f4809b084c940404b8096066a020c02f0002423c01c84bb24fe007c005863b0c6601243ae92990c163b540f792cd09e2106c02083d9078e114c75f856a808300bc7da80ed0e8e06a400f80db05fe16e4230848717de2f8c28087270c7e1a948774001805e00e425d8369005e007c00580390976010402683550001013678c804b9f360a848174001803e002c01c84bb005e010494c842d0eba0edc13e927f1fe6182c176863b0c4a18c4319806723e203e47b091e108ae11542218099076205dc41e813b0b9a201c1f2807b103a15b412a80010b0e13c4233804b09620fec327826d030a17e46a4404b91e61f94026864d0da6012c1fd864b1dee3a243f0897880971fb474386830689000647987e500fa12c4000894105e2192432e80b4800323cc0c281ab000213f43f98d4506323462000c8f30fda193c6818ce50096000203ec04d0c9a1924369865d016a35a46d082f1031e0d12033c00b005e007c01c863b0c6612ec02092990eba3fcc033902f050a0a1c2dc85cb020a11b40bb83d908c2095c00340678c7618cc94c875d005e12ec7f9801f0c1613c403382ff0b721d342b5822d07b23fe44fe83b50dc5019e1098ebf0fe2114c8fc80da808300bc01c84bb06d2002c00f80390976182c31d875d253218c402080e31f360a8408382ff08a6036a020c039003e12ec005835b031200bc31d86330c623d7c089824924fe3e344ee80411e3a14da020c5990db62fbc1da86cd06261bba01cc00b00720d6454d801f005e423c0208217205e09c42278f16808300bc847801f00821a7c0f181cf06ae1d1c6a087e70766019a020ca9b005e423c00f821b0e8e18ec02481db06ae3b546a08067096207bc02040679dd23b647008d3d1b4a3ab4806822504ba261a020c041005e071a024d0d722a20922020c2610082)) (q (ReplayFast.packedGroup 6 0x84274817d250a073c14c855d0d46183c2f386270ee23e7c41f91fb10450706001879c836f074431c81b703a206d40e081d50f4e136c0e941c1836e06d43dc805f00c2017403181c10f761ebc7c887aa83ab0174031840b0382074402a80510986136c130827d036a017c030805d00c606dc3dd87ad0bda1ee42b783f5033d074e0da805f00c2017403181b703821eec3d685ed0f7215bc1fa805500a209c413e819e838318dc0e841b783a2006c3ce41b580be01740c581b7038206d40c584bb1fe5074602e8063081d071e02f805d004e018403192492166442c42b41b78316145c02880531fe612ec15c41b580a2014c15c41b3877225e20ccc7d703321f120cfc5850dd5066e23c84fe833302a43e340e182aa1fa407041918ba23e043b48641106e20a44114189909a123441341878b0e1ac20c2c1050a3605d20c1c0ad0f0a02da0c0c20906161dac177417f8ba23e043af8fb711f24864481417b8b0e0e9c1fc83f082cb23a44cf89a68193420c87e85f50191058e36a8839121218d44bc86d500063dd493d84c902c6469c4f18867039e2cfc1848d3c82c72f9c3b88f25000201147978fdf16710566017888c81f7092407d820e82af03fc0cc908282a703447414151836a221a03bc4bb00ed047636e87bf0b4e16bc38f84b50a9e151c1794083823a020a090c4ed06050316090876681172bdc8d340898112022c062414f8e3e48620a4c055029206cc3ee414986ba0d5c12d4145861a0c243e9413b942e206447e4137842a0842041c08303c904c61e783c1017104be0fe92a2825b04b4448880f119504b640088a5066e2222095c2e3066a00dc4a6412995ea005c59a408b811602e2050c0a11175044e519842f143104464a5896b002e24fa019c7370d861b1433f871f108d00160028032810b0014042410d800a409a085c0050a95041e002839c8207001441e40fd800a108a07bc005045503d600286e881d7001407b40e9800a44f2070c00525fd037e00292fc81b7001420240d5800a1a4a068c005020d032e00290e08193001408140bd800a45aa05cc0050ad502de00285cc8167016447840b1a39222a2055c94312aa005c49c40a3861a1842050c0a9114d026618d8698811f064471c4083912a21dc183887280ff086c1b2401b89f6138c00d407d861a035419c90ef0b3a168c99540798ba2471203bc0f91f35019e78c800501c209a202cc8ab015222fa02bc087017900ae05392b500de1ef405280a704e200ac05c404b9086232a023c58d0ef100f62488ac28073040409b403783161f8a009c31d0e89002e2658262801315dc0bd400580ee01f4004804b0016271c0029234801300240258058800b0014004804b007a14b45f7835706a2329c65f8cb10f0e067c189801318a6488c1a4400b8012012c251808300b204b2004c04b18da002403e85c10096002c01b88d11e76119c02b80530026011c0258005007a314c666813f06be1a1c322400b8012017c031807d0096271c256807e8013012c002836b0012271c005920114e1002e03b807d00160e8c0889207001601dc004807d0072019c037820c80cf012c4e385550a6214bc0ef81dd022a0b043c1403980960262005c04b00ee00244e3804b19aa00140f883bb00ce3042004c04b18da002403b807d000a0dac25180ab213e119c04780790746158c03e852d009600e466a800b11aa0fdc471408f800a012c01e852d0a6204ec0ae816302ae310c6538c5301ea0fcc16a8c38801701f40558a47001501fe610805700a6012c2968c49106d01f628780768017012c8a2800a80ef012c2e088d119b601dc0258fbb026101de2e0804b11a2001466d8c430866032a025c0770f3a012a03bc5090096017c02e806100c615942e4800305fe016e25d85788097016c1ac923500ee016c025850902a603242e48531000201f4162910d016501de03b923480fb0d5402d40778192016c28485c9000201dc0ea80b680ef0344025c50900b603240258355046d012e02585c905960d54050404b8b9214c4000804b221a0b2a02dc50901be01dc04781d50c42016c1ab81590b9214c416281dd00de48f202dc08f00ee016c0ea86910c420d6c923807c80b7142403b808f0c4244e40ea800506d614b431a805b248a48d464d92012406213c058405b8ab615942e4924700fe0bfc91a920103ce1b0402d8277014613f4437408f80ee023c28a80da811f03241ad80c900ee15942aa92470496036c348807d8d8201f4047804481b701dc068c5092402034203fc5650aaa092c03f40d1909e1d72064c509000648d203bc0770a1203440ea80c901b5034631080768193172429880c903c101de284807701a218ec2e4856505fe401c276800681b7172407440d18a1201dc1ed863a80ef036c28485c90a6203440ea8077058e00040f080a080ef03440ea80db0a12172403b80e98596037e000923481b71884068c965019b142494c40cb8a5a2eaa064c077058d02de84b86608167016c2fc8c9a816341fc5b440a198e2227204cc5650aaa093483a8044811f088c1138bfe80ff3154849804480fb301c4358c7280ef14c48944067800a0dac07c91390ac632ea02dcc69181e0614657404d89f6138c14a403f81fe1e7a01cc1ed174d00de011805f0235007e0bc91431ee10036426887080070d4400181a50002) (ReplayFast.packedGroup 6 0x45401840518afe41a4125824f03b2027404f805100c5070e05d88d6836f06dc0e141e18b2628020ebc3291e4d032630380c883ab14243ae41d39c5a01720e8c31d07d5071e1868414838b18042a241c3914a22dc185887483830ce41a08a14836f06dc1868700836f267418a8ac6836b05bc02e41b3865e06ca050c0bb014106ce761832f1c960b54776419f853a0b120cdc85d1b9102460488a0882f7242427686d509ce106c2fa817901aa000209ec5d108d503662f9810a818b24542e8891120820e0c379819a8177052c48980bb07ba238a05dc915076e02ec28984068177052c47180d9018a223405d89170b2a17cc167819b0e560e9c340871d09ce12d448240bb817610b447183a70b0e03642b8813d0e42426c3b386f10dee428c1f7838906560dca09ec8e30c6e17442ca81b5121503160a588e301b2031409e86370ba2238c090886d015e05ec8ee86f4827b17f41db84fb21361d8c3b3886d027a13ac3d840c58296244a05dc14b076e02ec28484d88177052c471819f018a174c31b80bb109a3d048238904833f238c0a5819f018b23bc2e89013018a23b20cfc0d9076e18dc203884d1e1a139c251419b8c6e24220a5c635012f18e448488e3012e23ac4a98914812f03644718909085a0e9c2c38571122a1e5c3cd85e70b160f543e88775033e125406b86f10dee025c1f7903706e504f61d385870ae21bc437b87230e6a0efc7fd8221030d04962848406821b123478340e189ca22a206cc3f901b2239c1db8637072903660f483f911ca0edc31c839480ff059c03f40438c02010a02ec05d01b2073c5d08585234a1dc47cf843481b3036431c81ec81b303640e784fb01c221343a981cf15e625dc3cc8aa481c3073c8d3877309f621342f38a3709f621342e986df0e061f3c16f8099021210dc20b8b8281b3017431c86d5063e086c06c80e1039e062c01784170b0a179c42686e123be066c0a583ff0f2e1e6c7e140e1a0de1a3206cc05d063e038410d90d70d1a0362070c29901b300bc480405d80ba2f5c0e785e70b0a189c3b88f9f063e3dd47918b6880bb0c7c7ba85dd0c0a06cc28e85f701b2017403991e5021a049423a8ff880bb036430285dd0366106c2fb80b705420a7c18f80e100fe0e3449b849b093a01740f7853881c318e41b440d98c0a17740d9841b0bee02dc150851d063e3dd431c863501c240c406c81fd0cb20e3403f84f481b308ec06c841b253a0e047fc81251095038618f81b30c0a177420d85f7016e18e431a81b7027a0e3407084f4827b0a7c17e835b1536113c09e41b7863e06cc0db8f1100de01cc91e835a836f18142ee841b0bee02dc150829f0a3a0c7c7ba85530c3a06dc039810d0576049429a41b78bee42d429a81ef011a1e2a0d9c63904f106660d98635036e0ff40cc88c9166a0ea424b8733165a13b44a541b389ce18c427581b707fa06642ca8635165a252c58d88c9091a06cc0d58504836f18dc0cc86351679066631b8199036e2ca42fa8595162e17440d98708836f06640db83fd0382426c3b486411fba23020e0c5f507fa06dc2ca909b0ece1da40d986411fba22f20dbc1b709ce06642758946836f06640db8b2703222c4a0dbc4ed129206444a14199836e18dc0cc41b78ba216545a081b58be60b3c384419983322c5a0d9c2cf1681066684d87690c820edc24684fb082213fa0c8c5d110121bca02fc09d00bd0626068879e830b0ce4873418387f63f4c8fd41758c6e00020aad2bb0ecd05268338b6a81f742bc14181c5226603ea0a2c1730a7e008205ec053017900860108184826f00840c1400f8042003a08bc021026d01fe010807e80630084018410b8042042a081c0210a4103f6010878e81c300840e140d38042040a065c0211759018e010811680c30084201405f80421e0a02ec0210edd016e010875a80ab008438a405380420ec2028c021084100d60108034809b034400f4027846645ea012c0ad0c0e17d407e80cb09a9008e1fd86ee804305d40108023009a07040b784ee80431e740268003004601340e084ef00c2017402f806300b6034c030805d00aa0a343ce80211ea6008c0ba802f015a07040da804d0366017c012802700c6014407083bd033212ac0ee837d0452414c0c44051836a0144029814502920d6a0a2c79d038206d402681b3036e017c03183570956249a02ac79d00ba00840698f53038206d402681b3036e017c02a805100c2018c0aa87e904e20d641a7805b14a60f9c40b40d38f3a05d40178325004602b4026805f00ba0184031805b01a5008e0ba819d004503863ce81450f8e0c54408402382ea1e7401784eb00be017403080630af20c6c3ce8175005e18c402e805f00c213ac03185790382009c01180d5085618d4070906f051a00847a98299036e0bfc0b085690ab201340db875d08820f920bac1910c6a05d20c8c19102eb05d40e0804d097613ca0c8c79d038206d402681b30f723cd40c84175809a06dc2eb404d8f3a05d400dc02f003601342848fde82eb06d402f805d00c2018c7f984dd0f7605d43dc81b503821eb441d933682eb3fcc25d8023008200840ba8517036a06dc3d5879d00be008c0e3800b0f520fe41c38a53064204620e0c1d10382136c7f941d189c607060e084e709da3fca0e0c1b5038218343db41c18c7607043ce802f0046)))) (q (q (q (ReplayFast.packedGroup 6 0x120415e80ff216e279c1c38f9b07da05fa002c00d09b6138c2848517205206ac0cc851309c205e40da8481216e0af400289e7070e02541f68301144628a4515801513e106d627185090a2e06c681482b883570ae40bfd0b702fd066627185092052145c0c8850909c640a428b84db05720af42a04191a16e0ae20bfc2bd112d05a627084e30392260a0b1cf810ece1c8c37b856f07f647243aa85ab0cb5053605d88cc801b18e4006414b920e0f14457412583fe454208ec6670ebe3e042d085a321a612ca05fc4eb017d044e0a6920a80b301647088d7b032639e2084c0bb16ad036e3c88982815315bc7bf87690c821d9c39183fb030e24b4281848f1541029e30986150b42168c2a183d105e9029678c82b8812f066450a408f86ba06c2032c2610366281202ec5951f1901664a7818d011d00f606d927f01a500de006863a8067003426b802509a90036006800100b10036019800d00ba06d40b180ad064e4c1c85782990b0a00dc01e833d16ae21342e9835305be1a6408486bd16b614ac5b4403d801a01740da8163006e01640568299006606442f3803d1f7a1ddc3208b8b12d214ac4b1403780ba13247ef400d8066024c032800d00b20c9c0198625107200dc7ba8411035613da01bc327001a46dc15784c910723dd402c80330c4a13a40dc84070822294c1ab8359211e2a6c0ab91f303ba28540f787ed006e26fc49a406580660c9c0068f7500ca469c2f88b0e80cb1cc4019400d80661b5402c85e700ca11bc006884d012e104434b4097812600ca006c6d516ae0ff400680a9234e2b0c3bb848d0c822b847ee84e91275003636a83fd234e2b0c3bb800d0c823f74274894480cb00cc0328ba1234e1dc47cf91fb10a1019601986d5064e213403285d30bce071420b86e1051e269416f82c70dfe4b5a032ca3714610166019809700ca2274193846f0c723dd402e89090bce0162032c09700660194446858d0bce029418f86391eea189c3b98703014e0b8415281e6814f179c3e788ea814b019444688c7006616342f3833704163e3c3b88f25202d019603280978296234a032c065042e074a032c0650065016602c8b6b02d2231a049c0a900f9019646380a9116500ce31a8033012e05fa019c6390c6a2f9c019821f02fe0edc04983fd00ca044c05284fb080d02966a58eb1014e0294037898c822705fc1db81250c4205fc1fe80330126087c31a83b7039e49ec69c8309168901960bf83fd0066024c10f84fb0c6a0edc0e780650226047431084c924f6075c69c8d2706120d6459282ab109a291c6a441d782fe0edc092411d823a101c6a5411da2aa4ad4770411380ca05fc1fe803304fe088c08984fb0001044e0bf8033012613ec31a83b7039e0c9c3e691b70226087c08e4065839e05fc31a803317b62d149688064806701140ec883902fe18d41db81cf03ae15c45ed8b4500fa293410585890065076631a81e28357132493d819d080e294a0bfc63516da07640e7857b02fe078c26883d7035624520f1c1d9175e005c03e417f8af605fc2688a250c720f5c000800a82ff073c3f78baf02fe2baa0ecc1cf168906ae257836682ff11bc31c8000823b00ac25340a18176233a045c0a102fd01f603e8b050c6a2c0c2e8808b15f22b748e28af309ce0e14576408b80fa18dc582407d83ce1614459808b127a0474581852500fa2b142e881e4823b0c9c045893d1166161431c8af9234e1ddc320811d158a01742378b8b15a104760d585e71e8a0ce4022811d0afa2bcc8db91df15c9022e0f4875f1166078c0ec8af301162b720f4cf130b162b720f3c8b3000229840f387710c7e22cc31c90ad1605079e0f386391605079e4598a61215a4cdc3af8aed1f6e1cb426d8af283cb3e043af8f130ade16148578a0d21b224f40b7864315e5078e581852523324424562906f008907662748aed116600bc31c846f15a22be40c8c48d158505fe05d88d880971a240254169882e269437f85d3109a005c37081c5086e0a4c14b866a81eb106c07a412f800221b208bc02f11390366037812e818b403475382ad1dd1027e46788d910b2233204ec5090c75014615c886c803312f406a400b808a002c31c89010016136c26f805100320c0409d86e5028a21b4817871b111a1a8c48a86270eea1a8413288e280332404028809c8017240402888451202009404f83bd018a00640058f611ead0316480802500a2027c1de84f70bba10740b4880d0016046425584a8801701b40e686770015027e028809e813b15cc48a85850139027e48a8585060215cc04ed26b122501462738007004a139c26e837100a205cc1d7841d12b601b40e683a480a301442ee802509ce027420e84dd1212020c196837108ba256c3a3809e80a300942738050813f0734493409d804a139c0568051800e0dc48294025898e2404012809d1229009604f82ed018a210402884cd098e134401280d902fd0316028889d013a0314794875f1f6e47ec47140c5818a21e204fc4cd1212134404f811711ee217c472411789a2027c47284d1013e027448d83ab110a232445b84ed10da3f2c7eb82f6813f045c04f8190829f053c3b4419180f221e208bc09d119622f426681911211027e104830b0c2e0de417a871f0b461da4135409d8f2201462688912806302b451d857f015a41a40288215022e) (ReplayFast.packedGroup 6 0x1c8c0c388df029e13b446e40558c6e05bc12a90d7063a067414f82a102d60d6c0f582a304c218cc02a409d8c4a071431b809d01430a640b782550636010c10d8c6b039e069c130409d805e0312049c27f0f0221ec0f2877d10f21754054406989be0272031c20301b101268378048803b20c400e402b866600aa02bc16f0289013e1d5830d014e12d2021c631021500b689982b880571acc35a8f250ee61db42a491da80530c7407d402786de021c09b8528802b005431b805702de086c0b38027013600cc31980d2804f015c0b3807f0436005431b802b00a6009c077916503aa172c0af402780ae086c0b3802b00a601fc01680150c62010c1b1837701aa01d444e8029004e0bfc092804e805318dc036917306aa00a2021c707074900ae02b816700fe00540b786370316070c203839501423bfc021825505064a140158f9b113a0c440d04043829a18dc203839519a63c240e1856f111a163c03181090086097c7c24063911a3c2401686310436042c44e8063023201b417280c100d1018e77f8e0b10260ab49028eb080af0054276805e802b005404988c6802b00dc27180370a1e015c0b781670436004c1aa835900c61424075881d258200548d0810a802b227408c801481d70d64009816f00c604ec284805700fe00b40b3821b205e4a142dc889d020602840e190b91229018e01980fc80ab034c04d401380ae00dc009800d05062234145828900aa017c463812d03fe106c2b78741113a018c045405580ae00dc009800d05060d5410d807f02de435c83782e5005a107c2dc85bf1efa01548f88fdb090a06cc45c88ad115e10e4453405786aa003402b805f02ce05bc08f80eb00be086c09a82e50366046a08fc05700be01d434c889d04360a0c8ab801481d7015c02f807501d5046e45588ad03c622bc2f088b881d701cc02f8699113a086c0ef801480eb059c917811b250a41bc40e4057831a138c48440298052227408f8014809f0d5400a402986aa0b0c0cf82c52342198c2e280eb06b200a4204809d0d6d00a608d80750b8a03ac930835900ae0274218817d0daa00dc276805f23f20e3c5298029124e0db402789df08d1015e08d806d06b2015c01b8191001d072e91787da834b07ec07f81a50b7e072c17288150272413a0b1c5d902c507564c491f88347068c0ea41eb8a5203020f3c18b200e0ae20edc3fd07f605a20c4c56f0ae60624192802f0369071600781c483b3003c0ec81eb1f021d7c78989611f5e24e20ecc5d103d507560438fb2814f3dec053414b8aea25d202fc8f70296075448a40358afe41a402f80348297052c0ea8036829717b40ea858503fe15bc0a5866c83ab01f40ea886d0246231c1988467000e18dc2d8890883ab238c27589010c6e217c484414b8296231a049c0931229052e31b86e701120c2c0228083113a0c0403c814b01261fba0a5c4cd03aa0a2c141828900262234031841d02950756266850f0061022605d88d28107020c18388c681070754152808303fe076404481e70c6e24245a781db10be074a044c6371212164430384e709d6070c0e981db000e21b4317857f091a22340448da8831b13ec01b412f9cba387c0c68d8681233b3c04891531a6d044618d810b0cc5008e2b7802281573e7c31f8792801f21b431b80ab0bea139c000800f02f102ae097863710da25e400085510c6213c400c80ab07260442097c63712fe17cc097897f0c6e25e407485d11f021da43208201040a41041c186f312ed08162b785d112862564051886c840318dc4bc84e712ba20a44b8412f821604ba094c129174102660018908803f05e400f80f9013106460c58190813b13ac27480fc801b003404e41b7801a06da0e1c00d038507fe00686ca810700340414129801a04a2088c00d0221078600681e083fb00342d641f7801a2d920fac00d1405033600680cc83e7003437e41f1801a28e20f6c00d163507ae006895e83d3003459641e7801a24120f2c00d1109078e00688b683b7003447d41d9801a23220ebc00d11dd0756006891683a7003447241cf801a13520e2c00d130906d6006891a835f003450741ab801a2b7a0ccc00d160d063e0068a50831300344f5417f801a0cb20b4c00d16a5050e00689d8828300344e8410f801a26ca082c00d0b0103ce0068bd881d300344c040cf801a2e42063c00d178903160068912816b00345bb409b801a135a03dc2a1006901de0c48094804b390c77a81931b45008600681d5019a0094803857f0a1212ec7ce871309ea18cc074802121ad016e484805b001a21b40c781af035205948998d031ca601dc0ea80cd097624bc1db842d004a3e6c10f80f3013643a4087405b801a21b40c784fd0fc2395480381d5019a12ec0128f9b020a435a01dc0011139005606287ca8027128424f805a800b136c271800512ee003400984e3000a13841d58169096a21944c24013801a138c26d800512b205a44af40058026138c26d800504aa144c28b850908ce005424082bd01fe42dc1c389e702ee3e6c067807b035602d432e86d70715005627184db0a2e143c28482b908ce44cc1b78f9b018e03e40a18ff7012a149c1a6818f096e374428587fa8027136c27185090a2e144c00a927f02f2001423390af057244cc1b78f9b002601bc063823b01e603e40ed84b700763fdc0a08526802b)) (q (ReplayFast.packedGroup 6 0x2604480090032017c4638607018a016c056863309ce005c07a828f05360a742f5800b017a0604022400b80b6002400c805f015a231c273801701ea0a6c044829d00a6181c276800f0c660314446811d001615fc05c82150742240a004c013001a003c02d800900be42bc4468a1721b61dc431f87430189004e006805b0012017c857871b063600e400788fd1172048c01b85091c95003648a800900be016c18d807f1ee20054857888d02de03140068037037a0d6c17382e9008604f42c28009115e046c4568757114e0ddc4da40098012138c01b400980b600dc00488c7002642bc18d871b003e032c48c401f911a136c00780c50bce436c3ba87730d3a1a843918703003e072443e401f911a162427d80c50ade016c34a827f0b36099c2e8814b0e5e007a004c0370a1e016c26d800d001e031417689150b0a0ce40048031111a02b401481510116106c22f8a3b022a00fc14180348063016c17689150672439c3ba86a1018a161400480370a1e136c006856f0376082c180802902a21b9c04590b10061016e01180130046006448a858500b603140fa926a80b7031444e83110046004c022404380c2010a02cc0630949015e00c803280ab3d843ed404981e249ec8378408808f0d0419f81ae807b212456740178c6e012402386d5007a00640fe885f016a005c0d54049808e015402b8ba1032a09bc024405780aa1dfc5d04055808e01e402a801715ae053c3a140558e861d7c7db921916e5012631b86d4808f18dc023803d0092015436a8f4107560fec39981d680ab1b5402480b5082e213480a81d2809315bc2e891c5035a028c46d404789da003a01ec01902522e8400b8ad91742174c31b884d125a1b52014c1ff0166179c0a44013802641bc00080050a1200f4017800f00520a2c1ac80c300833ec415c403d803a41bc0098509007e084c28b803d012a010411d83ad21ad010601f835a807b144c28b8509007e41bc017922f1ec203e40368041007a1164364914502c100f68378f6100da01cc07c803f245e143c284803d263602040819144807b00fc10d401380260064014871b001e00fc00e906f21ae0a842848041007a021c04085170a26286c15c8509027214640a6403d854205dc0f584db1f62006438d888d001e22740238057245e145c01e819b05520ab402c82b1025d011e05d814d114e2d1c5ad4013803a006401f8013033a0d6c0b784e3008615fc0e840438176027c5ad403f864a00fa003c00709da001c273801902f100fe18e8022807b2fac015c43d008d008e011803d0055008e0158175007e008c0bc84bb0086003c02487db024e0a0c0e0812a8093008c0bc84bb001e03e455b8190807f008c0bc84bb008600ac007835b1ebe0c8c01f913303cd011e8e68e128087010c289802b008e01242848051870e0d3c11a40498046003c8f880f9156e01241a7804d84a2012e2cc81648093144c0214047804644cc01f81e7001d010e000802a807b145c000403389ea001427c402b80be00ac019803d09ce06d201ec89d0046003c46381850ee23c9419c8083205900ce01588c7113a0a4c011800f0bb20c1c019856f118e012c822403389ce017a015c179004700bc08b805f118e00ac180817f043e13b427484e3121200cc01181ff118e17642b7815b0a6613942d380b10ff9008e18087a10f4a06d40c488e7120e1764055858707f6008c496873d0b36035c08940338526011c0da88e702c6241a015c033005e00540154033805e045c463830700be13b40ff402b805e231c08b805f09da13a401588e701c2074a015c19d118e0a4c0c58033036a0d6c16f804703c60ccc2f7802b05b618ac7408ecf027e0b72019c033120e0eac8e190aa80671cec27288ae801f003c31b80db01d1003e00780368043025c50a80df161d007601b80198c6218dc0108033003a22343058003000202b400c804c806700f4857803302e6012476a8042809314a405f4043a15e00f40108033205e139c08084bb0c6e000402840338c6e42bc000802110da00a401e902f0542085c2ca80331f363b5402e827b034a0ae201ec637215e00042ca8021069e0d441ed834d063a026402e8399113a07e404680e3007a00cc0d18f9b12f6016c07c891c807b038c44e84e7097605c405f897b00da04cc08c805b1239008601e8021034e0172010c34f06aa008201ec043063600f2021c01d02b100f610d801d0c62182c0ac8111053241bc02180f703b900ee14f807a803b00741a783550042095401d821b0c6e0b949668001122100ee3188019003d008600a802f008601d434c401d804200ec4eb801c80770d4431b90d7033a0a84319803d2526423c02440218042062c01d4021803a008413f8055206a0d6a02ac31d00890086010800f0077007431b80a109da0484017811700aa024a010c03b031618dc15c8021019a010c000403b84aa062c814401d84aa02740c5809b003a40a4128401d831618dc12a835106ae43ec0c5908f04aa086c0f7808f014e00740548699007502a63a380432485007615282a90e8e0072053cecb1c56064c6c6409b8c6602740c581570c1618dc31886bb212203547d88f4701fe139c0bd8041039a450c88b80b9013615fc0008032813b0274053863712f215bc2e88f7f02aa0762053c637014218dc090816f0ade00bc08b91910ece) (ReplayFast.packedGroup 5 0x31a003c5d1125a1234595804f1769000e00e8003002e001c0348015005e02b401b86070c62054a003c007006d007e00e800a802b000c00b81a7003e005c01b8121000e00642038a53124e00541868410803f005c01780ad006e00643188633020e0484003857f004e294c00f8926804f005c01780ad006e00643188633020e15fc04a80f9000e01a40be84310bd213b494d81cd22ca0f3c8a381dd10660b141aa808d18d641041308a48802f1c4c00b8003012a00dc00c8007004602140bc80ad001a294c3198631097a073420380b7228e04c4419401780061c4c01b8019081218c400b401f87f6004a00bc023015a01da005c0370006005c36a817b00460484278840700d6002c05684bb191a12a4829840914a63ed41be40178daa008c056803702f6005c263806b20a641240734017806e04840bc401583b607da009c00903e60c5418481ec801b139c25e8019004613ac00480030072003c3049007191a00343188027057100362758019191a3ed41c780230012000c01c860901ce423c1ac801907f62a6c64681b9200e008c31883570c6604dc04681ef00c9002e00583fd007a002c1fe83fb02d21d0c3af8f4900321044004863d09d6003a005c019082207dc090800f001228b4186876b2129000600e800b0a12062c00480051f6200041ac80a48003062c00480051f62002c284800d0026086c0048513000206fc1ad81270a1e3d7c07c8fbb015a419410e902902060122006c18b001200147d8850900020c6c00a806d037e003200ac18b001200147d8800b0a12004e06185170571002e28b818b0a1242bc00480051f620004005806d001b3d840168ff680170034004818b069e00147d8836f001500362848001002609f41ac8283050e002433b8a930121002e12885130095000600c80370a12145c0008009003600140078fb10361000600a800f215e0064305800106b20a0c1a7902f0b72005c005800902e612ec02a81cb00761f6c0ae8a3b020a019c015800d03c1002e8578001069e0a0c00b828706b2002c00a800f00320dbc01581470011005e00c803700020d3c00a90b705060d6428487db0011003619f807c800300740008009002a003c85780050a12144c00b81731f62013480d806d1ec2003200bc009002a015a000c351002642bc00080088027086c00a90af042e145c1ad80130476406a009c05906b5002e00a800f0016004a00ad0af005e0022009c01900660022006c009226645241a5400b801a0064023800a801b42bc0c58009000214240b98513001a40748999291203601b47b0834a801b002485780010a2e142426d818b0081002e0c7833b0331))) (q (q (ReplayFast.packedGroup 3 0x3c00583fb09ce01ac009802103d20954057812321f635ba009c331032e3c1c2468633153643440f84011800e0c340018359006e006401180ad0c0e2a6c0088b410be6164423280d1033a05b2003c0370032002c00181a900260fec00389570e85001e01b80190016000c00986f902ae06dc003810f002a06740bc401587f60d642758019001e3ed407680150246139c0f44015910238d2003c037003206dc184800b000606a400983fb0306050c0ce84e700d6003c7da8141066203b40864003806e001c0018019200d001e01b801d003e13b42758007019e1d0c2e8875f1f6e2c640e38b82800f001c07983fb0e2e) (ReplayFast.packedGroup 2 0xc284800b00a20252005c003003601b47a3807100de03740728003000f003c28482b88007000c1a880370032008c0568003000e06747da80c901da003c54d8179001a0092003c07d006e006400580070022033c00181a906b2004c275818301e5004e01b801902f2000c7da80ed006e006401180ad0192)) (q (ReplayFast.packedGroup 1 0xc28b84fb000a122c0078fb1000e00042af81e6800b001400140078006145c0058003001a0dbc0028fb1000d003600d80028017000c2898003037e) (ReplayFast.packedGroup 0 0x12))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27357 : (runProg 6 (evenMask 217) (s27357,get4 s27357 0) p27357).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  intro h46 h47 h52 h56 h60 h64 h77 h78 h91 h95 h96 h103 h111 h114 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u32 := (R u96 Z1606 96)
  have u116 := (R u52 Z2666 52)
  have u51 := (R u60 (R u56 (R u52 Z2671 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2677 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2683 52) 56) 60)
  have u20 := (R u60 (R u56 (R u52 Z2684 52) 56) 60)
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27357 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4346 u50 50) u91 91) u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1010 68),(R Z5208 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2052 u36 36),Z5982,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7133 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),(R (R (R Z4762 u50 50) u78 78) u114 114),(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5365 u103 103),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u111 Z2233 111),Z6422,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3465,(R Z7444 u95 95),Z3465,Z3465⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4877 u50 50) u78 78) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1500,(R (R (R (R Z5494 u50 50) u51 51) u91 91) u114 114),Z1500,Z1500⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6753,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3708,(R Z7759 u46 46),Z3708,Z3708⟩⟩,⟨⟨Z663,(R (R Z5045 u50 50) u114 114),Z663,Z663⟩,⟨(R Z1763 u114 114),(R Z5724 u103 103),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R Z2805 u114 114) u120 120),Z6940,(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩,(R Z3979 u78 78)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z4532 u50 50) u103 103) u114 114),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1079,(R Z5259 u103 103),Z1079,Z1079⟩,⟨(R u121 Z2119 121),Z6070,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u128 Z3200 128),Z7209,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4797 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u121 Z1280 121),Z5389,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2281,Z6510,Z2281,Z2281⟩,⟨Z3540,Z7507,Z3540,Z3540⟩⟩,⟨⟨Z505,(R Z4922 u91 91),Z505,Z505⟩,⟨Z1533,Z5544,Z1533,Z1533⟩,⟨(R u128 Z2496 128),Z6819,(R u128 Z2496 128),(R u128 Z2496 128)⟩,Z3741⟩,⟨⟨(R u111 Z740 111),(R Z5094 u91 91),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨(R u68 Z1859 68),(R (R Z5762 u50 50) u114 114),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2917 57),(R Z6992 u95 95),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4045 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4650 u50 50) u114 114),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1119,(R (R Z5292 u50 50) u114 114),Z1119,Z1119⟩,⟨Z2167,(R Z6153 u46 46),Z2167,Z2167⟩,⟨Z3337,Z7249,Z3337,Z3337⟩⟩,⟨⟨(R Z330 u103 103),(R Z4817 u78 78),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1331,(R Z5423 u91 91),Z1331,Z1331⟩,⟨Z2375,Z6602,Z2375,Z2375⟩,⟨Z3593,(R Z7599 u95 95),Z3593,Z3593⟩⟩,⟨⟨(R u4 Z554 4),(R Z4965 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1573,(R (R (R Z5572 u50 50) u51 51) u114 114),Z1573,Z1573⟩,⟨(R u53 Z2724 53),(R (R Z6852 u46 46) u95 95),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3830⟩,⟨⟨(R Z806 u78 78),(R (R (R Z5142 u50 50) u103 103) u114 114),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1951,Z5801,Z1951,Z1951⟩,⟨(R u121 Z2939 121),Z7068,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4126⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4736 u78 78) u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1146,(R (R (R Z5321 u50 50) u91 91) u114 114),Z1146,Z1146⟩,⟨Z2186,Z6318,Z2186,Z2186⟩,⟨Z3388,(R Z7407 u46 46),Z3388,Z3388⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4852 u78 78) u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u60 Z1398 60),(R Z5464 u91 91),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨(R u111 Z2433 111),Z6719,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3642,(R Z7674 u46 46),Z3642,Z3642⟩⟩,⟨⟨(R u68 Z590 68),(R Z5011 u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1689 65),Z5686,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2745 117),Z6902,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3874⟩,⟨⟨(R Z915 u114 114),Z5176,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1971,Z5837,Z1971,Z1971⟩,⟨(R u121 Z2982 121),Z7108,(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z4214⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4382,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 Z1032 53),(R Z5214 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2078 u103 103),Z5998,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7154 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4769 u78 78) u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1219 96),(R Z5371 u103 103),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2243,Z6450,Z2243,Z2243⟩,⟨Z3472,Z7448,Z3472,Z3472⟩⟩,⟨⟨Z440,(R (R (R Z4883 u50 50) u78 78) u114 114),Z440,Z440⟩,⟨Z1508,(R Z5521 u103 103),Z1508,Z1508⟩,⟨(R u128 (R u111 Z2483 111) 128),Z6782,(R u128 (R u111 Z2483 111) 128),(R u128 (R u111 Z2483 111) 128)⟩,⟨Z3718,(R (R Z7783 u46 46) u95 95),Z3718,Z3718⟩⟩,⟨⟨(R (R Z677 u13 13) u46 46),(R Z5058 u91 91),(R (R Z677 u13 13) u46 46),(R (R Z677 u13 13) u46 46)⟩,⟨(R (R Z1789 u36 36) u51 51),(R (R Z5733 u51 51) u103 103),(R (R Z1789 u36 36) u51 51),(R (R Z1789 u36 36) u51 51)⟩,⟨(R u56 (R u53 Z2810 53) 56),Z6961,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩,(R Z3987 u78 78)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4560,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1093,(R Z5266 u103 103),Z1093,Z1093⟩,⟨(R u121 Z2126 121),(R Z6086 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3233 u64 64),(R Z7223 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z281,(R (R (R Z4802 u78 78) u91 91) u103 103),Z281,Z281⟩,⟨Z1300,Z5395,Z1300,Z1300⟩,⟨(R Z2292 u124 124),(R Z6519 u46 46),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3550,Z7525,Z3550,Z3550⟩⟩,⟨⟨Z517,Z4930,Z517,Z517⟩,⟨(R u96 Z1541 96),Z5552,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u128 Z2500 128),Z6824,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3760⟩,⟨⟨Z758,(R Z5104 u103 103),Z758,Z758⟩,⟨(R u53 Z1879 53),Z5773,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2922 57),(R Z7004 u95 95),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z4076⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4674 u50 50) u51 51) u114 114),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1123,(R (R (R Z5298 u50 50) u51 51) u114 114),Z1123,Z1123⟩,⟨Z2174,Z6194,Z2174,Z2174⟩,⟨Z3353,(R Z7260 u95 95),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z335 4),(R Z4824 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1338,(R Z5430 u91 91),Z1338,Z1338⟩,⟨Z2380,Z6630,Z2380,Z2380⟩,⟨Z3601,Z7633,Z3601,Z3601⟩⟩,⟨⟨(R u4 Z561 4),Z4971,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1643 96),(R Z5653 u103 103),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u53 Z2729 53),Z6869,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3837⟩,⟨⟨(R u65 Z845 65),Z5156,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1957,(R Z5809 u51 51),Z1957,Z1957⟩,⟨(R u121 Z2943 121),(R Z7073 u95 95),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4142⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4743 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1158,Z5331,Z1158,Z1158⟩,⟨Z2198,Z6330,Z2198,Z2198⟩,⟨Z3417,Z7423,Z3417,Z3417⟩⟩,⟨⟨(R u68 Z373 68),(R Z4861 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1432 96),(R Z5473 u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u111 Z2440 111),(R Z6727 u46 46),(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨Z3649,(R Z7693 u46 46),Z3649,Z3649⟩⟩,⟨⟨(R u77 Z638 77),(R Z5016 u51 51),(R u77 Z638 77),(R u77 Z638 77)⟩,⟨Z1706,(R (R (R Z5693 u50 50) u51 51) u114 114),Z1706,Z1706⟩,⟨(R u117 Z2751 117),Z6907,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3878⟩,⟨⟨(R (R Z941 u20 20) u51 51),(R Z5186 u51 51),(R (R Z941 u20 20) u51 51),(R (R Z941 u20 20) u51 51)⟩,⟨Z1975,(R Z5845 u51 51),Z1975,Z1975⟩,⟨(R u60 (R u57 Z3002 57) 60),Z7113,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4416,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1056 117),(R Z5221 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2082 u120 120),(R Z6014 u46 46),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z3180 u64 64),Z7191,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z228,(R Z4783 u78 78),Z228,Z228⟩,⟨(R u57 Z1239 57),Z5375,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u60 Z2254 60),Z6470,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3493,Z7462,Z3493,Z3493⟩⟩,⟨⟨Z464,(R (R (R (R Z4889 u50 50) u51 51) u78 78) u114 114),Z464,Z464⟩,⟨Z1518,(R Z5532 u103 103),Z1518,Z1518⟩,⟨(R u111 Z2487 111),(R Z6789 u46 46),(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3727⟩,⟨⟨Z713,Z5074,Z713,Z713⟩,⟨(R Z1814 u103 103),(R (R (R Z5741 u50 50) u103 103) u114 114),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2843 117),(R Z6973 u95 95),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R (R Z3991 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4582,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1107,(R (R Z5271 u50 50) u114 114),Z1107,Z1107⟩,⟨Z2145,Z6122,Z2145,Z2145⟩,⟨(R u128 (R u111 Z3243 111) 128),Z7230,(R u128 (R u111 Z3243 111) 128),(R u128 (R u111 Z3243 111) 128)⟩⟩,⟨⟨Z302,(R (R Z4806 u78 78) u91 91),Z302,Z302⟩,⟨Z1316,Z5401,Z1316,Z1316⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6554 u46 46),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3572,(R Z7553 u46 46),Z3572,Z3572⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4946 u50 50) u114 114),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1565,Z5559,Z1565,Z1565⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6831,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3801⟩,⟨⟨Z771,(R (R Z5109 u50 50) u114 114),Z771,Z771⟩,⟨(R u117 Z1907 117),Z5788,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2929 57),Z7038,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R Z4098 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4687 u50 50) u114 114),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1127,Z5312,Z1127,Z1127⟩,⟨Z2178,Z6214,Z2178,Z2178⟩,⟨Z3372,(R Z7274 u46 46),Z3372,Z3372⟩⟩,⟨⟨(R u4 Z345 4),(R Z4842 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1346,(R (R (R Z5448 u50 50) u91 91) u114 114),Z1346,Z1346⟩,⟨Z2391,Z6654,Z2391,Z2391⟩,⟨Z3610,Z7644,Z3610,Z3610⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4996 u50 50) u114 114),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R Z5658 u51 51) u103 103),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u53 Z2736 53),Z6888,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3859⟩,⟨⟨(R Z885 u20 20),Z5163,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1963,(R Z5818 u51 51),Z1963,Z1963⟩,⟨(R u60 (R u57 Z2947 57) 60),(R Z7078 u46 46),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩,(R (R Z4166 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4750 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1176 u95 95),Z5339,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u111 Z2216 111),Z6358,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3424,Z7428,Z3424,Z3424⟩⟩,⟨⟨Z384,(R Z4867 u78 78),Z384,Z384⟩,⟨(R Z1470 u13 13),(R Z5481 u91 91),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u111 (R Z2449 u103 103) 111),Z6737,(R u111 (R Z2449 u103 103) 111),(R u111 (R Z2449 u103 103) 111)⟩,⟨Z3675,(R Z7719 u46 46),Z3675,Z3675⟩⟩,⟨⟨(R u77 Z644 77),(R (R Z5023 u50 50) u114 114),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R (R Z1735 u36 36) u50 50),(R Z5701 u51 51),(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨(R u56 (R u53 Z2756 53) 56),Z6912,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩,Z3882⟩,⟨⟨Z966,(R Z5197 u103 103),Z966,Z966⟩,⟨(R Z2001 u47 47),(R (R (R Z5856 u50 50) u51 51) u114 114),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z3015 57),Z7121,(R u57 Z3015 57),(R u57 Z3015 57)⟩,(R (R Z4291 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4490 u50 50) u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1065 117),Z5234,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u57 Z2095 57),Z6046,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 Z3196 128),(R Z7198 u46 46),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z251,(R (R Z4788 u78 78) u103 103),Z251,Z251⟩,⟨(R u121 Z1268 121),Z5383,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2269,Z6493,Z2269,Z2269⟩,⟨Z3503,(R Z7475 u46 46),Z3503,Z3503⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4897 u51 51) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1526 u32 32),(R (R (R Z5536 u50 50) u103 103) u114 114),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2491,Z6801,Z2491,Z2491⟩,Z3735⟩,⟨⟨(R u77 Z732 77),Z5086,(R u77 Z732 77),(R u77 Z732 77)⟩,⟨(R u68 Z1848 68),(R (R Z5755 u50 50) u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u56 (R u52 Z2878 52) 56),Z6977,(R u56 (R u52 Z2878 52) 56),(R u56 (R u52 Z2878 52) 56)⟩,(R (R (R Z4026 u50 50) u78 78) u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4624,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1114,Z5283,Z1114,Z1114⟩,⟨(R Z2161 u46 46),Z6138,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u128 (R u96 Z3306 96) 128),(R Z7239 u95 95),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨Z310,(R (R Z4812 u78 78) u91 91),Z310,Z310⟩,⟨Z1325,(R (R Z5407 u50 50) u114 114),Z1325,Z1325⟩,⟨(R u111 Z2322 111),(R Z6581 u95 95),(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨Z3585,Z7582,Z3585,Z3585⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4955 u91 91) u103 103),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1569,(R (R Z5566 u50 50) u114 114),Z1569,Z1569⟩,⟨(R Z2663 u116 116),Z6842,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3823⟩,⟨⟨(R Z783 u32 32),(R (R Z5132 u50 50) u114 114),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1928,Z5795,Z1928,Z1928⟩,⟨(R u121 Z2934 121),(R Z7044 u95 95),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4116⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4691 u50 50) u114 114),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1134,(R Z5317 u91 91),Z1134,Z1134⟩,⟨Z2182,Z6302,Z2182,Z2182⟩,⟨Z3382,Z7400,Z3382,Z3382⟩⟩,⟨⟨(R u4 Z352 4),(R Z4848 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1363,(R (R Z5456 u91 91) u103 103),Z1363,Z1363⟩,⟨(R Z2400 u78 78),(R Z6673 u46 46),(R Z2400 u78 78),(R Z2400 u78 78)⟩,⟨Z3633,(R Z7648 u46 46),Z3633,Z3633⟩⟩,⟨⟨(R u68 Z583 68),(R Z5004 u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5671,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u117 Z2741 117),Z6893,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3864⟩,⟨⟨Z901,Z5170,Z901,Z901⟩,⟨Z1967,(R (R Z5826 u50 50) u114 114),Z1967,Z1967⟩,⟨(R u57 Z2953 57),(R Z7091 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4190⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4757 u78 78) u103 103),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1180 u95 95),(R Z5358 u51 51),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u111 Z2222 111),Z6378,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3430,(R Z7435 u95 95),Z3430,Z3430⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z4871 u51 51) u78 78),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u77 Z1479 77),(R (R (R Z5488 u50 50) u91 91) u114 114),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R u111 (R Z2453 u103 103) 111),Z6742,(R u111 (R Z2453 u103 103) 111),(R u111 (R Z2453 u103 103) 111)⟩,⟨Z3686,(R (R Z7737 u46 46) u95 95),Z3686,Z3686⟩⟩,⟨⟨(R (R u77 Z648 77) u78 78),(R (R Z5036 u50 50) u114 114),(R (R u77 Z648 77) u78 78),(R (R u77 Z648 77) u78 78)⟩,⟨Z1749,(R Z5716 u103 103),Z1749,Z1749⟩,⟨(R u53 Z2763 53),Z6934,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3886⟩,⟨⟨(R u68 Z999 68),(R (R Z5202 u50 50) u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u56 Z2033 56),Z5958,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u60 (R u52 Z3072 52) 60),(R Z7128 u95 95),(R u60 (R u52 Z3072 52) 60),(R u60 (R u52 Z3072 52) 60)⟩,(R Z4314 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4362 u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1013 68),(R Z5210 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2067,Z5985,Z2067,Z2067⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7139 u95 95),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4763 u51 51) u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1210 96),(R Z5366 u103 103),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u111 Z2234 111),Z6426,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3469,Z7445,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4878 u51 51) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1505,(R (R (R Z5497 u50 50) u91 91) u114 114),Z1505,Z1505⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6758,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3710,(R Z7776 u95 95),Z3710,Z3710⟩⟩,⟨⟨Z664,(R (R Z5046 u50 50) u114 114),Z664,Z664⟩,⟨Z1765,(R (R (R Z5726 u50 50) u103 103) u114 114),Z1765,Z1765⟩,⟨Z2806,Z6941,Z2806,Z2806⟩,(R Z3982 u78 78)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4536 u51 51) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1087,(R Z5260 u103 103),Z1087,Z1087⟩,⟨(R u121 Z2121 121),Z6074,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3209,Z7217,Z3209,Z3209⟩⟩,⟨⟨(R Z276 u78 78),(R Z4798 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1282 u91 91),Z5390,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2289 u124 124),Z6514,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3542,(R Z7508 u46 46),Z3542,Z3542⟩⟩,⟨⟨Z512,Z4923,Z512,Z512⟩,⟨Z1535,(R (R Z5545 u50 50) u114 114),Z1535,Z1535⟩,⟨(R u128 Z2497 128),(R Z6820 u95 95),(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3756⟩,⟨⟨(R u77 Z742 77),(R (R (R Z5096 u50 50) u91 91) u114 114),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R u68 Z1862 68),Z5767,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2918 57),Z6995,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4046 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4652 u50 50) u114 114),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1120,(R Z5293 u51 51),Z1120,Z1120⟩,⟨Z2169,(R Z6154 u46 46),Z2169,Z2169⟩,⟨Z3341,Z7251,Z3341,Z3341⟩⟩,⟨⟨(R Z332 u103 103),(R Z4818 u78 78),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1335,(R Z5424 u91 91),Z1335,Z1335⟩,⟨Z2376,Z6606,Z2376,Z2376⟩,⟨Z3594,(R (R Z7601 u46 46) u95 95),Z3594,Z3594⟩⟩,⟨⟨(R u4 Z555 4),(R Z4968 u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1574 u32 32),(R (R Z5575 u50 50) u114 114),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u53 Z2725 53),Z6857,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3832⟩,⟨⟨(R u1 Z814 1),(R Z5146 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1952,(R (R (R Z5802 u50 50) u51 51) u114 114),Z1952,Z1952⟩,⟨(R u121 Z2940 121),Z7070,(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4130 u91 91)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4737 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1151,(R Z5325 u91 91),Z1151,Z1151⟩,⟨Z2187,Z6322,Z2187,Z2187⟩,⟨Z3412,Z7412,Z3412,Z3412⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R (R Z4853 u50 50) u78 78) u103 103) u114 114),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u60 Z1404 60),(R Z5466 u91 91),(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨(R u111 Z2434 111),(R Z6722 u95 95),(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3644,(R Z7678 u46 46),Z3644,Z3644⟩⟩,⟨⟨(R u68 Z592 68),Z5012,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1694 65),(R (R Z5687 u50 50) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2747 117),Z6904,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3875⟩,⟨⟨(R Z916 u114 114),Z5177,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1972,(R (R (R Z5838 u50 50) u51 51) u114 114),Z1972,Z1972⟩,⟨(R (R Z2998 u114 114) u124 124),(R Z7109 u95 95),(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩,(R (R Z4230 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4390,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u53 Z1038 53),(R Z5215 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z2079 u103 103) u120 120),Z6002,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7159 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4777 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1222 96),(R Z5372 u103 103),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u60 Z2245 60),Z6454,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3473,(R Z7449 u46 46),Z3473,Z3473⟩⟩,⟨⟨Z459,(R (R Z4884 u51 51) u78 78),Z459,Z459⟩,⟨Z1509,Z5523,Z1509,Z1509⟩,⟨(R u111 Z2484 111),Z6783,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3719,(R (R Z7787 u46 46) u95 95),Z3719,Z3719⟩⟩,⟨⟨Z705,Z5059,Z705,Z705⟩,⟨(R (R Z1790 u36 36) u51 51),(R Z5736 u103 103),(R (R Z1790 u36 36) u51 51),(R (R Z1790 u36 36) u51 51)⟩,⟨(R u53 Z2820 53),(R Z6967 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z3988 u78 78)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4561,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1099,(R Z5267 u103 103),Z1099,Z1099⟩,⟨Z2131,Z6102,Z2131,Z2131⟩,⟨(R (R Z3234 u47 47) u64 64),Z7227,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z290,(R (R Z4803 u78 78) u91 91),Z290,Z290⟩,⟨Z1302,Z5396,Z1302,Z1302⟩,⟨(R Z2293 u124 124),Z6538,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3563,Z7526,Z3563,Z3563⟩⟩,⟨⟨Z518,Z4935,Z518,Z518⟩,⟨Z1544,(R (R Z5553 u50 50) u114 114),Z1544,Z1544⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6825 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3761⟩,⟨⟨Z762,Z5105,Z762,Z762⟩,⟨(R u53 Z1885 53),(R (R (R Z5774 u50 50) u51 51) u114 114),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2926 57),(R (R Z7005 u46 46) u95 95),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4080 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4676 u50 50) u51 51) u114 114),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1124,(R (R Z5301 u50 50) u114 114),Z1124,Z1124⟩,⟨Z2175,Z6202,Z2175,Z2175⟩,⟨Z3355,(R (R Z7261 u46 46) u95 95),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z339 4),(R Z4825 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1339,(R (R Z5443 u91 91) u103 103),Z1339,Z1339⟩,⟨Z2382,Z6634,Z2382,Z2382⟩,⟨Z3603,(R Z7634 u95 95),Z3603,Z3603⟩⟩,⟨⟨(R u4 Z563 4),Z4977,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1644 96),(R Z5654 u103 103),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u53 Z2731 53),(R Z6870 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3840⟩,⟨⟨(R u65 Z851 65),Z5157,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1959,(R Z5810 u51 51),Z1959,Z1959⟩,⟨(R u121 Z2944 121),Z7074,(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4146 u103 103)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4744 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1161,Z5332,Z1161,Z1161⟩,⟨(R Z2210 u47 47),(R Z6333 u46 46),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3418,Z7424,Z3418,Z3418⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4862 u50 50) u78 78) u114 114),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5474 u91 91),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u111 Z2443 111),Z6733,(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨Z3651,(R Z7699 u95 95),Z3651,Z3651⟩⟩,⟨⟨(R u77 Z639 77),Z5019,(R u77 Z639 77),(R u77 Z639 77)⟩,⟨Z1712,(R (R Z5696 u50 50) u114 114),Z1712,Z1712⟩,⟨(R u117 Z2752 117),(R Z6908 u95 95),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3879⟩,⟨⟨(R (R Z942 u20 20) u51 51),Z5192,(R (R Z942 u20 20) u51 51),(R (R Z942 u20 20) u51 51)⟩,⟨Z1976,(R Z5846 u51 51),Z1976,Z1976⟩,⟨(R u60 (R u57 Z3003 57) 60),(R Z7114 u46 46),(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩,Z4284⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4469 u103 103),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1058 117),Z5228,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2083,Z6030,Z2083,Z2083⟩,⟨(R (R Z3181 u46 46) u64 64),Z7192,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z248,(R (R Z4784 u78 78) u91 91),Z248,Z248⟩,⟨(R u57 Z1242 57),(R (R Z5376 u50 50) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u60 Z2258 60),Z6474,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3495,(R Z7464 u46 46),Z3495,Z3495⟩⟩,⟨⟨Z466,(R (R (R Z4892 u50 50) u78 78) u114 114),Z466,Z466⟩,⟨Z1519,(R Z5533 u103 103),Z1519,Z1519⟩,⟨(R u128 (R u111 Z2488 111) 128),Z6796,(R u128 (R u111 Z2488 111) 128),(R u128 (R u111 Z2488 111) 128)⟩,Z3729⟩,⟨⟨Z722,(R Z5077 u103 103),Z722,Z722⟩,⟨Z1815,(R (R (R Z5742 u50 50) u103 103) u114 114),Z1815,Z1815⟩,⟨(R u117 Z2845 117),Z6974,(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z4010 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4586,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1108,Z5276,Z1108,Z1108⟩,⟨Z2151,Z6126,Z2151,Z2151⟩,⟨(R u128 (R u111 Z3245 111) 128),Z7231,(R u128 (R u111 Z3245 111) 128),(R u128 (R u111 Z3245 111) 128)⟩⟩,⟨⟨Z303,(R (R (R (R Z4807 u50 50) u78 78) u91 91) u114 114),Z303,Z303⟩,⟨Z1317,Z5402,Z1317,Z1317⟩,⟨(R (R (R Z2318 u13 13) u46 46) u47 47),(R Z6570 u95 95),(R (R (R Z2318 u13 13) u46 46) u47 47),(R (R (R Z2318 u13 13) u46 46) u47 47)⟩,⟨Z3574,Z7568,Z3574,Z3574⟩⟩,⟨⟨Z541,Z4951,Z541,Z541⟩,⟨Z1566,(R (R Z5560 u50 50) u114 114),Z1566,Z1566⟩,⟨Z2658,Z6833,Z2658,Z2658⟩,Z3803⟩,⟨⟨Z773,Z5113,Z773,Z773⟩,⟨(R u117 Z1914 117),Z5789,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2930 121),Z7041,(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R Z4099 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4688 u50 50) u114 114),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1128,(R Z5313 u91 91),Z1128,Z1128⟩,⟨Z2179,(R Z6218 u46 46),Z2179,Z2179⟩,⟨Z3373,(R Z7279 u46 46),Z3373,Z3373⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4843 u50 50) u78 78) u114 114),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1347,(R Z5453 u91 91),Z1347,Z1347⟩,⟨(R Z2396 u78 78),(R Z6657 u46 46),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3611,Z7645,Z3611,Z3611⟩⟩,⟨⟨(R u68 Z577 68),Z5001,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1649 96),(R Z5661 u103 103),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u117 Z2737 117),Z6889,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3860⟩,⟨⟨(R (R Z888 u20 20) u50 50),Z5164,(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1964,Z5821,Z1964,Z1964⟩,⟨(R u60 (R u57 Z2949 57) 60),Z7085,(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩,Z4184⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4752 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1177 u95 95),(R Z5352 u103 103),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2219,Z6362,Z2219,Z2219⟩,⟨Z3425,Z7429,Z3425,Z3425⟩⟩,⟨⟨Z387,(R Z4868 u78 78),Z387,Z387⟩,⟨(R Z1471 u13 13),(R (R (R Z5482 u50 50) u91 91) u114 114),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R u111 Z2450 111),Z6738,(R u111 Z2450 111),(R u111 Z2450 111)⟩,⟨Z3680,(R Z7723 u46 46),Z3680,Z3680⟩⟩,⟨⟨(R u77 Z645 77),Z5027,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R (R Z1736 u36 36) u50 50),(R Z5708 u103 103),(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,⟨(R u56 (R u53 Z2757 53) 56),(R Z6913 u46 46),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩,Z3883⟩,⟨⟨(R Z967 u91 91),Z5198,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z2002 u47 47),(R (R Z5862 u50 50) u114 114),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u121 Z3036 121),Z7122,(R u121 Z3036 121),(R u121 Z3036 121)⟩,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4520 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1067 117),(R Z5247 u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2112 121),Z6050,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u128 Z3197 128),Z7204,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z254,(R Z4792 u78 78),Z254,Z254⟩,⟨(R u121 Z1270 121),(R (R Z5384 u50 50) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2270,Z6494,Z2270,Z2270⟩,⟨Z3505,(R Z7479 u46 46),Z3505,Z3505⟩⟩,⟨⟨(R Z488 u78 78),(R Z4903 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u96 Z1527 96),(R Z5540 u103 103),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u128 Z2492 128),Z6807,(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3737⟩,⟨⟨(R u77 Z733 77),Z5087,(R u77 Z733 77),(R u77 Z733 77)⟩,⟨(R u68 Z1851 68),(R Z5756 u51 51),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R u56 Z2883 56) u64 64),(R Z6978 u46 46),(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩,(R (R (R Z4027 u50 50) u78 78) u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4626 u50 50) u114 114),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1115,Z5284,Z1115,Z1115⟩,⟨Z2163,Z6142,Z2163,Z2163⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),Z7242,(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨Z321,(R Z4814 u78 78),Z321,Z321⟩,⟨Z1326,(R Z5411 u51 51),Z1326,Z1326⟩,⟨(R u111 (R u77 Z2325 77) 111),(R Z6582 u95 95),(R u111 (R u77 Z2325 77) 111),(R u111 (R u77 Z2325 77) 111)⟩,⟨Z3586,(R Z7584 u46 46),Z3586,Z3586⟩⟩,⟨⟨Z546,(R Z4956 u91 91),Z546,Z546⟩,⟨Z1570,(R Z5567 u51 51),Z1570,Z1570⟩,⟨Z2665,Z6843,Z2665,Z2665⟩,Z3826⟩,⟨⟨(R Z784 u32 32),(R Z5139 u103 103),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1937,(R (R Z5796 u50 50) u114 114),Z1937,Z1937⟩,⟨(R u121 Z2936 121),Z7047,(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4118⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u20 20) u36 36),(R (R Z4692 u50 50) u114 114),(R (R (R u4 Z158 4) u20 20) u36 36),(R (R (R u4 Z158 4) u20 20) u36 36)⟩,⟨Z1135,(R Z5318 u91 91),Z1135,Z1135⟩,⟨Z2183,Z6306,Z2183,Z2183⟩,⟨Z3384,Z7401,Z3384,Z3384⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4849 u78 78) u103 103),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1364,(R (R Z5457 u91 91) u103 103),Z1364,Z1364⟩,⟨(R u111 Z2428 111),(R Z6674 u46 46),(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3635,(R Z7654 u95 95),Z3635,Z3635⟩⟩,⟨⟨(R u68 Z586 68),(R Z5005 u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R (R Z5674 u50 50) u114 114),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u117 Z2742 117),Z6895,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3866⟩,⟨⟨Z911,Z5171,Z911,Z911⟩,⟨Z1968,(R (R Z5827 u50 50) u114 114),Z1968,Z1968⟩,⟨(R u57 Z2956 57),Z7095,(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4194 u91 91)⟩⟩,⟨⟨⟨Z175,(R Z4759 u78 78),Z175,Z175⟩,⟨(R Z1181 u95 95),Z5362,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u111 Z2226 111),Z6382,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3452,Z7438,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z421 65),(R Z4874 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u77 Z1481 77),(R (R Z5489 u51 51) u91 91),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨Z2454,Z6743,Z2454,Z2454⟩,⟨Z3691,Z7743,Z3691,Z3691⟩⟩,⟨⟨(R (R u77 Z649 77) u78 78),Z5040,(R (R u77 Z649 77) u78 78),(R (R u77 Z649 77) u78 78)⟩,⟨Z1760,(R Z5718 u103 103),Z1760,Z1760⟩,⟨(R u117 Z2787 117),Z6935,(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z3974 u78 78)⟩,⟨⟨(R u68 Z1002 68),(R Z5203 u51 51),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u56 Z2038 56),Z5962,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7129,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩,(R (R Z4326 u91 91) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4366 u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1023,(R (R Z5211 u91 91) u103 103),Z1023,Z1023⟩,⟨Z2071,Z5986,Z2071,Z2071⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7141 u46 46) u95 95),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4766 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1213 96),(R (R (R Z5367 u50 50) u103 103) u114 114),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2239,Z6430,Z2239,Z2239⟩,⟨Z3470,Z7446,Z3470,Z3470⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z4881 u78 78),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1506,(R (R (R Z5498 u50 50) u91 91) u114 114),Z1506,Z1506⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6760 u46 46),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3713,(R (R Z7778 u46 46) u95 95),Z3713,Z3713⟩⟩,⟨⟨Z666,Z5056,Z666,Z666⟩,⟨(R Z1787 u36 36),(R Z5730 u103 103),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u56 (R u53 Z2808 53) 56),(R Z6942 u46 46),(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩,(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4552 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1088,(R Z5261 u103 103),Z1088,Z1088⟩,⟨(R u121 Z2123 121),Z6078,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3211,Z7220,Z3211,Z3211⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4799 u78 78) u91 91),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1288,(R (R Z5391 u50 50) u114 114),Z1288,Z1288⟩,⟨Z2290,(R Z6517 u46 46),Z2290,Z2290⟩,⟨Z3547,Z7516,Z3547,Z3547⟩⟩,⟨⟨Z514,Z4925,Z514,Z514⟩,⟨(R u96 Z1537 96),Z5550,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2498,Z6821,Z2498,Z2498⟩,Z3758⟩,⟨⟨(R u111 (R u77 Z744 77) 111),(R Z5100 u91 91),(R u111 (R u77 Z744 77) 111),(R u111 (R u77 Z744 77) 111)⟩,⟨(R Z1865 u116 116),(R (R Z5768 u50 50) u114 114),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u57 Z2920 57),(R Z6997 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4047 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4670,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1121,Z5296,Z1121,Z1121⟩,⟨Z2171,Z6174,Z2171,Z2171⟩,⟨Z3351,(R Z7253 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R Z333 u103 103),(R Z4819 u78 78),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1336,(R (R (R Z5425 u50 50) u91 91) u114 114),Z1336,Z1336⟩,⟨Z2377,Z6610,Z2377,Z2377⟩,⟨Z3595,(R Z7619 u46 46),Z3595,Z3595⟩⟩,⟨⟨(R u4 Z557 4),Z4969,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1577 u32 32),(R (R Z5576 u50 50) u114 114),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u53 Z2726 53),Z6858,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3833⟩,⟨⟨(R u65 Z840 65),(R Z5147 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1954,(R (R Z5805 u50 50) u114 114),Z1954,Z1954⟩,⟨(R u121 Z2941 121),Z7071,(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4132 u91 91)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4740 u78 78) u103 103),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1153,(R Z5326 u91 91),Z1153,Z1153⟩,⟨Z2188,Z6326,Z2188,Z2188⟩,⟨Z3413,Z7418,Z3413,Z3413⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4857 u78 78) u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1415 u20 20) u32 32),(R (R (R Z5467 u50 50) u91 91) u114 114),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u111 Z2437 111),Z6725,(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3645,(R Z7688 u95 95),Z3645,Z3645⟩⟩,⟨⟨Z595,Z5014,Z595,Z595⟩,⟨(R u65 Z1698 65),Z5691,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2748 117),Z6905,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3876⟩,⟨⟨Z917,(R (R Z5181 u50 50) u114 114),Z917,Z917⟩,⟨Z1973,(R (R Z5841 u50 50) u114 114),Z1973,Z1973⟩,⟨Z2999,Z7110,Z2999,Z2999⟩,Z4258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4398 u50 50) u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1041 53),(R (R (R Z5216 u50 50) u91 91) u114 114),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R (R Z2080 u103 103) u120 120),Z6006,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z3158,(R Z7163 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R (R (R Z4778 u50 50) u78 78) u114 114),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨(R Z1231 u120 120),Z5373,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u60 Z2248 60),Z6456,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3488,(R Z7455 u95 95),Z3488,Z3488⟩⟩,⟨⟨Z461,(R Z4887 u78 78),Z461,Z461⟩,⟨Z1510,Z5525,Z1510,Z1510⟩,⟨(R u111 Z2485 111),(R Z6784 u95 95),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3722,(R Z7833 u46 46),Z3722,Z3722⟩⟩,⟨⟨Z710,(R Z5068 u51 51),Z710,Z710⟩,⟨Z1805,(R Z5737 u103 103),Z1805,Z1805⟩,⟨(R u53 Z2821 53),Z6971,(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R (R Z3989 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4563,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1103,Z5268,Z1103,Z1103⟩,⟨Z2136,Z6110,Z2136,Z2136⟩,⟨(R (R Z3235 u47 47) u64 64),Z7228,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z296,(R (R Z4804 u78 78) u91 91),Z296,Z296⟩,⟨Z1305,(R (R Z5397 u50 50) u114 114),Z1305,Z1305⟩,⟨(R Z2294 u124 124),Z6546,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3566,(R Z7527 u46 46),Z3566,Z3566⟩⟩,⟨⟨Z526,Z4936,Z526,Z526⟩,⟨(R Z1551 u78 78),Z5557,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6829,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3762⟩,⟨⟨Z765,Z5107,Z765,Z765⟩,⟨(R u117 Z1903 117),(R (R Z5777 u50 50) u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2927 57),(R Z7023 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z4088⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4685 u50 50) u114 114),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1125,(R (R Z5302 u50 50) u114 114),Z1125,Z1125⟩,⟨Z2176,Z6206,Z2176,Z2176⟩,⟨Z3357,Z7266,Z3357,Z3357⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4838 u78 78) u103 103),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1340,(R Z5446 u91 91),Z1340,Z1340⟩,⟨Z2385,(R Z6638 u46 46),Z2385,Z2385⟩,⟨Z3606,Z7637,Z3606,Z3606⟩⟩,⟨⟨(R u4 Z564 4),Z4978,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5655 u103 103),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u53 Z2732 53),(R Z6874 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3854⟩,⟨⟨Z859,Z5158,Z859,Z859⟩,⟨Z1961,Z5816,Z1961,Z1961⟩,⟨(R u121 Z2945 121),Z7076,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4150⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4745 u50 50) u78 78) u114 114),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1165,Z5333,Z1165,Z1165⟩,⟨(R Z2212 u47 47),(R Z6334 u46 46),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3420,(R Z7425 u95 95),Z3420,Z3420⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4863 u51 51) u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1447,(R (R (R Z5475 u50 50) u91 91) u114 114),Z1447,Z1447⟩,⟨(R u111 Z2446 111),Z6734,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3671,(R (R Z7701 u46 46) u95 95),Z3671,Z3671⟩⟩,⟨⟨(R u77 Z640 77),Z5020,(R u77 Z640 77),(R u77 Z640 77)⟩,⟨Z1717,(R (R Z5697 u50 50) u114 114),Z1717,Z1717⟩,⟨Z2753,Z6910,Z2753,Z2753⟩,Z3880⟩,⟨⟨Z956,(R Z5193 u91 91),Z956,Z956⟩,⟨Z1984,Z5852,Z1984,Z1984⟩,⟨(R u57 Z3011 57),Z7118,(R u57 Z3011 57),(R u57 Z3011 57)⟩,Z4288⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4471 u103 103),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1059 117),(R (R Z5229 u50 50) u114 114),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u57 Z2086 57),Z6034,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7196,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z249,(R Z4785 u78 78),Z249,Z249⟩,⟨(R u57 Z1248 57),Z5381,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u60 Z2261 60),(R Z6478 u46 46),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3498,(R Z7470 u46 46),Z3498,Z3498⟩⟩,⟨⟨Z476,(R (R (R Z4893 u50 50) u78 78) u114 114),Z476,Z476⟩,⟨Z1520,(R Z5534 u103 103),Z1520,Z1520⟩,⟨(R u111 Z2489 111),Z6798,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3732⟩,⟨⟨(R (R Z728 u13 13) u47 47),Z5080,(R (R Z728 u13 13) u47 47),(R (R Z728 u13 13) u47 47)⟩,⟨(R Z1816 u103 103),(R Z5752 u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2847 117),Z6975,(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R Z4024 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4598 u50 50) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1110,Z5277,Z1110,Z1110⟩,⟨(R Z2157 u46 46),Z6129,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u128 (R u96 Z3294 96) 128),Z7232,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨Z304,(R (R (R Z4808 u51 51) u78 78) u91 91),Z304,Z304⟩,⟨Z1319,(R (R (R Z5403 u50 50) u51 51) u114 114),Z1319,Z1319⟩,⟨(R (R (R Z2319 u13 13) u46 46) u47 47),(R Z6574 u95 95),(R (R (R Z2319 u13 13) u46 46) u47 47),(R (R (R Z2319 u13 13) u46 46) u47 47)⟩,⟨Z3575,(R Z7574 u46 46),Z3575,Z3575⟩⟩,⟨⟨(R Z543 u91 91),(R Z4952 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1567,Z5564,Z1567,Z1567⟩,⟨(R Z2660 u116 116),(R Z6835 u46 46),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3806⟩,⟨⟨(R Z779 u32 32),Z5114,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1919 u103 103),(R (R Z5790 u50 50) u114 114),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u121 Z2932 121),Z7042,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R Z4100 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4689 u50 50) u114 114),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1129,(R Z5315 u91 91),Z1129,Z1129⟩,⟨Z2180,Z6294,Z2180,Z2180⟩,⟨Z3375,(R Z7283 u46 46),Z3375,Z3375⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4844 u51 51) u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1349,(R (R Z5454 u91 91) u103 103),Z1349,Z1349⟩,⟨(R Z2397 u78 78),(R Z6658 u46 46),(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨Z3613,Z7646,Z3613,Z3613⟩⟩,⟨⟨(R u68 Z580 68),(R Z5002 u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5662 u103 103),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u117 Z2738 117),Z6891,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3861⟩,⟨⟨(R (R Z890 u20 20) u50 50),Z5165,(R (R Z890 u20 20) u50 50),(R (R Z890 u20 20) u50 50)⟩,⟨Z1965,Z5822,Z1965,Z1965⟩,⟨(R u60 (R u57 Z2950 57) 60),Z7087,(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩,Z4186⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4753 u78 78) u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1178,Z5355,Z1178,Z1178⟩,⟨(R u111 Z2220 111),Z6370,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3427,(R Z7430 u46 46),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z389 1),(R Z4869 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1472 u13 13),(R Z5486 u91 91),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u111 (R Z2451 u103 103) 111),(R Z6739 u95 95),(R u111 (R Z2451 u103 103) 111),(R u111 (R Z2451 u103 103) 111)⟩,⟨Z3682,(R Z7735 u95 95),Z3682,Z3682⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),Z5029,(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨(R (R Z1738 u36 36) u50 50),(R (R (R Z5711 u50 50) u103 103) u114 114),(R (R Z1738 u36 36) u50 50),(R (R Z1738 u36 36) u50 50)⟩,⟨(R u53 Z2761 53),Z6932,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3884⟩,⟨⟨(R Z968 u91 91),Z5200,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2030,(R Z5868 u51 51),Z2030,Z2030⟩,⟨(R u121 Z3037 121),Z7123,(R u121 Z3037 121),(R u121 Z3037 121)⟩,Z4310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4530 u50 50) u103 103) u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1069 117),Z5250,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2115 121),Z6054,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u128 Z3198 128),Z7205,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z264,(R (R (R Z4793 u50 50) u78 78) u114 114),Z264,Z264⟩,⟨(R u121 Z1271 121),(R Z5385 u51 51),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2272,Z6502,Z2272,Z2272⟩,⟨Z3531,Z7501,Z3531,Z3531⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4915 u50 50) u114 114),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u96 Z1528 96),(R Z5541 u103 103),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u128 Z2494 128),(R Z6809 u95 95),(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3738⟩,⟨⟨(R u111 (R u77 Z735 77) 111),(R Z5088 u91 91),(R u111 (R u77 Z735 77) 111),(R u111 (R u77 Z735 77) 111)⟩,⟨(R u68 Z1853 68),Z5759,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2914 57),(R Z6983 u95 95),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R (R (R Z4028 u50 50) u78 78) u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4628 u50 50) u114 114),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1116,(R (R Z5286 u50 50) u114 114),Z1116,Z1116⟩,⟨Z2164,Z6146,Z2164,Z2164⟩,⟨Z3317,(R Z7244 u46 46),Z3317,Z3317⟩⟩,⟨⟨Z328,(R (R Z4815 u78 78) u103 103),Z328,Z328⟩,⟨Z1328,Z5417,Z1328,Z1328⟩,⟨(R u111 (R u77 Z2334 77) 111),(R (R Z6585 u46 46) u95 95),(R u111 (R u77 Z2334 77) 111),(R u111 (R u77 Z2334 77) 111)⟩,⟨Z3589,(R Z7588 u95 95),Z3589,Z3589⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4960 u50 50) u91 91) u114 114),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1571,Z5570,Z1571,Z1571⟩,⟨(R u53 Z2721 53),(R Z6844 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3827⟩,⟨⟨(R u96 Z794 96),(R Z5140 u103 103),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R Z1945 u46 46),(R Z5797 u51 51),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2937 121),Z7048,(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4120⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4730,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1137,(R Z5319 u91 91),Z1137,Z1137⟩,⟨Z2184,Z6310,Z2184,Z2184⟩,⟨Z3385,(R Z7402 u95 95),Z3385,Z3385⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4850 u78 78) u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1367,(R (R (R (R Z5458 u50 50) u91 91) u103 103) u114 114),Z1367,Z1367⟩,⟨(R u111 Z2430 111),Z6716,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3639,(R (R Z7656 u46 46) u95 95),Z3639,Z3639⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z5006 u50 50) u103 103) u114 114),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1659,Z5679,Z1659,Z1659⟩,⟨(R u117 Z2743 117),Z6896,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3868⟩,⟨⟨(R Z913 u114 114),(R (R Z5172 u50 50) u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1969,(R Z5830 u51 51),Z1969,Z1969⟩,⟨(R u121 Z2978 121),(R Z7098 u95 95),(R u121 Z2978 121),(R u121 Z2978 121)⟩,(R Z4196 u91 91)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4760 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1182,(R Z5363 u103 103),Z1182,Z1182⟩,⟨(R u111 Z2228 111),(R Z6386 u46 46),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3460,Z7439,Z3460,Z3460⟩⟩,⟨⟨(R u65 Z422 65),(R Z4875 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u77 Z1490 77),(R Z5492 u91 91),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨Z2472,(R Z6744 u46 46),Z2472,Z2472⟩,⟨Z3696,Z7754,Z3696,Z3696⟩⟩,⟨⟨(R (R u77 Z650 77) u78 78),Z5041,(R (R u77 Z650 77) u78 78),(R (R u77 Z650 77) u78 78)⟩,⟨(R Z1761 u114 114),(R (R (R Z5719 u50 50) u103 103) u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u117 Z2788 117),Z6936,(R u117 Z2788 117),(R u117 Z2788 117)⟩,(R Z3977 u78 78)⟩,⟨⟨(R u68 Z1004 68),Z5206,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u56 Z2044 56),Z5970,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7131,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,(R Z4330 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4378 u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1027 53),(R Z5213 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z2077 u103 103) u120 120),Z5990,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7146,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),(R Z4767 u78 78),(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨(R u96 Z1216 96),(R (R Z5368 u51 51) u103 103),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2242,(R Z6434 u46 46),Z2242,Z2242⟩,⟨Z3471,Z7447,Z3471,Z3471⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z4882 u78 78),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1507,(R Z5508 u91 91),Z1507,Z1507⟩,⟨(R (R Z2480 u46 46) u64 64),Z6781,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3716,(R Z7782 u95 95),Z3716,Z3716⟩⟩,⟨⟨Z669,Z5057,Z669,Z669⟩,⟨(R (R Z1788 u36 36) u51 51),(R Z5731 u103 103),(R (R Z1788 u36 36) u51 51),(R (R Z1788 u36 36) u51 51)⟩,⟨(R u56 (R u53 Z2809 53) 56),(R Z6950 u95 95),(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩,(R Z3986 u78 78)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4556,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1090,(R (R Z5263 u51 51) u103 103),Z1090,Z1090⟩,⟨(R u121 Z2125 121),Z6082,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7221,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4801 u78 78) u91 91),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1299,(R Z5392 u51 51),Z1299,Z1299⟩,⟨(R Z2291 u124 124),(R Z6518 u46 46),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3548,(R Z7518 u46 46),Z3548,Z3548⟩⟩,⟨⟨Z515,Z4927,Z515,Z515⟩,⟨(R u96 Z1539 96),Z5551,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u128 Z2499 128),Z6823,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3759⟩,⟨⟨(R u111 (R u77 Z746 77) 111),(R Z5101 u91 91),(R u111 (R u77 Z746 77) 111),(R u111 (R u77 Z746 77) 111)⟩,⟨(R u53 Z1874 53),(R Z5769 u51 51),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2921 57),(R Z7003 u95 95),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z4056⟩⟩,⟨⟨⟨Z88,Z4672,Z88,Z88⟩,⟨Z1122,Z5297,Z1122,Z1122⟩,⟨Z2173,Z6190,Z2173,Z2173⟩,⟨Z3352,(R Z7259 u95 95),Z3352,Z3352⟩⟩,⟨⟨Z334,(R (R (R Z4820 u50 50) u78 78) u114 114),Z334,Z334⟩,⟨Z1337,(R Z5429 u91 91),Z1337,Z1337⟩,⟨Z2379,(R Z6614 u46 46),Z2379,Z2379⟩,⟨Z3596,(R Z7623 u46 46),Z3596,Z3596⟩⟩,⟨⟨(R u4 Z560 4),Z4970,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1578 u32 32),Z5586,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u53 Z2728 53),(R Z6865 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3835⟩,⟨⟨(R u65 Z843 65),(R (R Z5151 u50 50) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1955,(R (R Z5806 u50 50) u114 114),Z1955,Z1955⟩,⟨(R u121 Z2942 121),Z7072,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4136⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4742 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1154,(R Z5329 u103 103),Z1154,Z1154⟩,⟨Z2189,Z6329,Z2189,Z2189⟩,⟨Z3415,(R Z7419 u46 46),Z3415,Z3415⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4858 u78 78) u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1431 96),(R Z5472 u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u111 Z2439 111),Z6726,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3647,Z7691,Z3647,Z3647⟩⟩,⟨⟨(R u77 Z637 77),(R (R Z5015 u50 50) u114 114),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R u65 Z1700 65),Z5692,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2750 117),Z6906,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3877⟩,⟨⟨(R Z938 u20 20),(R (R Z5182 u50 50) u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1974,(R (R Z5842 u50 50) u114 114),Z1974,Z1974⟩,⟨(R u60 (R u57 Z3000 57) 60),Z7112,(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩,(R Z4270 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4414,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1053 117),(R Z5220 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z2081 u103 103) u120 120),Z6010,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7190,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),(R Z4782 u78 78),(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1235,Z5374,Z1235,Z1235⟩,⟨Z2249,Z6462,Z2249,Z2249⟩,⟨Z3489,(R (R Z7457 u46 46) u95 95),Z3489,Z3489⟩⟩,⟨⟨Z462,(R Z4888 u78 78),Z462,Z462⟩,⟨Z1517,(R (R Z5526 u50 50) u114 114),Z1517,Z1517⟩,⟨(R u128 (R u111 Z2486 111) 128),Z6787,(R u128 (R u111 Z2486 111) 128),(R u128 (R u111 Z2486 111) 128)⟩,Z3725⟩,⟨⟨Z711,Z5072,Z711,Z711⟩,⟨(R Z1813 u103 103),(R (R (R (R Z5738 u50 50) u51 51) u103 103) u114 114),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2822 53),Z6972,(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R (R Z3990 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4566 u50 50) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1105,Z5270,Z1105,Z1105⟩,⟨Z2140,Z6114,Z2140,Z2140⟩,⟨(R Z3237 u47 47),(R Z7229 u95 95),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z301,(R (R Z4805 u78 78) u91 91),Z301,Z301⟩,⟨Z1311,(R Z5398 u51 51),Z1311,Z1311⟩,⟨Z2295,Z6550,Z2295,Z2295⟩,⟨Z3570,(R Z7533 u95 95),Z3570,Z3570⟩⟩,⟨⟨Z532,(R Z4937 u91 91),Z532,Z532⟩,⟨Z1564,Z5558,Z1564,Z1564⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6830 u95 95),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3763⟩,⟨⟨Z767,Z5108,Z767,Z767⟩,⟨(R u117 Z1905 117),(R (R Z5778 u50 50) u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2928 57),(R Z7027 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4092⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4686 u50 50) u114 114),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1126,(R Z5306 u51 51),Z1126,Z1126⟩,⟨Z2177,Z6210,Z2177,Z2177⟩,⟨Z3359,Z7272,Z3359,Z3359⟩⟩,⟨⟨(R u4 Z341 4),(R Z4841 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1344,(R Z5447 u91 91),Z1344,Z1344⟩,⟨Z2388,Z6653,Z2388,Z2388⟩,⟨Z3609,(R Z7643 u95 95),Z3609,Z3609⟩⟩,⟨⟨(R u4 Z566 4),(R Z4991 u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R (R Z5657 u50 50) u103 103) u114 114),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u53 Z2735 53),Z6884,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3858⟩,⟨⟨Z864,(R (R Z5159 u50 50) u114 114),Z864,Z864⟩,⟨Z1962,(R (R Z5817 u50 50) u114 114),Z1962,Z1962⟩,⟨Z2946,Z7077,Z2946,Z2946⟩,Z4162⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4749 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1174,Z5338,Z1174,Z1174⟩,⟨Z2213,Z6354,Z2213,Z2213⟩,⟨Z3422,Z7426,Z3422,Z3422⟩⟩,⟨⟨(R u68 Z379 68),(R Z4866 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1469,(R Z5479 u91 91),Z1469,Z1469⟩,⟨(R u111 (R Z2448 u103 103) 111),Z6736,(R u111 (R Z2448 u103 103) 111),(R u111 (R Z2448 u103 103) 111)⟩,⟨Z3672,(R Z7708 u46 46),Z3672,Z3672⟩⟩,⟨⟨(R u77 Z641 77),Z5022,(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R Z1734 u36 36),(R Z5700 u51 51),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u56 (R u53 Z2755 53) 56),Z6911,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩,Z3881⟩,⟨⟨(R Z964 u91 91),Z5194,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1998 u47 47),(R (R (R Z5855 u50 50) u51 51) u114 114),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z3012 57),Z7120,(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R (R Z4290 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4472 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1064 117),Z5233,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u57 Z2089 57),Z6042,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3183 u46 46),Z7197,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z250,(R Z4787 u78 78),Z250,Z250⟩,⟨(R u57 Z1254 57),Z5382,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2264 u36 36),(R Z6480 u46 46),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3501,Z7474,Z3501,Z3501⟩⟩,⟨⟨Z482,(R (R Z4896 u51 51) u78 78),Z482,Z482⟩,⟨(R Z1521 u32 32),(R Z5535 u103 103),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u128 (R u111 Z2490 111) 128),Z6800,(R u128 (R u111 Z2490 111) 128),(R u128 (R u111 Z2490 111) 128)⟩,Z3733⟩,⟨⟨(R (R Z729 u13 13) u47 47),Z5081,(R (R Z729 u13 13) u47 47),(R (R Z729 u13 13) u47 47)⟩,⟨(R Z1817 u103 103),Z5753,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2857 u103 103) u120 120),Z6976,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,(R (R (R Z4025 u50 50) u78 78) u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4604 u51 51),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1113,Z5278,Z1113,Z1113⟩,⟨(R Z2159 u46 46),Z6130,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7238,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨Z306,(R (R Z4811 u78 78) u91 91),Z306,Z306⟩,⟨Z1320,(R (R Z5406 u50 50) u114 114),Z1320,Z1320⟩,⟨(R (R Z2320 u13 13) u46 46),(R Z6578 u95 95),(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨Z3583,Z7578,Z3583,Z3583⟩⟩,⟨⟨(R Z544 u91 91),(R Z4954 u91 91),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1568,Z5565,Z1568,Z1568⟩,⟨(R Z2661 u116 116),(R Z6839 u95 95),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3809⟩,⟨⟨Z780,Z5129,Z780,Z780⟩,⟨Z1924,(R Z5791 u51 51),Z1924,Z1924⟩,⟨(R u121 Z2933 121),Z7043,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4104 u51 51)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4690 u50 50) u114 114),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1132,(R (R Z5316 u91 91) u103 103),Z1132,Z1132⟩,⟨Z2181,Z6298,Z2181,Z2181⟩,⟨Z3376,Z7399,Z3376,Z3376⟩⟩,⟨⟨(R u4 Z351 4),(R Z4847 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1358,(R (R Z5455 u91 91) u103 103),Z1358,Z1358⟩,⟨(R Z2398 u78 78),(R Z6660 u46 46),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3620,Z7647,Z3620,Z3620⟩⟩,⟨⟨(R u68 Z581 68),(R Z5003 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5666 u50 50) u114 114),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u117 Z2740 117),(R Z6892 u95 95),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3862⟩,⟨⟨Z895,(R (R Z5166 u50 50) u114 114),Z895,Z895⟩,⟨Z1966,(R (R (R Z5823 u50 50) u51 51) u114 114),Z1966,Z1966⟩,⟨(R u57 Z2952 57),Z7089,(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4188⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4754 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1179 u95 95),Z5356,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u111 Z2221 111),Z6374,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z3428,Z7434,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4870 u50 50) u78 78) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1473 u13 13),(R Z5487 u91 91),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u111 (R Z2452 u103 103) 111),Z6740,(R u111 (R Z2452 u103 103) 111),(R u111 (R Z2452 u103 103) 111)⟩,⟨Z3684,(R Z7736 u95 95),Z3684,Z3684⟩⟩,⟨⟨(R (R u77 Z647 77) u78 78),(R (R Z5030 u50 50) u114 114),(R (R u77 Z647 77) u78 78),(R (R u77 Z647 77) u78 78)⟩,⟨Z1743,(R Z5715 u103 103),Z1743,Z1743⟩,⟨(R u53 Z2762 53),Z6933,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3885⟩,⟨⟨(R Z969 u91 91),Z5201,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2032,Z5954,Z2032,Z2032⟩,⟨(R u121 Z3039 121),(R Z7124 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩,Z4312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4531 u50 50) u103 103) u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,Z5251,Z1076,Z1076⟩,⟨(R u121 Z2117 121),Z6058,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u128 Z3199 128),(R Z7206 u95 95),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z270,(R (R Z4794 u51 51) u78 78),Z270,Z270⟩,⟨(R u121 Z1279 121),Z5388,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2279,Z6506,Z2279,Z2279⟩,⟨Z3534,Z7502,Z3534,Z3534⟩⟩,⟨⟨(R Z492 u78 78),Z4921,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u96 Z1530 96),Z5542,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2495,Z6818,Z2495,Z2495⟩,Z3739⟩,⟨⟨(R u111 Z738 111),(R Z5090 u91 91),(R u111 Z738 111),(R u111 Z738 111)⟩,⟨(R u68 Z1857 68),Z5760,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z2916 57),Z6986,(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4042 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4632 u51 51),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1118,Z5291,Z1118,Z1118⟩,⟨Z2166,Z6150,Z2166,Z2166⟩,⟨Z3331,(R Z7248 u95 95),Z3331,Z3331⟩⟩,⟨⟨(R Z329 u103 103),(R Z4816 u78 78),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1330,(R (R Z5420 u91 91) u103 103),Z1330,Z1330⟩,⟨(R u111 (R u77 Z2336 77) 111),(R (R Z6586 u46 46) u95 95),(R u111 (R u77 Z2336 77) 111),(R u111 (R u77 Z2336 77) 111)⟩,⟨Z3591,(R Z7593 u46 46),Z3591,Z3591⟩⟩,⟨⟨(R u4 Z551 4),(R Z4964 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1572,Z5571,Z1572,Z1572⟩,⟨(R u53 Z2722 53),(R Z6850 u95 95),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3829⟩,⟨⟨(R u96 Z804 96),(R Z5141 u103 103),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1948 u46 46),Z5800,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2938 121),(R Z7049 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4122⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4732,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1143,(R Z5320 u91 91),Z1143,Z1143⟩,⟨Z2185,(R Z6314 u95 95),Z2185,Z2185⟩,⟨Z3386,Z7405,Z3386,Z3386⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4851 u78 78) u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1394,(R (R Z5462 u91 91) u103 103),Z1394,Z1394⟩,⟨(R u111 Z2431 111),Z6718,(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3641,(R Z7663 u46 46),Z3641,Z3641⟩⟩,⟨⟨(R u68 Z589 68),(R Z5010 u103 103),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u1 Z1663 1),Z5685,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2744 117),(R Z6897 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3873⟩,⟨⟨(R Z914 u114 114),(R Z5173 u51 51),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1970,(R Z5831 u51 51),Z1970,Z1970⟩,⟨(R u121 Z2979 121),Z7107,(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4198⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4761 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u56 Z1186 56),(R Z5364 u103 103),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R u111 Z2232 111),Z6418,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3462,(R Z7440 u46 46),Z3462,Z3462⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z4876 u78 78),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R Z1495 u95 95),(R Z5493 u91 91),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6752,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3707,(R Z7755 u46 46),Z3707,Z3707⟩⟩,⟨⟨(R u77 Z651 77),(R (R (R Z5042 u50 50) u51 51) u114 114),(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R Z1762 u114 114),(R Z5723 u103 103),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u117 Z2789 117),Z6938,(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R Z3978 u78 78)⟩,⟨⟨(R u68 Z1008 68),Z5207,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u56 Z2050 56),Z5974,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7132,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,(R Z4338 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27357 ok27357)
