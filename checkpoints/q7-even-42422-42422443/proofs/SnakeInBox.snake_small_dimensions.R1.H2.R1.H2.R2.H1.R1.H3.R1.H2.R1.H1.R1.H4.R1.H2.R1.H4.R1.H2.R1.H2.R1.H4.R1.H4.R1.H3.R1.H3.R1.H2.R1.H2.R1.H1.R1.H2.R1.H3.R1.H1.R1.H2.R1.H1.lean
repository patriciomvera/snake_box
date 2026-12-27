import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s35858 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3457383) (lf 155655) (lf 155655)) (node (lf 15369412773) (lf 1026933975342153806) (lf 15369412773) (lf 15369412773)) (node (lf 6107537483) (lf 981897974504915022) (lf 6107537483) (lf 6107537483)) (node (lf 8523735119) (lf 855787292823371790) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476885643) (lf 1080962875541815348) (lf 11476885643) (lf 11476885643)) (node (lf 1062952877964951692) (lf 8043708256622689763380) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1761367) (lf 9298167937122211463254) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 127553684439066) (lf 16443547829) (lf 16443547829))) (node (node (lf 10256632912558071889926) (lf 1144026464598868044) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 34638441930775) (lf 125351037141046) (lf 34638441930775) (lf 34638441930775)) (node (lf 69825498701903) (lf 124809334915092) (lf 69825498701903) (lf 69825498701903)) (node (lf 141304358953151) (lf 104464745218086) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14832328845) (lf 1080990363466727526) (lf 14832328845) (lf 14832328845)) (node (lf 175926021652528) (lf 9298122885732774887482) (lf 175926021652528) (lf 175926021652528)) (node (lf 132506789404873) (lf 138001460740158) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440943) (lf 891817192441036862) (lf 3440943) (lf 3440943)))) (node (node (node (lf 7158066364012550996100) (lf 3506545) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 1080981568917209174) (lf 3288670245) (lf 3288670245)) (node (lf 1495254455082893324) (lf 9298140911126400680014) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 141303419363505) (lf 7969714097152671875092) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 87420906365067) (lf 126452763508790) (lf 87420906365067) (lf 87420906365067)) (node (lf 401425) (lf 9371909858729212428340) (lf 401425) (lf 401425)) (node (lf 1108004270019068054) (lf 8855464095949909688410) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17249001689) (lf 7969849211738563002400) (lf 17249001689) (lf 17249001689))) (node (node (lf 2214797333) (lf 119855827861588) (lf 2214797333) (lf 2214797333)) (node (lf 101716906541208) (lf 1144034160575987766) (lf 101716906541208) (lf 101716906541208)) (node (lf 1153045214430691488) (lf 1022424878290599968) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 17248952545) (lf 1153022671488221232) (lf 17248952545) (lf 17248952545))) (node (node (lf 990895282450497676) (lf 98966650142772) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 55530505150531) (lf 9371972912422530613306) (lf 55530505150531) (lf 55530505150531)) (node (lf 892971) (lf 2056412) (lf 892971) (lf 892971)) (node (lf 3375425) (lf 14765490270) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1630343) (lf 3441021) (lf 1630343) (lf 1630343)) (node (lf 8560118009301034123428) (lf 1080990365010231398) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12322920480632667160590) (lf 1035945568885194836) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 811091) (lf 17181081620) (lf 811091) (lf 811091))) (node (node (lf 10805715087) (lf 963872583764852794) (lf 10805715087) (lf 10805715087)) (node (lf 12148170915) (lf 9372080995515052818484) (lf 12148170915) (lf 12148170915)) (node (lf 15101272217) (lf 9298240000213807661152) (lf 15101272217) (lf 15101272217)) (node (lf 1108019664322756792) (lf 8560081973902582349860) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1269787) (lf 139646433132551) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 7600977394952135344186) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076773038304280612) (lf 1022421580158320678) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195149) (lf 11811930160) (lf 3195149) (lf 3195149))) (node (node (lf 855771350710796430) (lf 119857371365430) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 56630687948871) (lf 1008918473160163404) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958059) (lf 7231790286609372577804) (lf 1958059) (lf 1958059)) (node (lf 3490127) (lf 13154107460) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1384601) (lf 113260301967438) (lf 1384601) (lf 1384601)) (node (lf 12684976269) (lf 8043618184630142189620) (lf 12684976269) (lf 12684976269)) (node (lf 6107586627) (lf 1135032458745249876) (lf 6107586627) (lf 6107586627)) (node (lf 1859795) (lf 972880883672088598) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 1144016568860000314) (lf 14161207443) (lf 14161207443)) (node (lf 103915996995749) (lf 1026932871938015286) (lf 103915996995749) (lf 103915996995749)) (node (lf 123709890977997) (lf 1022418279878557708) (lf 123709890977997) (lf 123709890977997)) (node (lf 1711436586065756268) (lf 972867685774458916) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 102815008776339) (lf 1144034161046044762) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523341879) (lf 8855364999165921312826) (lf 8523341879) (lf 8523341879)) (node (lf 131407143297191) (lf 124809335210040) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277079) (lf 8560145035292481929272) (lf 3277079) (lf 3277079))) (node (node (lf 11208532131) (lf 1135009371282964538) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 8855419052257054507084) (lf 1646665) (lf 1646665)) (node (lf 16175177933) (lf 14765096972) (lf 16175177933) (lf 16175177933)) (node (lf 3490139) (lf 17181638744) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 1138821) (lf 1138821)) (node (lf 6912663591) (lf 1144027565653999694) (lf 6912663591) (lf 6912663591)) (node (lf 13893214411) (lf 1144027563506171982) (lf 13893214411) (lf 13893214411)) (node (lf 17114734831) (lf 107761669537806) (lf 17114734831) (lf 17114734831))) (node (node (lf 1206973497100812292) (lf 1144013270325116980) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3288653839) (lf 9298086853637220974644) (lf 3288653839) (lf 3288653839)) (node (lf 52232775720983) (lf 9371972927815693402198) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800631) (lf 91270202834976) (lf 8523800631) (lf 8523800631))) (node (node (lf 118208171548823) (lf 981897977524863054) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424633159703) (lf 139646433132598) (lf 65424633159703) (lf 65424633159703)) (node (lf 69825364418639) (lf 1022425977131155478) (lf 69825364418639) (lf 69825364418639)) (node (lf 1153061709118619838) (lf 891803991993270310) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 14832378005) (lf 1144040757645852679) (lf 14832378005) (lf 14832378005)) (node (lf 175925618933792) (lf 8486484160886587736122) (lf 175925618933792) (lf 175925618933792)) (node (lf 16175145189) (lf 124809335308356) (lf 16175145189) (lf 16175145189)) (node (lf 3522869) (lf 104466221875262) (lf 3522869) (lf 3522869)))) (node (node (node (lf 565253) (lf 3424627) (lf 565253) (lf 565253)) (node (lf 7046832169) (lf 1026940572411920474) (lf 7046832169) (lf 7046832169)) (node (lf 130306960629957) (lf 8855446074954330406990) (lf 130306960629957) (lf 130306960629957)) (node (lf 9445818464107210014896) (lf 7969822183543728963604) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 7600770206283894702214) (lf 138547391594550) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16174686377) (lf 8855419039062914973748) (lf 16174686377) (lf 16174686377)) (node (lf 1777753) (lf 9298194960918998990938) (lf 1777753) (lf 1777753)) (node (lf 17248985321) (lf 108862389141536) (lf 17248985321) (lf 17248985321))) (node (node (lf 5972959257) (lf 123154362794068) (lf 5972959257) (lf 5972959257)) (node (lf 11585104751532957909018) (lf 1135030259721961526) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 843875) (lf 124809335013408) (lf 843875) (lf 843875)) (node (lf 3416479) (lf 103365904941104) (lf 3416479) (lf 3416479))) (node (node (lf 105014166282395) (lf 963869286907691060) (lf 105014166282395) (lf 105014166282395)) (node (lf 125907571876035) (lf 9298239979323086733370) (lf 125907571876035) (lf 125907571876035)) (node (lf 811083) (lf 15571116136) (lf 811083) (lf 811083)) (node (lf 3547567) (lf 882809986878046270) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 352267) (lf 1144046257351671920) (lf 352267) (lf 352267)) (node (lf 130855776895174) (lf 1008926169741606996) (lf 130855776895174) (lf 130855776895174)) (node (lf 2023669) (lf 87970996813846) (lf 2023669) (lf 2023669))) (node (node (lf 11879587985) (lf 1008908577555300357) (lf 11879587985) (lf 11879587985)) (node (lf 837768498751226002) (lf 981886979388424246) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12765696389844703002650) (lf 9298194966416557129828) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1040507) (lf 8560118002699601379364) (lf 1040507) (lf 1040507))) (node (node (lf 1270064574753816586) (lf 1026938371845161046) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1548475) (lf 8265060181606887161914) (lf 1548475) (lf 1548475)) (node (lf 9003074085041039229124) (lf 15235072038) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211535) (lf 120958090985520) (lf 3211535) (lf 3211535))) (node (node (lf 1297089471455625232) (lf 131951999451190) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 118211393167559) (lf 1135019264605585484) (lf 118211393167559) (lf 118211393167559)) (node (lf 2056363) (lf 90169349013516) (lf 2056363) (lf 2056363)) (node (lf 3490133) (lf 120959433162820) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1138699) (lf 123155906617440) (lf 1138699) (lf 1138699)) (node (lf 12685025421) (lf 9297996781644673400884) (lf 12685025421) (lf 12685025421)) (node (lf 14430134419) (lf 1144040757645852756) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 10067099670) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 112159112200268) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 1144026463994478646) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832853197) (lf 9530269710) (lf 14832853197) (lf 14832853197)) (node (lf 139104664395965) (lf 96768163708966) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 120409073901723) (lf 1080987064797626464) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341883) (lf 981886979388637242) (lf 8523341883) (lf 8523341883)) (node (lf 9076843046387410583718) (lf 124807858847814) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277083) (lf 108863999754296) (lf 3277083) (lf 3277083))) (node (node (lf 8338730055520019054755) (lf 963882481047224396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286981) (lf 8486511192379956658252) (lf 5973286981) (lf 5973286981)) (node (lf 1941733) (lf 140752253452300) (lf 1941733) (lf 1941733)) (node (lf 3408225) (lf 15570108510) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335431) (lf 3506539) (lf 1335431) (lf 1335431)) (node (lf 1035920284480454790) (lf 125354929586260) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893198019) (lf 8486466157483194499150) (lf 13893198019) (lf 13893198019)) (node (lf 17114718415) (lf 17181032462) (lf 17114718415) (lf 17114718415))) (node (node (lf 1155211) (lf 112159112134710) (lf 1155211) (lf 1155211)) (node (lf 7449600039) (lf 1026919677798547508) (lf 7449600039) (lf 7449600039)) (node (lf 103366625961301253300994070) (lf 9372026971011221946454) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13798732086115580952630) (lf 101165807632416) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 963853893275631750) (lf 1080977169192976462) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1515577) (lf 1080981565829988406) (lf 1515577) (lf 1515577)) (node (lf 1585320401457315872) (lf 124809334931478) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 141304359002353) (lf 972868785286086694) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 12684796045) (lf 1135039055815114759) (lf 12684796045) (lf 12684796045)) (node (lf 13624713411) (lf 8412724206189379584058) (lf 13624713411) (lf 13624713411)) (node (lf 15638241449) (lf 1022435875957178438) (lf 15638241449) (lf 15638241449)) (node (lf 3522871) (lf 108864268386374) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1613957) (lf 3252619) (lf 1613957) (lf 1613957)) (node (lf 12416524455) (lf 1144034162723766362) (lf 12416524455) (lf 12416524455)) (node (lf 1062962225558880396) (lf 9371972923417646891086) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1153054011597586608) (lf 140750106034196) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1187857) (lf 918836583665713157) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 8855446060660679245876) (lf 3691421747) (lf 3691421747)) (node (lf 103971162662587912732344344) (lf 9372081016405773746266) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16443449529) (lf 17181179936) (lf 16443449529) (lf 16443449529))) (node (node (lf 12416393367) (lf 131948912214021) (lf 12416393367) (lf 12416393367)) (node (lf 105016045559987) (lf 1135032458745249846) (lf 105016045559987) (lf 105016045559987)) (node (lf 1892579) (lf 11006664740) (lf 1892579) (lf 1892579)) (node (lf 3383707) (lf 855780692532379696) (lf 3383707) (lf 3383707))) (node (node (lf 87421577519247) (lf 1080962877219536948) (lf 87421577519247) (lf 87421577519247)) (node (lf 8412634141899923931268) (lf 8043708269816829296716) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958125) (lf 124809066037336) (lf 1958125) (lf 1958125)) (node (lf 3375437) (lf 17181425726) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1646727) (lf 3473791) (lf 1646727) (lf 1646727)) (node (lf 1400971) (lf 98961684086836) (lf 1400971) (lf 1400971)) (node (lf 130855776862350) (lf 1135026961187029076) (lf 130855776862350) (lf 130855776862350)) (node (lf 2007219) (lf 91269531746326) (lf 2007219) (lf 2007219))) (node (node (lf 1812127763) (lf 1035930177802911802) (lf 1812127763) (lf 1812127763)) (node (lf 11363446580124630417428) (lf 1080966172666970166) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 121510733439179) (lf 9372081021903331885156) (lf 121510733439179) (lf 121510733439179)) (node (lf 2089211) (lf 140750106165284) (lf 2089211) (lf 2089211))) (node (node (lf 10671579275) (lf 1135024762768031830) (lf 10671579275) (lf 10671579275)) (node (lf 16980091061) (lf 9298077849736501100602) (lf 16980091061) (lf 16980091061)) (node (lf 1892455) (lf 11811971120) (lf 1892455) (lf 1892455)) (node (lf 3195157) (lf 12617973816) (lf 3195157) (lf 3195157))) (node (node (lf 123705863954585) (lf 927843788423544890) (lf 123705863954585) (lf 123705863954585)) (node (lf 127007486173379) (lf 8412679180088710447180) (lf 127007486173379) (lf 127007486173379)) (node (lf 7584194661) (lf 7305739392490930634764) (lf 7584194661) (lf 7584194661)) (node (lf 3211609) (lf 13288325190) (lf 3211609) (lf 3211609)))) (node (node (node (lf 2885902347) (lf 138549069389948) (lf 2885902347) (lf 2885902347)) (node (lf 15906349221) (lf 7896125296833490157620) (lf 15906349221) (lf 15906349221)) (node (lf 48933972369477) (lf 8265123247394833252438) (lf 48933972369477) (lf 48933972369477)) (node (lf 7852564565) (lf 87971265249306) (lf 7852564565) (lf 7852564565))) (node (node (lf 10182981044251920580612) (lf 1026932874152804428) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 6936804533563976614036) (lf 1008919572671742006) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16980386013) (lf 1022407285298987028) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513899808129212) (lf 7010591501604692099110) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10805797013) (lf 1135030260460388448) (lf 10805797013) (lf 10805797013)) (node (lf 17047216314) (lf 1080966172667183162) (lf 17047216314) (lf 17047216314)) (node (lf 62129454243913) (lf 124809066807384) (lf 62129454243913) (lf 62129454243913)) (node (lf 3293473) (lf 12348801080) (lf 3293473) (lf 3293473))) (node (node (lf 10773132748219717271556) (lf 1035940075085283404) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14564270279) (lf 9298185946023162839116) (lf 14564270279) (lf 14564270279)) (node (lf 1957999) (lf 87970459942926) (lf 1957999) (lf 1957999)) (node (lf 3375461) (lf 1044953867785846872) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1597579) (lf 3408241) (lf 1597579) (lf 1597579)) (node (lf 2751782949) (lf 139648580960340) (lf 2751782949) (lf 2751782949)) (node (lf 14698504331) (lf 8265123242996786741326) (lf 14698504331) (lf 14698504331)) (node (lf 13577312605488510992432) (lf 6789077440436839301140) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13758505101) (lf 9060384822) (lf 13758505101) (lf 13758505101)) (node (lf 11142328850567661928462) (lf 8043744285419708792884) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 119311441748119) (lf 8855446081551400173658) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783975) (lf 12617777184) (lf 17114783975) (lf 17114783975))) (node (node (lf 1677910037) (lf 1144027563976278094) (lf 1677910037) (lf 1677910037)) (node (lf 3825639465) (lf 1026940568519524406) (lf 3825639465) (lf 3825639465)) (node (lf 141302345474209) (lf 15234973722) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304358904033) (lf 7010591507102250238000) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 846764701211852940) (lf 1144052852273938437) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 14161633475) (lf 9371954898024021098554) (lf 14161633475) (lf 14161633475)) (node (lf 909421) (lf 15235481688) (lf 909421) (lf 909421)) (node (lf 3473723) (lf 15570796648) (lf 3473723) (lf 3473723)))) (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (node (lf 15637749925) (lf 1144037461258649696) (lf 15637749925) (lf 15637749925)) (node (lf 1695823) (lf 9372026966613175435342) (lf 1695823) (lf 1695823)) (node (lf 958515) (lf 108861583835156) (lf 958515) (lf 958515))) (node (node (lf 2214731789) (lf 927843786745823290) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 9298194940028278063156) (lf 3959873587) (lf 3959873587)) (node (lf 15101272279) (lf 9371972933313251541088) (lf 15101272279) (lf 15101272279)) (node (lf 15638143161) (lf 91270471270436) (lf 15638143161) (lf 15638143161))) (node (node (lf 14563877013) (lf 138547391594580) (lf 14563877013) (lf 14563877013)) (node (lf 9224227824150620029098) (lf 1144040757645852726) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 59930430971973) (lf 1044959919126413348) (lf 59930430971973) (lf 59930430971973)) (node (lf 3260681) (lf 1153029268558086192) (lf 3260681) (lf 3260681))) (node (node (lf 720663361889681550) (lf 112160789856310) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1630279) (lf 9298086866831360507980) (lf 1630279) (lf 1630279)) (node (lf 1941675) (lf 127558584336488) (lf 1941675) (lf 1941675)) (node (lf 3539277) (lf 140752253861950) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1646725) (lf 10604290102) (lf 1646725) (lf 1646725)) (node (lf 12685025451) (lf 1144013269854765108) (lf 12685025451) (lf 12685025451)) (node (lf 6107603027) (lf 1080987063388209236) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 828744801116946454) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 1135009369605242938) (lf 12013707411) (lf 12013707411)) (node (lf 11363716796102272647188) (lf 112155823800374) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1126020867820241050) (lf 9372081028500401651824) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1711436586065756268) (lf 14765293604) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14698111123) (lf 1026940570868416602) (lf 14698111123) (lf 14698111123)) (node (lf 4228341815) (lf 8043708259921224646714) (lf 4228341815) (lf 4228341815)) (node (lf 108203214782563847118798886) (lf 140752723509296) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326229) (lf 140750106329144) (lf 3326229) (lf 3326229))) (node (node (lf 1008894837821472912) (lf 1008908581716361274) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8486430125394151096454) (lf 9371909871923351961676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693645) (lf 882808890453426188) (lf 7315693645) (lf 7315693645)) (node (lf 3359067) (lf 140750776680518) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13624254603) (lf 98964972666932) (lf 13624254603) (lf 13624254603)) (node (lf 1062952877965000868) (lf 8486421107193269551156) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 12544308436063486623812) (lf 9371927891819419615318) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007269) (lf 855787293628678170) (lf 2007269) (lf 2007269))) (node (node (lf 12147957909) (lf 1135019265344110668) (lf 12147957909) (lf 12147957909)) (node (lf 9002857884217955877012) (lf 1144027563506122806) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332690034767) (lf 1022424877485293588) (lf 53332690034767) (lf 53332690034767)) (node (lf 14093884496544902529086) (lf 855787294433984550) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10403094669) (lf 1135032459349426276) (lf 10403094669) (lf 10403094669)) (node (lf 4228325425) (lf 8265105217603160948794) (lf 4228325425) (lf 4228325425)) (node (lf 13282160193960214593576) (lf 15235268670) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3195173) (lf 1044956072177893432) (lf 3195173) (lf 3195173))) (node (node (lf 15369281699) (lf 113260301549646) (lf 15369281699) (lf 15369281699)) (node (lf 15638143177) (lf 9371981929517390020684) (lf 15638143177) (lf 15638143177)) (node (lf 925807) (lf 91268994875406) (lf 925807) (lf 925807)) (lf 3506533))))) (node (node (node (node (node (lf 155659) (lf 3539303) (lf 155659) (lf 155659)) (node (lf 8412526037914533249156) (lf 1035941174596911182) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6107553867) (lf 1008919572671791182) (lf 6107553867) (lf 6107553867)) (node (lf 1040495) (lf 12617629710) (lf 1040495) (lf 1040495))) (node (node (lf 13624369291) (lf 1135006070465789957) (lf 13624369291) (lf 13624369291)) (node (lf 3288686631) (lf 8265069185507607035956) (lf 3288686631) (lf 3288686631)) (node (lf 52232775721043) (lf 9371954913417183887446) (lf 52232775721043) (lf 52232775721043)) (node (lf 2023543) (lf 17181130778) (lf 2023543) (lf 2023543))) (node (node (lf 10256777027746147745798) (lf 113258623828046) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 31339772698647) (lf 126450682986550) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232909938767) (lf 1044959918052671508) (lf 52232909938767) (lf 52232909938767)) (node (lf 141304358887615) (lf 855775194974240806) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14832607387) (lf 1135033558861054054) (lf 14832607387) (lf 14832607387)) (node (lf 175926021652512) (lf 9371909862027747311674) (lf 175926021652512) (lf 175926021652512)) (node (lf 132506789404841) (lf 140752723623998) (lf 132506789404841) (lf 132506789404841)) (node (lf 3457327) (lf 12752224318) (lf 3457327) (lf 3457327)))) (node (node (node (lf 106501) (lf 3539313) (lf 106501) (lf 106501)) (node (lf 3825541157) (lf 1135024764445753430) (lf 3825541157) (lf 3825541157)) (node (lf 12249124496039062568972) (lf 9371927887421373104206) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 141303419347121) (lf 96766955749396) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 113810124972175) (lf 126452897726518) (lf 113810124972175) (lf 113810124972175)) (node (lf 925745) (lf 8265123228703135580212) (lf 925745) (lf 925745)) (node (lf 9076770979996205891734) (lf 9298185953719744233562) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249001657) (lf 855771896439357472) (lf 17249001657) (lf 17249001657))) (node (node (lf 3825410069) (lf 123151745449989) (lf 3825410069) (lf 3825410069)) (node (lf 1531963) (lf 1026943867054456886) (lf 1531963) (lf 1531963)) (node (lf 140752589652128) (lf 15235022880) (lf 140752589652128) (lf 140752589652128)) (node (lf 1157564759124345056) (lf 855787295105073200) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 990895282853150860) (lf 918833290633904180) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 55530505183301) (lf 8855473085556978401338) (lf 55530505183301) (lf 55530505183301)) (node (lf 909411) (lf 811102) (lf 909411) (lf 909411)) (node (lf 3408193) (lf 127555966140510) (lf 3408193) (lf 3408193)))) (node (node (node (lf 204817) (lf 3473789) (lf 204817) (lf 204817)) (node (lf 1400875) (lf 1135033560538775654) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339945998) (lf 1080981565829988436) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 811059) (lf 140752253517844) (lf 811059) (lf 811059))) (node (node (lf 11879456911) (lf 963872583899070522) (lf 11879456911) (lf 11879456911)) (node (lf 12148170899) (lf 918836583665713206) (lf 12148170899) (lf 12148170899)) (node (lf 1008925627905540248) (lf 9372026976508780085344) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1153056760108089528) (lf 1153018272636338212) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 50031738707987) (lf 139647037456468) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685107381) (lf 918836584202731578) (lf 12685107381) (lf 12685107381)) (node (lf 107598678058756990325784612) (lf 1022424878693253158) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3244301) (lf 127555160834096) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 123155906297910) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 1026932871938080844) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859787) (lf 82472767504396) (lf 1859787) (lf 1859787)) (node (lf 3375445) (lf 127556503011396) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1646745) (lf 10604306516) (lf 1646745) (lf 1646745)) (node (lf 12685025445) (lf 8264979113515059462196) (lf 12685025445) (lf 12685025445)) (node (lf 6107586579) (lf 1144039658134208596) (lf 6107586579) (lf 6107586579)) (node (lf 1859763) (lf 103364160110614) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 1144016568389681159) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 1035940071326974006) (lf 99517816152213) (lf 99517816152213)) (node (lf 139103322218715) (lf 15234859020) (lf 139103322218715) (lf 139103322218715)) (node (lf 208915598835820) (lf 1044956070835716132) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 120407194820755) (lf 1144034161180262490) (lf 120407194820755) (lf 120407194820755)) (node (lf 1040447) (lf 9298086856935755857978) (lf 1040447) (lf 1040447)) (node (lf 135805189808295) (lf 1044959920468590648) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162395) (lf 1153025970560024632) (lf 3162395) (lf 3162395))) (node (node (lf 12013838499) (lf 1144016570537721914) (lf 12013838499) (lf 12013838499)) (node (lf 4899528773) (lf 9298140910026889052236) (lf 4899528773) (lf 4899528773)) (node (lf 1974509) (lf 9396011020) (lf 1974509) (lf 1974509)) (node (lf 3539291) (lf 1802334) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335429) (lf 3359083) (lf 1335429) (lf 1335429)) (node (lf 127004935774371) (lf 117658348077140) (lf 127004935774371) (lf 127004935774371)) (node (lf 13758980291) (lf 8043744299713359953998) (lf 13758980291) (lf 13758980291)) (node (lf 16175194319) (lf 14765113358) (lf 16175194319) (lf 16175194319))) (node (node (lf 9887797105876965343236) (lf 1144013270459334708) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4228259855) (lf 9371873829932193398836) (lf 4228259855) (lf 4228259855)) (node (lf 48934106488855) (lf 8855473100950141190230) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 96767761055776) (lf 7986798679) (lf 7986798679))) (node (node (lf 118208171532435) (lf 1008919575289135182) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407855654) (lf 981902372551442486) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843297) (lf 15234940950) (lf 1843297) (lf 1843297)) (node (lf 1153061709118554302) (lf 14765309990) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 12684894349) (lf 1144040758250029158) (lf 12684894349) (lf 12684894349)) (node (lf 4765294659) (lf 8855419042361449857082) (lf 4765294659) (lf 4765294659)) (node (lf 132506789388489) (lf 1044959921273897028) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408183) (lf 120959433932868) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1155205) (lf 3473779) (lf 1155205) (lf 1155205)) (node (lf 7046897705) (lf 1035947771666677850) (lf 7046897705) (lf 7046897705)) (node (lf 121509793800333) (lf 9298167932724164952142) (lf 121509793800333) (lf 121509793800333)) (node (lf 1085498367919587504) (lf 855787293226024980) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 927820697673220230) (lf 138547525812278) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16174686353) (lf 9298140896832749518900) (lf 16174686353) (lf 16174686353)) (node (lf 53332287348821) (lf 9371981937213971415130) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248985305) (lf 14765260832) (lf 17248985305) (lf 17248985305))) (node (node (lf 5973155865) (lf 125353251864660) (lf 5973155865) (lf 5973155865)) (node (lf 11585104751532957843482) (lf 1144037459110920246) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 811075) (lf 1022408385884373028) (lf 811075) (lf 811075)) (node (lf 3482023) (lf 140750106263600) (lf 3482023) (lf 3482023))) (node (node (lf 88521357582479) (lf 981883685417205812) (lf 88521357582479) (lf 88521357582479)) (node (lf 125907840311491) (lf 9372026955618059157562) (lf 125907840311491) (lf 125907840311491)) (node (lf 811051) (lf 2097379) (lf 811051) (lf 811051)) (node (lf 3457347) (lf 118760007204926) (lf 3457347) (lf 3457347)))) (node (node (node (lf 1187975) (lf 3383707) (lf 1187975) (lf 1187975)) (node (lf 3959775243) (lf 1144052854421438588) (lf 3959775243) (lf 3959775243)) (node (lf 113813011087502) (lf 1026940568519524436) (lf 113813011087502) (lf 113813011087502)) (node (lf 2056437) (lf 7969714098252183502870) (lf 2056437) (lf 2056437))) (node (node (lf 792721505079378060) (lf 1008908580038639674) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1482805) (lf 1008908577555300406) (lf 1482805) (lf 1482805)) (node (lf 12765696389844702937114) (lf 9371981942711529554020) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1007707) (lf 1153022670682914852) (lf 1007707) (lf 1007707))) (node (node (lf 1270064576834265106) (lf 1035945571099918422) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 16980091067) (lf 8412634134196832010298) (lf 16980091067) (lf 16980091067)) (node (lf 9003074085041039229092) (lf 1022435873809694758) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244303) (lf 140752253747248) (lf 3244303) (lf 3244303))) (node (node (lf 10805829785) (lf 138549069316150) (lf 10805829785) (lf 10805829785)) (node (lf 127007486189767) (lf 1144026463994544204) (lf 127007486189767) (lf 127007486189767)) (node (lf 1663147) (lf 91268860657676) (lf 1663147) (lf 1663147)) (node (lf 3424599) (lf 140752253911108) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1006739467) (lf 126454441500774) (lf 1006739467) (lf 1006739467)) (node (lf 15906349233) (lf 9371783757939645825076) (lf 15906349233) (lf 15906349233)) (node (lf 14698569923) (lf 1135039055815114836) (lf 14698569923) (lf 14698569923)) (node (lf 8389566565) (lf 17181098006) (lf 8389566565) (lf 8389566565))) (node (node (lf 46732801122323) (lf 963882479503720524) (lf 46732801122323) (lf 46732801122323)) (node (lf 134702591025317) (lf 113255335444534) (lf 134702591025317) (lf 134702591025317)) (node (lf 16980353243) (lf 15234875406) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345131228) (lf 792724800190939174) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 120409073868947) (lf 1080987064931844192) (lf 120409073868947) (lf 120409073868947)) (node (lf 8523341879) (lf 1008908577555513402) (lf 8523341879) (lf 8523341879)) (node (lf 9076870067985174806694) (lf 1540195) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211553) (lf 891813887597920312) (lf 3211553) (lf 3211553))) (node (node (lf 1351717) (lf 981896879556739148) (lf 1351717) (lf 1351717)) (node (lf 7047028805) (lf 8855446073854818779212) (lf 7047028805) (lf 7047028805)) (node (lf 16980484301) (lf 140746884366348) (lf 16980484301) (lf 16980484301)) (node (lf 3473761) (lf 2097246) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597575) (lf 3539307) (lf 1597575) (lf 1597575)) (node (lf 126455112851590) (lf 126454441230420) (lf 126455112851590) (lf 126455112851590)) (node (lf 14698537163) (lf 8855401038958056620110) (lf 14698537163) (lf 14698537163)) (node (lf 1144046262788341966) (lf 140752253468686) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 13758472331) (lf 112159246352438) (lf 13758472331) (lf 13758472331)) (node (lf 11142112670088564097038) (lf 1080962874132299828) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 103367511432038939215151126) (lf 9372081014206750490710) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2089207) (lf 7969822190140798730272) (lf 2089207) (lf 2089207))) (node (node (lf 963857191877664902) (lf 1080977169327194190) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3825655861) (lf 1135024762163740726) (lf 3825655861) (lf 3825655861)) (node (lf 193520556818464) (lf 124804636852246) (lf 193520556818464) (lf 193520556818464)) (node (lf 141304359002337) (lf 120957419896870) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 14832279693) (lf 1135039056553410672) (lf 14832279693) (lf 14832279693)) (node (lf 14161584323) (lf 8486511182484352008250) (lf 14161584323) (lf 14161584323)) (node (lf 16175145161) (lf 124809335324742) (lf 16175145161) (lf 16175145161)) (node (lf 3359035) (lf 14497054808) (lf 3359035) (lf 3359035)))) (node (node (node (lf 122887) (lf 3309943) (lf 122887) (lf 122887)) (node (lf 15637749927) (lf 1026943870946803808) (lf 15637749927) (lf 15637749927)) (node (lf 1062970472097464460) (lf 8855473096552094679118) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 974965) (lf 104463537258516) (lf 974965) (lf 974965))) (node (node (lf 1140973581) (lf 918836587491065914) (lf 1140973581) (lf 1140973581)) (node (lf 3959857203) (lf 9298167918430513791028) (lf 3959857203) (lf 3959857203)) (node (lf 12691760790363645214744) (lf 8486529217773582450784) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17248887001) (lf 140752253616160) (lf 17248887001) (lf 17248887001))) (node (node (lf 14563877015) (lf 131950321729620) (lf 14563877015) (lf 14563877015)) (node (lf 105016045559963) (lf 1144039658134208566) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859779) (lf 15235055652) (lf 1859779) (lf 1859779)) (node (lf 3178761) (lf 1153025970023153712) (lf 3178761) (lf 3178761))) (node (node (lf 105014032031895) (lf 1135006072748081204) (lf 105014032031895) (lf 105014032031895)) (node (lf 1026930679425286276) (lf 8265069198701746569292) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941731) (lf 1044959922616074328) (lf 1941731) (lf 1941731)) (node (lf 3391821) (lf 990910678028714046) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1187973) (lf 3506559) (lf 1187973) (lf 1187973)) (node (lf 12550758563) (lf 1026919677798301748) (lf 12550758563) (lf 12550758563)) (node (lf 1071970524325265550) (lf 1144034160575987796) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2056439) (lf 96767089967126) (lf 2056439) (lf 2056439))) (node (node (lf 3422773267) (lf 1080966174076698682) (lf 3422773267) (lf 3422773267)) (node (lf 11363716797751741530148) (lf 1135009369000722486) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 121510733439131) (lf 9298240003512342544486) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056411) (lf 104464611000356) (lf 2056411) (lf 2056411))) (node (node (lf 12550660251) (lf 1135024762902249558) (lf 12550660251) (lf 12550660251)) (node (lf 16980091061) (lf 9371864826031473524794) (lf 16980091061) (lf 16980091061)) (node (lf 65428391796839) (lf 15235153968) (lf 65428391796839) (lf 65428391796839)) (node (lf 3227925) (lf 972880885953790008) (lf 3227925) (lf 3227925))) (node (node (lf 123705863954577) (lf 102265185271866) (lf 123705863954577) (lf 123705863954577)) (node (lf 127008023044291) (lf 8486466156383682871372) (lf 127008023044291) (lf 127008023044291)) (node (lf 8389533805) (lf 101164465455116) (lf 8389533805) (lf 8389533805)) (node (lf 3227993) (lf 127556637229126) (lf 3227993) (lf 3227993)))) (node (node (node (lf 5033385995) (lf 138549069406332) (lf 5033385995) (lf 5033385995)) (node (lf 15906152589) (lf 8043699249423435006004) (lf 15906152589) (lf 15906152589)) (node (lf 46734814781461) (lf 8412697199984778100822) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852564533) (lf 96767358402586) (lf 7852564533) (lf 7852564533))) (node (node (lf 10182981059645284720644) (lf 1080976069681348684) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9002857885867424759972) (lf 1026933971449659446) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16980353229) (lf 1022408384810631188) (lf 16980353229) (lf 16980353229)) (node (lf 9335178535360133824700) (lf 101166210285606) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10805797005) (lf 1144037459580928096) (lf 10805797005) (lf 10805797005)) (node (lf 139650796044446) (lf 1135009369000935482) (lf 139650796044446) (lf 139650796044446)) (node (lf 62129454243881) (lf 15235514556) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359011) (lf 127555697705016) (lf 3359011) (lf 3359011))) (node (node (lf 10773348921001831055364) (lf 1080976071359070284) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15638012103) (lf 9371972922318135263308) (lf 15638012103) (lf 15638012103)) (node (lf 7584211047) (lf 90169483231246) (lf 7584211047) (lf 7584211047)) (node (lf 3391845) (lf 140751984640088) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1335443) (lf 3441009) (lf 1335443) (lf 1335443)) (node (lf 3288670247) (lf 981902377114878038) (lf 3288670247) (lf 3288670247)) (node (lf 1679437) (lf 8412697195586731589710) (lf 1679437) (lf 1679437)) (node (lf 1657386792662171696) (lf 7969669061156398088212) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1679501) (lf 119855827861558) (lf 1679501) (lf 1679501)) (node (lf 11142328850567259275278) (lf 8265105214304626065460) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 119311441649815) (lf 9298167939321234718810) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783959) (lf 103364831199264) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214797335) (lf 1144027564110495822) (lf 2214797335) (lf 2214797335)) (node (lf 3825639449) (lf 1035947767908483126) (lf 3825639449) (lf 3825639449)) (node (lf 141302345441441) (lf 16845586458) (lf 141302345441441) (lf 141302345441441)) (node (lf 17249050865) (lf 101166881374256) (lf 17249050865) (lf 17249050865))) (node (node (lf 990879889287708812) (lf 1144052852743716988) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8338874188302428700867) (lf 8486529196882861523002) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 893027) (lf 16846094424) (lf 893027) (lf 893027)) (node (lf 3506491) (lf 2097340) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1171591) (lf 3375485) (lf 1171591) (lf 1171591)) (node (lf 12416589993) (lf 1080989265498603620) (lf 12416589993) (lf 12416589993)) (node (lf 43435743043599) (lf 9372081009808703979598) (lf 43435743043599) (lf 43435743043599)) (node (lf 974947) (lf 14765162516) (lf 974947) (lf 974947))) (node (node (lf 3288473613) (lf 927843786880041018) (lf 3288473613) (lf 3288473613)) (node (lf 3691405347) (lf 9371981916323250487348) (lf 3691405347) (lf 3691405347)) (node (lf 14564384969) (lf 8855473106447699329120) (lf 14564384969) (lf 14564384969)) (node (lf 1153056760913527000) (lf 8560036937906308562980) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 12416458905) (lf 138547525812308) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150620029082) (lf 1135039055815114806) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 59930430971941) (lf 140752723410980) (lf 59930430971941) (lf 59930430971941)) (node (lf 3293449) (lf 108863462883376) (lf 3293449) (lf 3293449))) (node (node (lf 855771900802187414) (lf 113260301500470) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 47834058006599) (lf 9371873843126332932172) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958115) (lf 140753059471464) (lf 1958115) (lf 1958115)) (node (lf 3359055) (lf 108864805060676) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1253521) (lf 102265185058821) (lf 1253521) (lf 1253521)) (node (lf 11879669901) (lf 7527109350565335220276) (lf 11879669901) (lf 11879669901)) (node (lf 5704933395) (lf 1135030259721961556) (lf 5704933395) (lf 5704933395)) (node (lf 2056419) (lf 855787293360242710) (lf 2056419) (lf 2056419))) (node (node (lf 14161191059) (lf 1135009369000722439) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447603) (lf 963882476215304246) (lf 103916265447603) (lf 103916265447603)) (node (lf 1126020867820175514) (lf 124809066274904) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1711436586065756268) (lf 11006623780) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12550627467) (lf 1035947770123173978) (lf 12550627467) (lf 12550627467)) (node (lf 516155) (lf 8265069188806141919290) (lf 516155) (lf 516155)) (node (lf 108203214782563297027211302) (lf 1022421581366280248) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162391) (lf 7231979461982978293816) (lf 3162391) (lf 3162391))) (node (node (lf 1335331) (lf 1026922980225876026) (lf 1335331) (lf 1335331)) (node (lf 8486466154191170060422) (lf 8265123241897275113548) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389501005) (lf 12617613324) (lf 8389501005) (lf 8389501005)) (node (lf 3391835) (lf 14765719640) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10403045515) (lf 981883683739484212) (lf 10403045515) (lf 10403045515)) (node (lf 1062946280492531852) (lf 8855355988668131672116) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 12544308436063486623764) (lf 8412724221582542372950) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007221) (lf 140750106083354) (lf 2007221) (lf 2007221))) (node (node (lf 810731505810817156) (lf 1144026463994478597) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424645268) (lf 117653516222518) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 69825498701915) (lf 15234924564) (lf 69825498701915) (lf 69825498701915)) (node (lf 14093884496544902398014) (lf 120958896881702) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12684845205) (lf 1144039658604183652) (lf 12684845205) (lf 12684845205)) (node (lf 4228325409) (lf 8412679170193105797178) (lf 4228325409) (lf 4228325409)) (node (lf 132506789404901) (lf 16845881406) (lf 132506789404901) (lf 132506789404901)) (node (lf 3309861) (lf 140752253812792) (lf 3309861) (lf 3309861))) (node (node (lf 125906229436579) (lf 963883580558852174) (lf 125906229436579) (lf 125906229436579)) (node (lf 1044953874296258756) (lf 9298239989218691383372) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 8523735143) (lf 846773496498749454) (lf 8523735143) (lf 8523735143)) (lf 3359079))))) (node (node (node (node (node (lf 548875) (lf 3211625) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 1080977170870698062) (lf 1368103) (lf 1368103)) (node (lf 6107521091) (lf 1080977167783460942) (lf 6107521091) (lf 6107521091)) (node (lf 909391) (lf 120958896685070) (lf 909391) (lf 909391))) (node (node (lf 7453250302387237781643) (lf 1135006071070359604) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288686607) (lf 8412643138097551884340) (lf 3288686607) (lf 3288686607)) (node (lf 52232775721031) (lf 8855464093750886432854) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800679) (lf 140752253567002) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256777044238889312262) (lf 113258758045774) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 30239992635415) (lf 131948912214070) (lf 30239992635415) (lf 30239992635415)) (node (lf 69825364451415) (lf 1022405086409916438) (lf 69825364451415) (lf 69825364451415)) (node (lf 1153061709118619886) (lf 1153025969352065062) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 10805747853) (lf 1144040757645852677) (lf 10805747853) (lf 10805747853)) (node (lf 175926021586976) (lf 8265123232001670463546) (lf 175926021586976) (lf 175926021586976)) (node (lf 15638257865) (lf 15235317828) (lf 15638257865) (lf 15638257865)) (node (lf 3375413) (lf 972881985733853246) (lf 3375413) (lf 3375413)))) (node (node (node (lf 172037) (lf 3359091) (lf 172037) (lf 172037)) (node (lf 7046766629) (lf 1144031963700510806) (lf 7046766629) (lf 7046766629)) (node (lf 1495254455082844172) (lf 8412724217184495861838) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 141303419314353) (lf 1153018271562596372) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 113810124955787) (lf 131950321729590) (lf 113810124955787) (lf 113810124955787)) (node (lf 7583703081) (lf 8412697181293080428596) (lf 7583703081) (lf 7583703081)) (node (lf 1108004270018969750) (lf 9371972930014716657754) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16577798361) (lf 1153025968949411872) (lf 16577798361) (lf 16577798361))) (node (node (lf 5972893717) (lf 123154228576340) (lf 5972893717) (lf 5972893717)) (node (lf 32439015923739) (lf 1035951066443415606) (lf 32439015923739) (lf 32439015923739)) (node (lf 140752589619360) (lf 16845635616) (lf 140752589619360) (lf 140752589619360)) (node (lf 3162371) (lf 12617908272) (lf 3162371) (lf 3162371))) (node (node (lf 88521357615255) (lf 927840489888661556) (lf 88521357615255) (lf 88521357615255)) (node (lf 55531042086981) (lf 9298194943326812946490) (lf 55531042086981) (lf 55531042086981)) (node (lf 909387) (lf 1859678) (lf 909387) (lf 909387)) (node (lf 3473729) (lf 17181409374) (lf 3473729) (lf 3473729)))) (node (node (node (lf 598033) (lf 3506557) (lf 598033) (lf 598033)) (node (lf 352291) (lf 1144040759793533030) (lf 352291) (lf 352291)) (node (lf 113813078204559) (lf 1135024762163740756) (lf 113813078204559) (lf 113813078204559)) (node (lf 679987) (lf 84672461881366) (lf 679987) (lf 679987))) (node (node (lf 10805715085) (lf 981886982274367546) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 927843783054671926) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 9372081019704308629600) (lf 1794139) (lf 1794139)) (node (lf 1153055660596461752) (lf 101166076067876) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 50031738707979) (lf 981902375571374166) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685107381) (lf 7896125300132025040954) (lf 12685107381) (lf 12685107381)) (node (lf 107598678076771388835266596) (lf 1022425978204897318) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260685) (lf 17181311024) (lf 3260685) (lf 3260685))) (node (node (lf 6509830169) (lf 125354929586230) (lf 6509830169) (lf 6509830169)) (node (lf 113812943986883) (lf 1035940071327039564) (lf 113812943986883) (lf 113812943986883)) (node (lf 1859755) (lf 84671790792716) (lf 1859755) (lf 1859755)) (node (lf 3424597) (lf 17181474884) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1646761) (lf 117658348478550) (lf 1646761) (lf 1646761)) (node (lf 11879620749) (lf 8486340042399976734772) (lf 11879620749) (lf 11879620749)) (node (lf 14698602707) (lf 1080990361923141716) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 104463671476246) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 1144016568994218042) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447589) (lf 1080976068271767606) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101305051) (lf 16845471756) (lf 15101305051) (lf 15101305051)) (node (lf 141304224719069) (lf 6789194543922755797030) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 102815008776331) (lf 1026943869403299936) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228341815) (lf 9371873833230728282170) (lf 4228341815) (lf 4228341815)) (node (lf 9076870068535266394310) (lf 124807321976894) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195163) (lf 107764488110136) (lf 3195163) (lf 3195163))) (node (node (lf 11476983971) (lf 927853684028194892) (lf 11476983971) (lf 11476983971)) (node (lf 5973286983) (lf 9371927886321861476428) (lf 5973286983) (lf 5973286983)) (node (lf 16980484325) (lf 127552744914956) (lf 16980484325) (lf 16980484325)) (node (lf 3318163) (lf 15571058792) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3391851) (lf 1138823) (lf 1138823)) (node (lf 92370185240710) (lf 119857371365460) (lf 92370185240710) (lf 92370185240710)) (node (lf 14698520779) (lf 8265105228598277226574) (lf 14698520779) (lf 14698520779)) (node (lf 17114718439) (lf 9530228750) (lf 17114718439) (lf 17114718439))) (node (node (lf 1207006482449645572) (lf 102263507337270) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 4228210703) (lf 981883680853753908) (lf 4228210703) (lf 4228210703)) (node (lf 52232641372183) (lf 9298194958719975735382) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798647) (lf 792721501656055840) (lf 7986798647) (lf 7986798647))) (node (node (lf 711652314142883974) (lf 1026933973798649934) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 93696104730989123407855638) (lf 1026938369496236086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332690018337) (lf 16845553686) (lf 53332690018337) (lf 53332690018337)) (node (lf 1148555360443678910) (lf 11140841510) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14832377997) (lf 1135039055815114757) (lf 14832377997) (lf 14832377997)) (node (lf 97322144410151951708749891) (lf 9298140900131284402234) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 132506789388457) (lf 140752723673156) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424567) (lf 13289095238) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1220741) (lf 3506547) (lf 1220741) (lf 1220741)) (node (lf 11342766245) (lf 1080983767940464730) (lf 11342766245) (lf 11342766245)) (node (lf 1062970472097464516) (lf 9371954909019137376334) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1153054011731837104) (lf 12617678868) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 927828394321764486) (lf 139646903238710) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 131953274978448) (lf 9371927873127721943092) (lf 131953274978448) (lf 131953274978448)) (node (lf 53332287348761) (lf 9298239996915272777818) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248985273) (lf 10738188320) (lf 17248985273) (lf 17248985273))) (node (node (lf 10268893333) (lf 126452763508820) (lf 10268893333) (lf 10268893333)) (node (lf 11585104749883086422042) (lf 1035953265466703926) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 811043) (lf 124807187562532) (lf 811043) (lf 811043)) (node (lf 3514795) (lf 104465416306736) (lf 3514795) (lf 3514795))) (node (node (lf 105014166282391) (lf 1008905283181477940) (lf 105014166282391) (lf 105014166282391)) (node (lf 125907840344261) (lf 9372080998813587701818) (lf 125907840344261) (lf 125907840344261)) (node (lf 614443) (lf 2097403) (lf 614443) (lf 614443)) (node (lf 3227975) (lf 14765506622) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1253511) (lf 3408255) (lf 1253511) (lf 1253511)) (node (lf 1400995) (lf 837768490630168628) (lf 1400995) (lf 1400995)) (node (lf 1071970524325265550) (lf 1035947767908483156) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2007267) (lf 846767999477399574) (lf 2007267) (lf 2007267))) (node (node (lf 1543675923) (lf 1008908580172857402) (lf 1543675923) (lf 1543675923)) (node (lf 29140480991253) (lf 1026922976333217846) (lf 29140480991253) (lf 29140480991253)) (node (lf 12765696388194831515674) (lf 9298240002412830916708) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1007675) (lf 855787294299766820) (lf 1007675) (lf 1007675))) (node (node (lf 1270064576834265098) (lf 1080981567239487574) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 16980091067) (lf 8486421110491804434490) (lf 16980091067) (lf 16980091067)) (node (lf 9003056068993060733092) (lf 1044959919260631078) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260687) (lf 140749300285488) (lf 3260687) (lf 3260687))) (node (node (lf 10805829777) (lf 139648580960310) (lf 10805829777) (lf 10805829777)) (node (lf 127008023060679) (lf 8043744298613848326220) (lf 127008023060679) (lf 127008023060679)) (node (lf 9224444023323630321834) (lf 96766418878476) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3473751) (lf 140750642462788) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1812045835) (lf 131951999623280) (lf 1812045835) (lf 1812045835)) (node (lf 15906250893) (lf 7600977391653600460852) (lf 15906250893) (lf 15906250893)) (node (lf 14698569875) (lf 1144046255204073556) (lf 14698569875) (lf 14698569875)) (node (lf 8389566549) (lf 120956346155030) (lf 8389566549) (lf 8389566549))) (node (node (lf 46732801155093) (lf 981896878013235276) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025301) (lf 963883575726948406) (lf 134702591025301) (lf 134702591025301)) (node (lf 139103322218701) (lf 124809334865934) (lf 139103322218701) (lf 139103322218701)) (node (lf 9445872513900345131196) (lf 8560081975002093977638) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 120409073868939) (lf 1135030259721961477) (lf 120409073868939) (lf 120409073868939)) (node (lf 140200551866527) (lf 1026922976333430842) (lf 140200551866527) (lf 140200551866527)) (node (lf 1908841) (lf 1859772) (lf 1908841) (lf 1908841)) (node (lf 3244321) (lf 118759604551736) (lf 3244321) (lf 3244321))) (node (node (lf 55528894275619) (lf 1008918477321011276) (lf 55528894275619) (lf 55528894275619)) (node (lf 7047159881) (lf 9298167931624653324364) (lf 7047159881) (lf 7047159881)) (node (lf 2072813) (lf 81373390077966) (lf 2072813) (lf 2072813)) (node (lf 3490145) (lf 17181769832) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 126455045701766) (lf 131951999451220) (lf 126455045701766) (lf 126455045701766)) (node (lf 13893197963) (lf 9298122896727891165262) (lf 13893197963) (lf 13893197963)) (node (lf 1974385) (lf 140747018584078) (lf 1974385) (lf 1974385))) (node (node (lf 13758472331) (lf 113258757996598) (lf 13758472331) (lf 13758472331)) (node (lf 11142328850567661961254) (lf 1135006070466052148) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 103367511405016791359471638) (lf 8412724223781565628506) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023655) (lf 828750298675085344) (lf 2023655) (lf 2023655))) (node (node (lf 963857191810515078) (lf 1135020364721520718) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3825655849) (lf 1144031961552699446) (lf 3825655849) (lf 3825655849)) (node (lf 141302345474265) (lf 124807187480602) (lf 141302345474265) (lf 141302345474265)) (node (lf 17249067249) (lf 140752253665318) (lf 17249067249) (lf 17249067249))) (node (node (lf 14832607381) (lf 1144046255673950320) (lf 14832607381) (lf 14832607381)) (node (lf 13624729795) (lf 8855446063959214129210) (lf 13624729795) (lf 13624729795)) (node (lf 16175145129) (lf 124807858077766) (lf 16175145129) (lf 16175145129)) (node (lf 3391803) (lf 1802428) (lf 3391803) (lf 3391803)))) (node (node (node (lf 188423) (lf 3449251) (lf 188423) (lf 188423)) (node (lf 11879653541) (lf 1080987066475348064) (lf 11879653541) (lf 11879653541)) (node (lf 8707854107422429315212) (lf 9298194954321929224270) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958563) (lf 990896381558767636) (lf 958563) (lf 958563))) (node (node (lf 2214731791) (lf 918836583665713159) (lf 2214731791) (lf 2214731791)) (node (lf 3557187619) (lf 9371954894725486215220) (lf 3557187619) (lf 3557187619)) (node (lf 12691792317210438467608) (lf 8855464099248444571744) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17248886969) (lf 140748226543648) (lf 17248886969) (lf 17248886969))) (node (node (lf 10805780629) (lf 131948912214023) (lf 10805780629) (lf 10805780629)) (node (lf 103916399648923) (lf 1080990361923141686) (lf 103916399648923) (lf 103916399648923)) (node (lf 1859747) (lf 1022435873675477028) (lf 1859747) (lf 1859747)) (node (lf 3211529) (lf 107763951239216) (lf 3211529) (lf 3211529))) (node (node (lf 105014032031887) (lf 1144013272002838580) (lf 105014032031887) (lf 105014032031887)) (node (lf 1026932878448541828) (lf 8412643151291691417676) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2056429) (lf 15235514462) (lf 2056429) (lf 2056429)) (node (lf 3457357) (lf 972881979425620030) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1253509) (lf 3539327) (lf 1253509) (lf 1253509)) (node (lf 12550758539) (lf 1080962874132054068) (lf 12550758539) (lf 12550758539)) (node (lf 1728595) (lf 1026943867054456916) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 846777895082197014) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 1080966174210916410) (lf 10134659219) (lf 10134659219)) (node (lf 11363716797751741530132) (lf 1144016568389681206) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 120410684874907) (lf 9372026979807314968678) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056379) (lf 855774095462613028) (lf 2056379) (lf 2056379))) (node (node (lf 14698143899) (lf 1144031962157006934) (lf 14698143899) (lf 14698143899)) (node (lf 2072765) (lf 927843783457488954) (lf 2072765) (lf 2072765)) (node (lf 57731273252903) (lf 124809335144496) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277077) (lf 120958897029176) (lf 3277077) (lf 3277077))) (node (node (lf 15100813465) (lf 963872585442574394) (lf 15100813465) (lf 15100813465)) (node (lf 127008023109831) (lf 8855401037858544992332) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584194637) (lf 8560117989505461846028) (lf 7584194637) (lf 7584194637)) (node (lf 3277145) (lf 17181491270) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9597722763) (lf 139648581034110) (lf 9597722763) (lf 9597722763)) (node (lf 15906349197) (lf 8265060178308352278580) (lf 15906349197) (lf 15906349197)) (node (lf 48933972254741) (lf 8855419057754612645974) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852433461) (lf 101165404979226) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268876947) (lf 1080976069815566412) (lf 10268876947) (lf 10268876947)) (node (lf 9002857885867424759956) (lf 1080977167783411766) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1135030266232520908) (lf 124807187431444) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2089087) (lf 828753597209968678) (lf 2089087) (lf 2089087))) (node (node (lf 12684894363) (lf 1144037459715145824) (lf 12684894363) (lf 12684894363)) (node (lf 139650796044446) (lf 1144016568389894202) (lf 139650796044446) (lf 139650796044446)) (node (lf 13282128667113555558440) (lf 127558584074344) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3457315) (lf 17181376568) (lf 3457315) (lf 3457315))) (node (node (lf 88255274414891845003001860) (lf 1135019266887614540) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14564270277) (lf 8855473095452583051340) (lf 14564270277) (lf 14564270277)) (node (lf 8523751535) (lf 846767998940528654) (lf 8523751535) (lf 8523751535)) (node (lf 3424613) (lf 17181671518) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (node (lf 3825541159) (lf 1008923974879150166) (lf 3825541159) (lf 3825541159)) (node (lf 1495254455082893380) (lf 8486484171881704013902) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 1657386792662138928) (lf 6789122476433113088020) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1171471) (lf 123154362794038) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 8412679166894570913844) (lf 1450033) (lf 1450033)) (node (lf 1108004270019068102) (lf 9371954915616207143002) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16577781975) (lf 140750106132512) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825410071) (lf 117656804573268) (lf 3825410071) (lf 3825410071)) (node (lf 12416622761) (lf 1080983764853276726) (lf 12416622761) (lf 12416622761)) (node (lf 140752589652184) (lf 124809334964250) (lf 140752589652184) (lf 140752589652184)) (node (lf 17249050849) (lf 828759094768107568) (lf 17249050849) (lf 17249050849))) (node (node (lf 990895282853200020) (lf 1144052852273938439) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1613893) (lf 8855464078357723643962) (lf 1613893) (lf 1613893)) (node (lf 1007725) (lf 1802339) (lf 1007725) (lf 1007725)) (node (lf 3522875) (lf 120960776110168) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1237127) (lf 3391869) (lf 1237127) (lf 1237127)) (node (lf 15637815465) (lf 1135032461027147876) (lf 15637815465) (lf 15637815465)) (node (lf 52232104501263) (lf 1008923970718318676) (lf 52232104501263) (lf 52232104501263)) (node (lf 974931) (lf 9932881940) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 102263507550266) (lf 3288604689) (lf 3288604689)) (node (lf 3691405331) (lf 9298239976024551850036) (lf 3691405331) (lf 3691405331)) (node (lf 14564384921) (lf 9298194964217533874272) (lf 14564384921) (lf 14564384921)) (node (lf 1153056760913526968) (lf 6789194542823244169252) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 14563942553) (lf 139646433132549) (lf 14563942553) (lf 14563942553)) (node (lf 9224227824150619963546) (lf 1144046255204073526) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 57731139018789) (lf 1022413883576811558) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326217) (lf 118759067680816) (lf 3326217) (lf 3326217))) (node (node (lf 855771900802187406) (lf 10603888694) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 56630151028807) (lf 963882476215369804) (lf 56630151028807) (lf 56630151028807)) (node (lf 2056431) (lf 78074720927756) (lf 2056431) (lf 2056431)) (node (lf 3440975) (lf 118760409858116) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1384593) (lf 102265185058823) (lf 1384593) (lf 1384593)) (node (lf 12684976293) (lf 7600896326860307644468) (lf 12684976293) (lf 12684976293)) (node (lf 6107619411) (lf 1144037459110920276) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 891816090379272214) (lf 2056403) (lf 2056403))) (node (node (lf 10403111059) (lf 1135009369739460666) (lf 10403111059) (lf 10403111059)) (node (lf 101716973740197) (lf 981896874993221686) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224362949183415074970) (lf 1022398488668962828) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 208915598884980) (lf 127554355527716) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 14698111115) (lf 1080983766396960858) (lf 14698111115) (lf 14698111115)) (node (lf 8523341883) (lf 8412643141396086767674) (lf 8523341883) (lf 8523341883)) (node (lf 131407277777095) (lf 15235219512) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211543) (lf 104465953177656) (lf 3211543) (lf 3211543))) (node (node (lf 2617548835) (lf 1035930179480633402) (lf 2617548835) (lf 2617548835)) (node (lf 8486466157489772093574) (lf 8412697194487219961932) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16175177957) (lf 103363489021964) (lf 16175177957) (lf 16175177957)) (node (lf 3440987) (lf 14496284760) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11476787339) (lf 1008905279020367877) (lf 11476787339) (lf 11476787339)) (node (lf 1062952877965000844) (lf 9298077846437966217268) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 12544308434414017740820) (lf 8486511197877514797142) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980549861) (lf 855768597904474138) (lf 16980549861) (lf 16980549861))) (node (node (lf 1237015) (lf 1144026464464650316) (lf 1237015) (lf 1237015)) (node (lf 31339772796967) (lf 119852807913526) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332690001999) (lf 16845537300) (lf 53332690001999) (lf 53332690001999)) (node (lf 14093884496544365527102) (lf 140750106181670) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14832328853) (lf 1144039658134208519) (lf 14832328853) (lf 14832328853)) (node (lf 4228259873) (lf 8486466146488078221370) (lf 4228259873) (lf 4228259873)) (node (lf 15638257893) (lf 1022435875420307518) (lf 15638257893) (lf 15638257893)) (node (lf 3359023) (lf 140749837156408) (lf 3359023) (lf 3359023))) (node (node (lf 12148088997) (lf 981897979068366926) (lf 12148088997) (lf 12148088997)) (node (lf 1663051) (lf 9372026965513663807564) (lf 1663051) (lf 1663051)) (node (lf 7449927759) (lf 96766553096206) (lf 7449927759) (lf 7449927759)) (lf 3408231))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3691307043) (lf 1135020366399242318) (lf 3691307043) (lf 3691307043)) (node (lf 6107521035) (lf 1135020364117213262) (lf 6107521035) (lf 6107521035)) (node (lf 16175194343) (lf 104463134605326) (lf 16175194343) (lf 16175194343))) (node (node (lf 1155085) (lf 1135006070465789959) (lf 1155085) (lf 1155085)) (node (lf 4228259879) (lf 8855364995867386429492) (lf 4228259879) (lf 4228259879)) (node (lf 65427317923927) (lf 9298185951520720978006) (lf 65427317923927) (lf 65427317923927)) (node (lf 8523800663) (lf 90170691190816) (lf 8523800663) (lf 8523800663))) (node (node (lf 118207768879251) (lf 963883579015348302) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638307581975) (lf 138546787287094) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364451407) (lf 1022408384944848918) (lf 69825364451407) (lf 69825364451407)) (node (lf 9445881521099734106302) (lf 108862791794726) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12684894357) (lf 1144040758115811430) (lf 12684894357) (lf 12684894357)) (node (lf 1441185969377509408) (lf 8412697184591615311930) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 15638257833) (lf 1022435875822960708) (lf 15638257833) (lf 15638257833)) (node (lf 3424565) (lf 120959031279678) (lf 3424565) (lf 3424565)))) (node (node (node (lf 303109) (lf 3391859) (lf 303109) (lf 303109)) (node (lf 3825606697) (lf 1008926173902405722) (lf 3825606697) (lf 3825606697)) (node (lf 121509793849541) (lf 8486511193479468286030) (lf 121509793849541) (lf 121509793849541)) (node (lf 1153054011731837160) (lf 101165002326036) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 711647915559436422) (lf 131950455947318) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7583703057) (lf 8486484157588052852788) (lf 7583703057) (lf 7583703057)) (node (lf 1108003719927611542) (lf 8855473103149164445786) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577667257) (lf 107762877497376) (lf 16577667257) (lf 16577667257))) (node (node (lf 3825475609) (lf 123151745449991) (lf 3825475609) (lf 3825475609)) (node (lf 11585104751532957909034) (lf 1080987063388209206) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 827491) (lf 1022435873407041568) (lf 827491) (lf 827491)) (node (lf 3260675) (lf 120958896963632) (lf 3260675) (lf 3260675))) (node (node (lf 88521357615247) (lf 98966650388532) (lf 88521357615247) (lf 88521357615247)) (node (lf 112713432342723) (lf 9371981919621785370682) (lf 112713432342723) (lf 112713432342723)) (node (lf 909355) (lf 2056286) (lf 909355) (lf 909355)) (node (lf 3522881) (lf 990899682912272446) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79791760605869320014184452) (lf 3539325) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 483371) (lf 1135039058096914544) (lf 483371) (lf 483371)) (node (lf 131405532684431) (lf 1144031961552699476) (lf 131405532684431) (lf 131405532684431)) (node (lf 111830139851395718072385586) (lf 6789122477532624715798) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879456909) (lf 981886982408585274) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 963872580610506806) (lf 12550824083) (lf 12550824083)) (node (lf 12765696389844703002698) (lf 8855473108646722584676) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1024123) (lf 990893084097576996) (lf 1024123) (lf 1024123))) (node (node (lf 1270046982567772170) (lf 1008923973335646294) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 139100906021045) (lf 8043699252721969889338) (lf 139100906021045) (lf 139100906021045)) (node (lf 128108474179749) (lf 11140882470) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162383) (lf 972874282844225584) (lf 3162383) (lf 3162383))) (node (node (lf 6509830161) (lf 126454441230390) (lf 6509830161) (lf 6509830161)) (node (lf 118210990497987) (lf 1080976068271833164) (lf 118210990497987) (lf 118210990497987)) (node (lf 2056395) (lf 87970325725196) (lf 2056395) (lf 2056395)) (node (lf 3473749) (lf 972885277960503364) (lf 3473749) (lf 3473749)))) (node (node (node (lf 7379454317793767374980) (lf 119857371734106) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 15906250917) (lf 8855274923874838855732) (lf 15906250917) (lf 15906250917)) (node (lf 14430134467) (lf 1135033558256894036) (lf 14430134467) (lf 14430134467)) (node (lf 9224480056518695862450) (lf 14765178902) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7748434236364146507923) (lf 927853682484691020) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 1135019264605519926) (lf 103916265447573) (lf 103916265447573)) (node (lf 139103053766861) (lf 124807187382286) (lf 139103053766861) (lf 139103053766861)) (node (lf 141304224522429) (lf 846773498109362214) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 120407194820747) (lf 1035951068658057312) (lf 120407194820747) (lf 120407194820747)) (node (lf 69823216705591) (lf 963872580610719802) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076870068535266394278) (lf 124807724630084) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244315) (lf 1153029269094957112) (lf 3244315) (lf 3244315))) (node (node (lf 12013854883) (lf 112160789921868) (lf 12013854883) (lf 12013854883)) (node (lf 7047028807) (lf 8412724216084984234060) (lf 7047028807) (lf 7047028807)) (node (lf 15906676941) (lf 17181016076) (lf 15906676941) (lf 15906676941)) (node (lf 3375457) (lf 2097372) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204359) (lf 3457387) (lf 1204359) (lf 1204359)) (node (lf 1035920284480454790) (lf 123155906297940) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13758980235) (lf 8412679181188222074958) (lf 13758980235) (lf 13758980235)) (node (lf 16040911055) (lf 127552879132686) (lf 16040911055) (lf 16040911055))) (node (node (lf 1207006482650996740) (lf 102263641554998) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 4228177935) (lf 1008905279020630068) (lf 4228177935) (lf 4228177935)) (node (lf 103367511432038939215151174) (lf 9298239994716249522262) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 1153018272367902752) (lf 7986667575) (lf 7986667575))) (node (node (lf 7895918115861830975622) (lf 1035941173053407310) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730988573316399126) (lf 1035945568885194806) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 193520556818520) (lf 1022435872735952918) (lf 193520556818520) (lf 193520556818520)) (node (lf 17249067261) (lf 17181229094) (lf 17249067261) (lf 17249067261))) (node (node (lf 14832607393) (lf 1135039056419192944) (lf 14832607393) (lf 14832607393)) (node (lf 13356277955) (lf 9371927876426256826426) (lf 13356277955) (lf 13356277955)) (node (lf 15638241481) (lf 15235334214) (lf 15638241481) (lf 15638241481)) (node (lf 3473719) (lf 972886383780364358) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1351813) (lf 3539315) (lf 1351813) (lf 1351813)) (node (lf 11879653543) (lf 1135026963469008986) (lf 11879653543) (lf 11879653543)) (node (lf 990904631520952460) (lf 9298185947122674466894) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1153054011731804336) (lf 120958896734228) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 927828394254614662) (lf 139647037456438) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1466419) (lf 8486511179185817124916) (lf 1466419) (lf 1466419)) (node (lf 53332287332377) (lf 9372026973210245202010) (lf 53332287332377) (lf 53332287332377)) (node (lf 16443580633) (lf 127554087092256) (lf 16443580633) (lf 16443580633))) (node (node (lf 10805780631) (lf 126452897726548) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124557991190806554) (lf 1080989262411497526) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876195) (lf 1022424878559035428) (lf 1876195) (lf 1876195)) (node (lf 3547567) (lf 990896383437815856) (lf 3547567) (lf 3547567))) (node (node (lf 105014166282383) (lf 1035926880945750068) (lf 105014166282383) (lf 105014166282383)) (node (lf 918844288368394372) (lf 927853679062138956) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 109412288176133264657432618) (lf 124809335472216) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3260743) (lf 12751454270) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1384583) (lf 3441023) (lf 1384583) (lf 1384583)) (node (lf 1532075) (lf 918833285130797108) (lf 1532075) (lf 1532075)) (node (lf 130855776895118) (lf 1080983764853276756) (lf 130855776895118) (lf 130855776895118)) (node (lf 2007251) (lf 7305658333195195957270) (lf 2007251) (lf 2007251))) (node (node (lf 1812111379) (lf 1026922978548154426) (lf 1812111379) (lf 1812111379)) (node (lf 31339638464533) (lf 1035930175722176566) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584825607806998102042) (lf 9372026978707803340900) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2072827) (lf 12617809956) (lf 2072827) (lf 2072827))) (node (node (lf 10671579283) (lf 1080981567373705302) (lf 10671579283) (lf 10671579283)) (node (lf 1548469) (lf 8855355991966666555450) (lf 1548469) (lf 1548469)) (node (lf 9003074083391570215076) (lf 140752723427366) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178773) (lf 855787295641944120) (lf 3178773) (lf 3178773))) (node (node (lf 15100813471) (lf 918836589168787514) (lf 15100813471) (lf 15100813471)) (node (lf 118211393151171) (lf 8265105227498765598796) (lf 118211393151171) (lf 118211393151171)) (node (lf 1941613) (lf 7010591487311040937996) (lf 1941613) (lf 1941613)) (node (lf 3178841) (lf 14765572166) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1812062219) (lf 131951999639664) (lf 1812062219) (lf 1812062219)) (node (lf 12684927117) (lf 918833285667848244) (lf 12684927117) (lf 12684927117)) (node (lf 981902380672499858) (lf 1144052852273938516) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389566517) (lf 140752253534230) (lf 8389566517) (lf 8389566517))) (node (node (lf 10182836929063844724740) (lf 1008918475777507404) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996881045) (lf 981897974504865846) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101305037) (lf 1022405086275698708) (lf 15101305037) (lf 15101305037)) (node (lf 9445872513900345000124) (lf 846777896155938854) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8043618172539877081226) (lf 1135030260326170720) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819316894) (lf 1035930175722389562) (lf 12819316894) (lf 12819316894)) (node (lf 62129454243941) (lf 2056380) (lf 62129454243941) (lf 62129454243941)) (node (lf 3277089) (lf 14765457464) (lf 3277089) (lf 3277089))) (node (node (lf 55528894308389) (lf 1026932875830526028) (lf 55528894308389) (lf 55528894308389)) (node (lf 13490512069) (lf 9371954907919625748556) (lf 13490512069) (lf 13490512069)) (node (lf 1941709) (lf 82472901722126) (lf 1941709) (lf 1941709)) (node (lf 3514795) (lf 120960775340120) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335435) (lf 3375473) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 138549069316180) (lf 1384489) (lf 1384489)) (node (lf 14698504387) (lf 9371909873022863589454) (lf 14698504387) (lf 14698504387)) (node (lf 1657386792662171752) (lf 5903633724897170210836) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1187981) (lf 8926167094) (lf 1187981) (lf 1187981)) (node (lf 11142328850567661961230) (lf 1144013269855010868) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 119311441748167) (lf 8486511200076538052698) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023639) (lf 1153022670414479392) (lf 2023639) (lf 2023639))) (node (node (lf 1253401) (lf 1135020364855738446) (lf 1253401) (lf 1253401)) (node (lf 3825655833) (lf 1008926169741606966) (lf 3825655833) (lf 3825655833)) (node (lf 123709890961569) (lf 1022421579353014298) (lf 123709890961569) (lf 123709890961569)) (node (lf 17249067233) (lf 140748629196838) (lf 17249067233) (lf 17249067233))) (node (node (lf 14832607373) (lf 1144046255808168048) (lf 14832607373) (lf 14832607373)) (node (lf 14161600707) (lf 9298167921729048674362) (lf 14161600707) (lf 14161600707)) (node (lf 8855486620552901755048) (lf 14496325720) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3440955) (lf 1540190) (lf 3440955) (lf 3440955)))) (node (node (node (lf 319495) (lf 3187075) (lf 319495) (lf 319495)) (node (lf 12416524453) (lf 1135030262003892320) (lf 12416524453) (lf 12416524453)) (node (lf 1062970472097415308) (lf 9298239990318203011150) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 958547) (lf 855765299369590804) (lf 958547) (lf 958547))) (node (node (lf 3288473615) (lf 918836587625283642) (lf 3288473615) (lf 3288473615)) (node (lf 3557187603) (lf 9371972909123995729972) (lf 3557187603) (lf 3557187603)) (node (lf 12691792317210304249880) (lf 9298185957018279116896) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17248755897) (lf 7010510435711887654948) (lf 17248755897) (lf 17248755897))) (node (node (lf 12416393365) (lf 131950455947348) (lf 12416393365) (lf 12416393365)) (node (lf 105015911276699) (lf 1135033558256894006) (lf 105015911276699) (lf 105015911276699)) (node (lf 1876069) (lf 124809335046180) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 990899681972748336) (lf 3227913) (lf 3227913))) (node (node (lf 105014031999119) (lf 102265185058870) (lf 105014031999119) (lf 105014031999119)) (node (lf 1026932878649892996) (lf 8486430127586663841868) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1941707) (lf 16846127198) (lf 1941707) (lf 1941707)) (node (lf 3490125) (lf 120959030509630) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1384581) (lf 98966650789940) (lf 1384581) (lf 1384581)) (node (lf 11879669925) (lf 1135006070465806388) (lf 11879669925) (lf 11879669925)) (node (lf 5839167571) (lf 1035951066443415636) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 101165136543766) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 1135009369000722437) (lf 10403094675) (lf 10403094675)) (node (lf 93091568007182266614972436) (lf 927853678659469366) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1126020867820241098) (lf 9372081023002843512934) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2072701) (lf 108862657576996) (lf 2072701) (lf 2072701))) (node (node (lf 12550627475) (lf 1008926172358901850) (lf 12550627475) (lf 12550627475)) (node (lf 1564735) (lf 7896134307331279798330) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798918) (lf 1044959919931719728) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293461) (lf 103366441812024) (lf 3293461) (lf 3293461))) (node (node (lf 15100813457) (lf 981886983952089146) (lf 15100813457) (lf 15100813457)) (node (lf 7896134315035445444742) (lf 9298122895628379537484) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389501029) (lf 855787292689154060) (lf 8389501029) (lf 8389501029)) (node (lf 3342681) (lf 972886377472131142) (lf 3342681) (lf 3342681)))) (node (node (node (lf 11476770955) (lf 837768495663366196) (lf 11476770955) (lf 11476770955)) (node (lf 846773498378748044) (lf 8412634130898297126964) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 64327135043605) (lf 9298140915524447191126) (lf 64327135043605) (lf 64327135043605)) (node (lf 2072821) (lf 828747000140202010) (lf 2072821) (lf 2072821))) (node (node (lf 12147925139) (lf 1135019265209892940) (lf 12147925139) (lf 12147925139)) (node (lf 9002839869819446395028) (lf 1135020364117164086) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332690034775) (lf 1022421578950361108) (lf 53332690034775) (lf 53332690034775)) (node (lf 14093884496544902529118) (lf 8560118003799113007142) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14832378011) (lf 1035953267547095140) (lf 14832378011) (lf 14832378011)) (node (lf 17047216286) (lf 8043744288718243676218) (lf 17047216286) (lf 17047216286)) (node (lf 13282160193960348811304) (lf 17181728956) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3178789) (lf 120958627856440) (lf 3178789) (lf 3178789))) (node (node (lf 12148056227) (lf 1144026466142371916) (lf 12148056227) (lf 12148056227)) (node (lf 15638012101) (lf 9298194953222417596492) (lf 15638012101) (lf 15638012101)) (node (lf 7584211023) (lf 7305658328797149446158) (lf 7584211023) (lf 7584211023)) (node (lf 3457381) (lf 140753058463838) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (node (lf 7046766631) (lf 1026938373388664918) (lf 7046766631) (lf 7046766631)) (node (lf 1495237412451287052) (lf 8855419053356566134862) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1657386792527921200) (lf 87970862596116) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 9961593089371192508422) (lf 125353251864630) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 401449) (lf 9298122882434240004148) (lf 401449) (lf 401449)) (node (lf 972895731106496662) (lf 8486529214475047567450) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17249001705) (lf 104464342564896) (lf 17249001705) (lf 17249001705))) (node (node (lf 5972893719) (lf 119855693643860) (lf 5972893719) (lf 5972893719)) (node (lf 12416622745) (lf 1135026961187029046) (lf 12416622745) (lf 12416622745)) (node (lf 123709823844512) (lf 1044959918455324698) (lf 123709823844512) (lf 123709823844512)) (node (lf 141304224686305) (lf 8560118009296671146032) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 990895282853200012) (lf 1144052852877934716) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 46734412128323) (lf 9298185936127558189114) (lf 46734412128323) (lf 46734412128323)) (node (lf 893003) (lf 1859804) (lf 893003) (lf 893003)) (node (lf 3350935) (lf 118759873036376) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1368199) (lf 3416479) (lf 1368199) (lf 1368199)) (node (lf 15637881001) (lf 1144039660281905252) (lf 15637881001) (lf 15637881001)) (node (lf 12322920488879339946054) (lf 1026938369496236116) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 974899) (lf 127553281785876) (lf 974899) (lf 974899))) (node (node (lf 9731956877) (lf 102263641767994) (lf 9731956877) (lf 9731956877)) (node (lf 12550840499) (lf 9372026952319524274228) (lf 12550840499) (lf 12550840499)) (node (lf 15101272265) (lf 9371981940512506298464) (lf 15101272265) (lf 15101272265)) (node (lf 1153056760913395896) (lf 96768029491236) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 14564139161) (lf 139646903238740) (lf 14564139161) (lf 14564139161)) (node (lf 9224218816401005428890) (lf 1144052852273938486) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678076773038304280644) (lf 124807187578918) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178765) (lf 14765391920) (lf 3178765) (lf 3178765))) (node (node (lf 855771900802154638) (lf 117658348077110) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 56630687899719) (lf 981896874993287244) (lf 56630687899719) (lf 56630687899719)) (node (lf 1958091) (lf 6051198665889813790732) (lf 1958091) (lf 1958091)) (node (lf 3457359) (lf 14765555780) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1646737) (lf 102265185689658) (lf 1646737) (lf 1646737)) (node (lf 11476967565) (lf 837768492375031860) (lf 11476967565) (lf 11476967565)) (node (lf 5839151123) (lf 1080989262411497556) (lf 5839151123) (lf 5839151123)) (node (lf 2056371) (lf 12617695254) (lf 2056371) (lf 2056371))) (node (node (lf 12013723795) (lf 1144016568389681157) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 1008918473160097846) (lf 101716973740181) (lf 101716973740181)) (node (lf 1126020317460381850) (lf 1022407284762116108) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 208915598884972) (lf 17181212708) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 14698373275) (lf 1135026961925505114) (lf 14698373275) (lf 14698373275)) (node (lf 516151) (lf 8486430117691059191866) (lf 516151) (lf 516151)) (node (lf 128108608413863) (lf 16845832248) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227927) (lf 855785090578890808) (lf 3227927) (lf 3227927))) (node (node (lf 87650737709102135901454371) (lf 1080966175754420282) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8486466157489704943750) (lf 8486484170782192386124) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980517101) (lf 107761535320076) (lf 16980517101) (lf 16980517101)) (node (lf 3473755) (lf 127557845188696) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13624270987) (lf 1008905281637974068) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877562298508) (lf 9371864822732938641460) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 12544308436063486509076) (lf 8855446079352376918102) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16980549813) (lf 10335535130) (lf 16980549813) (lf 16980549813))) (node (node (lf 47832447000599) (lf 1144026463994478599) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638441930791) (lf 123151745450038) (lf 34638441930791) (lf 34638441930791)) (node (lf 69825498701911) (lf 1022435872601735188) (lf 69825498701911) (lf 69825498701911)) (node (lf 115457101795695841518534718) (lf 7231979452087373643814) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12684845197) (lf 1144039658738401380) (lf 12684845197) (lf 12684845197)) (node (lf 3825606689) (lf 8855401027962940342330) (lf 3825606689) (lf 3825606689)) (node (lf 16175145191) (lf 138003474792510) (lf 16175145191) (lf 16175145191)) (node (lf 3408175) (lf 1153049060304551992) (lf 3408175) (lf 3408175))) (node (node (lf 15369314469) (lf 1008919576832639054) (lf 15369314469) (lf 15369314469)) (node (lf 5302231115) (lf 9372081008709192351820) (lf 5302231115) (lf 5302231115)) (node (lf 909415) (lf 101164599672846) (lf 909415) (lf 909415)) (lf 3424615))))))
set_option maxRecDepth 524288 in
private def p35858 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb1486f479d8f3a1ea43f151518d9a0d9c3f650378a2640dc3ec46fd8d9613ec37e514f819207623e5c8350f9545363d4879ca2971e3c8a4c81f1001451e0aa81baa15f1b341b390ae8dfb0d7437e514587aa15928a1c8490f26450636486f90c7e0c9a89fc7e90a2144f6827883aa2771b341ac90aea273117427b84c6a26f20fc3f450b78a5242da89ac6850bf61bda899c0c3015144c62e1866109b944be1e08556a25b15bc30c512b881210b2894c3f700cd449e36a8fff067e400416282c721c51d8e41b8762a24b1dbc891d093008d3ffe36a85cb04a609547ff512188ba124a88fc5e10c4d44762fa86f6901f203c2d7511b8c121c1288cc5e3082643e288bc69b0e09445636386870df5438636a8665058a0b1c87084dea2271b54272815f09b613642e5866506811ca6394883ca18f1b2c20085db218d44463359062a21b17bc886510f849e0d24886c09b04f9442e42587d8a2131b2437e51078c021bf2882c6090e15440e30590788fdb1a2437d472d8e5a1fb208ac0dd022944062558492a1ff1b541b6870c894b1b540b49014893f129432b849ea1fb180c87dc6c90d120dac37c50f98c16173287bc4150822008287ac6c90db242fc879c6c90d0a17ec37c455b8a52156a878c5310c1e0f5434e856aa1df102486450ed8bb61b8e33686e2901708cc116854a8e631cc440585ae901b16bc14a880d107e1dfa875c5af1076212c405420f8a6214d410747e18e5a1f82874c5db21cf141c36490e50db220ec39887d9109240d2872c5070806180436486330c6e1bdc81784c68fb720fc3ed50e38832438620b8020a1bf103c2058020a1bb1bdc817d02f0fb5436e2f783492161436685c884ea1af18f437b50d58a6614d401050d38d0e142437b50d190861ed640f87b4a19f1864866c83d107e2062865d009102d43262f79078a18f213439487db10921cc441d86d90c6e131a862c5f521871b2437c50c18a5e17a483c50bfa13a2122395c5290f2a1e64394872b0efe1ff4407829b0ab610ec2d750bd8d921bfc42687290f2a091c85750bb8f0242e641a87fea02340442d750b78782156a3e6c801103e1f3285ac0c70559426637f9099052942ce2d787df103e203a858c09b04fd42be15c8326a15b16842d6861b050a110a855c24705720cba854c457091d1bde36486f6a14f131c21090a3a1461f62852c8492147212c3d850a1848e0a8c14a509f8fb24276425883a8f07207c3c1509b8d92091c1b4829b0dfe42663c1881f10a1425e06a80faa12b00fc1065093902a1ce2848c38f07b10bee017822d03c2080a178c2f10ca20bea847c03f045e0832846c751211720e43b5414d88ca13620a5c14d0006052a844c0db01b2199a843c2bf0671421632c86650939420e016813700cd158629885610b99420633d82f4a0ff01041ca840907ad41f683c85cd0da605ba83dc22f045a09e283cc6d5049e173283bc03f0462019a83ac40d0b9941ce02083f300cd41c629886d10d32199a837c32120db19ec17c506b82e205d417c506985ca0c823bcc8390ef141961169064a0cf04ec0ec5065807e078410850638e621b8641d86e0a0c3093c13f8181067d417e36785e50cfa1bb282ed05b0dc220ec3988793104a0c9c2d58646a0b7166c2d08647064e416641488350f2d415e02d84c2a0ab1edc2d7872d1021414e22b84ab091d41460b181670041405e23286d3202e137c20b83d8a09f212c3c950498d920ae4344832f204e1be281fd0310a1d40de42587e6a05f1ca4426500787fe10827fecffd09bd40161e7802097eb0c4c1c147bb94823354802883b107a1cc439487bb0fb221243f48c65207e1b248248bf5205e329c22c9035206e401c619502f8da613a48175049a07e1b24824900f194e05548038c330c021bf4289844306ae070c826c09d0379412620083ff194e30cc0aa9006a00b40146698cd50d924124632504b857e0be2824c66d0db9401633b900488ff149c2ec83a508fe0b3c2a2503b8fb211641d287310f8611e2802ccd514821b242f686cf06aa40fc37990050fb61ca4426903aa08f072c07a8198a08b021c0f5827ea0871b3c2f683550cee1bb2820c4ab0a1d40be0aa86c9207e136c26c841308ca40ba81cc52f0a9140663af88310e95401e81f86c9200e322c3439018a00f401c8148ca6a00f40fc36490070c7a131c2d29038a07f13ec28084ff194e30cc645903d8da6055480b503b8c0640e61b186fca06f05040aa84c9194d401e36486f70b4a401a81ac6c90c02100c37b863d098d40be6458c330d0e180437b50058d9213ac65384fb200a40ba3d3c3850e5f1cbc3d3503387ea1aea818d0090fcd40be27584f3194e2fd420084c6a05b1b7c2d08326a0571b4c232841309ad40a63699016a0471b24814501f8d92408c398883b203e1e54394884d20531bec37e86330b321b6a80fc3290c72407a813c84d204b20fc3ca50238d921e4c42483290c7e1bea810c2b3064d407e19585a10db5407636487d90fb61cc4394883b109a1b642cc86f6a037093c19e50198c061bda80bc413202b119426f50138b5e2134808c83f1019403e3658459098d40361c783ef0cf20eca805c7a12013212c4245007898e401622c8c64a0071cb4429500189ba199419f4fff89ba3ff6235846d00413fee1ca83de9ff313f41ff83c1087d) (ReplayFast.packedGroup 6 0x43a088c03d0221044e01e8112815b00ec05640a78076029a054c03b015103ee01680fa821b00f4086454b8a5e152a2a6c52f0a9915a629885688acf14c42b345658a621592101c02f04050ec601883b0875f00c41d743b580620ed21d9c03107650ede01883b686731b5419c433b8daa0cea19ec6d506790cfe36a833e8a9f14bc2a746f38d9e1bca378c6cf0de11bb636786ec8dd71b3c37551f18d8e47c28f5c6c723d515262ee8548a2631b4c898420f807e083a806c03120191c963928006a3ff029c03e91fd80fe17328fdc3db0a660e5c33351f98b8a095412986672333119c23480209e57049401491989d3b3a747ac837f1e5547de2fd8558a0071b2430084430dfe1f0680187c0a3eb0e541ec51f38c9a195435d51f18d961b345c651d58cf214bc2a586bd046e47528f7c6790b121aea8f6ca3709f628ba8f5c6cb0d9232c28a2c6970c1614c42bf9144a3bf477c8f4c041093d479e29a85c5040609ea8f2c5270a5233228f1c3ff08853df615591ca9d6b3df41bf8eb4a3c3478428084ff18294786615850919011b168ee86c4a3bf1a5c24f84a1072e0f628eec50109f63082362cc2b0a0e326a361c6c30c921b128edc415014a02128cec4bf2339476609981310d7d475635d86bd027e0c828e8c4c10a4946be305917d8812113a8b9c4bd093d450e30591728f271b1c3c95137a0121fc2888c5290bfe1a34888483da26e20f2888c2090ab13bfe36391429093212c42490f292f742ec14a49778cd6175c370c6c70dc1200633587958bae1b6e36386da8e0f14c48e84049806215246d68049234e195429888010e0e1e544bd48018caa446c1b8479586c6360a37cc403201d0836015802f04fd01263ca80310a9236b44008eff234e1bd4024800b00ae0d8c106837123a21be4782489f8bae19ac87a46f98c061b1c44f868904121be44bb88490bae4442450c343005a00bc33d904a913f227c33588a09dff47540248057001608348e880310a9246bc4bd4eb78d1e41724bdc04900ae002c106802f006222b44bd898706e223841af85270bfe1a341048eff1d6e091c29e913b22fa15628ead1d90d261c1c016802f23aa0db442b51d9805a00bc44491d58cf61ffa400c79500621524024800b00ae08348e8880123aa4762805d00b0705476637a80550596015c19083710cde0d8c45083131ec5475602a82cb00ae0c848ea51d78ec6051a8eac66f06c6228418983491eb1228644f88a10bae43d2400c04900ae002c10691d100aa0b2c1908dad234e46bc4568371130e0d7c40051d3848e44ea36ec6c70db940861239020a3a315fc34a8f66a39f09642e651cd840a0a7414a51cb8c1618b28e4c57f238f181c31451c588ba141426451438db6427684e91428f7f207c3df51c38a0a1bda831c2cf07011e4e8318792a36f211c8d8c72f0701466623a91989de3125c33349518592199a400c20906263bc23ffc2bf068a0be23cac9510afe260c2ff856d006215244bc85271b5a46c4454868d041215643fe87ff100220fc41a881f0f2a1e043c791c1110a46dc015802f053a0a54121824704fe0d0c46c51c185620c4c18551bf8b8218b28dec6cd048e0c9c14b91bb8f061e628dcc3fd0891416682c8646a3630d8c8d8869313351df6425877ca36f00ac017827b0486093c46c913b115146d610c8d4c92a3254445451b3869223628d3c02b005e093c8d351b186ae0d8c4cd87078c121c1a7bfc6cd048e212c3c983269d97181c313495192a200c42a48ecb12f13d9e30385669d9719ec4428055005e00c402b831306423dfc765853d1ecd25466d68951133646be349911aa35b413c3d0495192a224548d4c60b0c4d1f663ec884b0fce143a4b7d0a3083925468d485010a1225bc4a891ab8d2e12e435d51a98c021b24454868906d61bfc426883f0f2a189c2e091a911b2091c85745498a5e19e42c48548a35300ac01791a7869209fa3fbc81f0fed155e2fd8556a34b1b4436a83708e6f20c439b8046a2cf011c8b381f0a34719ac2eb852705ee07ac2a086db23431fd441a8840a33f04c403347d3893606fa25ac7d309691f3e3e7875b906e1d6a8cec4c100cd466e8a487dea2ef04ec8bb4827907e209c32347398e72011a8c0c1c923021d7a8ccd19901e21f443a8c8390ea146661f484b6a32f011c044917b0e69464e0668102982f1b448c98c0d981a13dc27c84fb182d30366068c2d0a06320a606c5050a0e30328c9c6d30da2464c64e91959832142463851938da61b44605919198f213f46114c0b89fe1404605508b826604323a0d08b0e81463e52183c1140d46361ac8b3ea3171a143468b3ea3130acc15c8a56a30f0c34427878d906a1e328c2c4f50345460e3398829906a20a43234747906e1d1a3e9c7d3230320c43b6515da302457463b51818a0a1424610517f86ba0d84569517da2921e623e6c68b091e1f342ab517b90721d028bcc13d22ef032403351758b12189a8b9c5930c4d45c604b827ca2df1d0441c875ca2db13ec639516b873a11e28b4c04703e6459e3bc87348e731ce407888150ea9424e25b804721261f528b2c97b12fe019a8b1c6d10daa0dd28b0d00b0701457e09f8066a2bb141c60a46d9a01e19b42cf86d8a2b711941cb83d6a2b344c426e85cd08da11ac1289157849a00828aac15320370d2480d5153858e)) (q (ReplayFast.packedGroup 6 0x1f8496fc84525bb19b436e52db8cfe1bb296cc6770d7d4b5e2d086daa5ab02e404752d388b21322968c3a50a894b3e10082f8a59b0ddc19d52cb868a421a19dc34506754b2611a82aca58f43dc2e652c58db642fc37d52c3a3f20cfa934c60f24d14b06667924f8cf2493a95fc5a9098d4af62ed8beaa5771a4c38452b98d2a15aa95bc66f0cda2a4a95ac2b10cde4aa2950c2b925414ace2ed91fe99171a343478c8aa56304b408652af8402152a956c20905294aae86c9110a297452c18552a98a521a34414433b857e0cea953c56d0acd4a9633786dca5471dcc41d4f0584123c12880c45722014a861588a66a53f172c13e529d88ba1164621529b8266044a94cc23104254a5e15f82f4a52b0d24916427184e21732949c12f02194a46100928f8bd2153a946c66d2416427c830528b82be449a944c40d24c14a1e0af927ca50b17b41aa86f2a507115c23c52818d0e12ac37d90310a2149fe1278338a4fb103427484dca4f70afc33352798cda12ac36e883d0a2149de33586daa4eb13cc3795273849e421a938c1f704f149be22c9254a4db04ec033526b87721272927c695249d49a61ea8448a4b719b434384ab24b61442933c66724cb0e4c1d752638d32183438252618bde026c219501da03a131c2cf85a524bf1b6c85f86f6a4bb19d441452558cda1b6480e84c7109a495292dc7e90fce1ca480492598db6166437b5257a012131c92ac5a50ded493e2be880b8aca15a42d8880b249e4252929d0bf0db549463e48844a49f07842a5524d871e0f5a925d20b23cf479c4225249874a11e420e921b8f6a1f1a276c4ed2435491e306869907e20fe42b2524589e21baa921c233212949060f39094a47f1f6c263523d8bca19f4375523b9ff211321d6c5e7075a40e291cc827109948de3f087aaa43b179490e5225874a489291ac07b014d48ce06e9231826204328e2c677238948be11f8596a45b093c19f513f89561b6489f522b868a0cfa914c23b0641489e24787cb0fb90ca615983289e9b01ec0574eb59d6a3d32856c5d92159489689c9060a44721343ed90608db31f6c39486d8a4430e9425584570ce211e290fc75b0e4d487633e90388ddf13c4377521b8bd61baa90cc07b0151485e2db86eaa42b102422452138d261c12908c4011025483e23c87c90ff1483627586eaa417176c36d52098bd6139c3755207a13e1b728ffd09f0db547de3089116a3cf1cb428751c58bd613cc37551a388ba464e20084c6a2ef08f42cb51598806131a89cc4790f8a1f72897c5db21e942f624f849d08d20432858c46509ad42b61d2853ea1571a4c853c6110e091ef63de87cb091d426e06180ac889716fc2255099871e0f6a834c7e1098d4186200900e8e571814395505d8d8e468a82dc6d322b1412630290aca06b1b2484c502d8d96429a810c3692179405e36a9060a0031b1c82e4ffd8d8e40b223fc67308fd3fe601d91fe909714bc8f347cd8a521f3236cc6c70db120fe3698ffc8b3b167482d48398d1644ba41bc603213520d6020901690671b5480048318a0e40d2417c367209120b62fe8ff8905714a48fb48258d9a408240fc0352325155e2948556903b08ec8bb48158d924712409c6cb227120460988320901f17bc85847fb86ca42aa3f6c6c90fd91fce11b906886571b34195453f8a4e14fa077c02501dd07ce01381f283eb009c0fa41f1804e07c2046c0230119022601180888117008c045408f8046023a081c0350205041601a8104820300d4080409f8066027a079c02501e503c601280f0878700e41e146fb8d921bea2acc5290ab11ece41f87b28fdf20fc3f9477390961dca39dc84b0e751ebe42587fa800f20540034745902a1d123a6c8150e991eb640a87ae8ebf20c43af475390621d4a3d4c8310f591e463d487908f131ea43c447c98fde1f223dbc7ef0f6d202640f880e871b207c1c641df903e077a3fac81f10391e1e41a87868f8b20d43e247e5906a1fd23cfc79f10111f5e3cf87d68d231f9434848078fca201a3bdc7e50ef51d9641c87648e4b20dc392469190661a42323c82f0c8d1eae41686468eeb20ac3234773904a191a2d7c8130b5d1cf640885ae871b1eac1c641df8eea077a39dc77303bd011e39e80468e6b1cec02347338e6a011a393c733008d001e3938006a40b0e942ec86710846021c13f81eb0a89441e3649106864f1b34193432f8d9a0cba194c6cd06510cb6366832c8dbf1b1c36f46ff8d921bfa265c6cb0995133e36584ce898f1b2c26344c98d961322266c6cb0999150629385408a87149c2a145458a4e15128fac04123e93df62f18f7ca11700f48455133807644ca7b3c5311ecd480e2f091caa21f17bc887515b8082456a80dc6d52035455636a9154a20b1b44882511b8da2446a88bc6d1222d48061169094901714bc4055097805a425a848c0412121045601e8114a1a7180486950158da640520a6c6d30299421e36a9086842300fc1084215807e08521edc04107b50f7e02083de87b301041ec43d780820f5a1eec04107b93fee0208ffa8e131b44384470b8da21c2a382c6d10e091c36368870c842700fc10944db8da6136a26cc6d309b10d0636a834089bf1b4c26f44d78da6135a26ec6d309b91bbe36786ee83d314d40f4439b8a660e6a055c03b015502be01d80ae8ad714c42b5410f807a) (q (ReplayFast.packedGroup 6 0x365637a8c0d2329344e6ca8db10916344aa13c22f0421509611f8320a8471c4488d542186ae1c32a0fc355283b19f4379541b82ba056401052af8d024aba071c08301c605baa0cc50509f62de2a0bcb7709fe2e12a0ac2fb282717a481c54118266126c088540f871e0ecaa06c413089d502e30582aca8131dac3a880eea80f08c410845638abe158c35d5097825a425a773c28f1dcd5016117823d0ad1500e32c865120720e3c4055401858a094c19c52438ad6490c2b253ff8bce0eac2a753fd8bde09fa9fdc0c708614fe635186ad0ccd0e9e2f083a70861449e0af84e9224d4fde01e803b03814fc60b490e127e14fd612a833ea7e7103427084daa7e305a412a8340a1c3199487042558b96094c12a883ea7df050422e84cea7db0e949de525588b2141c92a53eb8d12430a9f4c40d09ad4f9e00d8202a7cb19dc97a53e38c0e15fc31353e18e9a1da29efc5df068e4b6a959c68708ba4072318d2b3234518be31885b10c5d20e62948838a7bb427c26653db8db6427c8ac53d98c2243fa9ebc7d922b14f56158868f0ee54f4e7458e9f06f23a42870c4df083243829e8c46509394f3e1ea869d0939470e34391c2a79b17a413e53cb87fe10fa9e4c4a502d2172c1a053c7a29a215486153c5a186169c1934ecb8af63b2a9e1c609222d4f064048774a4cf49941d7838f0939477e34b86bb0afa163c35f823f0a5e42ac8ef91d910221fcc16d92670a9d4efe3fb87dea77b14fc9ddc41d0f6e1fe2819c3b707ee40ca9dcc3f7076d4d2e1ae934aa76f1f8442286dea76b46b41c053b38f6e20829d8c56d053a18629d7c65905e54eb610085e904f11fbe3f78818a7570b0c07b82f4a7530a0413e81f704a200829d3c6570d814e960a99294a747057c9d0c46524f94abe2f492ae8f771eec65d539f8b0e49042b5539d81be03849cdc6af0d4a199a083c01b002a041c98b41f1859e07c29ccc3db07ae41fc97e539782224e5607080df0ccd4e4e00b80c10356029a95cc5b10b7e10c221bd2b90b2d10be21b85b7085d4e461608320a71f0b14129833ea71b17a42a5538b8eb604029c4c5b90b9610ca9c3c2e901f51146340854e8897112c22853858c1a1c329c1c36306b60d7c56a4f0f80ca017c30a82ac8e8f3fac1518f0f0e8e18542858eb10a1a3f849c1805f00ca4e029c1c4c300c2016c9c0c2ad1e894dfe156937d80ca018426152f980c24be2787c69326fa032406287050b8216c41518f0ea6fb1a4c38487470c2a142c9be813d03b206a40d681af1fd638449bf82a31e960ab403284c2a6ff3a0c0378e6b031a06246f38e4102324dfc27e84f926a14dfe059809f0e931d248bd8088a6fb18549bd82a31e894dee156823b047a1b0a944c4e9251145f6308917ca6f316c42df8432a2d3033c9a650cf8f420e0a5dbc0270ae215bc8b44747854612048fb869b0e12498c3a390cf26f20d5c88b85f1176e175430d87a78f4e208a9bcc6150a163fac75884f901920ab4030823b03b23dd40d481af035a3a0c7088e6b00de04749a84bb78c2a433c93191f70e8e445c2df85c10b624de4759926123ee498c5db80c9055a08bc56b82091e294de630a8eb10192063c0c69377855a4dce11a827ea19f498c8fb8747222e17042d88e8f1e960634787cf4b031e09f276fc5d3219d1d1e7a281c7038a18549b982ad00ca085c11e8235045e3fac7f68edf1e1e009c01b8f9b04d21d1c6f380ab003201a41ec80891faa1d0c9bac3e70e6d4dce06380c31fd61d1e240850d1bce38447f38fe100d602243a1873f0ebe1d1c04f84f9087a3f5424d8e6b103e4d44720817d1d054dc603282aca6df174c9b6c66f0db54dae3fa87a4a6d316dc2e58278a6cf17b49b2c67f0de54d8e1118027006a047489153618bde10d29afd1490ee94d760718666a6b7078c101400381de000c04453598cf2152a9abc0cf01e14d5603e80aaa6a71d44078477b819a03c43a7875b103d1d5e3bd8756a69f01ac9a7530181de4c04081534f813e4d3c3a4535181a20524081875f0ecd4d3e8bd808aa69b01b404481490ec61cfa054c075017e02a28a0d009209e45029a5c6cd269220243cc885122814d2631d8643268f430c813d027064d4d1620984dea687466498b849d021640129a0c24f252a0d2415f82c504fa09fc99fc2350405433e86786daa67b43dc97e533b85620c4c16953398192419a3a5c11b264a03443a5875f020544a60189128a66f102499ac4ef24c14cce23284a0a663117422b8c50a65f13fc2828c94a65b16648615059a0b22092995d1a10a7d4ca631f8326a64f02dc05a8e8aa64b01bc04f53238c06091c77f53218c16113a98fcd911a9615546d9531d8186458c7fc531b8e6a201c2bc531988ba115c6295317a332128298ac6590cca1282989c247052d42661f79098a62319bc552516d991245b463d530f806200ac218530da21240c4289530b849e0cf2984c651067d4c1e85f86dea60b115c23d530381de4c063a8875ca5ff0a74043827ca5fb183c2e652fb85624aa2968c5d925a11d563a28754a5f3016c15652f78802108a3ead1230faa12ca97ac5ed06961bb2979c5db0dbd043e06e810ea5e30c4c158830ca5df093c1a48338a5db214c4229022a5d717041a052e98bda1bb281ac60320694b9e307869d07aa1592972c5ad065d4b8e3019108a5c3) (ReplayFast.packedGroup 6 0x3443a55417a832505a083c055020d4d262d19348a27f13dc89f52258ce24892425c5b31095507e306941ea7d717d49f5546f824651ba9a7c11f28e11cee059934e83e3088c0f841df8a5a077a295c52d0e750e36295838ca9530d4ca62547f881e52a2a3ec23728f951661fa947e874f102c1d354218b6651629c3c137270d20e62fe88389d971774765482b8d0a20aa40fc119103d155e34285568ff71b343fd44ed8e3a13b2a07c3ef281d355e05f8d56a78f0fd4a1553858d324e12948c681252149361f7924ca4030784900509187de4242857c367278e42baa0fc6992485404e294901321e5020e072808302dd455e15191d4a2a70a8c8db936e924b0b0ca69482fa1be454c0ab833e8b9f494c9f542818b9e0a0462c85d10baa174c62a8bc118b613cca0f428185022dac2cc85cf29ea316c2eb85db124a31545e08a8f105e443c62e829d22c22bfa417c715105d10d604d852f081a416c21a85cd02b205741d59156a3ab0d6c9da9474905f1a4c33fc58923a90a062cc85cf0b420a04a7c8a8f069e249462d867f0dda1c4462e882f15fd24961a78929124a175c2ed8c5529fa2f02140d4fb0502508454794f98566162ca7c8c5ca9930d543785421925224941a7936729fa316c2eb8c54850353ec1ad85a109e6316c140834f151e0acc3378327208f453442386dc8b171a4ca644281a9f613cc62d85d718aa050450785a112522494a7e8a8f056619bc14086490dba53e441d8c5d209e1824a108326850353f404d85cf0b420a040f581ff0b16411c9ffc1cd0396019a823c2b3033203a484b82d903761e141ab858da09e0c9a2c5c58b07590a0604d854f0a96203c9ff82810b1a094412680210556411c89454fd8d02080440793ff04a2093401082c301ee0be2a7dcbc10bb6176462d8c5506aa1c6c82f52db881a13a426d435186a24b6aa7cc35d0b32173c2d0832729e21e64342878318ae1c1c102829529da0a7462d871b239153dea498564a9eb1c6c9f254f3a05e1bfaa78c5990b424d1aa76c60306c6091c8a0883b29da53be31986dca9db0d8c3018247228220ec4008c55218621348129475064e2a3c31c86db0ba63164a75c589255d457e11d915ea9d3209c3c5830aa3030ebc8c083b28ad31a742b441f3843e14f40ee81f2a6ab030c8fec0ab26aa47f2a73c6950ac953962db844ea9c712e424f54e18bc618aaa6fc0c32469537600983b2a9b7004c1d754d98b62170413c54d78d2e129aa6ac139027a068a040c08301021732a69c2c10041534630584090bc21732a67d43b05a953362ed94cb88021072a64c715223549ee36a927aa98f0b0416190f6a98b13cc9b254c3a52a41e4a60c15b02ae4352a5fc5e1235e52f60618ff8a9770ffc20e50cda19a186aa5cc2a30c3113b633b84eca96f193c32b86bea96b28945048503146152ce2fc8296a96314a42f98730a83b1794a0e54af90aa4422a56c1f903d152ae42187f70a8952a604a808584a20212a53c247105d1f5e303862a8eb30ebca498391089112de3ac87d7096d097e139825ea6bb0f5c9ab83da81cb03949ae51818bce152a3a5c06f016a046c3a5935109f24602a52c3f100cd528e8bd944ea9431a9c3589088a93f106c045476fa2461dbc0e4549d8d561a849ca547987f251e213bc2770b720a0212fc25f0b9951e609e9478a6a712cc9a987d0a81350240e4549b87ee0ecaa4cc3f307b5525ea098202a92b01ac0445493871e0fbc1d7549187ea130a045c06d01154236090908ca91f1a6ca3b518182364604081548d827a03040ec548b84620c82a44c06b0166027a882c7152209521e1f883d6a11b03348465073847241caa42c6110e154dd601c9374a907078c16442eb85d60b743335481904e1ff42ad547f88560ebaa3ec2dd04050bb607d82df05da199a9abc60f0acd01e6090935680ef01dc03c85cc8e73009439c547b836a48d2087c133021d51e601580c500cd51de308870ca8eb0d6c41251618d120d84189916121854d9e1a89366a8e70e4c1da44478bba46a2222c445088e1732a38c48b020551be06782cf01dd51b600f801b0766018c07d546b80be01741d99469803e080aa33c0dd2115415e02f9056a8cb005c05341f5843207740fa477b82321deaa31c5e1086942360e4908d01e1518600b80aaa8b31714a2c545f86aa35b29ebc45927ad5176a2e89e306b22732a2ec35d06c226daa2dc23b1021516613f944b04f9515e67781251a4d515608c80cd0201511e3fa87de9a5b14f469651b5a88e36a2695cd2b236a34e2a29c129024233faa28c0bf00ea029aa27c0b9289b01b4044544b8a5e14d499f4d2b844a087c69554498052009c697544787d636128b3c1dd22cd35a62aa8d688ea302e467140038e6e1ccc3a187510005511621583b4a887030c156544185d246526abc075015534f669e8d570436353269ec229043e34f2a1fcd23287b36642868da49e571d8408147cf819e3caa258c1030f9e12c23a0c0b900da02243a081c8a32b14bc29a9194a877413c3c254398236040aa1bc0a3089d50d62d684cca86714bc29a8239040550c669084751a4d50be27b942d88ba1322a15c52f0a660eca6b1cd391a060b3c6b154298a5e14c46318c6d0ade31a26aacd291ac20dfc6aa41678a1227fa0b1c16702c643528cac237040536c6339853d05a5)))) (q (q (ReplayFast.packedGroup 6 0x5694a5c8cd10a4e174499b8c3b080617dc36682470e62205c30d55a789de0a749c450bb8a5242eaaafc71d19b1056638e815905ae1c5cad28ac12a0a2ffaa92c41309b5254600e801f12a154162ea90b3854617e4a3a95690f31056638b82a302b2146427284f119621c5c5ff82d7216656929e0c6710baa557c85650b3869e175420086cd048e17e4ad385d5080211642938671074a3cbc85987310f8e05043d8921b88fa4bdc07480870331056638e81589e5f0e9420085d50f6a10720acc71705ae56941518bff243632c41a7867b133e266c1ad815906224eaca828419082e249401081f705e505662fc8159255e15f466b8b3f231654a20accbff19a23cbc97c85f9048e2cfc4bd8cd70d2a4f0464984b908ca0534250815502b204329e0c2470bf225ec66b82b90ce2149c2ea86cd08ae1a3ca9293c10c1e0ffc61d4f2f86e23cbaa92c5270bf21b3415c914b0d1e335ca7488290d2a081440d95250acd0bb635182eca43710041a785d50d9a091c2fc921b2b4f3344957856d0afa186466b94b1102d486e36685270ce20e9485984590282292c0e7819f033a021c07492f7243611f2ad2c71d17590cae1ad824706554e261a7809b27124432ad1c4790f921eaaad0c15509b1567e29485fd101156762328666ab3713342d6832aab330ecc21754a98bd652a23f7c7ef0c2d565e0aa93f2a1771a2c4144559852a42ec2ac559581fa129a953c7830fea0a5430c8205254d564e277809b26f14ed612382a3276a0c9aac8c4ef2a41563e2b692aeaa1f0b04a87558b88b217e412386cd0baa5584859863b0c86562aac6c60d0d32159aac5c6cd0fba1f8c414914d0b560cbaac4c3f5075d42ce20090b2aa1f0934a8755878b6e172c13f5585805e00ac13b55838132024c053557f889e0ff4404454b88a255fc2a55581a5224abcabfc3f7075d55f62ea85d117e155ee204843282df03940b752cf8d024b3a83ac5e120e942ce8599560aaf305e413f42d78e420b5aabbc1f704fd0b5e38b82d6aaeb05e41748276aae70a8c59d55718546291aab7c205238155b6277809b034549ce1a19272aacf100c26755658bee186a12ac25521c20cfaaacc4d909b619942e5833eaa630d042e085cb0e1a418e32b84de8abb290c10489ca85af54c438e8cd90692556428a851909ca13bc6588bff0baa0b5c0a0817d03021574560867b2ace412a2aecbff028255843ef87f50baa093c2ae81eb2ab633442f4827d053a2ffc2ea87b98bf2186a2aec6752ac21f8c39787dd0f8a116413f82770bd20a7466883a52ab6418c23e42d7996211645ff91eb049e1b5419f8651055e19643318665057e0b1c5608b3f0cea0c4c2ae80e90326425c07d82ed094201843608c930d1e1ee40f5935b05ae15f43c28cd70a521dca3dcd2f904ed1576127833f058e4e3c2008459133e266c0cc8087012e0244010824f067e0afc5608b3f062619d41578651271e33642ea899f05461ee466885e92aca157466b956b8a521a3410494e88f730e9421191b10f7155962f4854f26b209e42c892f92251556638e95592ac9559e0f582012acd55a63fa861aaacf3344aadc671074a556cab0c4592ac155961a4871d049e1b5419f86590cc6199415f82c715822cfc189956505da3d52ab2c19d039e292aab1c697094148163fb87b52409558620084ccaabf1fbc30c555d8ee61fc2aadd3bf0a8955660a98a4aaaaf16c42df842caaab0e441da555387ea0ecaaa8c5f90c31553e2be954d8d2a159aaa5c1fb004155261c883aeaa8f07acaa2c6790afa493caa1c54b0a9a0fbc1c785e7075d54c638b871d2a61550609c80faaa7f01041e98020aa7b16fc26f4fd787823f5aa9dc56f19ad1ebe3d78816a47717042e285cb2475500e22c84cc8abb199432c94030a8e54ec2ae8395218154ee92185bf073554e61cc846ea117421484584a6aa6f0d7c4e55535885e10cc01890deaa671b2c22c8826aa630d7c59f552f86c24faa91fd1c308ba141491f884caa5b1cc440b552b8bc618b2a94c24705720824a93c30b052a1e0c3c751cd8c0e18ac8e68f66a75f19249d75271849a49c2a92c56d0c31548e051844aa7eb05a49fa55218136073c0cf551f8d12402482790c30b4e44eaa8ec5d70cd61502a8dc40d09b5438e33282c321c6137aa8cc4e52a2d51c62fc9470aa2f544ca0d951589b2136c23684190041544e235841709ad4d86206809b26c1432620690c8aa23093c15f880f03ee093c887880f0bde08d4156802f009620bca61550f83ee07a2a86c37706e2542e0a99509857e4a52a82d5050cca135aa83c2f126d209dc0bc84dcaa0b136c26b864f08d60bcc0fb941aaa07178ca80c24f04f125ee104897b290144f61238801227a44eaa7fc6db1076413c1ae86892276169ca69458d9076169c2c654fd849e178c83d53fd87e60f5a896c2a322594a2e272928aa207178c2099102a67f17bc9fe933f04f953ee2ec85d1178d53e60aa84dea9a7494c861514b8d1a08248a59480a98b4db489e8824a90315bc8884bb78a5252022b9c573176d4cf6298933ca5871b5496150138d92404a041c5c70105173e2e985cea6a704949a942ed826e0bb29cfc659273d4a0627f9280a3f31b548fc51fb808247ea816c401205940863019020a15f1a2485754b9869e53f2941c66d250551c62e994b88e97) (ReplayFast.packedGroup 6 0x4a8e29392a310015ac61e7839a901740e4a49880aad5f193c26b56ad84121e5c3c6830a98e3116422b8c70a57f210441d882922164afab55d20b217e434a96bd0250e524b5c19356a982aa5492b53c13102215a962fa85cead370554b4d56a3848e5a32a1ad435065d5a868a89649109e168c414569fa2f6023ab30c34d2cc1139e20684e721615a76ac79110ad371a741ea93cf28ce129ab4cc15520294f260b490e127914cb6363882710522134420932cad2f2054b4ad02f23855a4e2fa91c2ac931b2c37b884f2c922132b48d40f085950eea1d82d8a68f0da43018247268d4d961a99364ad1f20a43ee84c6ad1b18141ff8730ab7b100cade568b8b8209f29f4c4e927d15a262f1827aad0f21043e2847aa65b4cb436d56859aae06f20aec15d0832137ab41c5e304f95a062fd855aacff141450e536189d24d82b3ed09f25a559ee2e88808acf3057c94a56778c1a32eab3ac155029959ceaaa947309bd552eaa5911702aa59aab38d5f9109d407e1ae901eacdf13ac9b3566dac56445c199966b8b7e4052b34c1690299599e34d8666aa970dbcb15454baa96152ab32c2e10ccd598e26b818309bd59860af84eb2ab1597e0af902885f300bc01682f8acbb1a6c386565b87aa1a743079242acb30d8cb2050138bf6404ab2bd2230df5595632c870ca9ef181ca7b480d8a5217fc104880ca1bb437483054f78af653dc81c56538fc24182b28c5eb09e61bcc32893a4ac9f449494a564d8412156ab25c5070df1592641487db257d591e305862a8c8f1b243235645a9e253fab13c6cd204a589ab21c50524dd590630190c282cf059c50e563f8bea174ca6953c5a05e45629a4c7972691191e2d58647105245349a4c84f278916ae2d593488537027414d563daa662132b1dc35b06c62e620dfc1bf037601ec0555639a08e2092b1bca39144e141c4ff563587ee50aab19c3f3093d58c6250849f08ce0f62b17cd5703710cee0af833aac5b103427490b0ac571a6c384537180be4dc2b14c345224d3ffe0af8ffeaa630db40b49530ac4f57a441356258af618aab11c69b21fd588622b8eb6ac3f055496d557b8bc255eab0ec4090861530e1a782bf049e530c40781f7105d586e1d28b9087534a44ac083a924cd55a62fb95688203033408c8100a43f487c0815619873a4a42b0bd53f2485585609e81d8ac2718342b2555185465542b08c3f5076d415682a94baac1f1fd43f5560d8f8e11e23dcc2a30f71582e27c87d920c1552e018802f0a9d152eaa5854aac130db45fa560783860662b02c36d22a9580e27c86f8ac0315b497353b388424ecc30d55ff84ee064c178522588b248920acc72102b157f62068432abf72104afcc7c508f157de09b80faabeb1b743c48846ab9f197433094d0a24b054c1bb4bf582a60cea211c1c9006e44920acd5cf0e2e05645fa8bab08462afc33695f38dba57c641d959ba09e51d2211c1592b9e1c5c5fa959b08453ade363835905723adaaddd04f2bd1566e5d5866d0dba20ec8278b3d0cf61b4c4ca89970ff60d640a090db19221a5c23284df2a23438c945c5c30ccd436e15c866d2b752fd621187172b9e26544cb928a8847573c0ac87170cda544455f86dd1076413c5fa81590cda1c5cae79511157e1b74420842317fa1e1c59e933b03d6093c86d5511ab9e1c5c2118159195e54445d5835b0cda1b7441d8a49209e442c5fe84592b360504a9055118e2e573c2118bfd068a5442211c1590e2e573c33685db0db620ec82795f1157e108c5fad4751755108e0ac95cf0e2e32bc33685db0db620ec88595610282108c1ab901a88470564ae787172be22afc657850b0cda176c36d883b22165584423872f10821e1c42187b5080211643638b3d17ea0ac4189933b25520e0416a81eb19aa02f407695450392333c3b583a522f6513c21155f1ab9e1c5c0ac866d195e176c36d883b221655840a095091756413c8e98b3cabdf1a5c33d82bf23f248aa871c2c121c55486277834f2a41574eae98842abcf579c41d55edaa1a3e0aaf5c9250ccd42ee22b90baabd316ac3218326ab77115cadd55e7a09e474aaf2d33b0702578e0f5829d04f5578625c86972665577e2b695de890f121c41455df86221b02aeec4c109720442aedc35f15d157661af8b20a74f193c9d3522b857e48aaaebc3a529755756a8692caaba71ed41d294ccaba307ac99d55cf82b2573633685d32b971b6cae4c8432b8f0a8c2fc9568ab8b5434939521b874a486aae1c6510cb21b02ae0c5030df156fe1ff8808ab7b181440455bb8d1e4002adcc31305a956de01f80410ad556d62e5827aab6705544ef55b180ca0842ad7d2a1255156b61a49408ab57100421055a982be5422945c3492515569e1a2928aab4b1a6c9e85511ab265442aafc4e502be0532a04c4e52607057caac4101a60604023b8c0cf01dd1a460678121281115c6012802908f90b5e157834082b31c8438b871d2abe056416b95a8863308f415642d7ab56116416b87172b4a1c74ad38ac10cea557c0ac8999133a142c99b8c3b080617dc159835b22ae51d418c831306361e6482787830f7e1fd43d09313070a02d40e4876d0ee21cdc30d861d0b3a15c41f386910a0610faad5c7170546557aad3c7172abe056438e95a72b5332c42069334ab4f1c5caaf81590e3a569c4cf899b05ae)) (q (ReplayFast.packedGroup 6 0x29945af87130b9e2df45b784ab0a1e13fcb915725974a5c8e5d397218d261c3c853520989fa4102532c5cf16fa13f43898b6f0956143c3f3900921a62e9c3878fea8bd717ac5328ba30b9e2df48048ba5174e5c9c3894ba589fe1a1c88e4a658bd640248858713169a173c5be86770e3648245c488130b4a470cb9045eb8bd62d32069c0d3056a1f062028407000d17ae2e78b7d16de12ac22b87e70f861f0423c839d0bd62e2427b850e8bd71c4c27985eb081a10b23e0c7130cea52a453247138b9e2df45d2871317261f045d384ff0d0e2dbc22b866d24de12ac5c497230f8620ec23c920b073a4d845a65723974a1c4c5c987c1174e173c5be868709fe4024a11c6030ded49ae0aa9344a45f174c287883d0db51f065d2972b0b162e8a389c713245e1c4c5d387c117461a4c8558b5f054649acb968b4ca4d75bb440c872921da2dba3e0d7210e27173c5be868716de1c4cb218b888e272dbcacb8b4d21da20ec80485cf16fa1a1cb2c45cfa4d62e6c3898b930d2e12e43e085cf0e4247ba935c7c10e262e4c5d285d72e8a2e9cb9c90e72e491f0633b87c10e262e4c92285df2e651f06389871d17251c4e9358ba52e725c8c34b8713174e14043e084a92d961f9c80494228f832dbcb9c926b174a1a5c3898ba70a021f042328b892c061f844298acf86c6441a3e0cb6f2e7249ac5d286970e262e9c28097230f825cfc5c447c1ae7249ac5d28713174e1404b9184e7093a2d3456783b907fe1a2421f87c10ded5cfeb0187e110a6508e37b8689159d49aeb9c926b169a5cfc5d394231076442c80488312c5a2e22a11d2dd16dd49aeba0973921d22e24232850107fe176cb91869716de1b8c336884324961efc254926b087d1c4ea118712ae732d7cb9c903d17115d1e27d926eae870ac433a8826ae732dbcb9197432e8e5d045c98acf0dea0d8427d9739174a0dc42798fb6ae8f4cdc5af5745adea1c4aba1cb4d16de5d0c5c99733039e477aba1cacf2e465cf4ba0cba72e7f162c389573d8d125cee27d90dcae7313ecb9bd1090db221328efc72123bd5cd609e806707e2112ab99c5cf09e21c74b98c4b90a395ca61e4844aae4b5afc5c445cf974a1c4c5d3836316de19b43898ba717465c8c2e78acea45f05645b751df89721492389cba32e522e4cb988b4d0e262e9438b85d505461a6c8538b5f07fe5bb440c87b30e5210741ce97248e271a6c38987050b622dbc5a68ba305461b4425c86770dda1afc35d91df173648bc9dc83a526e23cd2b98c69b2e595cbe1899152ae5b2dbc37a81592b261c12b94cba32e522e94b95c5d32b92174c3718b6eae532e8cb93c70f0e8d5c96400936f17364a445325723ae4617e45d157238c065c862c58ba6a2cf1a4c38642198432459aa05c0c3297a502c05641138226043434b93949ec70df47b1571f8952149297ad2f50ca24bba91bc6cb2422117491b4fff906613ac7ff564f81f60662003c0070ed2051a977d64f25dd5c76305911eae3711742819158ae3354748d08800ae2f1fd43cc57158a0618c2b89c40110115c4622e8eb6aca30d54b2850758da641d2959c4fb2565041e0268106ac4b1774b1255a189ca5682b63c6872d8d4b4633892d0ad031a14b4057038bc25872856c671215955f62e9957c89af1c4c26b547d83c651f2419c4eb069a057c19f86512e0620cab87c03b0895477e33c91de8e73048439c56af8bb2575ab56c2b92d5a474a26bc4e309ae1bacb5786490b7e1c1226bc5b10b6e1c1432b84d6a42f13c40aa9216a57f17b4a64459b88b24afc36d859b0b3e20a43ee900eac271a64b09570d886610bc9bc840b2936447ab85c36f0e115c269009542a47b13c491e4495807200d424a570788b2115c63c50b1a22e16fc27590b0ae0b1ed4a5d505587fe4152b81c5b70de55c063f4850eadff17dc30b56fd80de4d42b7dc09b04ed5be69ca810cadef0e742b6921cadeb1c649e156f3a216580a980c11926015bc60aa81b8a603033498056ef848e0c9ab76c5d52ac9092e1259350ad9b1a74b6646f189e21bc2b75cc4f09f63162b74c4eb2ce95b9e66084fb19594d263c693488763093484a438f871e0ec2972d0250fb64b92b72c60b08995b8e3209192adc3175430d56df8bea185ab12c6072c494b1e30592c6a76313ec96244b1823e12c29d6d2af27624eb2972d2e5099d56fe2ed95beadbb149c2ec96db8d9a180c1238808ad6b5ad43cb56a185721b34b5056d9a0125b5ab50c4fb08b25a82b6bc501220d488e91186fea78b5b2428393c4adab17b41a856d3a18643cc3008c34ada3453442a879b0fc2117428286ff0b4a133ab67c4fb23255b361ea84a6ad97140428756c98c02141c37f521789b2136c3279216ad8f180428486feac8b0ae41b39644ad8b16dc2df8628ad87095c13385ccad83035caa045818a524d7c88843cd8b021a7430383cd0ac9568e29383a52b455afe2729674a94f180ca53566b93a24b9c4ee452d8a5a0aec3b945e78bce437cb358020a79b093c9e6412d825a0442b35c3ab08591a06b3591168a971a042a556bda9e2534ab5dc45926595ae61238792996732cc1d28be8ad5f5abc37550638826418c85355ff8bc618a23c9c793064d4cb6996859b0b46534aa83d5ff2a0d5ade0c98276ad6b1e1c169433d867a1704b1156b38ba61b6a93ac5eb24e9) (q (ReplayFast.packedGroup 6 0x5c923fec79102d21ff49fb93f12226253481489110a022e9a889c16927ee4fc427f8ba7a22625a23fec79106ae1ff441d9009174e59a495b90fd16214ade3439640974f1e442728169174e213439487fc974f2e9c27f850121fa2c448148af4974f43f459347fd82d21b74a8492b68f231c245d58791172a13fc2808b7f13be40f45b0479189ca1c245d5879116c214244ef96bf16fd1e46ad99524861f1a1410490fd06d6214442791490f1a0c3cb4047098e125d3c1b6879116c21ff45ca84fd16fe2e9cb748ba8974f1c24ba7836d0ffa2e543c88b6109fa2dfc34d8ad12c3e11941ab8b4f2d32176c46a88d30b6e172c20b95eb14ce4a84189866f0db6210c42088470f6a1e1c397900705a60e0404395e28ffb1c24ba7836d0dea5dfc384974f06da135c5d48ba727e61ff43408b7e8ffb1c24ba7836d24c613b45688b4f0bb61e445b08209216e1ff439486e316e12e9e0aa974e8f231c24ba7836d0f222dc45d3815520c51e46209861108921c24ba7836d172a40f45bf87912d5213ac5d48b710956200c5ce976f09d22d3a401c6791005553eaa785e90afa48049ac48038afa5c223c8c3b906da2b4481e8b7f0d1e0d5c27690990bfe08242ad87fd10061ca43c891c114ce4a445ce88012e422ea2ba7c9df10de21b40af9725869209528cdc4e52a491ba612a90e10dd24a2a384c7092e4a5d3c0af919aae9f5d3cbd2911314695e9627e8a20ae9f2814a3b84130cae5d3ab92c9df0e131c243499724aeff05645b84709aa621bd432b84650e1251dc5bf8b7116c213f40ac8b94aa6305a4a9886590cca5dfa958c0d52561529602094a4af47082485b87fd204a474abd0c5ed0de55e7e0af901aaf3b14047f555a38ce2568ab4dc4fd1fb9466e80a85bf2cb93e76232969a9c5f466c85b42999f1638bc23a8f9c85270a642d38292ada30ac433a831329d10a562ff82949dff180c77f53098bda0d2c12793090de54b963088452865f141422e96d125ca0cbc42685a70dfd1e4e159866f0f2542de34590b6abd719ec36985c3083257aa945c6d32516137aa88c67b0da6119434d951120295e6e22b86870c8d5e6632b87048a9711ac23685b70a955ab634696aca4bb116492e429b8536114abcbc415014a114ab3dc5272cf556ee36686db108620ecadd95d28c87149c2eb90eb1001109632086350c76190c800441f884a167c20f5795a8ea5c5caa857698bb656aaa7fd7691075409e33594fe9dff3bfcbca8639204d5e5686186331dfd5e4e1b393eaa4ef176493b53fd8bbe0d428ddc7e110a61f8c8a693288ad715ac2b3839527f90a561b291d3041246ec14a56b58566209433796b4af2319ec900909504620bcabc7c2c504a60d0285bc5fd216d5e363c3933aaf170d7c8a9559d8da65672b5ec6450c7a18dc2c6c35d29e25af42c686daaf13054c9155191981a4642bc3c9d709ee27522a5c419081a152ab84c6990c1a584cb848566af0b18fc3c9578389ee13f461050558a4e4152bc0d07b04255bee1a796faaeff54f4386577d82a62862921c60724855a8e36696a2a657175c9958800aef35de4216577b8bae4f6abbcc19708615daebb590ac9e733ce429e8ec2aeef08bc15657758772584abb9c50109fe2d5abb8c35d29a55dbe1d290ed24a24a0abb6c50116b15dae8d090ecaed3402487e5767941a1414505576587725d8e3058448a4af442c92b5761ac0645d68179174a06b0da481a575f82824b32baec3cf089140d61239034aeb70d843f6532986ba4ca2bacc6032eaf0d8c8845755a17e4422982c5d70dc53c9e25593049df70da48844e059e4e38141448efaa627027414e9312aea70d84ba8d0f309d94bb680787e125d94ca688486fb0b4e4ca2ba7c15f09bd574e12395bca237574c4005055874a176482a47198e32446aac1c4090c1646bc2249583281e5c0aba2c4572e895d360aa927cae9711641d2847cae93141c8835745895611e2187c30f07725652b99c5d1074a5ccc8764fc9874a3f224b7c5d1074a10044b79060ad431a24b50571fae3e11e2b21c6872c855d062fa9108a7b711649ed573f8dc620f48205739ab92482ab99d0d1297559f6b3e86e2ae3f073cb8f572d8ba25724400572b88b213e49ed521b88b2486ab93c3d124855c96b92870cac8b1a24b22572582aa54f2b91c1692a1149162f79244ae1b050484f54f38ba61b8a84fd561213e43b2922d593298548f61e784a6a3af475c3a752178bde5c328bac6010a0e1bda40ac50529e620528b8c403242d40ce1b687089f9b210c3fa9470974f1bd40ac4b9b8b1218ba5c9c6090bd52e2633b924496fb41849df92d096df13a481549dd8c221122276c4ed13b92d7e1f883da969b0a8cb764a658d2e1b02389c5db0c7a18cc8ff91928bd717748ba45cf8bc645c20b7c08102dd13b65b787130bd62e4c2e784ed1699173e2f58b930e26173c5be841b0e3a29945c48401247a2e6c1d29033174e141491f8fcd0be2180484c955508922d7a819c7130bd62e4c38e86770b9e2df4349972120662d7c2818fcca47b1c4c2f58b930e3a48f290bc601247d2e8e2fa923e94cb17ac5c992170e2517ae5328b5f0e2617ac2e78b7d2e422e9c5d1972317112e8e3898ba3241b177c38d867724195c8e2008603247d2e8e5328b5f0e26173c5be8ba32e461f9c8049724ae47) (ReplayFast.packedGroup 6 0x14cc27483b48433106c1da416581e64f1c68f80f302ca14bc2e18533266a0ed20b2d45f232a07ac079839d1a6a14c4391831f02ca07d466b8d4d167d07d62eb866b032352ac40041658a5e08dc8ca82e501e634d4bdd853112fe332c6b483ef02ca35d2079cd0301e60b948ca40f39a0603ccbdd83110b7614bc2d9898b1666064407482e710be2adc11d82b10c521c6c668866f2bea0b520c8c2190d6e0864297898b166614c4665897d1a6a5eec69594491a060644079861518c6056465c8cf119e612bc66d8cff08ee11cc6d786e719a24b742bc8841100a4aa43bc82b103e912be23a84af1a024c6c0e3818f19dd33ce6788cf91b0e04946c4931b038e063c6904cf187d60fb46c341f59a5e33c40fa8d4b08ea33ca697cd2f03ea350a42fc13710bd34d62988535280d262e07982190e4208643308d030322262c2e18d2d2cc613d4ad94d2d8b8616ccbbc4d039a06510468197c30326367a681cd03032234e4be08d2c99e334d423a8cf09a5b14bc6318d2d1acd34e6681853120ca353c1328d3918d22c246a6c2091a9134e62e185b3086236146a683a51a71353e2dd85b32f7618ac0794d4d8a5e5f046314d39af822f2a68fd7bb23e5340e35b821981e65eecbd54191af7636ec35b97bb1b1614c429a8db30322084410c8d4d00c6353c42f8d58832317142d98237047609e4bdd8db31b1617142d9823b046e09ecbdd8d1f0322340a68fd7bb046235342988d1e84335eec6c58db307d200a429885350422353401b8d8d1a9e50c4190885f05960b946818d39024a11d410c893f0162019aa18d7bb0a6204dc6ac4d8d8a6212da6b4c5b30b8a08342dd8067055653826accd031a3f11d4bdf498b8e3603ca25bc8af0412262a0b2cd691a7d03ce0b2945f232a0b2c17497bb1a3e362c6818dbb0e461adc2858db307d2049423a84b701e5347e0b2945f232a0b94a728d7682cb059468f94292f49347e68f8d4faf7635d268fc1652f76353c3738183032a1c8c35b850b2852362c6d98d1f0f9e340a6a7c1652f76517c39194291b7134eea188cee82cb0594298853504760844bdd852f1b76363469d8d4f0a7a332c1048b3282cb5eec2978dbb1b1a34ec6ac853d0546333a0b0c16102ca4352be1c5c50b6609fabe0cd711ace11d467a57ad8b8a198cbd657bf98d2082458457bd835e419abddc6b51b555ee62dd85b30c561ad431657b78b8a16cc13d57b58b66171413c57b380ba01840ec57b181925e9aa13c5310a6a509abd7d1b710015eb6a60833eaf5716ec2d986269aab065c6aa553baa763342bd4c2b305a55e9e0d681d8af4b517c391577f8a5e14c402f805d0b2d35560c58d54ae4b0564637570f82b2318ab84c177067d5aa627b8ca4ad030d14179566982b231b2ad9cd370a7a3622a8ac5c30a5e16cc299843307695396391942982b250a2a08c1590e453d2e2e990e69cdb0d8c1518f3291cb0a8c7a548b78b625392447c3f70eb1217e173832089cf164c2ca806689af217c27388cd008200ec25c871d1186112c45d8feb0a12140c47284d7118d217e27388cd097200ec020844b11762374461885f118e140c7f584e7119a1c5c45f964311c9217e44784e7119a565c42f488f91ba010401d8e6d11ca56cc45b888f27e34fc47f5488fa1d2231c27388cd007600f428d888e9cdb139c4668e6d1e2622ec38b93f1808200ec972ce11087a3f52789c0412e1d39b627388cd0e2e3faa447d6f110bd139e25484e711ca4b9446380410076112c45d84f92a29139e285804d00a2130c9f888dd2822223c27388c6911f4fc446e941109f613cc01f803d1fea3c4c73686b71eee0c0c4475411916e00f425494d7118e13ecb3487e90fce50443ed90091176464c89a84552d9a13b2b34c04100765b2cad954d7808200f4a6b53f1808200f49f888c72cd2535e23294d6acd3142c95b52e5808200ec34c84ed25ca22ecaac88c32bc713f41e08fd0aab31a6c23293f2a5cb104c97253f1808200ec9f888b72ab213ec27c88e5117640163089004aab3010401d95592b67112c45d55598952545628794118806010401e87e90fce1f6c8049159102620c422a88c311ca1a6c25353f1808200ec254844b117613e49f89700a7ef44d427653f18fb61ca48c9863724154ade028804d098541ce305804100764016204844c92d31ca440046998c1a1a64adb494d8c1616dc313486f87e211223fed51320a254523d3c2a30f4e1ee23c8c57f29cd1c2601790728dd30fc4a08849b003a0f5a271c2312129129625284ff0a0a3262252cc7f09f631d20b6c68906c247020b5c7090f221ff40b5816d094a323c27f85091982291c61b8169233512961a6815f2ab2138c25284ff129a253c12a44a592d225ac12a416b82d605b666c8997132a3ffa0b5c6e908261294523869708261294814816b10da05b443790d508ca1b4c33b90050ccd1ba6232955f256e05a4b3493f10a0225a44b58cc10d2e1ba29f8c169122230dc489834b04a94ade51a850114091ff63c887090ffa4adcaaf93f0a7e700f402084a6a117244c4888020a00b422c0209004a7e3292451a85012cbe2812802c2c5200a422a95bc7090ffa292495b8a2109fe28d295bc7fd0e121e440af8a49233628842848a04a22708048bb508b8cb2422a5d3c4650d2e4a2a3fec7910e121ff44cb8169132a))))) (q (q (q (ReplayFast.packedGroup 6 0x11d469982cf14a104166cc8d0b0caa16ec33085c50cc607640d781a71b4a128438681051af10586a138d491b32342c32a85bb0cc21714331813b2f7a07646bc81a7060e3694250870d020b0d042448ac706ba011a06bcce3017602cc10780b10cc6348c6758d53027a00ec0b083f101ae08ec8af9083005e41bc1a7832081af1954331864d02c2196c29883f123f6120467180d70176354ca138d491a1601146ae8303041e348c09e80b319d6010c058865503b206bc0d381051af251dc68c875d008e0344036876506ba051a0b0c38901af338c05d8d53016633aca138d490076083c691813d1a16011405886550b76198433185310c9a035c02c83f907e211cc10c97bd02c235e494583070d6e36942538705181a2c6a10ccce30176354ca138d491a1601ec1ce85c30b6610c429785311aba0c0c5968ae3074a2c0a06bd4271a9200ec09e8d0b00f614bc298853307b2035c8af80671aba08d411e83031a6636a4239853d1659035e00480aa808b01141078d230a3636aa022c6550cc2128406b850b19c602cc107807b073a16ec2e185b30862348c6858ceb1b32073c6d28449008a02c410c92191a31035e2858ce30166083c022807b073a170c2d985310a6652642188d231a1633ac6cc8da91b4a12240e782191a32035c67d847513150866244807b0a5e03442588a1f074a27a2107c751041e09a46b6421787160f0a107c0bd1aa501e605c80790eaa022a054c3e7224501ee6c293c71b0a58d403d80a9043e352403d8217041d045e061947a815333e403d80a9232a0b946ba40a99a6a34aa03dcd99015250f403d40a99b0a14bc29982191b0a02a403d852f0a663384054811719f22624402807b02520c443b68cdd1816338c399917b0116310266eccdf1b091db608b8cf91312201403d8129004a1cdc3b681c900f5302e01280270046302c66e48059a6a2012670d4450ea1337e29785332889310667d817d1a3126264c48d849817337ca208ce09317195429785310c9a310461f8c3d0ade1aec3908c42930b04a408d8d0e900b00e401b8d4485ab33c46c940a99816361203dcd851a46201416a807b030a545203dc0310b76170c297940f2a2a340c22480a880eb01d403d81a085ab348c4c585191b0a20140bb818d03120b54a158063018200ec01886550b76171429a853319fe076401081af0356476c38689851b492016691880519da063c67344af8a5e14c42574c0b8b86302a684c23f21050bbe17794329a0714d4299803b00ea340a4c5cd85278e262a681c0210cc2198c0d581a701cd33fe01d86610cc607640b081ab01cd262e6c2963523e50b5616a9130900b3614298898b08724244402416182c2076266dc4390a0258da0b0c14f02c1262e6c28cdb0136262a66dccdb131533e632a864d0d8133ce09797a699e336bc2458d1099b7106c39d8ce2981749844c5c52f0a660ed24c4c52f281d261e6da8d93091a34424c2c0470caa19842989091094e30344becc0b1b2920164028da4915f19ac995485f9a26217c24284891a11217e6c8848d1a1d201621e8d8e8f3f1954330803d0082128a06bc03b01ad1de6a2f84f48c5345eca2645798bb24ef223fc0cf08fd15de240881e8a7f06ac0ec42f58cc6193413182f5289512be11e86250b2d11fe09080ee82c3054486a404782c20d7c0234161915a22bc02383570b8a198c9c1834102c22732023c0471aee011c6c1847786920dc2023c53108ee2ce42978b3308fe15b4a2f8b3f0bae200442187f5008e0a7431284af1679011e2e285b30a5e11dc599945f167e11fc2b6853f1002210c3fb951d03d609ec0238d548a7f11fc23b85770ada14c459c852f166619acb8c81eb2f6a0a743128b3d0be63b7a23fc47f08ee22b445797ad06e2359223fc4770a622ce42978b330a7e15bc59e85bb0b6611fc131862a88ff11dc2bc8a590a622ce42978b330a7e15bc59e871b167e11dc2988b390a5e2ccc2b78b3d0caa011c32686c10952200442087c510861fdc2dd85c30b6618ac14e97af278e5de4574847f161115e623b853f0caa011c32686c1278e011c331864d05ee14bc59981952b6514fe23b853f0aef517c59f453f88ee14bc5998d751002210c3fb951d03d614fc2978b33008e198c3268d6320ba296229fc1951b7112de18997ae81af00b429a853300f6035c01044af8be6186223bc4af06e235942988535042a12bc1b88d410412011c6ad8313157611dc1a98cd688ef14c429a8215095e0dc46a0852f0412332c89e8476895f198c94a85310a6a08542578d41066634fa257c531096e08244c394c088ef082427640f38d1a17fc1b29528808f5eec07980470caa19349e386ba808f011cbdd8721285236a21c4c5bb0b8611220b2c06300ca0c82023c04701e605940318065064214bc29994a90769011ebdd8d350a62011c66b80f302ca0fbc9e3931f198a19543308c6f095612746494165a85603ca023c0f3278e5eec8f980f30a5e503c02341179b520fb46cc40478e465eec23b97b9053a08ec0238d8f07ce0f946d940478a6214bc665866b0bae32fc39186151a6a5eec0b28d2b01e60e7418888011086211c3fb872f0a7e15dc3cf80470a6214bc6658b390b8a5ebc1ab8359259613b2023c989130a0c441908117008e071c1c444779a6a5eec239cd8f1b5215546a442d58a5e) (ReplayFast.packedGroup 6 0xab46a844418092225c4c785db10e221e4a62960511a50a160248897131e176c43c866f0d8e1814029885910e20024055802f1a6237cc436920b108620ecadf96a3051a234c1b68ed28507014c0248859001202ac005802f00ae0a0c1428df3212a3ae415682891d7d0a16024828500a600b402b82ad0546388a142c8790092014c02b82cf050a0ab41518f1a850b0a14024889700a6015c15682a30cb63d144bc86b50a7a3d0a142c04900a600c402b82ad05463cd2141c5d510f21b1c33786db0baa18141ff805310b221c400480ab0016015c421883b0f7e1fd430d86170ada0a142208ce907725a34b098283042237e2142c5d50016015c14282892d1a42546a348a58b9610c242cc85910e30834024899510f2014c02b82ad041a225c4cd936f1076413ca3a8cfb11c1216643882a310b1223634990fe910b0d94a62487190b20a74024802b005e221413b887110f2012444b898f111319bcb1c488580920d7c45248718692234a42cc8790092225c02a805300ae0ab442c898f10e20c84454831306be3c641b6915711b121c644b887110b321e434988850ba64dbc423872f11120e0418988590c2243fca62888c911318441ab9166910b1a4c43c8049110a475446993d910d92216024887906262292440c6930e2e429a43cc0491102225c44285d30f72206439494f310f10126106804911722222459c35b2989012644b820d009222cc4cd40498062152444b820d00aa014c015805700b219bc45c9165127e175c45e88fd0bc25c0c02489190e4225ccb958961081a10c245ec20d00ae01540298059006215248b285d7008e19bc36d884310761ed4827947511c25abc88d89192206258245cc89711671c544594295848e0a5244bc05300ae0d54ac287ff05590e3eb5790a32c05035e06b8e0885f317b4375420d80a6015c10682ad071e0be2377c6770e3a1bba2a6c5d106c6180c89690cb21e50be644b820d00a600bc02b82f9055a153476142f985f20834151898e912f0be4106898f0546153417c820d131e014c016802f0062015c15683631c4a225c44282cf0702196c3d289790fea174479c8cde912f014c02b820d055a0be44c78e6d0dea22841b8454d85f208344c7805300ae0ab4151854d005a388a2a6c2f9041a263c15186f50e46014c02b82ad05f200c449c854d1e7a11d479a44b5896a07222a6c02b005e00c435985150d561534217897911ee0e9479b489185664d1a106c89105f21ffcac285e3053a01241068625112e093c46c48978ffe180c17c802d001600bc02b8369112e2214178909511520c4438386892a52260a44bc24706d2180c17c82b328ea4d1c3cc86830d0a1e0c8e689828fff177c33b87fe9123180c17c83551122091c85788a891230be48d947ff8e361bb21c7c3552b090be617c8615071e1ffc1c782f90ba619a445e8891081a102446288d1117122461c785ef261d1ffe029802b005e015c2f7824f055a09ea228c5d30cd10e3e17c85f5071e1142334c36919fd0e3e2e9802f0062214442687f50e5253cc474920b24ee185c334838e88a30be487e85d31122225c336973885f324cc016802f05f219ec3ff82f900624a442f184510bb62304467860306c619aca6986891119230622885db06c60d3c10682431dfd0be617c88f108a2176c36d883b19e22302478c66f10f1114617c8451126623a41b1803111e2175c2a4892a91e321e433788f124a65902478c02b00625c0c3428903125a531487385310c0e22f4864891e8f23181c3c848b38bc60122228c02f006224cc2f184511a0623c41b1866b0bae338c1a193231165340e01780310bc600ac1a79587086133fe1238efe92670be449948d18cda141c9ed42f985f233c496e883b118340241b190f30dae180cb2c91090d0e2304465c2472281230646888c1228a22e42f1850100921c844654cf18bc6469a43bc6852cb10be645282f90cda014c02b82ad2c8a33ec46942f985f200c487e884d0e5243b42a48877006200ac206887b8bc210c243bc80111e1215e104816c85f30be4678836110ee215c43d860322c20a7467dc3492b09215e1b086890cda5aec15782b1274a215a43bc6890cda21dc46282b12d750be6344866d0cf633c41b088a1118a5aec157834f05f133c6336964499db0ac44024ceba17e5aca673c8510fea5b7a671c02d005e5614178829d06225eba670c71b27f9337e2fa86188717177c1c54cdd89f646ecb67465b805e00c432d4c4182da08143834c0ba19654ba563c3612d49287e2fa85d324bd18c628286309317100491f49898c7a4472402c52723051f6681b92108edb174c36f47659d0e3abc29e8ea68eaf060c81447558cda58823a8c66d0ba64f6a399c4ab0fb112c62e984b08cb719e49474581824e38a22b0c4fd1fad157e34d9332896313f4b9f44739f863f7c23a8e3e87b30f04854438f8ada1534495438b8e3653221c4c5d321e90d0627892be85eb2194284886085cb08cc1f9855f0b2d08661f7838e841f02ac00c801700fa01fc2b095b107b107c61179442834f07c43ab946e82c344d485f9304826b1a342c041058bb24fb206bcfc1087a3eea058c20f1a4501161078d23008a06346cf404581ae011467180bb0166083c058807b0cc619346918d0b19d6354c6cc94271a9205846ae8303020a04d467d82f505ee)) (q (ReplayFast.packedGroup 6 0x476e3c592f0a3a317fcb2651c7a38e42528e6c5f90e61471e11882330d7946ce20091ad874a4eec96851a98f6e10728d3c3a5241e4b4232dc2190cb546861b08689057223c4a78883b0dbd467e33a82b32f3546760a88198a333176c9db9210a32b06f40e081cb022133ae6758ba4a32317ec7e6518389fe141464d5179849a52b28afc393076544c611d823704ed44b617982c12129449e059944ca0170d84805975aa2470cfc9c78663058e36a288fc4eb25093e767ce90288b4716942d1968ea1ff03440a450f78a5e19e433350e7a16e13ecb2950e38bd24d62870c1392921437e1b881baa1b30da437d50d58d1242dc3f084fb0d92116426385a50b521bfcba1884ca19313ec97150b789f6214c9714219843251ccb08849ca1470d6cadd5077a35e5144abd506b88024f74905505d86aa1ffa82dc18903711d262ef871b27c501aea44806b0e91406680c94889ecf0944048815123b508be11e822f1ecd41462f193e2904b0e148d68824a0970d0ca84824f057e4b3c2f482012af140de2e995c90dbd409e2ee85890c55179e36597128127024c2f350218d423a9a7ffd593223d3ff6336857124a25aca7ebc23706413f361ae90c3109a409439486dd0c723ff27b1c6930e313ce61ad93b497131c745c44f3786c24f12795c4f107153c66155862e9dff178c3908f7d001246a2769c36121e507460e881d300cd3b0e2fd83c10a121f32753d0892a81111e2c484469a730dac69c4ea58bda1bca74bc45919b915c622c85709cdb009c012866f28ea0acca1d4e298bae20048d08027005219ac2a245fd8d16139e1e085fd0a06100c22e87bd087d002600484e69c4b0024a884e09801257aa6fcc00927fd37b600494a48ffb00243fe4dbb8012569a6dcc009248936d600497349b6700247ff4da980124b1a6d2c0092c2d179e00485e684ab002412a4d91801241426c7c0092791363600495ee9b170024b144d898012530a6c3c0092a7d361600495169b0700248714d79801254626bbc00927e920be004882e9aeb0024a634d69801252e2492c0091249359e004915e886b002421a4d658012449a6b1c0092835058e00481629abb00249d44d5b801243826acc0092679355600493429aa700249614d5180124c5a6a7c0092331353600491f8909700244254d4b801246726a3c00922f12076004881c9a8b002482d4d43801243da6a0c00921bd20fe004883e9a7f002483b402180120082033c00900cd205630188149a7308246984d358c120dda699c6d12ccd197e004865f058e0b1412792c6867b054c1b6833c9a6342dc86c96c69a5f149c33982b1104d34860e891d08b4f16842d397550db50f7e235846507bd347e300868709fa1bdc81892089a3318341084d138bb65ce22cdc6c70b35343e365925c8c871b1c321432f8d0e0cba685c50b2321340e338977a902b1a1c40a4cff8d96574a67dc66d27b524b6336972a923f19ac49645c98b92247a488c5d1122133c62eb902699d319bcbd44cdb8dea336a671c0c12f7915ae2df856a93371024a1b49958ce25d2a4c7c3652d59260e2ec955a92f713fc92d49798cf641aa077c11901dd085e1f1821690db0afc436420d8cf60832016c693005925ce1b6953092c3119cb58493f8cf64a5a49cc67b24f524ce33d93aa85e719ec179492d8d8e4a8a495c66d2d75247e2dc923a92330d3ca8349158be625ea488c5f32259240e30594be91fb1b2cade48f78bba53da479c34f2ae923c61b0951e8107170c04148e98d124082470c00907f208f48bc40ef819a03ba46cc3932935001608c80cd091a001479548d38e524094159936d0b420c9a468d4ff24151636343858c90eb00ec020844b10e91bce33b86f2919f0d34a0e48c18a92265a43ac8c110e923161d28fbe918321a443085011fc5128e34b84a2917b122c7ee48b9a0c24efc85648ada9e642fc5d241dd83ba069a17bc67b05ed1eb635686a327291d3606090668b0717849f143c38b06471a04fc43919b658dc27c8a30800b1d343d6809f000a0f0a454c0cd269d22862e885d31661225e11b82e927ce4e1a11fc0090cae1aeca5b823f24d921e62848a1a90e302e4045486d8cf65a0242cc8591d4a0de474b485986fe3d8a32dc0090cb219949f996b10041110651c89c306ce27621a3c131102219ec0894285836648ca106c347209501662cf86de80af1c8431740558012019c8af823d0d79014e2ee858926b10126004803d233d00c61809454805f19b48ff9402801716c42e0827e8013002c45c805300ae0ab4017800880170834004805500a600c402b80592522002c8b2402f869e5612005c00b005e0834470913d115900be4508008805b1c5c819402ba6d60e02005c897041a266c00480312522002c45c898e80170a8c30a805300ae0ab444b89790016225c016803112723cd47118f4508ea1acc79e400b912e22a402b800b212a08344cd958d130615bc1048eec8013225c004802f001200ac02488f30ba621e4ae4936e805f23dc015c05300ae0124156802b005e00c42f788a504f50a0e7e6936e801321640048049122217e444b89150bb621e49b782a321990026141887900a6216400480ab00aa00b402b8285088237b416783211bfd11061418049112e263c2ed88790cde1b1c436844105160a3432d968d0dc1196e024805300ae) (q (ReplayFast.packedGroup 6 0x3cc433185bb25160ccc8b34f318da2199c76483352a7a459a777c23d1d013b8e11a8e808eef1ddc74c4e479c8e3a62751cdd11e82388c6fe8dcd1e7600147294e8d938e15bc4e2426d83720dba12dc25b04da173270ec5b7253d36862d8968a87bb368470e427187e20f7212ec25d04e134360998d0c9cbf1c0c36891fd03710de672f837906fe3a8a72fcf3106f63a3272ac5270a52332a6fbcdf71dc6174c3d34e2d9a8249826fbc7a7104a174c6fb43079caa3d3c1838eee9c0716dcada4ddb9c5a3e347cc8e5f1f2e380c6ed83e700093f4e03280511b6a06bca3b428f851e37f2412c2a310493eee72393d29ef30fac1f38fba9eeb583c30d4e479c8e3d427aec121024e389a780d3d31bde0dfc1be8f5c8f530a241458f00842f1ea410b4edd83ce0852767cf511c5a0b3c7674e3f9ee63b741678e3e9ec30b3c7b74f35833609a40ce4e879d0e387a799ce231e360b3c75f4e879d220b3c7434ef39e66387a771ca8915722aac2fe8a9e9bef13b45c08b630bfa2e326e0c039006e00cc6fb4023804a00a40118dc09d83525c9ad8ec09ccb053c0fc8020817302e47324ec79fa60f8c7e14e4786f63e0a70ece471c2e047470e4dc586fa0dfc7b041f3844e371205ecdc31b9207cc6f240b9817a02e2732c0b90176371a6dfc025004e008c6df4e57ab1a41c4164c1e7059108ae763822304563b8a728ce511eba39941818f009ca33bcc72b82ff1ca13bce18083071de5254629989509e673a247488e7103ba3a1a3bbc7771ea10f6e227844b08220f6a727c0351c9d366e05e8d9a9abf357c6cd4da182423682764c6d10e020cc43334dcb812e019a113c2290442089c6e58ec89e5b525c00f81e126b937166e58dc49d8314d43334dcba82a3b926e2c22304563b023bbc37f1e4907ce0938ddf1b8a372c0f980d106064e2c3bb4f2182b600822bbc3e70aed393e01c80371c9d3b1e76382251ef114fe060812f0a7d3ae67f08fea843f089410f8eb89def3dd41bd8fb08b0304ac2c04e478246048408c8e469d1f379ca4a8e109d0300ec9954dd5807e019a6e8cf4307d63cd2054cdd501523742725c7230d2651da70dcfed07ce3f52703cf4304563c6a6ffc23504760bc26f8c67b063a1b0205cce8b017237326decdbd1b8e02cc6f84dbd817202d46de4def9e360dec79640319bfe37bc0188e069c33389c1bd8e329b43049c08d8e18817f00ec05f80669b374c9c6fe461f83aa075c033461d8c3e166430e4d7b9e423a3c1bd8f329adf3dd41bf8eb09537048454d4d5f816e37c2692ce5706fe392268dc04107de019a108c21120ca41b2686c6d102221c049ca4cfd9d021a4471f4ce59d02513c6f24a9b824a04647254871823604a470d40a9807202a23b1c0dd02211d4e2f0912a8b7b17a423fc6792071051e36986cf0a1616f454d81471b4e14346d08d9b19fa064c0be83f1027213d42618ce51a36106c240849b10e234343a180d10ebe50e20a3ca9b1b5a051c6d3850d0d6e366a0a3cd5f153634946d38da11ade065c0c18ce50da21b3c68d806d289e033c3a1873f0ea61d8c23f8147029213ec27b837b1112324a692ca9b0b7a369c24086d30d9e142c2868da11b36126c68693a90eba45ec6b781970306339468d84f50172527a54dcef71a491c9e54d92ca8aef00d401287270eb615dc26145bd8b7a3bdc6d68d250da21b5435b8d5f06f60dc46bd4c178c2a1c8a2dec5c70b7a112432e86530a16127460b8da6a7cf04f4a4853dd830a09f22dac6d10b7a16d436787230d6618aa9edc36906d62b229eccb8f06b22c82577caef23422d6277bcda1031e35ba776c5b30b8610c2772ceed1dca08a410d8ef69dcb3bb4772821f1e3d3bb610e822b044e3bb2774caf11dd20c4c5414ee9984e2d6c4c78af0851f3cb41478ee8a793374c6ff8f711ed23d9471383e3000b10f400242f98e1e19dc17c870f0cee063c97453c58c225d729dfc6cd048e17e4a9687b8a39b091c8e645a38b4659221ddc3bb087d489e22e92272e35185e2ea87f50f6a1074b7b861697271c545c953bd8cde44ba9ddc52f0bd217329dbc67b2cc94aae95590fca0231b2c200861b10321f6cb719010a76b1a1c27f86fa800b02cc002412b824a04a40958e1ca757096413584448007009400153a9819a50e29d2c48b019a4d4a9b5c13d09851636159866f0b1920961ad8824a25b4804119912c974b12ac5d284ff207d4c7e00b931e8423079c10853439be23a241448e8a9db73b6c1678f7094b30acc15c8a58a67b1a243428687161d4cd65c184f7171d4cae0618066a647286c9618a38a63f00541645317895257e281dc67120765582987d03f2e814b3e2fa86872445342e2858d0a95372a6c27d84ff15312a6e551850515354b2e55a8aad09ee2a82963c6710cea2ada961d67f144d4a8e3388540a52f1a3c91b4a1b943628c427b8a24943713fc27d8a1aa4f71a5c93d4fe18a1a3f8293dd6330d7549b6344830a981b059c5048a3909fa28920b3c1670a0213fc4fd497d981a25f2685ccdb09f627f24bec97d1a16327292ec2091599496e29e83eb2635494e56a82b114d549461a686eea48b167c31b84c6a47719bcb2252338ada570a766cecd1e9e0b3c715520f9a1e1f72904c4651a6547fe15983269c13105c704483d8a2620f436f51f9840a43c28f9c05b0641) (ReplayFast.packedGroup 6 0x16c42e0861504fa4dc47408e1b1cd6379c7208fd51fd6001470841f38002498c05780e10d2619ec35e82f107f2185411c82010b2d06ce3688133272d03861a780af83e61854000921325720fd405792f92b26130a06fc5d3219a5aca057c001242617042d8827d0002484c0f992b901be4de405784ef20ad02be95d90ab015e1a4c36880ab0032005498f9553036643da057c6930da20cc41b680ad015e415c00c801509c2370caa940df8002037c0f9921326f2060c70c40df8d261b440998111003a038406f8dd09c3300040f9921326f223940dc91c509de1d1c81b8a3691cb16fc2d888e527ce10c2472c51726f107ce30a80012576484c2d885c103e623946fb810f25f248a41ee93710986142c08b8dbd1d6207243b5917b1d1d37de06482ad02ea4dca6f7d37125f2148c26148e591ca00040f992130b8216c46f748e5800223926f7c18304f933f667e821f1eba020a67ece3f19f907ce00081f30cee484c2df864f09be33cc2858def1d62379c7418741024239026f7c001242616fc0f9864f09be1ea23f9cfcf1fc610f470547a98002386417c41f380024aec30a8df703321ea43f98def03e51fce6fb87a9000213040cc8e2d242617042d887f304f538b60008df70ebd1ea600086930c2a4adc82b87a926e24be402a47a99bee00040cc819b06aa1ea26fec43d1bf91ea627a84c50f5137de0008df71c33145c7f34df7827a1a4c9be936b07f20c8435e4def89821a4c6f780c3153937be90985bb0d261b449cb81b8953b130425f8a9c85c70b8c11c935a9bb724948364dd1a1ee554a6e7c13f098537160008fe681071dbc0418ec68d233a0c75886911c81166e336859a9b8711bc87b4d9ba8fe24926afc5ef04f934666cd8d5e9a1b19dc97442f980020be4679c4f51fcd339618991d4953b015402782ac914b031c02a484ba6e2130a403c6932e151ea605c8e411d061e9e8b48de68ecb0a8ca5947639db23d8471d475f9ade3d1239bc58700cd1cd691a844a8d4313a40b745758826102427a41b389d211ba087c1b3021d0fc62dc88a487af02ac0dc43b38b66170c216412d849a20fa06ac925210102f606a812c811302049dd40018002022438b86b70c2a02f49be90b50eed02f60c68f9481131c5c30a905726fa0ab430a800120ae4df405e9167011204e46f686b32c261adc13b90650eee06240ec81af051f3c2c79f82891c15022630a905726fa0ab40008615051e022419ac6b70eed0a3e35980010e1e0a3c0cc81a309ea05540af905726fa185405e833386de459a147c61520ae4df405e916726d604f467981d907e206bc6ed40bd855a3682044c5ef26fa415c9f38431055a3872000c0010112065c6cf40898e2e4df482b80010c2a0d3c156884a81073de43b7408187ea5522000c717000205fc04480010d561a8405e8081030610ba040d0570e1a0ccc2f786d1010218549be82ad01ca0fd4261804d03064a2471692610106007c7018e65076502f60c19378811318549be9057055a1aac35086d10002039435980890c2251dc54e947b0b7a113ca06828e8113000435b86b30112415c0ba947b0c2a4df415683d70426060c79f80bd2685022682b861526fa0ab4368800102ea1aac35086b70d66459c2d885c104f60cd42a881bf243202222a8c1330ec5022630a82ad22ce17042d8827b006216f49c281bf01124d0a19ac0e507ea584493292af0cce0cd4a4143d7a48e584cac683d7003e4252147ce032a723a1a000c00103161adc13481971d5602f479f41f386920dba0d3c2a31e7d02f61bf8f6e811339446e28dee80031b440008133293a0442018c1e11a31000600087030b821b4435986ab26fa00c42d8861520ae0ab413d86110c1a09c435b9201011206ec056834f204202f49a14089827a07641a781c128c2525a018c5b10b8218549be9057055a09ec30887030d561a8435b86b30da24f9c87083f50172130c09981bb240202b49a1808908360a3c018837d06fe373a018c08f0e861d7c70c87a9006102261fa9611075e4994957901b12a1000635586a10d66397c2de937d20ae1b4430a80010bde10c4206834f1d79000635586a10e1a34343598e5f26fa1c3c82b86d10c2a0d3c81087a7055a1c3c350870d1bee066c27a84c50d6e0f741a786b30b7a4df435590570da2380c0f980b92cc61994235808910de27748fd935d0aa21d94011909503b6069c39a8575006a0004722934d1b851cd61bf8f7307d63d922bac7370e6a1d0c403837f19ca15d4762853d1ec9069e7118f1b1d7e069c73947658172387c6e391691ce1022604494870eca02b405ecea31a4a0dfc9e4408981720f7401181b90156005c03490952b1a09c47278765017a02243a18737054637426fbc349069e0d5c9be90570c2a12a40e1936b027a063c92381d91fa60ab470184db1bed1e9e1a785bd2afa1c341ab937d0da209747438e8d09a2066c0e187a69d7b3a341568e02817b02f46e94e8d9d0e525c00d9538844f09ac8e741f383e6089c75e82251e3d37167468dc49d0f4edc7604e5fa6fa1c3c35586a10d6e1acc82b86d10c2a4f9c87083f5153a130c2f781331d0e438c8c0940f08160ab4386834f0892397c799903713653cce1518f329d0f1b4412e842703352a761fa9611075e438c1c8825c8ecb1d947548e871d5a39242468a9c9e63)))) (q (q (ReplayFast.packedGroup 6 0x16fc0858371222e1aac3598089174e395cabe82af0bf2186c2bb881b103242e481282c9adde13b45699481173d076e012861503b6030c05582ad04d6001400c840f2aa65de20edc1db0592009435984bb04c6498413490e305f7102cacc42c99fce076eb168025053a18540c78183032a065c0de8dbd103e1aac39186b70d661b44381962303725274131803d0932126c1a782271a66584c6a084270592076c7798dc11b7e33f42fc82fb0aee2bdc5448ce516c50bee6e080d70aee3d741f184f905f632a470785731be50f8e6e08fd11c7a3dc478683e31db6378c10e800285f713e421e82fb1555207e0c78183037a06e424d870b08ee0d3c1a492630e8e3ba23afc0a91fcd1d7623296628eaf119420696628aef174c866876c834f17d42f98a44804b069c01285b30cc2170c9e385770e871b9cb318597aef213d22bbcdab0049154669684f4804b069c0c78024850b042c14242fb9ed238e41678ed6850b4edca414241869e0bea012c0250d661ae43af410389f24f5a045c09f1fd500960d3818f0116009475840a98eae13d2012c08b0152126c0d38195032e390409080251bce02e47f68f4504523f549ba874306fa35bca278fb1050a3a0a054c1a70306022c0d380a9032e379a054ceb109023a0c735811b01a2040ca51875c8117069c0c786ab0d6e069c25e84bb032e305c054808b0216126424d8d332c263b74780803d06da06dc065824100cd022e60b81a7032e060c0ca86b70dce12ec24082a509ea106c04542a58d2e11942a884a6811702e41528e1f1ce239246e3808b103d154680a88350b2216dc2e588030b2e5632152c0b9054a394c7398dcd1c460334a1c808ba2de022a152c37f1a4a389c6e98551275102a660b86d1097a02a4a4e810c8153069c0cb81950d6e1b9c25e86970976120474384a708ca13d420d83dd017235ec69282a50152387c75485771d5d35ee7038d7a81530f74692837f0152389a746c40913b93a1e60b86b70d563c0424b8ec906dd3a061ce95fa8fa71f4c2254e7ba3da292a60bc1a70dce305a732c9bb0a02273272fc2a30529027e04f96371a16282232fc6630cbd043e94c810e8b0304842c04a5994b2494a728c4fb2cfd391630594369c87174cb7f48798a0e21e2208c411278921c609088709c7f182c90a44478e42111a712c12f2f611646aac8e24800b16440024031845a00c24b0c41112c138c62ec921a9c5b17e495344358bd210d26d2c69d1b4936262f78d88905f172c4174e1b89f61a149374e1986de523a70ac44b05c2113c0208d749bef1a1486e4def86be0d6c4db4de98ba624b26e8c6b71fcd371621c87a89b870d543914d7b9ca6388c79d85771e85216636f866d2d0d1fbe225849b03711a4634b86910d7a164446c87ee8ec71d8c42c4d19aaa6503c23384a691cb4994a4984a690b338ec9808e66909709346a747efa81e129a3d4cde91c86384c7379019103d1a4634b864f201a129a2ddc8591af5165e17d827a85c3112c77885c30b76113a120c24105c2520a054c81f004a1d743b0917b054a0dfc96a80a88aa35a7c3ae454f80de43fa2a0d2850e45138670a873b1bd50de63f7854084e30de478e8f5f06fa3a520ffd16d265e5aa465c41f3a18a432c66f41b386e206f2087d201042a0b0417940bd94ee15bc53c400583fe438a000c0012156000430a8005027202f408781b302f2386442541b3800202f408780050c2a06cc90985bb0da206542e085b104fe07cca50938683e7484c9b885bb0d261b440ca817d0b82498c2a78ea722261af20d9c6150002001405e810f1bde484c2e085b1027203240c38df70b2e453a087c005021e064c0028001021e02f40c28d5724c609c40f9410f8002484c2e085b1000a043c0ca827c821f00140d98001021e484a0f9c0011b8506ce00092130b7e16c421981b30002484c2df84db0b6253242918cf2836700140b88001242616fc26d88e50f5102f600092130b8216c400281390c2a02f40d9937103e605f40ca8193031209fc77181b883e707cc0c28dee83e7484c2d885c11bde061c0649376836700146e28001242606540c98da0821f05ec6d04005800242ac000800503e613842a88693242616ec0d986b102660444087801b1b8a498c10a8d19032e09943484d19800207cc0028d5724c609c409984e10222006c10a8dc10d26484c2dd81b30d621b449ce8dc5003a51647208d191d623b9401281210e8e020a2a8d29b0aa25a12348ced11dfa3d6471881dd1cf507ce00081f30d2218540028dd10302386430a80050d22031c9bf4e19818e09a42cb4dd180021a4427086151bdd1a462708001215600146ab926304e207cc34881811b851a462708001215600146ab8d19242616c4931827125760d5c0f98dc3032e37443858a070e8e3a7418891530d21374633b86ec9b8742ac2918a9d8e161d1c4ff470ba5ca3faa2cbc69324262a742e0854f8ca20cfcb8544e1800a06346e241f3800a026c0f942f983f2153a0f9c001000a165c27082f903e51386000800509c2165e8558d5689c3000417c81b902aa4afc0008523000233ca17cc005031a000495d9213035216fc26d81cf05f107ce00281810371038635c8e9c81130224a0940af86da40cc385865925d500160008693242616ec057867b0366498c855827101c207cc18e86b9027e) (ReplayFast.packedGroup 6 0x1562f0862b0b7e182cbbc8c3b073a0152071c0a70952038c6628b99193a19b422c92dd10821f1423c839d0a9232e429381b481c7029c25480e3093232c45f2833125ba176c2a48843073a5c1224cd6032c161f8496f8bfe866332c46528be50117022c96e40e38196029c25e84bb0952038c2a4839d000a0cc4033899f12c619b41f143318d6e07341b88f0081c7029c2f0833101961acc3558697095216d431585bf2ef20e74aa984670cce0abc07192dd084f20ec827827186b65bba071ccb119a219c41f140cb8196029c25e84bb095209c40718b9b081d038e305842701c657fa213ce450b6e472a071c0e3133e0022207cc2318762eec88d8c3084e3480c6118c3b1236116433692dd10821f1423c839d04e2002431742718bc2026495c862c8197029c25480cb198a2e6464e866d08b209c4205cbef0bb61b6c42087c508f20e741d28549197109c62f091c9197e14a43178589197206d640085d719fe210a065c0a7081613d431783311b5a12f434b84bb0d5e1ae42ca8589081e00246fc834f012e3a9c0cd80cb036a109c138440b897a12a4205862e884f13e46588ca5155a2c842eb8884881716242054415863a019a205c40f0bc215b400480990c5a4ae41ce840a881f267c4bf89630bae24b2205c4390816334465280558cda0152205c67107c622bc65843e388b244e4b014331971e2eb417dd2e12c050b861e78e3e84831a5c0298549050a2392115d0e50dba20ec8858217a01220c20d3c69709761b4c232962d2cea0554b3181970102152470182410e0e20d425382852b3a4e6c35596c4830f1a149a341758afa16f2053c349014d036e337924a814f029c35587230dce1502053c217000612a41aa80db0112029c5248a15146a291c4f981871409029e06d808908ca131434b967502aa06540cb818f202a535c05c8e0902ea029c62c979d1809029e0538b9504563302053ce83014e069c33692dd2d7a21043e287a708f5069ebce8c36814f029c5d441878cda1404925417598da2afc7418e411bce03ac9a640db89ea05d40c38ff52dd6036c1ae91a1034e2c7210bcdc30692085a167c36121a9085e3ab91c5000605d410b8c6d05932dc48d08b04842f000c10b8b8b04d332bc8d08b1c842f000c0c38363034f085c0d3822ba3422c9a0d3c4fb034d085e5ca80db034d061e5d5835b17560d3c0c341db8b4e42720d3c6d903172134864418791122afa06dcb9501b62eaa0baccd918d62ea465696e708b246ec26385ad0b4a42bc59d416f8bb6531208bd1e725b9038e2c485950ada00248b2976b1201036e27d8b8a815313ec51640a7a5ba21143968b4f2d962d840448b8b09f64a32045d0d12d5d0226054902a80ff1624a6e800880ab116423c87c30f8a442c4209603100230c2001c00328be000c2e185b300f60e74bbc8d9f0306405427a400386aa000a012c2fb0865000e01280550112537c044800300fe523c30a872300aa038c8148025018600ec045861526e2514415680a71ace09ac1a78015082a1a44aa080da81c7000c81480890c2a009402a80c30116514415680a704d60d3c0028019082a425caa980db8b2e066a044c00300fe523c30a872308721204225849b011205fc0c1817b0f5102260019029000601fca47802500aa1854391844b07aa069c21c829d04d21d7c20d84e10aee39ea03fc0550006009430a80890e461c0c03f826b263901fe30a800300aa0224391869b0da21c0c3558025011601fc8be940d089e0b841348ea709ea0cc4071819a811347dc044407f8cf61c8c38186d11c29015600180250c2a01fc02a8183022e392c7f340558006036c30a8e4b004a01fc06182ad04764dc497c803b0d2e0154325864f2756129c0d58ef71d61036e0128615000601fc06182ad047a098c0db81af20520d3c12c826b0d2e438c68c814909ea3cd4aa080db094e4694222414988125de203fc0030896126c03f87d302ea070203fc00308960f3c020807f030605ec0a8814f0042000c2258497093618542408fe70d561c8c35b8d3303c61d8a03fc0030fde063c0c5802500061fbc0648187089601046da8235093623840e1835707aa125c14e86150902371435587231d9234ccaa182af070a1e943d19149204a1ca43b682c88067103c05540038006185403f846500661aac391869b1e6201be3ae85bf066500ce03f8033000601ba044c34906e901be012808b1d621194262815d0eba44cc0408fc51fce38447f58481030606547418e4100de1d2c0678e6b0292126c3b38fd50e16085a03fc025000612a414e85f900fd00ce944803300060222045c13d229d0226012861525f2453c135926104d20d3c1a486970b8e16fc205842f2aa619e40b78ea71e6901fe2bb8089142d00ce01981970692185401282630d66438c00184bd0e461a6c36886ab00fe1c3495c96f91a3102262bb8a07145e040c51b407f80060dba019c4e9032e000c012909b0116498c88b92b921222a72001c1db00060094061803b0c2a120413193710156359c135834f003200540a8807f2b12550480a85971e6a06ac3b1400383b6009430a826304d20d3c0448fe70d561c8c35b86b3271a1b44b08902104563dbc7058de11db23f947df8e3b006602cc1f58123059e000a044c02506920d3c12c829d031e060c27a81bd0da611943ae83570372)) (q (ReplayFast.packedGroup 6 0x1542c5859d00de0154325c00318b2192c64c84590d9628d41b69385164e32ec1af868d041214a4b68863f86862ac22cec0550c7e01bc02a8003172a31643a5870f0b3a42c464c459d88b2167433a835315611d2e037800318b21cae5ca8cc10d2319b436e883b209e474c593459da3ee30a4366962b24c62c9c1ab8cbb048e474c10482b90d1a1674395464b8d2e1194b3686ab1e6101be1a4806e830f28b427c8a0481b70db4b15406f86aa0154001818700de036c31f8a1480df01bc02a463f8c121c54a954541948e4b7441d904f13be51d44d8418780aa000c2c58187064b31ac152c58b16e20d6c444834f1525061e0c380da850b05542c8418788ca01543688697097659d40aa875d032e1a0470186ab0d660a94142959c81b701542c5800301b647dc35992e7069e029e8f8807f0cda4b74420883b209e029c22c8187048351d48e98a54830f2b44ad784ec81b7162c1a7808981124b7441d910b209e029cb018b6128ea2a1a053cb8b28ea2aa2044cba9195a30dc55e94750f3a580a03fcba9157a2cec6698313131d0156053807f241a061c03f805509520904507869708ca24e49d180891432285c4fc89a713ce140406d4241830e0154507807f048201540c38a1913a6285c4fc835d0a02441c42688d3069e269a120cb6f0111061e03f80a7241a090402a8325030e28dc336836300aa27b42ed807f011227fc30094d308671a244e1432580fe061c044824100aa12a41a483250cda4b7441d9009209e10cc994924b139d10ce28089d10c7e2792192c9e1140e0d7428096cb2062441a120c0a700aa01fc52592dd10861ed40c389f70bb609040448a08848352ecb57839d0a9228fa0c3c07f014e178420684e9274205fc219407f80aa029c03f8241030e0d345068a0f09f6285c11589f9228a045c509854113cd061e03f834d014e015403f8241030e28bc96e883b20120c944fe84e1a28a21dc515432599b62b3a0c3c0a700aa01fc120832508b212a451b818713fe19b496e8117108227b43e28479073a0e942a48a3286631a14b9d432589f60c941989145022e1384ba3928d0d0a27c2270ca43034e27d2198c4fb09c2281a192d6030fc20d8c85b424194320d3432541db873a152203fc0550d2201fc1aa8a0f141a274c02c8a1680ff1a44053805506aa01fc51386c90952061c1988324830f08ac51b407f80fe061c51789fd13ae4b748a2835d1076212451541878c02336c51781db13ad01fe254807f030e13ec22c824100b24a344e7424193c233744fa41878952045c120407f80fe17840c3469180aa28641aa86908e1b13cc1c5469180aa029c325c64b146212a422c8a4b0cda4b7442087c508f20e745048549022e28fc88d89f68c9728e451896030fc2211496e8a4a8c8b1b7c92286dc8ae719bc54744998d123cda207c68d2b4501561a4805488171b2434292392269069e2fd8df680ab0d540538055034e102c2078b6b29da316a207c40f093215cc02c8c01022e2efc31fc5db0cd10166b5e835d09f643248dd884d098e1ca402c457396d22d5427d9145022e13b45a18541a18e44d224cc4a916e63144603835d09f6045c85b84f50931103e2808601081e08ac5b4835d1f9a441c319863f25ae2132207c50116e631448dd91590c7a19149a3440b869e31bc5ba8a9701c719bcaf94055814e069c02a407f819615fc0714055a3d6029c254805500fe102c198832517b6326c60c8b850bb619b48a2835d21ea325a192c459064a19b496e884110761f148048479073a1524207835d21e615048a28cb28a832ecc1d28c24881f586c5a4432597da2e5c615860b228a32f429485fb0d0a0c948138cb6864b116433883a50bb240ecad18479064a179c3e343318bc2045c6158b5b25ba0d7441d900921e60cc4613440b8952102c27a840f0a8219b496e884110761f14804857306ba5af48798479073a15242da914517620e9460d45b597be0e9464f457396b2451443b84ec8a8313d42078c210bc6182c31586b32395103e27d840f09c31b6442683632191103e27d84a9081e0d7485b84998e5a14447fa8f490d6e0dfc7bb440f96a245fc873440b8952178408b824118422d6496e835d107640248798331183909062f084fb04822d8c937868509da0cc6303857f0c55090627d845906ba46ec85b90c9098e1f2442685ad07fa409419397790c7245aa08bd2030d6606d203fc0550c0201fc08b8c9b170a19b41ae8fcd0dba18fc7bf883a822f141cb25822b23762e5a03fc055095201fc0c3811683b719b496e835d03b5061e28096032c1608ac8dd8b5080ff015405384a90bc201fc2c48549073a038c28086012c4a09046548187226a191431c967080ff029c02a807f0952178435980e30d56140430086970b6a18ac2df86072ef20e74aa984670cce0abc0c382418cda4b74420883b0f8a402486b8478830f2e340c38ca8822f140408b850f171a1f9c1ae9009220d038e3eb80ca80ff140431786b90bc212f425d862d0b7e5de403f81cd1d69032e28096032ec246ec34284ec80ab029c25480cb0d66038c02a8cc5185a327433681b508b2102a02ac0e301961acc05384a900aa0cc425d854924ca1aac34b85b50482199a198c4a9014e032c35980e300aa103c30594e080ab06d46118c3b08b2015433692dd1d0215220dac5e12c8d) (q (ReplayFast.packedGroup 6 0x193c2504d01a81e001468d4c1d9fb638ec23a8fbe953701ec6808d1d0f9e36ba2c0c10906410fae54d8c1d023e385a095cef11fbe0fac7de41278b0204ac093405fa12200cc218805f23e900ceb0e80330861049e7498123024e3882779c5852a993bc61f483ed1f853ba61328ee89ddb12f425d80669dd35ddc0f44ee78afa11fa772c3ab25711cde1b08689230e43ea2c2c5850e6d3b8e0ac8a969beb09ac595428b851637d2770c6b5243a51f276ed45f1db93a6e27c8e9a9d33143474c4edd849e17b46d08e1d0b99398e7cf848b1cc537ee7738dfa9d5f01748f9448786be2c72241c483090d392e72594848fcf1a342ff8eae8fb313dc3ec42178a261fa43f387db042d0f6634583d89db740948ff4ed99eea144a76bc2b906153b4690786f89d930da406596ee875b19e42c783ac891b12142468e609d8f19e42c785bd07ea1b021bcc5d106f13b165c791d316413b0610991789d7f32ac1048b20899f11742674ebd8fea337a75dc15918a53ae629485ff0bcd3ad604e94b296731a2c3478b389d6314a4158820906260d7ca744eaf84120d7c15883132a4d3aae3478cec9d5331e487e8b0a9aef05a46ad8d769d4705645e548498d0e14144244e9586c22b12713c40308022d02653cc75194e5e8c58e471f9c4e310a375c5df0e3e1baa205c52908153a3e1ae919e9d0f091c9a54e838d0e14149114e81aeee08f4ac64e7ba2fe4632739d49908950f2e30783cb0b0a539a738c6950b0e082c9ab4d919b2220fa735c2a30baa38b272ec24706b61d9272bc131272d394e34585af88ae3922212d14d084a16ba724c6cd056619d482c4e458f3209c2720c56d08fd38e63fa96ec9c5f08247174e27960a5e8c6324391ab024a4400c801f072220fa244cf911f1e122472e4d6f8afa35bc9274e23a09e0d6caf496a29c3f15b42de4e1184025512707c66d0cd62db2705c81b2aa1381eb8190991c7d37de189978a9be7397c62b4de7880a001a6f0c60f2a99373632c86be9b8b1f4c2a483ab0041370e22b881e9b83222455a4db585724d249364d7b88ae4d7a2b9c66d0ae535be92685bc903f19d440f4d6786260ac41af956a9a5b1a3c15c88289a4b07acbc6884098fb1a1c63e4d1986964c2a67ec8110371309e6138e9a82c7198432a816299cf1034a3141e783ce471a0b1c66302c64a2a66ec8f10626433a66dc5b70b7e189a659c6590d79325e32786570d7925364a696e4984f3d5c1bf8f289847162c9bd4c1d90e22a6c7104c1b8eda4b7450a4c1980f60e747764c179d723ac25efc5b70b7e18aa5d3c6f30e452dbe6d094e096ab16e42e0862a85db2a542558a9e81b30bb406c93f88a9f153c9f0932495e33e141bd8f52825b1b4c209812d0aa12b3e6c19080953b0abc84042f98bd20be239dce010e76375a1dac3b7076a0194a344a919f8e3fc429e8ee09457006c07d46a98d521a7c333496599ce5d0247cd33d0ded22be337866d152d227658984ab160d221699e86fa90ff19b4335866f152121262fa90dc899f17d4b4a84ce903f0accb1347ef8bea5a5a3e9c1f900a5105618f84148f93193c32b86ba8f533aac7f1850d1fb51e9e00486ba8f3b08a498d4225844a496a3b3c15509b51d7612680208eaf1b4c88c474ba5f248a2395d0e525651a462558fdc8c97484431fc7e1216d168e34388908aa3178c87c42218b6e16fc316421b8452088410d8eba84d72bc42838b1684b313ec22c85a2823b2e541ae8cc281c73f647fb85551e2d02264948965074a23ba02ac08928be0152053c07b005201146888035014d022602a85c30eba0222053c11d01a2487a044c0551b3e12ec02a942b0aa101fe3488b9480ab0d54044807f00aa12f425d80030ece535c23286d3053a1a5c62c8cc106922e54135825906b6029c0718e09164e173414a967681c72e546608ab10eae4af4a6240a7848e0d6c6618603213a4b72044c0a7069a01fc04488690c7d022607180a700fe015414e8089068a192c62e828118b62a3c57f866f06c20c4c8db86da8c97029c03f80e3068a022431f897112ea255c44e854110fd18fe25d84bd00aa1d8c07145418d120d84158892a89374bb436c85a5109a4422071c0a700fe192c03f8003014e2c9c62c8cc10cda326422c8cc30d120d8499682b10c7d032e8a694ae814f0d5402a80a700fe162c0719145019625c44ba84d712ce0c96342919081c701fc053858b01c625c44ba89570456242a071c0a700aa032e25e84bb0ec5029e001807f18b20d5439540898c12588a03fc349019601fc38a93c280ff0d5403f8003142a0d3c2a0407f80aa032c131826b0da21a5c00184a9069e038c3599359011211943ae967502aa49ac2df818f26aa06e424d856500fe029c152cb710483317c89e8b04814f4b7441d8845209e1cb4120816b0a1d0226192808925ce029a071d1f724c6552c04482a500fd032e1aa874b00aa12f425d876701c6032c3b184d71242016449d40cb897612f402a874b0ece038c15482ab0ec637b426b879106ba032c96e80591076256c80488768197257c87380cb11f241cc48b4149873a05223b3d4d70ec5038e25d84bd00aa1d2c1a7876309ae267c071888a8ec70aa415580668e970d54391874a8ebf0dc47d8474b86e21d2c1b18fb08e970dc40018bab06b63ec22ced1bb2c9501be3f0964a80ab) (ReplayFast.packedGroup 6 0x4b9c2b6857d215a271216bd0090a521a1487994b110520d5c12182d69b9b54bc4df4daf93ce285420089bd2a5e0d8442696a50fb618dc33784cd2ebe269a6d5c5310a49366e6cd90609b5326f48d089d29b3f279c4f9866d2c8617d47a5836305460e244f489e51dbe58044f84d9b8fc2214cba04d998cde269a6c9d70d259935f634b8d4f127112361b592228363127c842844b03620cfa244c489091a398a6b9c2a3186d35c643c89fc9adb1a5c33d86bf05b6345a6b0c507140d00a60148e929a9300a477e4d3d80523932130c02904c134ee0148e56825b00a409646a980521aa212dc02904b51d5e01487568aa300a42a84d3780524fe206cc02901b1089e01482268d4300a43504d3380524e5a12fc02904bd0976014825c9a5700a49044d2980523a9a693c02920410d1e01483468f5b00a43d64d2380525b0a68ec0291a65345e014959c822700a40894d158052502a688c0291b51341e01490ee9a0b00a4a5e4cf9805241d267bc029220533d6014935499df00a4a6849038052240a49cc029127101de014807681cb00a4072444580521112175c02905d530660149394967300a49cc4a9b80523fe24c3c029211126160149078929300a483e45cd80521732333c0290ccd1be628386f9205e5d2245bc60308b24424428884d0fea1f6c263859f0f71217e28391750df11f3e87d89ca8f3f0da487e8ac88ef30d8c1519471070215b41888a648ec342fcba04743813a3972313c5b90b82189a321d0090cc50e461c89672882f006400f8417107d169e2d386428e27180487d4663a3425d4a024c23b01860122330c5e3049e05fa32fca230a0a28ba326c64d17551956a84874a8c9b2b444688b4e8b8b54bc4dd45c388ea3f022d9ccf116ad0c1e2099345089e22dc23585c1060d165e1b18159060514d63288dcc8a670fcc8ad453182b22862183c3071ce514be99e90c2842b423c10a44cf80ba3a0225ac505099d12be3018e86886b180c76441638da6058a059d39f29cd01ae059806a80ab17e402a442b8bc6197a211c68716710ece863871322390c666cd908085ab19c471842258baa4042111c1290969009e0138224812710ac049417f8daa448a0b1c4e9086902c6281922680f70f949d2405586b64282023c671234d01165e1889f178900a603d8047008a014402a802880f702c403d839d076601140238041007a12e44c38318816300a402380450a2e014402ac6550cc24fcc9b54047808e0114020803d00521e7c0c68c1910be0c62023c07b073a0ecc022803d00821e7c16a8318808b01140238d72808b011c01480450cc606240c68c1900aa05fc0148517008e16cc32686b726721bb40b184f4808b011c32a864d01621afc67c80450b6633e401485c50cc6088c840943304f1088e2e285b327b905fe84094208163011c6b98029027619346d58519031a3064058914f02c61de2058c04700ab16cc01485c5031a09f2023c029031e367a022c4af0c4a4dc2014cd6d0052367a01ac4b900a900a601a802900f60e7432a85c30cc216cc32680450d7a14543a1404580521acc6d5403580521adc6d54029808a35cc014817d006900a66cf8029008a33e43319081286600d40c097c2808b00d40c18d9e806b367c6b6864d0caa00a435f86e7006a01ec1ce85c30cc2198c2d9928b0b2d00a66cf8045008e05fc0144047832a00a2022cd9f032600a66cf943f005200d403d839d0b8614bc2d985350a66060421880891ac61de2014d43f008a36ac35a80470446341c03d802904c602c469194271a9234ac21143e984ca0662023d43f1b5600d42e186610b8a198c1f4833f09be011c387910d09e90fa66d5803500f60e742e186610b661d0a18cc07b0a5e23ac48e83a512910bbe0dc886482ff5104be14035806a35b2053c23b2169011603d8d7119ea1f3c68a403582fe05ec0bf803519f20bbc0ca834f212e029a01ac17f1b56088c28585310a6a1ad4a2082e7032a425ca0383e9008a34ac01a831887d32614682431980f600a43b78d2882ff05fc3b08dab0e4233e4bbf831919f25edc1a7943282ff142c0bf422380f60fa46cc40478446011a0bfc17f032e2a6a3b0c7611b3d088e1b8836304451d8603d839d1b561ad48da8d070a1600a467782630162509c6958d49006e33dc69387612125341ea29945699df065c03d839d236a00a429885350172501c69e8d49006e33dc6938cef0ec2341a67bc5310a6a501c6a4803700f600a467b4d07824a424a67bd4530edd1d8603d839d1a75088e03d8d7d19ee1f3c68b40a7808a01ec29885331b5e347469b8d611a220fa4111936301a21d84053934f090252646c94d059a4e047c6824035806e00d46834efd83ee095c6d44ef786c60d6c5a94ef193920d944ef4e9986be270a749c017001a00541288da89c9b18841134dfb8ca2504ca3e4d8784660ec2183c5310da6104c97e40038006000211fc697093e1924250804124f608fa145c28b1bf50c0e1af8b0885ff0bfc1838e5b06063be21e1cd8728090a5e3018296842b085484a43018b7246fa10ac3c304290bfe183830105fe39326a9c4a10c9219946a947d7836a17843eb909085170a1c1454e219df23c8c1448e0090e33e4c74c8f9687d717845ef843084eb21c41f5426184c209d42e64e178042353c91e4d51893e01046a846498c92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13bc0ba97070cda0b5c1d986c70d1e5acc420883b0f8a1f2c885852d08f211ec24a95c119aa19b4b5988430f06054c19181bb03720d5c04e80711776039c151829304122fe2038c09d06ae19b4b5988430f063ff484f839f019e001c03887648767174c5848b1515d219b4b8390ed2ede210c4208b330fea1f1423c839d1c3e554216bc00117ca367c62941758eda17d40a985d30d8e18c433696b3108220ec3e2900916065a4c22c8adb08f210041ce83a505ae2c340ba8b0e8167139405f81b1097200b400082c909521b1c05984ef076628c44fb8a251432427cbb790ed08b219b40a08a3f10824b343c389b506260ac497d82d32a8e29121d9cac7076502ce27789cd0bea3a54318402d859202fc0d884e50e3e00b427780b3189e138c63640b3859202fc0d884e50e3e12e401684ef0b0a31d40598c908b0b19b405f81b109ca0b2438f802d09de130425f851509521b1c6538dab195e2ff42c28cd5abba0b1c97745858d1e115c0a981b91d4e33540738c390a0602c491283b92581039e34a80a3014a019c30785851ce23bcc2b29777238e34fc1e8864f0ca23a74010819501cd3a9e758950b157d36aeb218daa994f2cf4b218b1c8e3f12e428a84a913921c7c44092631d511c7e50a8a2d1d4e2922326c50514590b2605f81b10972145425484ef09ca0b2444092bb24c600041ab864d19163b24653866d0e3e3012764cb7f17162d8427384ec994f193464582b9194e4a748004ca7994e307a326cb0516222b9458e8af50cda5c52164c4e509de02fc0d89037059118c656c8afd13162bea164c4b90c620b245d58c6d0eaa3242164c6310c9a0b22318cb3d160a2c445728b1d0cda18c2754cc8b145a288450284e714813a9eb218a209d2b2704b2189be87675d9c4f383b314191a96336866b18bd16ee390905087b7182c1ed40bf9d02130425f87631d2a3a0426084bf09721c846d6862f0602165435786a51a6616ec0a99789037234a405f8349033116ee74087210c5e1ae42c583770b753a5674084c1097e1d8c74a4d719ae252d274ace810b161c8431786b906e216ea6b8cd7110f352d443c850513f53a4e2f189849a87350cbae8020891b1a24301848c9d0f0d7474a4e839f6a3ea423a8e369d0306c4739c7210a491de61b089c0885710ac97744af8d122c6a0d8c7cf03610ea681b8c4e83630ea427284f103621de42578cad09ca13c458f8cb12a5e21443c18b8d06e2529c72e8141209912be27881b1095e1de466c8b3b1752395e3018247215d1d0e0fb82f2895f13c43bc81b109de0ea46d78371095e2b9c5a89793294e21440a087830e8606f2257c4f103621de46d785d5080212bc2ea8e5715a5398e2ea84ae9c63183c71647798362139427884ef0ef232c45f18b1f1cc632b26e6c5d50f711de61d481b109e213bc3bc8bfb18d6116466c815316761a241b08499186e180c7418c8f21f6213c3c69509157a470442b820521e2334a3bcc4f109de0ea40d884e523d636bc6e6845902a61de45738361116e2f5c573952f109e1e343448d8d0d2e29f442b8ced17ee2bac5f848b78a0a22da3bcc4f109de0ea40d884e523d636bc6e68e3109e2054c1b18d9b0a0e36347318af714ae1de459b965b07aa5e3c735c49f036e112a3bcc5290d0a43cc42787791a1d398e2ea8e57aa5e3936ae388509c631754200845910922c4c344952f06c212641518851109e30540f9878d0ada38c464686950c1e4d5c7358205048605b4bc48a9e9c630d8442b880d153e090cbc44dcd8bea054c5e48b07080248fc622952f109e1e3442887f50baa2d34aa88c070ada4b9c6338d8d10ae2a526d7d7250a4906c627281b1206e32bc6d5c4e5189e19b42778be111a22c72564d52f1591367e3368d12960717d41b18ea90d0e430a0d8c3a909de14940d890371b5659a2575c6790afa17a44054ac78cda2b1a0d8c1b12cd2138c059d6430cda0d8c5758ae51622176c87490f515ea2cd4977860f07aa02ca575c3630d1224ac3bcc2af25dd138e0a98d9e836336bc0d885f50cda5acc41d900921f6211c39788430fea590c7a581530ef20d8c27147798ef22bb2271c5f50ba655442b684e30ef34bbc328877889c714bc1a492ef1bc24e3c27195c294a30b1497741b19e9617d42e981530eda2b64575898b06c62bec6c6824f069229440d8866f07aa43d4581476daa5e2134394876c9b5f0564181cb0902a60c0cb979509152d36ae164864d15ca2b4420085db095d193633691a10c990af615e80069b3f2c145e3860313162344621866f1b1a2a4a1d4c3a90f9f1c5c29245c5868a24fa1d4c4f109ca0ea451783a909ca28b42e283a909ca13bc50689eb21da20ec804952f138117161d484e514610ea627884ef1b5617146cf89f5142e100452389e10bea48fc511869706ba100491f8a2308b21f3c4e58851109e213434482b90f6a1f143ed9025103e50d44d98141069e0b541d48a3c9b3f40dc4ef91a11391171627784f10b8a27d427884e51b56171450b91eb148e17d44248a2308b21f3c4e5884f109a12643c687db140e55840a08d8d136619d497d816d23f2290a2e2cdab09ca13c48f584ef1b5e367cb21909f028217145108d8d136215044e445c5a1da20ec420909f028243a42ed84012c8619b422c82d721da20ec80488430fee17146e6952f138e) (ReplayFast.packedGroup 6 0x162c4da458183a21c842c5888b13d107462c088fd10f224042a481d100a2536a0e8c58110f224042c48721000a3c646a586c302ca07424cac5dd0e4219fa480c58b11fa1c844ca890113d126562c5866d0e4243b4420899512fe27a60e780bf0a4526563e28459074a5c7a43cc58b11fa27dc2c0834713d24a3487688791086210422387f70f8a28fc96882cd132927a62c08347251a43b443c8841088e1f1433686c7147e289429383a509064a0a2c0cf630cda1b1c1a388fd0e4231e4b838be5155a176c36d88410b0232ac97d8b208b0319b45f285db0db6210455686c70c0e17ac6528eab16410d1e39089e90c5e12e439089e9235619ec3618dad0476283c2c08346941f1c844f491ab0c9e12e4ab149e98b2a249c2c9861f23bd24a62ed887f0db507460e88524924f12e445948b99202250c4b188b912fd23f604d88fd0b121c8427792169247035c71e84751fb923f63908ffe8ddb04ec9144497892e119401a84b9089216dc20486ed19e523d68ad84d88ab317fc104855891d7174c4e089bb137a13e4b3e48e589720002467ce810a4122de740851e916700f48f44839a462570a419c24324092026a4988e50976127a37fc41b073a524c8dc841c8c830d6c8de45858e1e410a140c58516d6081c62e9605141d081e2c28b6b1252081c6248db30501081e103828198b620cc2b988090c060a0457f868924bd081e2c28b6b141e20cc54788090c060a04491892715fe1a241b586ff10a2213c426878d0fb659445e0840102da464c26582070c82118423185e70492001a419ca0f0b0a542c5b54809906631242828507187a300c507858516d62bfc0a990fd109e1e344048c5b069a4e3cb2d8c5710ae54245474809941e16145b58aff21fa213439481531252363414088089067283c301858516d60a044948db31aee316c57f8363068a1a242b994d2901315cc36d474386ee406a2d4cba7257d161657f84271cae3172213c427151e16142d48c5a884f109c3a1904318b51d0e14088b2884f0a042138c5d0e8619a462d47438e36109c62e8c590bea091c8578afe884f1d0c159828118b6109c9b6474385661b3414086930e1e429c8e28c03178209c4302824707fe1e64acf880918ae149c3a48c550e8631623f7c6971a2d1db60ca82f68ebb091c85186350c7223f4722474395fe200c6f945a98b1640dc62c40b5816a110a2d1c4651c12405210bc5012c061f8410b837d216d03461b382b90a4e19c4414884f218901ce039834d0dde168c56f85a306821a1c0688363218a21343ed884f0bea01cc12788330b52542c9b3950909e205045ed8bc125864b4a2d4c34d0d0e1b243ae84570e8633b4ba1876d0b52233c278923f17b51db63778be68ebb1a1c3648bc1177e29bc278845d19da233c5e147438dde29d22d1c5ed0b4601cc1a080d106c60d343a18ba513cd1d0e2fa8341247e0ff44c285f5247e16a43f7814122e21a1c862884f0f1a1704bc4833f055e1d0c3078ba515b229bc42b8bc48e8729b46878bae8b4701ccb30834101a22e945df40d180e60d341b183410ffe23d46d98be124a22fac34385050df6214c3969041178d01ce03980d10b4659bc06883530ffe03449b3836306821a1c5f085050df6214c39684f1178e41045f545a380e603441b183410d0e431442887830b4615b43a1966f255e2efc5e191710ade2ebc5e28de1040a01523a1c0d106c60d043a1966f26ce13c445b8bda8e872e941a045a386820d8c03980d106a65b549b3966f09e21bd434390c510a21fd42fa95510b3e174491f8bdd177e2f6c957928109560dc435a86b315e10346068834120ba29ec1aa8a6f0dde2e9453a40d18b460d02039c34100e6296c1a986ef0ffe2d0c5a48ba5169d01ce33b8073169213c494240738cee1a1c27f9423109e21343e587db250a13fc45888b50d0e1b242758b43168e115c33a910125a60964263807301a20ad46f343418e3e2f5c296871d0e3e2f5c1a0852c8e3f27a43ae852d0e3e2f64a85883914e114b64f48bcf148a2f643a1852d2a162d123a1c743148a2f623a1c7430eda29c43a18bd713d220e61a4866f22aa0d5c56d972f0c0643f45ea9161109e178c14e87872ba254023a1ca71179e27a441c8b4511d61c3c3a148eb8a5a2f6241cc8eb1b662f3456d883906be2f6486a8bbc948b291441c8bd7161e2c0c5384b0f97aa17e415180df8cde037a581c6d70eda58244f448398e1e20e2522c71510731d0c4f4476d97ae1d765a2824715b644ec3cc914d0fea21543ae8bd121fa2f645c98bd50ecb0a8c2fc85d30c351d7656d913d16891d0e38f8bcf0e8e162c5ea471f839e162c5ea80010f9d193638b92ba8c631c3c9f245858e1e5b52296cadb177a0d9c8d08bd70cee14b453890d50b0914b68d08bd70cee14b42c2d11f179914b6b50867117a24abc708856d25562f4a271c155233512d627b8be4892b07dc6be43b38a521a2c6bd8838873f481c263430389ee117488084ab020211ea16bc2c10e850b263b185e3049e0d24a81827d0472372a038c071149105d60a084b481cf09443ae40b38a0a26a2038c64d144100b605f81b1097212a4164802d0002139405984ef02ea0c0c05f81b1095212e4164802d0002139405984ef02ea01c46cf8bd880e302fc0d884b9005a000425484c1059213940598515097e)) (q (ReplayFast.packedGroup 6 0x39c59c44118d264b9c00086c085272b4c18982a30bf20d5c1498411081220545a84411856217349dd85ef173e2d44293867322964a5c276926917010a4e56982b10546090c12687e709da596caa78b81173e1a3c22e85270ba219cc06fce2d0ee90076434850b1c960d5c407801d01bd07ee20485ef0b99037e2fc82a303f6037c52641fb8ba65cbc3718a5e803b1d9443485d30d26142c725880f0c221bfc33d90ab0d261b4401a86b30d6e135c14981fb003a00544c380d485274abc70741fba1561acc97384ed09ae1adc01a82a30bf219ec34983570c221b44b598edf108615bc3c184111c2a02740db80a50526385c492925d03f60bca3b2c5d30d26203c30880010dff1bfc371c6e310861fd43b246ff8ba617e4151887916865b8468988191c1e1ecc37f929090f322fc33d899b10f215b4360841507960eb4276856f16d921e645f8edf1ad2383a434c869110257341404869901e22045cb483182d613dc5c5482389ee0892407c61111191dae28a8e808cff4264746402b8a1625ccb0f802b101e19fc5a88b631752175472582a30f722b4c1ab8823062646c233fc9730056587c40781550d9a0d6ca3a87970f0e0c1c6358c37167619d4814926b2676323c22a81eb1d5619fcaa28ccc860f0a8ca828ce515cd00ae28589732c3e1dac5a88b6317521754725830705461ee41ab831100551dae3b58af72c3e1dac59d82a30bf20d6c1838ae70622205601596e08ed720c40aa961f0d9a1dac34782b910d2264c20b881490d3587c8e987990fea0ae42fc82a31e725b841888307177120c60aa859112e62e046478c15060e2c4c18882b91e710c1e2858155205225ccb0f8869060e2e04647852d0bf20a8c8e997172dc10c1e0aa88692a4a49ac332876d03d611ac22a90290c2225ccb0f830711ba2dcc5a88ba90956011c0008831173d21a60aa952524d619943b681eb08d6115481486112c3e2c1c4558ae7167622740238001166220c69d3880303f65264bcb863a860f0554b0f86cd24d611ac22a902905721a3c8e987990f0620540008e5d274e0274183481598d612ac40a476d8eda0bca40acbfb2b465604666480f94d229f455e85d5048e0d6c3dc91892e2e0c9a3b5c45508ae4d1460346c38cea42ea33fcba9157a334c63585291ca504b626d84d90b7e5e62014c5e30da600a4096463b8826055441f45a7a6b61aa2146c5db0c021b1c280920b108620ec3df900923c6441c37b828d0c765a3225bc5dd0cfd121622c840124910d361a686f0815f054c057443389f61f7c4288989098d10be0d8851e87ef03140ec4309806a35b2111c7df10a220c20abc22302ae417451a41578446055c2c28a3882af0c24111867702ae27641ae85f5218621444268355223e0a0493a92e9144e27b422c8d9b1ca23cbc40f8a33135a1a5c1eed291255e0fdc359926686130c242198a3886131614111c223146e162c81b8a34844728e451b82810cda055c4ec96451385055e0ab86310446162c51a4157850228e40ab8a3507ba0d3433b927513da1d0c18487e110a654bc4e141578e8628e41a487ff146e0a040af8a270282427c4f69643143a056c0ab86d510d208ac4ff8cef0c16094c6a14223946e18544e1842f06ae5cbc11189ac885f270c74c972f24e626b21eec6f5138628e451b8ac705010c260a0815f2ac2289a111c24f069228d41ab8a3710d219ec91595a9209605040ad8281144e427c4f6910f1b12203c24a8a1d102a28e438186930c1a00049b891770d75037606e929283c7336cbb141378c162a6a08ac4850445043609b8fd6811f0d8caec402f8d86005c1278349271e054c41785ef10f2252404d8d651a0e222c2179401221e023c71281a309e60ff41ab8141101e07e4086809f005e04544d58a0d146227f45178a290cea18042d3411589961f8442290b714964b7450c410d821a045497c8715222d07262868f6c811f0d24361824f271e054c2f7888b085e203c0fc910f0136023c0d1802500c6453a047c08f0bde0d24361938f02a6005c127880f03c2359443c8d07105e252444583fd028250040fc81e309e605dc0e48357221e0d2401792ef061227e474d8a0c83930d24361910f049e203c0f181c8811f0d24361824f101e078c1ee808e805f0a0451b8a271466175c01743dda21e0726977858b0e95023e0e1809b06921b0c9c78153221e537c12788791aca341c445842f034636f4279940106ae050440781e103f2078c20d81c9011e4bbc14e8309142e26f44d384b714210c261ee89cb140e26cc5178a3d06260ac427c85271cb23bd41848ed087bb0a742c5876b07ba23ac4e4476b935626c46f489a487bb37dc18997af1475023e0478715146e270c4d68df7146907261a48d650d8621e4683938f02a6222c909809f1f49023e0e183dd2c6e07243b5917b011e3772217c349271e093c40781f9013605f4217488b8d86093c1a4880f03f2026c277888b2ada10bea36842e911723f40eb8349049e203c964910e90f30d24361910f049e203c0fc81e3046a026c95c946b25de182415646c38d8620be163815725291b0e04d8349049e4cfc41790c1101e443c11a85ef10f24a5432c86c30c4219fa43cc09b0692093c99f882f2182055c0ad8ee500411b0e41792f9055a03ec06493fb03320eac79045818d124ec20e8c58103a2) (q (ReplayFast.packedGroup 6 0xf46349870f25b10c560cf96c103450a6e34e860f2b6e4b9c1fc90f104660a6cb66813300ce1abc22495230b8e044a14dd2e70c1e1acc32784968427188c2e641b78c2a00aa09ac58b00575c8400ec80f0c221b4400e802b291e40f41ab81b7026a2b445828b1d048e4b74444884310762954827867b064e0abc68e82130bb6446c75c8b2f10062cd2109c8a715ca10241604135836e00ac81e801d101e084c09a8537054a203c00e802b0c2240f40db8213026a200442084590cd647c434d86d1227a235488d8b4f0812266c10584ed25520abc95082c10cf6199a109cb8b0656313a09ac1b7101e00ac81e91f1003a04d430891170d36084c5b88b9d169e19b422c880321da13b442092fb07ba299a109c32b04260f4462f4241abce1b7209ac611133610240db880f005640f48f8948f06ae1a6c00e86d104163c4c21b86a5173a317c66382b9048e116409a41b7901e18440159117207a47c4a4783570d36007436886f51752264c59d8c6b195a091c15c815908b206dc666880319a614a434682092da22af421b83dc836f31ac656845906ae14dc33881b70812555427a88c517f506de09a8cd304160f540518452826b17fc3468209176e4aa41dc8781053500ae00e880f0056200c09a8ba91676323c6358ccd0d9a0ae434784570a4e19c4414879723a504d6440802b10060074407813515a22dfc5b88b95173a1a3c41884ab260a5dbc4208b4f0f96102485483b913b904d60158803003a090409a8b11227a321209ac8811c9600ac401801d0d4a0f2c1ab8f130c221b4422b81b7164e2cbc25585d72ede2224b5c885915ca295415780e90812266c20a8134836f115c3528eb680570074407802b175226444c68b3b191e334c6358c8b08ae08242ff852905721b348e9898f052a1e643cb8315062e0a848a488292222156c33883bf263500ae4408e4b06ae0074407802b042606dc588832babce4b720dbc66d06ae184436884571d6e2c9c59a92dd0d16222441d80df209e13dc1958b1d0282418c38081b684272c14632913d23a6263c62f879906264524b4e8a92836f19b422b8eb7164e2cd425592dd0d162224800884114aa0abc3e2867b1e4e03a406f84f7163a104c09a86b71a7604041a78e60826b420412e82f681bf19b496e88410f8a3c9c3e58101220100ae3638ad116fe13b45b88b95191620c42558457041219b47588a670d2642ac01586b720ae4df410982ad1dea3bac1bf9278805719ec1048f11026a3fbc9009299055e1db200ec611003a00ac15180de81e7082c1ea952281bf174c36685f9048e0d6c06f86db0c6a18e43208271013a55fc3cc40df848e17e4366884310761e0c82794b32bd20274abf402b803a06dc00084270a161d1c72583570e02037c33c858701e60a8c6728f130056200c6b48ab88057109c21c802b003a06dc000850b0e8e392c1ab870101be19e42c380f30546091c2fc88030cfd03ce15182932bbe03ca33fcca917ee208c6464587803a06dc21382a3048e17e406f86790002184421c86d1162600ac58f84f7044a2b9c2048803113a3d1c33f8d23251d109e0db80df00020074183835b05462ca46728803156632f4ac7829281bf06dc00e86cd0c222204349916706ae161c5948cb719021b8c21382b9048e0a8c29385d10d1e115c33880de8b0f10e40158881036e000430882a30eb2321c6518c61095613dc7f78f470b0e13d23acc7590546007412382b9087200ac308916706ae1a4c0db86cd0ba210443bf8765099e32323b2c4110d1e4cc43b2477f8eb210442e882a3003a091c308916706ae1a4c2678c668ecb174429382a30c22459c1ab8693095619c4ad188270eea1dfc71694b317ee02748be4759887200ac0db8001003a18445898b312ae6228444e8b1f0a4e13dc26b8f4715ce161e97c84091336026c2f78e8d1a0210c2267ce2d0f32474a1e7c4cf05590c1e0e787ce836f2204a4783570c22445c34d801d0da23c4c1838409036e0f3c2c385ef0582173412880e71aaa1bfc00186ab231234a407285ef0b9a090c193904f0f420a8c792838504b6581a2c3c611060e102436885868dff19ec49286668b0f17bc12685cc836f184418384091e26523c34d86d1200a06dc16084a68417596c87883d50796082c6ea810922e50c1e3089117060e523c1ab801d0b0e1bfc97386b31cd51bfeabe91e50546091c2fc93bf0c360ff440b84530efa3ad22c3d03d060e523c1ab801d07aa0a8c2c3824719522c7c48a8ca28dc72ca465e8411196d161e8f2957d048e135c5738bf1122a2fda183cf130da2184434d911707a2161c00e843707ba397c1838ab88b0f18442c3954f166d161e00e8611207a2c7c34d86d10a5222ac21b8ae70ab3175426b44378812266c21b93ba89af10049df4437800a09441268eed1aa90f461ea924e858317bc2e682511095043e160834f2a1e07dc179810f0d6a4b9a09ad56b2bbe04d2149c68d054644442ac90b90b42382a00ec69310d2142c725880f0c2210e4368801d15a62374151802b23e22e341498a6907a213b42088b9f255e4a446b4858f0eb11046a4087af12210f465b990ab0c22553c5cf83d10d6e1ad49738de12c262e04900940f09ee12ac54843d18c22553c5cf83cb069e2dcc33d85f911ba1b4449984110ada161c89693c1086e43c45a883d10bde) (ReplayFast.packedGroup 6 0xc6600683188ea300346ed461f801a187a049c00d012505fe006817e8e57003477f471f801a2382385c00d1a11002600680088e03003470446f7801a37e22a5c00d0a951b8e00687fc8d5f00346dd4699801a36e2348c00d1a21095600682548cff00346c74641801a363231ac00d1b1517360068d888b8f00346c24587801a360a2b4c00d1af1156e0068d748a5b00346b44511801a24920b1c00d02c512b60069478891700346b14485801a357221dc00d1ab50f8e0069128867b00346ac4331801a355217ec00d1a9d0bd60068d4c85df00346a54207801a351a0e4c00d103905d60068d44825b00346a0411f801a20fa071c00d21050086006802080cf003403340d783923dc2044cfaf0a1a3eaa027c00d0c123622026d0372e42272a025c4ad038a1442020d03f0ded00fe35b8c26807b1844683403b89ca04b2009c5d90909004613c81971c05003600680110ab64fc478989128023004401e8013220a00ec020844b06c6246a009c011001a3ec2008c00d008200ec008844b0e16162c48d8013121613ec27f843a8027162c48d8347120e0bd428285c7121100462c580130022246c01ec00d27e1004e006801100760104b728413129a15b42c49073215622e2008c357001a010401f803b0f22112c3858fd91e2e0044487855510a2213407187f70e52162448680131002245a009d1c511ce42b44824011a26a441c487400f902e5b82006c0890e2e00ec020844b007a012c48b8089001e00340088013206e1c54845403d8112012c020803d009e081c177804d09fa035c294811f093e25144a9961f12e6247452281751185047e10384fd0b160cc40009559206e257a026c089009e012c10382ef05fa013408f80031f2d047e0208fd10076383401e8e69093e3f7408f848b128a5bf4028c1551cfd0136026805112ba556426185cd1fb90bf638a808885df1a64020886710d65564af18864840f255c0ab869912ce14a44b8961f12e60a0447788cd02eb19b42ed920b2d4620ea027c0890096013c27c850312e2055c4a388b30b1625ac01a85d3067a1d74466404f81121a64025804102ea081c7ee8fd102061acc497804f1fd1081e0258089040e010401e84a9093e0bbc38a894e85df010401d804b007a12a424f89530fe639a42e98fd119f601ec71e81951f2d081e020803d1cd212041038001117a3f42103c17508ba120434c971b0fba1f2c38a898107821a2c2e6848e82eb25c42c582810ea225aa044c04b01120bbc0ba82fd07c614b43959643040d14b628189750902013402884c30d22250a1f1c2fd00960bbc0ba80890a5a25d44aa84f9116612a44a1866d1a060f8c917897f073a2302296c04b05de05d4044852d00823d2c4a7891d0f224954342894a8a5b0bbc025808902ea141c020803f1166439435986970ad24fcc22a901d0d121a1445142fd80960bbc0ba8089008200f417e94e3008200ec4aa90e90e3e13bc3f942fd80960bbc0ba80890b0e140c201803b007a590c869884d10c61f6c0e793ef037105d60448403007600f44cf82fd124e254c39088731326073c0ba81b885fb24ec4cf89712ec21a2445542ef80960bf44af8089008200ec49d852d12e20bbc3f9452d8b8e21ca17ec2fd0a5a535c490452d85fa012c29682811242171c431452d8112142c0268041007a01444a1891d098614047ee8e6909163f4217ec04b01120134020803b00a219b4296850b0fe60bbc4b1850105fa2514261869085fb010401f88b30d2e1acc35b93f30ad23fa422a895b0816013c44d8f0905fa3daa177c01300a213a41d794d705de140427e895485df0144026850b0986010401d803d1fba248c255818902fa0bba296c04b011214b44ba895729ae251c869884d0e5243b4477961f09d221d2296c04b0112010401d803d0a5a258c43381cf037205040a988c70c6a538c4a246358a12407a2e3c03b007a073cb78452d808200ec27287f2811300ec020844b001e003400880131236245c044890b0a5a24242e387212115171e01d80410896241401d80410896171c48386870cda17d42e997712b5a22ea2e3d6bf10c114b601d80410896246c01e852d29c6241a296d6431209022601d80410896245c48d8089120a00ec01e852d120e590c4bd890903865bc4430452d80821e44a6b890f1c362422044c9171236244c482866d011233ac27d843b920e535c48440898cda287c34488948097022438d804a809f00fc2aa8f0c809700ec020844b00961c3c48d404b8e1e265c02580410076013c15682a31e7637f47a04331929e55644ae40d78d32252caac895a81131c7401d8041089600f4044890512161c6c48985f50662127c06b84ab120d0cc633b890b120a010401f86b3256e00d42b494d724ea243c484833111cd035e01d8041089600f424f890709fe3f72044c71b0082004c01d80510cee171c21d94d70d2e22cc9f984a90d6600d422a9275075e035c90e80890a5a226424c89208a5b14b447683a512b114b6b058499112510ee01d8041007a39a4026805109863f7431a85cd1c1a3f44245843b123a0d5488f9275128a14b421982171c7118d61408947223e1a1c42f89568b9b253c25589368b8f14042848507128e535c4ab458782b2250a2adc6150096013c1519380892f479c36f4437946213ac525442789f245621fcc68d23a1)))) (q (q (ReplayFast.packedGroup 6 0xad415b92d30f82131a08ec3550bda343433b92750e3a025c2fa84fb0a0e50640ab8b5b0d2e3d9c10584ed0d0a15345c88005023a45242ab95230fe60cc48428ec0823b1bd4428963b2185025e1aa86ef0bda025c405905d06aa31642c286771a1a330c30c92750d9232645f58459023a542c1b192ef164e2ac41578313091a126433a956b094a30a41058cba823b32645f58401198631645ca811d0b3a2ac432384a50a0e1a5c1ee8c29196a082c2ec87bb21e6404c41988508c8f595c83086850d0e1f8465d8c7f10a65d241058c288b3b116433a82b3233e191c63f86851976082c61485070b39202e1aa86ef012e055a06bc0d71d21025e82e80968c632ab45458a7f2c162a5a0bfc153049e05fa04bc35510d2025a2c0c56d255511fe3008040861f1ed420083a50bb21072053d475157d025e1aa8f970c62142c2c086191016029cb7584fb0a02307c34b8f6709e618641aa85ed1a1a082c3dd887710a2213c3fb91490f1a2c7404b824f049a2e2c17e82b9061d025e3428f6717c22c741b0847f012e07ac9688ca107ba07e42ab8aa905fa565497840979ece09fc13c8097032621ac42b8aa890d7543c6ff87f3066111fe58e820520ca41ec0b6827f1552064c108420ba1e24b9c10592011b0e025c13f440f874a1fdc3da92d1208a107a053c50b0b021864405863109e60d542f686cf195e31b45fe86cb080213e422c8c390cee343434b8f67081e12a4198824d08fe202417c8ccf0ce20e942ec8579236615b40f586c104fe029c13c447f849a1a5c636845917fa1004084847f05f2333c33883a50bb215e490291b30ada1f1c0f586c108fa09e411d939101d241ba23fc6970432499c1ee81651d8d103e7b3869717fa31b4285840f18322cf423f821915d60f743dd8abf0fcf1a3433a8eb088ff25844358020881f3d9c34b8bfd18da142c404886b06621f9c35986b7053620bc499847f0f76296459e840f199d21ae12682f9199e19c41d292052c19202e28584a5195e13dc64846318a1616a230cc4eb0b530d542f685a88b03160451685e58cee447a2c0ca1506aa19dc434927513e629241e8c36321cd0d2e1e88bcb069617d42c090fb15b116064328bc907a22f2c1a582a30c2a21443fa8581178653ec2a68cdf178a15b4ab2880a8b03213c3c680451686412c53783d117962b6442b8bc508a31a54575404587a22f2c1b1834b054621945e485f50c2a01142f2861929f611445e1857d178a0a4c56c43d186961604000886517920f44188870f0c622d0c1a591572daa29ba432d037069516062c0828113ce1ffe25c83068b030d2c3a3870f069640dc5e4435382aa168a1a5c34b0b162f1a1a5c58117960d2c1a942c98b260b221a9cbc50bfe1a141b18bc92186213439483530ffe29ba431c34526051ffe4398b43209620045e14353a54a2f221a5cbc7179616045e286850ffe0d2c1a98a6e86971ffc448834b168516062c08bc68b7719ec15f82f52f1116062c0858b179516062c085bb050116063a48bc90f22218c5a18ad906c21a24a4985491786175c3358581067a33dc5d7860129a5218e3a488748bcb205c804952f15b111462f68b89050219dc88f833d09f60d547d1804586ba15b42288bc50d0a01145e3856f218a2f0c43c884c808b1144431804520ba2f22022c35d008911462288bc30bca2f1c3a488648bcb11445e185d10bca19a45e445e588a22f0c2e8856d0bc9202e43580728bcb19dc039911f25ce0cf45d795c70445114634a856d0cf211445e485e5101521e68129475255e29ba228c86308a22f1a43acbc910e719a42e985d71786218c5e3486ba5ce2eba432cbc90bae19a2431c67910c62f1434a88f690c70d74879884d10ca2f24469886290cb21348128ce128ea29ba431d4eb14dd155e1dc94931c82155a1d4c4010c2d0cf6432833d10c6314a19ec86b189e219419e83a9151a31445b4910517260d5c62585d7298921ae432903718a10ea61a783a890cb0d541d4c86b07523a9462843a987520cf45b48afd10ca314c678923b189653ac546486b90d6314c43a8c4f206e0a8c4398c5090eb21ac62987ff10c521ce2fa833d16d20d742798bbf2dc2232c40b486b90d2219462848698e1e3432432c58b07510cf619e8a0c906313cc37946998d3220c219ec24f0daa2bf4b02978902a64554017882f0692314c546929506ae2efc9c786890ca21964301886718a24a142f684f105022194428884f0f7e1fd43c68857189a0cf46008501169a4f2c62783b92485219e33785db29a5218e431883b2012219687e8afc90c731444318801189614b49528a8c90c731449798bbe85370f5414d486189fe055a425c6031df520fe15984348a2b146428a842e8fab261cafb46ff82521f52006c00d0dfd0b0600682c08ed700343b54029801a00a231dc00d0c7510be006842e906300344454827801a22da017c00d005d168e00685a29047003446740e7801a039a40ec00d1a850b2600682c8836300340d84815801a3a0205fc00d017d1256006849488570034215402d801a00b2330c00d0cc1105e0068416901f00345674391801a0e423fec00d1a911fce0068eec8fcf003470b47cf801a354a3d7c00d1b211e9e0068d768f0300346e2477f801a1e9a20ac00d08291d8e00687628ecb0034a9a40d5801a03523acc00d1149) (ReplayFast.packedGroup 6 0x334b378be517de04445f985d11a6e0bf423384690122121414e89f701222fbc7b38151177606642fb82f983863b62088c4f9177627dc7b382fd1a6d03362c285ed011e4d94278966f29520334088807317b212d40fc4111812e023cb378585037e08042f6936509e203340ff85d12646542c0f5811103fa011c19e84f7188d011eb8391b3008e12ac63c41fd8a4e0a045cc8b2b190631c496886710d9a1a3c15c955c8223023cb3785850bda4d9427880cd2646542c0df820103fe07f4a3e81f703d60d5404b83510d9e17d4a0b82f905020d7496886b50fe20444804852e85f31b2429384ff09f60cf458592d10ce234dc34482b90fe211543b942f3867a48446234111af223782077c28103f204442ea82f308022df407742f3993a325458b86710a8a44dcbad423d812e1754047966f067a464c106d5c70fbd03362f6808f06a24d9427881bf040251f4b3794a90cf60b2c04b83550d9e1ad4351831f019a34da088c28103f20e940888c9483f301cc5f74111874a1004077ccb9174631ea066d47308aa1b3c69986b71c7a3f74734812b1f8207e407780cd08ea1d3c9a9833d06961d6c3ec85d5038640b40888087049107f62f6808f26ca13c42c2966f06aa25f47cb4111822211bc1cb8e6911523f420fcc2810d6e34dc7ee94730b8506fe04783550b0a083407bd3832bd90176047835503fa017418e82f080bb017404794a90bda4d94278806503fa0d5403085852cde19ec0be8193031203dca84827f2b0e09dc89880e7047a0bcc9d7950d27064abc3608665076e130c1cd89610dd206fc04f8fae817b07240cc408f86aa21a41aa85ed0de607e40488087011e02f4017882f2cc2025c30a83550bda13c40c08193252a4e3c68c865900420d5c17c829d04ca4dc485a8655000a08f41db95c309524df44b083c30c2a184c4c283fd06163b3c53a8a7309f64c3a185c5f50baa4eca17cc09706aa0a8c79241f9811e02f4017824f105e598404b861506aa17b43678edd04fe0a749b892f9046a03ec03380c903460664278815302b619dc68682f903f2044c977874b08a219641f680730baa0c2a1f6c677046a35443598809292d0d3696984cb08020d2a185c5f52646415c47c95c310a215b475e42f986aa02f43678edd049e17b413f823526b64bba047c0bd25ea02f4977808f017a0c2c04b861505f216a41aa86cf26b651f411a8edd031a1dda185c0970c2a0be405e85a90dca023c017824f105e59841aa85ed2a02405c13f8659058a02440c9802126e21d2c85a83b7047a1b04254937d12c23b3c3188ab485f302f42f684f1069a4c240ac977c856b0a0465c898317dd023e04786cb017a00bc22882b506962ba453f8bf908b21f9a15ac097017a0d5482f808f0802185497785d5000a093c41785ed0d9e0ad4ad5841d010e0e7476e827f1dc24be415680fb0192066419b8e46856b1edc41087b8811f02f404b802f2cc22ab459082b106262c845f285d525de023c32c87b915d6206c6558ebf0f1a1a34185411d8a4e0e948d4873c817b0d54434811d017a0d5415a84f1257e5e8475d864f2b4214c215ac11d017a025c30a85a909e613ac5f28b8f2a0a2ab2124c98701ca0662122d603288e559208ec0bd06aa0474122886906aa17b441886ef17dd091608e80bd012e185428582450b0a16a42798a7f22ae0c4c57442458a16047405e835510d2025c30a85a909e62d4a08ec4c5017a025c1aa84010baa047415a858511be238c5ba87b9044a206427c93350f662d944f1841d1ece0e741d28ba10cfa417c17c921d0d2e1acc19842258baa1ee440c87db054617e420082252326132c122824908c2118c00342b586aa17b44348b7517320564378411d817a025c1aa85ed1a1a1c74434811d0baa1314a8285f90546091c26b82250a5213e43938abb1516082c4da411d8baa1004140963b156a19d4a3a9157104a562c3cc831b0e821ed421040bd812e0d542f286771a1a1c7493a811d056a02f473183ec856f17542fa923f09f6439c15b43ed86ba0d2c22c83a914ea0a8c6728ade817b0d741aa85ed1a1a19dc93a871d012e17d42d6859f0802100c03980bd0dfa43cc5d989ed04162fa205ec35d10a221343c191490fea40948ff8a6d13463974aa8820b013a02f453c855708950ade85b930f261a0adc4b243a989f641a485b42b78fc21edc09483ed0966071c26595ab0c521f4215ac3550cee49d404b85f5056a091c8578adc856b0d7419e83551a1a1c7404b85d5056e2e941d482b50baa54143dc8a8107bb5b6440b43a9aa0a2a6215bd0b315450ad61ae83550bda025c15b82b5041654144d542b78baa393487942b5aa0a2a9a08ec3550bda343433b92750e3a179404b811d067a2d1c5c285d5174a275c5bb83630f72205c804975921e61404276820b16b104761aa8d0d0cee49d438e8097023a0d2c14084010baa571c219411d823a0d54686867724ea1c7404b82b707ba04741d483550cee49d404b85f5094a0ad427644a5a5ce15f44e7896f13b50f7608e83a906aa17b4686867724ea1c7404b85f5056a13b410582b687530d5433b9275012e17d4039840120c248fc3ef8f2f07522dea15bc4591c4e131c3f082b710a60d8cba442b79c4e17d45a08b5b086625bc30b8b5c856b11642948685226a4374427884d116222d452d8d0f0fb6)) (q (ReplayFast.packedGroup 6 0x48c07885670e9e08140ef872482bb0c8c77b4111874a176433986db10861ed4a664105820a004c088801905062ffa082c0130ce610040828111002600641418c6e8223004c33981110696176400c8c6f0db6210c3fb951d03d60d2c36d883b209e210c3da815d18d906fe1a4950282bb178ca3a8b75049e0d2413f80872ed104460ae811117fa13140df81d117fd06fe82e8bfc82bb04445fe8bef037e12a4255815d17b107e600c8bfe82bb004c34b815d0ce613144fb801917fe13d42eb86db19f6210c41d8bbb0fee442c3058f672546403c7d08db7066207ac1fe822704c20934b4441bf82222ff40ae8bef00322ffc36c970082bb004c00c8bef17fe13e45dd84f717b2116433986cb100221048a28bf925f62ba2088c0130ce61004082401394fe004c54b815d108626d48768111158105761878a9680272a5c0ae8a7f0a6e4b1c009415d94fe2a5c55a838f151614dc96383a5080212a42558aa10d2e446c2bc8ac10ada19dc97386bb15761c6c2b78abe822313c47718103839e148a07bc1c10376030405540ef88020ada059c0b3135502a607780a9193103be27d815681a311940ae800c812f4a344e94095868e12e4217408f84b65c0a039c095090901be59196cf1631017656f850115ad006604785ed26ca00640be95090b0a0d5407b4047849a55da00cc5850bda023c9b284f12cde52a404b835500de1714178908103d608040fb86590032011c2fa807300ba034414080ef02224b446ca932306ba1fc47b390090a2214bc307972681a317540688ba525a246cc3f88b0b16ee4024bc940d18bea0cf4200923f08665b745b3405d80e617d40ff80ef00ba0cf44c58c3e80bb17d45d28c732e7a2c32023c01906aa023c0379081055e0bc410085ed26ca13c42c2966f295201740238ca518c632e464481ff0e664842023c097011e52a42f693652cde16141aa84f100de0bc40f5820121020abc00c805d0baa17140fe8047067a311c27b931904790176278834b17b207e45748bf317ca12ac34785270ce213dca9997008033023c1aa806f05e207dc10081eb2102025c2f6936509e21614b3794a900320d2c02e8ae917e62f945f7867101a21a345fc965b177617dc0818379095248ca068c08f295200641a5966f0b0a01745f284590d960d5403782f104022fcc33880970ba2149c2f6936509e22fbc84082af03ee07ac3b987ab0fe21f8495196030ade2eecb2d8bf880bb023ca54801906960d540379081055e0bc40fb82011266025c2f6936509e259bc2fa805d0a4e19c40688adf17b61a24b1e90fa81a3023ca548019069659bc2f6936509e20d5404b806f1266171484082f1040207dc02e86710ba20abc0f580d115ba13ec22c840b13722b8c1058ad70446085cab440d18ce2174429386c90d1209645a3979310a2213c42987f710521cb495185450ada15bc23885b52d964b9c5d8405d869619645f38ae117ba1a24bb08bb501a227ba00cc08f06aa01bc17881f7040242042e28933012e17b49b284f12cde52a402e8019037e083419e8b0116da10041b382b6841b023ca54966f0bda4d94278835500de24cc2e2908105e208040fb805d003206fc1068acd1d2e2c62106c097011e52a4b3785ed26ca13c41aa806f1266171484082f1040207dc02e85f5003206fc2ea86892e762e1c7269792837f19641408b23192a1a2442f8157184a03467b3855b0cb5006604b805d0bea023c1aa806f05e207dc10081eb0b8a24cc2f6936509e259bc00c828102224b441ae87f1201243cc884979304d6596c59240198a4e17d42ea8019067a100421987b50fea179cad596e104864bfa00cc5f50baa19c496883a523660de43f887f90fca15bc80487b71036107cb708087053a00646d0879f1b4a12bc862405d812e1754047835500de0bc410085c50b0a59bc02e833d16ea318c2008527277d017604b8355011e59bc2c2805d00de420417881eb040217540688ca525a21f9440d87b881a317540f591b3147e03340688141033209943bb40d18baa0834ab040cd8dee12ecae183f3210901be1aa8097011e17b41a8936509e21614b3794a90dae1b3c18881bf03d608040fb947d019a0edc03780d11a6e0bf40488019053a0be41408b99193a2cac15a8cb906b23cbc0a087a50332070c1c342f9812217541a6833d14323d9c0a882f918110d360488251069a2c845c78ca5081e0d643d28387086e070c8ce434d812217548d98a3f1ece054461882f9833217dc27c82f88033006400a80910909034604b85f50bda023c9b284f106a259bc1aa86cf0d6a34dc22a82fd08ce11a40488485053a0344b70881b1032205c3f287db20125b3c19e8ac925a25e4c58c40d18502044406886890d0a2c5c5918b2516fa4b9c13541118bea2e445c28acb1e5e214487d40d186ba431442887f70fea4b44b768c251ece055a037c097011e17b41a8936509e206fc06683b7040251f40fb835500ba59bca5486cf069604443648d3708aa0bf423384690122121435a831f00de2b7c5a48be70d120342037c34b069a1a243428ac315ba2b8c1ae92e7216e01bc56b434d8d920d2c1a68add168e03445ee434d8122185427d911d109a1f6c1a681410332453c9b886f6876f093c915830b82b61252088c6cf011e52a42f683510b0a0d5404b936509e206fc0fb820128fa) (q (ReplayFast.packedGroup 6 0x30747338fcf00f638ea15bce730e420adc0c78f9a856f1c8428e4293a45648a2110c7632bfd078e7958517005a162c254872111fa0d1c15b84e503c632c46378bff192611648c992250fba33443e584471d9630ec1ec8cd683c70d1c47e87210952130425f8517005a0adc27282c103c60b343b18b9a83c712a4998868704420cf41a591930fba1f2c24783b90f22319c2738c072a4600240f14221a66212a43b18b9b0c5e15b42bf822105263b0c5dc8c2f244a3082110c56d0afe0f6c1498eef0bf61f341109764859b31dc1a08c45244a321a160c2b70a2e00b4254872111fa0d1c51189f5142e28bc3439061244a1f7451e87cb088e3b2c8c790a8856f0adc28b802d09820d1c272872b22b90ade28b802d0b1613041a38c9309ca32c4281872b18750ad664b84de852732a4664922517ed0a460168522850700142de858f0c3d09fe343845d24ae20ec36f85990b3e48fa135c0531a46409a09bc1cf023502b609b80ac84c31944659417f869205fa0f3c65103cd09663668d2c81a31b4c068423d8d9a4732008c5b7002108ce1af8292844f1a5c4044223864639ea0fec68903f9013609a804c843319741604217aa4a23d2106c6d51db9082e28c876a840f1734017420185364f3a0ffd2e721e208cc1ea829b0c1e114c84a869d217a016ca32405f9aae017a063c0c71dd107f61b38db483db1b2c12c41df8d56349a0e2ccd1000e32c20d8c5e1085906460038a3e82bb14d432886590e3e1af20a4c4fb2ed90516329865d0941048e25c823e822b14341f28114823706c42904111846a081a06ec1a501b9041636a844081e313f4201845d073d03ae0788c628083140402086332495037e18d81c50705004e3b7812902364482003c007002623f4047c007005e001c009870d011e2ad466280eb1731023e29b800700260414305840901be0b840a381232aa6023c08b40df828a14dc00380f10026041438692c701be178422c84c502922eb45c193350bae1b6cb3e884110b249e40a087c501d2070c088809b0331052622c852701d6324c1ad8e490d1e2cfa06fc537258e13145608a6b15421c9c2eb9711048e0d6cbc280de828b14dc0038013020a12a4091c60b081217842278e3f028e1114a0783f122565de40c68870820b004c003870d01e214dc9638007020a048c3ca8c3a8247001c0788105100203c422c8007198a109c3f1914d158200bca3a8bac820b116441d910b020a33142138c3a820b116441d910b020a413c29385d7024600bca3a8b64824720ec88588432c0600bc67f8b98820b2ad42138a8a802704140038019002600bc5d54013805e2eb40098105000e00bc6fb8ad4802704140098a6a820b14dc07892c7020a175c36d883b209e5cb4053411182925d12082c01919b2174456082b301e2116429b8527020a30ec1ad824704e20a8c72497950f321a0c718953a820b100c9df40f183a2004c5ba8a9701d719cc2eb82b306b65ae2046c35906265792009c02f000f001c1a5810500262c24158801918de1764200831324ee210c42087b50f0e36c420e4007828a004c339808d08b20e94082815d08f212a4003838f032200645258cc5039e36ba003c123002611640468673074a04140a2815d08fa03ac2b880190bb21004078856d0a4e1b2c08881911876050c59f860f25ce0ac434a856519260ee49ea8eab0d1e1fc43d887dd0eea4b4497b9561071a07b403680068323446c04641118026023400c811119ad048e22c808d002619cc1d28105028a057423e8349049e006420085270d9615bc09181910fee481496885e3059a3364687884124ed064633985370a4e210c3ba892905622cfa091c1050ade05141a48019011a462c346812315f22cf4ab081410cc105761a4824f00320e942ec840108b215b433985270d961f1c3e187c50fee1ed4902910b10824b4497b85b10bc655840f58087028209dc94a938f055e19643b9908f0ace05742b7868d167905768768cd6828b0234009801901e204445d641238a6e1f844228928811b0414009808d0a7a14e400c8bff0ce61b6c420878726762ba2046c0f116a604140098673011a1f14420815d0bae07e2046c67300322ffc2eb819100322ffc2eb834908b219cc23e80eb08f2093c36a88fb11fe15b429384c503da0b3436d88411a1e1a0c0a283fd0806101c0918bbb0e7e15440468bfd0ade2fe4307856529263e2c6ec84f5031a00b20a2c01917fe175c36d883b2216210441783490952116429b85270d961314a0184c70282120c94a901b17b2570c10c87cf24623e2c0d6802d09e9048e20284070e4903c608280130ce603c429d8123107605140aec0190db62ffa0a2c1230f620414078853d0a76532a0a1c0191339048eacd801281e3091c29b814308b20d2c078883b03bd03c60a1845906961764200893d1282118c2308013056619cc29386cb209e1cc40e887930db60cb442081450f0e33a416c812301e21d3c39282910a55050e00982b30ce6149c365815d02861dca0aec5370fe220ec0ae92d103bf24a40e8415d92ee07e20a1c0130566413c0a1815d064d050e34181050a4e1b2c20085d90e62154c0a191ad03a3006463741438bb21b2c29384010e6217c4009910b056604142b686730a6e24a42668e29108621040a181450fee1e1c968854505b20b4c4a08c690742) (ReplayFast.packedGroup 6 0xb6c33342398c2a10ba0d3cb8f09f22d92079cb8d09f22d8a078c419004101be0798b2f00de2cc40788b0d034e2ccc3048711222d069e4e280f1161a03cc59781a7068e2c8a0d3c06f166203c458696e9163203cc59784fb0e361d248e28b2d15c2069c580406f84722ccc0788b0d01e62cbc1a3806e84c3542c017423981e6162c597406f80de2c8a078c261166208e4078806f166503c65808261166219b411c84ab0506271409a8af324962b84b0f80f116310a0e11c84fd138a04d4579426181e62cbc3a48b2d0d1614a41c5871b0bbe08e41a884eb09e653d45808a5316322b845668675056648da11ccb2304722c640798b2f04c2162c599426181e62cbc1308f2b16610986b218b0084732c8c4e280f3165e1394271961f2b422bcc570864f0cae1bac38c8b31166608e4b5540f384c22c8c0798b330e2e239441181d70546308c7a2427391ca0c1a130c0f316661d1c81b870f166108a621d929481e72c0400c8b3101e620eca7940f3a01227141b185f52e8243cc8618b2d0d0e2c341148b192e9203cc57942299f3a2bcc28096bf164501be0378acd0452098458c815f082608e48148b0d160213fc34388ad018a2cbc3e5976520a5098627d89c504c20d5c24d8b0084c301bc8aa8acc84532bcc114822b163108a6579806f159a057c11c822925b62b82114c50124165aac41d8b0d2012441c1ab867f138901be1148ae1047201ba114c9c52c3e016458c406f938a482c41d900922160a34579850b04522c6403792b309f61154586913504022cb211cc66d160108a60aa920b107640241468af320522c3427f884a826f12e409b420b87aa0a6cb2d844b093e4e4c41340e1841618bc070820b045218b42f082bf06020cfc9ef852502be33ca114c20b057e0c0419f908702a634d2105c2bf245a08a407c82c90472054c313820a845308a411cc609242508a615f906d07d20afc836912504ae421a106c71909e9082e1bb908683cf0e5c1c983fa83b31d8ca9541858ba6100c2fb84f91c865594b8d8443087e143c2898229016e0f9c37f417389de41da0b8c457105a0f0425587bc818b2104427925881671f0c3e2900910824962048d1632886178c68a407b995e001c66740258bde0092038c43d1f0100fe01f817100e206bc0c6807b2402381203dc173049e0cfc01f818d00e2073c00c817106da06bc0df87231e8a19640f38e1305123c52038c24f02e60cfc328803f2a121964163866504aa05c41ab80c525260064887818d00f654040df94d90bd2024409d9067291650942b3832d09421aec38b80711f41024603d95010bd24da40df8173271e093c19f82c7007e0244010818d221e194432c8665018a3e6c0c286c1277207641cd4071859a01c4105820d0bea4cf443380b2841b3aeca0880ea83b30b94a28828e830b146cb0a407b849e05cc19f9509007e0a44106826102e65424127833f052200fc163818d2526194432c818503b2018409e935b0d82151c03d41d9849e05cc19f9509052200fc32886590cca03140ec851b0d820b0411c83e3050509860b99509049e0cfc148803f04e64e3c16380910042063432c865102e2031436a839504be34d41308703174e075428d87090d810a4609d8fd684c3093c0b9833f007e083629a820d04c105ce0b9803e82e305c401f420d847212b20b8c173261500fe01f815b82be095201fc171007e056c2608291041a146c0a9819e841b093c0b8803f02b6130414893cd04ee0be4171415b82e20c2ca6a803f02b6093cb41820d06164f3413b82f90e460b8e0a9833f03420b8c130430b849e357c10684f485f3542c7eb42918a2e20bc0a9950b2c9d00fe0b8830b007e146c7cd403f82e20a4401f830b0a464f341278d5f02e20c2cb0884b9052238746d08277041a5a0c0ad830f10de112417c913128fa1a9c35c86b11e5a543419c430b8522093c106968302b61c8c7d24291849e09dc1068d5f2d06056c0b8830f1c3a3684148932309ea0c6c0cf830b06290c6ea46844e852312e4166831b05220cb628d8fe685230cd4148431b8a2e00b2187c30f013e12e46b8430f9fc60b647cd42f98a2e309a16cc5150e4505c60ad824f2d06083470e8da1279a09dc16c947d06720cfc17c81a902ee057c0b88ce30e46113c04f8ff482e30b6436a93cd04ee51f417c824f067e05dc28e8d3708aa1ad4898861f02e2057c4178339035205040ad8d5f041a51cc18783fb072e11bc1e48299067a3f8c28389f8861f5c3c75d815918de3a8c335906a85f3093c9e6827705b251f419f96831abe0834217815f112e461216cc24f2d060b64217815b041a1c8c74e42d9849e5a0c17c82d90a2a3e5217cc2d9049e14d4b84851c85b3056c1279683041a1c8c29a833f02ee3f9a160c2390daa24e42d3420b858227da0adc69302b5077e26984f482b736843828717049e09dc9e68e1d041a357c16c820b067e0db490081df03ee0be436a867b01ca24e40ad8021072e0a3c4ee8f4c83bf36841278277279a0b64105833f03be05dc7ca41df9b42093c13b93cd041a357c16c820b0e0a1c5c127833f05b20db417c86d50346077c17ec7a902ad0be60af84f484170db419b82c7057e4d6c030820b2f66593a105c705041603ec0d042d9acaa49fa019c5e1006502260448e9e859b197c52542c1868214144f5407b9fb6))))) (q (q (q (ReplayFast.packedGroup 6 0x87e00c8a9e84370064555421780322ae20f4c01909e9078600c8bb8837b00645fd41b3803227d20adc01917c5053600c8ae68257006453e412180322d4208ac01917ed044e00c8ca281cf006451e40e5803230ba05dc01917e102e600c8c8681170064664408380322c1a034c01918c1012600c8c6a80730064633403780323112013c0191529008e00c8b72803b00646034011802201e40aa86d30d461ab435a87d5003a34dc011802709ba05945ef81c91e69009e00886b50d5a1a8c03c801d0da634dc0118715031e178c0aa93450da6598c2df8bdf19ea06ca011c15502ca1d2cb3184d901ca16dc2e581971bf609ea00ec01900f211b423580e7029a008c3ab801d05b1008e00c86a3002201e40a684d1032e13940c7961f08d611b407384650cca1ab436986b70faa055435a831102261c540f083df004e0a040b292650b7a4a6401180690f5e07a40f58037172a2e445a48b5b2e662e5a01bc019006e33048ab8ab2806f4b7442188410fea1e1c6748a83156229d4045831a80474a64239812b004600dcb5387030e9609d4727825d0172087c04180bb1d1500de0de81bb009202e401b8e8b1e823cec08a8f3c806f085c14f8121017600e401b8f068243056c0908e32842f0064464887d1cda25b205dc76f0176371a0f0d61302ca456a013c01100f2587c0a681130e2a1a8c2688197031e11b423286ad0da61adc3ea81550d6a0f7c0f080892d4e1c0c757816525321d2c13a81b91c9e0974055926500d204ac1c38dbf043602ec05c82a31b9237940138dde83c31b4c0aa83571a7606ea0adc28706fa3a22089c01900220534268819709ca063c235846d01ce119435b86d30d6a0c4416c85e31a7a0a2c31581eb0be2181c1ef8371022602241b1801902b62dd454b82c918dd056e1ad815a82270a04b1d81e1042e4b7441d90090225085e00c8b9715663a3c64041e180322e646e08cc482b713b45cc8b8302b62d920a6c46b002211b407386650d5a1a8c36987d500f205543719525029a066c13781e90462355c67e414d80f21b8c235846d01ce199409d81e0822743cc63e90c2817702ec8cb407980321b4c10b8d37055e043403c945d0226053441d92dd13c2292c4e5827d8d124d1a0a6d009209e5bbc4f190fd136d044e00c89d3137a269c50b923b143103960a686d323020ebca4180e524f901e635686d30d6e01e4089855e80f304340088eaf0d6e1a8c38b871520ce0bf4188818300f1085e13e821702761adc14742919f663e9c23a8e34851734f4b44427d842e04ec008810d0d46119435b831104f9085e008810d0d46119435b8311042e063c13ec4e50306055c12a871500f30dbc0ab9477011201e413e84fd06b6274212ac3750731085e235846d01ce19942e381e19fae522c0f4415b89561582086c349002102f6336828c80631b8c26c821709b61994b0985cb058d00467ca80190d5a1a8c36987d5017a1c5c01882550d6e004423284d31a760434438819902ae0074b17410d82ca063408640118d6e02f438b825502ca00c40088177031a072470184de802321c40ab94f90e96172c008414d8da611ac4a840bd80321ab435186d30faa095416c8723006202f40d084d909b615a433285b70b9607a413c8231216902f600c825505b2056c0aa80bc821b072413b40bda8ba0dcc7c340318d461b4c356803101ca056c7ca84d3290634da018c0312a4a136c0a686b50d4616fc26c80f103c2159c7fd846d270e1064332951b046e1adc40880bd091245e41da8299141502f611b88111d5e0a441eb40318032095416c82370d6e00c44088703017a043213eca2113aa455c4d440bd8a2a1b4c12f8413031a355c43881b902ad00c600c825505b21b4c35186ad28ee459c2d885c10b7e00c400a9387017a355c132828a817b09f49b880bc821b0a44086819887b306345b743c39aae066212ac3c302be09541e1c71506e24e0c7c14399a8ba0222078c39908da03c21e0c7170972445cb7a81d726f60f040c7818d1b410f0638b9730876f006452343a18d361c5cb85439f8536209a1cdc0190ab900ee38b815f00750e5e38b815500750e5600c8a2f1462275c8d089c0872700645254131962a13dc59041138262044a1c7d0092ea10e3631f960287170c4ca67913a870f3a2c7a0850d1e790dee0038ab686f304d4602407780ee00320fdc3131ee1049630881fa824304840928ea086ab134438043519a6e42021a6c1331a65096622b867104b10cfe9ed93d8808318040204339acf2057c21d400f8be652c40074337858a0cc219ad0092cb10cb60ac871714310c6e5428b4d14ed0c565178d611495005600d801501ca047a0c2d60303090c3e1a78f9a86171b1c1ff90eb21d90c064b0802085f34b2400540ddabc25afc272814d01ba519c28f42e58d2e168a171c7172cd1034634d951301a10b6e1a785ef0136011c3b2428b85163882164c35b2d690b1e94c81e8851305641a540ad8a96136a03ccead1f5e0dec7f58f710d6e3ab47d7837b1ee20a2470680ad038e142c1be8f411f2e3fac1638e7f1c7a08ec7ee87a9032e1b9c6f1807909ea033c262934c80f3369c20d80791a2a11d42148fc0815b3ab41be8f411b4e3fac1bd8f710186055c35b851f0a2a188c05642c78d6e0654147c51f05f90a267d7809d037a406c6f742838cf6) (ReplayFast.packedGroup 6 0x152e27d831500b221349fb418b862a062a11fc0c1047d151e8849737218e2192056c0ad2b4114f633c826d0d7e1624256453b908e215481145398fc6211c322441582be4b32155c2ab0b9d081e1279509209606040be81e91abe24fc10385ef26e210542df915f27f514de0af8742834f1d84a7941498292069a289c1cf073d137e234812d0431136e0e7809489a70cd441d44cf82be07a20d1c1a30d420662258cb6502922d6a12cc52704b10fee773924d249d01ce2f7927100e6008213fc50504fd0fde1b7864c86d3180c1b48fcd107653ba1efc71702350f068e9875d04821e6c3f09244823712e41e0811a85d719e447e8dad0a92014c2c491ef07ea1af44ca926505d50f6627d84ff08650d961b284ce86d3091c1b4860322810c563ed87290c890be64e483b7142a288477890da81930be46d040af8e2e498c18a8717015e000406440af8e2e02bc52086930e2e429c0578a05007628b418a8a210a061a644f991a31c5e272218ac4b906290e464728314863b194429a86bb1d5e0594a12870b03aa20540ce43158e2e0f0441140e1868a0382090cac3063a2d2c18a8b53024243f44b4884c863b0c545a981210722296c33783612d4a2d3c02981eb26761e143c3900910820c721c8ce11062a2d4c2768581255d0c7636d859921f50c564e782e982420c545a382e90d360d4c52d8ac31bee0c72174c3410242162c5a7802b05d22d0438b834b09622d2218ac315063b162c5a7431585d21c5c0908b490ba618541a5892d168200ac4e742e98c2a1d1c5a488e50193046c1518f4501924dea136c6c100161aea12ac6d32b420554327865703760d3428f424d867a0a2c96e883b209e3b1412695c515590936126834904da09547cd426d84da0a2c165824d005e2f942ed866f0db6210442387870e5e2c84156c31326760e040f5829d037d09b6126835722aa28c212acebb095909365c79475051619bc82341df856256e20c3c18702ad04160a3810483a728ac2b441798c2a12b47cd412392fa3faa08fc6d502a60d340dc40cf83a6048a063c0cf23ae1dc2018c29905720c6a00ac939057e0bd4ae781de8017047c0188011063a1b4c35186ad0d6e1ad412a8715018e0d5400a95a9069e05e469d800b0cca134c1368703049a0a94174825f03310a961a796b720d909b60dd82ad02ad0936a21826c80171a8c00886d304aa00c438a80c706aa0d3cad482eb09be53e40c0800a82f31fbc18a855e818f0c7418f95a9069e171c1529391049a07dc8368179018e067a0bcc15502f2002e1b7800b22cd0956008834f1f2a1adc008811f00621b4c35186ad0d6a0d5400a82550fde4ccc18ac35310710956ad486d306aa4e0ca868d3b04aa53e4044815684ab134c0dd825502ad096e310825a85cf170412d8b54855b37bc04442a58b8e4e440fb936920da23cc26d4291854a0122128c01704a1047e35b8031104d03c6289861a8063004418e83150e4200c406482ac8063047c35180110e0203c42db9271062a1c5c3518011023e1c04206854b2aaa00c41aa86b705ce218c1b785970522274c2148a11227a26f218ac6a30022047c01883550b7e0c7c35a914f10c62f7c19984ac823f004408f8315063e0c749c884db03ee25e218ac011003e005c0c4818f04a307dc3a8411f8062004418f85c70a320fdc3a68177010a047a018c0310b9609441268155023d084e5ab846701ef4684576403184261d9c35180110da6084c3719513002e003435a85b709aa03dc38a81f700624dc41a7927081ef004435182132a261b4c3718017001a135420986ad063e0c749c88d171a7603dcad4837084271a8c008831d06aa084c18a94f884271b4c064839105b2188410943918e2a0ab218ac6b5031e0f6435a8011031e19940c4906d09a6146435b84ad00564804ac683df062a0fecb0f8390862b0c7437b410d8d8e4ad2008c10d0021006600c8314859b006416642d980320b62079c01901e5077e00c81de841b006410641c580320712298c019282114be00c85748a5700646b9452580325b4a290c0192f05147600c97248447006411142ed80320bb228dc0192305145e00c96e68a270064abe450d803255c227ac0192ae513ce00c953689e3006499844eb80324772273c01923e1136600c86c489af00648f544d180324782266c0192311132e00c917e898f00648ae44b58032462a259c019110512be00c8886895b006439144a5803232da24dc0191319125600c8cd0891300644cc448580322cda241c01915a511f600c8b1e88eb006458944738032288a238c01916c5119e00c8c1488c70064503446180322a22229c0191395113e00c8cc08897006464d444780322e02221c01914d1110600c88da887b006446b443b803228ba21bc019171910ce00c8c76885f0064654442d80322af2214c019142d107e00c8b2888330064559440f803232f2205c01919890fb600c8af687d3006459f43e780322e5a1f2c01919010f8e00c89e087b7006452143d780322fb21dac01918550ebe00c8c348733006464643878032324a1bec01917590dd600c8cd686e70064647431b80322cea188c01919990bf600c8c368593006461d42c78032336214cc01917510a3e00c8c20851700646584287803232b213dc01919a509d600c899084df006452b425d80322b02118c0191365)) (q (ReplayFast.packedGroup 6 0x36e57a8469166903160088b1104822dfa05bc0b70e2e031408d8a20818b02dc05789df09020be205bc011149205cc96e8a2100ff20ec34383348093012403f8010809300440248beb21da21042a98b2702ae25cc1b6960919322ac422c80b6809300440188c990092330c2568f9b068a2ac42a08b26809300440188c9925ba21040248b2708b200440ab8bf5156202de0869385197501261b68156806318d40174011876e00c414c80c5089e0044143804900560bf418d80ff23a501260188299018a02dc16384ad1f3620fc1a7842c80630edc06280312c0a12b2018c0310636054c062844f00220a1c06d82c706c2542421690d5009102de0088287006202dc17e850709f20b1c1ef844e816f02dc16380110a2e031601884db076d00461db8031037a055406285910d0210b400881fb063503160de8171018906f60b5803104ea091c01582fd0c0a1b34b168285009206f4216905506360c4c188898f100609ea13ac03108ca0b1c0b8844f0a0249ac17e4171ad7e00c6018831a81ff1e6c3f09603009102de01583b6806300c41db80b72c0a0b1a05bc031076e0dcc05b828701fe113c1b5864b04c206f207fc373016e0a1c28280310d3206f42468048816f00c41db80b186921e9a018c37301620b1c14c8031089e05c4428884f22921f2c27f868f093609d4024910120a6096407f83b90622493c13d8209206a44441df8837016e1e720b8c2c7089e13fc8a88298806300c40de80b106e60edc163850905320d9c3478171085a14bc1439657009114be1b384e502aa138c056804905fa0c44b638259109d14262828509050e138c17e417186ce1fb434783670a5e2132018c0b105320b1c1b38031076e0dcc3478171089e565c143832f0a0a050486c884d2a4210b4297cdc3009105c605882c706e60a64024868f09fe0d9c37d88530e5a4102058c3b700560bf414c837301621c5c93197a304f502c62278373016212ac02440b182e2113c1db802b05fa0a641b9828708061a3c02488130bfa02c43ee827b07720964927831082e30edc01582fd06e6113c27e82990d9a00c434781552c3e012420b81bd08ae12acad181711fba0c4413d9487249d061e0b58186818703240618da08a1f1adc438450d84ba009c10d92cf02551386a07907f086111a62fe8b1c84a315bc252401f803e09421ccd385291e1a6cb18408f89ae09340e280eb08b2023c1bd887f1666359c66542c5870e0b14a85821e858b11d43449659109e1e3442b839902a6181c94a83492c0a10ac7498659058a15aca7e9094815302a45244105820a3602208c73518190fde01a8f9a87ab3e6c0c78fe687270d6c1b1837c86ff1adc7cd818f1ba10a6e03c839284031c847cd8201031e00b202bc7211ef63d141bf8eb303aa075c004805684031c847f341ff8bb6388c370407983fe162c28680790fea0edc2fc96e1036618742b692af005e07fc03c87f50b1614341db861d0ada4abc11883e319ca114a0ffc58b0a1a01e43fa83b70bf2039c2e8861a80f301e40ab864d0b1602bc1b740798f1e01e41fb81ff067210ea0ffc4f308a6162c1db84f709f211cc05984e103fe0f6c346841104664704073856d255e08c20ffc50b04020f5414d81ff08d2127c29792930f51138610290f107350fde3cc83e323a6114a03cc3f707c61fac3ef84290a1e12ac239807908764184b0181b3007a02ca03cc6930b160edc232893904621d1c03c81fb08a5134e332967887ef1fac1fb8473208210a21fbc3f708760c8c3ef84292c06118e70c80b287ef1fac28784a9064610a4255847308ca157cad292b106b64fa4a49836f1d050e563478774864b131427c820b83d23f8a0edd6db10a243620b3c3b7145a08ac52441618c2a03162568fea8167118c05995cd13f102ce2318a05016605cc2c58a08816728144fd89f908ae076c0ab84ab0b16282434381670416118c06287cb091e0ee40599745073a15243c88a0102c2280a105c20b08c5076e23189bb03b627441928a0904165912192c3f703b727e44dd846303b6281433696b310764024a9780af1411082e33689f883b727e41a389fb11fa2794231866d21da115c42087c5056e12a4bb7847903b628020b9c39501ba05cc1058325045627e2192c39501ba05cc10586f525ba08ac41d89bb2216402447883610a821a2486189d1134a1694baf940284171de44e0833d13fa1a2433686012c8a534c27089d682e70e5406e86f502e61de44e0833d0cda5914b5289d7085628b20b9c20b072a05cc19284d313a626f47698347109a1ca437a8a1526de57144d344d38d0a134a105c20b072905ce1ca86f5138e284c1b085410d1219b44d7963f2c8a290427681731b2627c2269c4d325b913862ed869913d50e560ab85510a9a20ec80483951a165d621cac1570aa20e5437a84e10aa712b41a48f9a89c3153441d900909c2153441d900909f644d4bad9145138d15460ab83950a9a20ec80488410f1a0c8c37a855120524b349d1855306c24facbad8ed32dae05ac5018c411349154e41d900910861efc3da86f5137a39944dd89b9226a18049e596af138e0ee4927806e8aa3057c1ca454da5ba200450892a5183653ac4d34395872a213439492dd1b510e560ab854d0dea517486483948a9b055c1b190f32dae15341b489d08a9b11941008663138d) (q (ReplayFast.packedGroup 6 0x420dfc1bf0021029e0538010891b18542984487a04e0042027c04f00210f3e30a83ce805300a4008446991fa00421a3c3470021113ebb18010885710ac008442d8c2a14aa212c6150ca900ae015801088431f5c0084215842a00421f5c3eb00211076703801087f31e0400843df99ce00421e6cb6f00210efe5aa8010877b1f4c00843b78efe0042170c2e100210e9e25b8010874753ac00843978ec6004208bc117002106d60da8010872b1d4c008438b8bd600421bcce3f00210dce3958010845f08bc008436d8b060042029c05300210dae66d801086cf0f340084009801200421a1c79100210cd6921801086375c74008431797260042188c69100210c26ac1801085fb5c0c00842f98c2a13d2174ccf900210b96a81801085c7162c00842db99de0042163c90300210b061d3801085534f8c00842a18c2a4be214fd14500210a667be8010852315240084287a286004213dc707002109d68d7801084d315ec00842678b12004212ac615095908a62bf8010840f1c5400841fb8e4200420dec6250021062e3118010830f1884008417f8c1600420b8c609002105ae303801082d3178c00841678bc200420acc5dd002105462ca80108297164c008413785520042092c62f002100ee326803b06dd02be1d1841c806313ec0c54025806202bc3498349005e026c88789390a5a4dc41038024823b0044151811d002217e42bb411d8dea581414d411b8aee0a6a07fc1e91fcd036eae2802e818b0acc1c540b789de0b6a056c69f058102a61a38136814f178c0bf407b8e2e1472028c6d1024901162ec811c807b0d8466e402b84ce1ff2008c03d00a200ac00881cf097200b428f403d80f600f46368c43002209fc022407b80a201ec01e837880f701ec02840a185720e5203dc07b005600f47cd834f06922a4c5b880a1026e310a050c0110cde011401e9711160901ee03d802b0e2e1454050803d18da0044022850721d200440a981cf0d3245541a4950b15ca0d5c0ce8a7b0a7603a4337878903bd02860158717008a13140b3407b805600f450a803d16e20b8c022807b06ba5d2203dc04500221804283803d109a0d7480f88d30282151ca908a928057014403d803d050200f400880450056301427c960516e214e48a691d3160901ee022803d00220a0463684fb160a0c5442690fc80b30544050947e808b02a401e8c430022029c022832302d6016401e805112e605a4636975b109a1ca44008c5f00f6134c9a2407b807a301405480591a7235bc632404580a202dc0538059007a00440aa8b71008a0e5c2728c6d015a1a94b224045857200f41ac80110d8e01ec015961f180a01141ff824704e218142ed8424816f016401e801116e22a4c1ac8888815300f419e805901ba02dc2568f9b069200f4636801116e248ec05440b780a2004401e8931126a00ac4b98c0505222dc489e91d30f3245244018c65052a0fe4888898f053e0a841de8317263502a61848a92814f00f419e4059807a2c12028c03d142901260aa82e4807b0124008866d007a09044e44049807a004402880a704d20124053803d002219b436e883b209e142c25680111f360164a3a80da814f00ac028801100924b7441d910b014e02a458e40a780220cac01e4051802200f4028802b0cda587c120801115ea07fc572405180a20124285807b895a0c3a028c0110cda1b7401e80511076413c053405186d2004201ec03d028201ec028822913bd014603d8051007a004433686dd10861efc3da897300562d84302816b098a00440a5961f0ed20ba43a285db23c60ffc893842080f7014400880490cda01ec4ef8b8b00561b745b096f3107501ee0289605007a050400880490cda28b460d8459108220ec885842701660d246b5938f00f654244d8407b9392004436392fb27aa2904b2d8a2080a30044024850b0cda12b436e8f9b1076402403d834900a102a622c842715e901460248b8b175613ec028407b802219b436e883b201205ac02880490a16154a028d759175500f603d803d02d6014203dd74f007b0044024866d00f61164054803d018a116400880490a1619b436e883b2216109c05b84ad1fcd02de008866d0d8e00ac1b6938518662bd46b3835f150e0d0c7c3403d802201ec84f80490a16277c01e89f2815301ec00880490a1607a405b89df007b306c41d910b25a6061c01e80a8816f01ec22c8011009219b405b80c58dba20ec88592d3084e13ec5b0802b175502de024850b016d01ee024850b145a2e2c03d80b784c207a203dc0110cda1b7441d900900f632bc87e8b1c80f728b41b684871f59012602480b7018a01ea06dc34f157d01ee0e7807b09ca138cb3a95a104aa11541ab80db02b2148a06dc0110cda4b7441d900901b6304c3898b1081b7004434390d3222a4cb457a82b902d501ee00880db039e01ec07f811b02b22eac3aa81371921046e008866d0456590cb2292dd16c22dfc41d839f0c8503fe0088ad106d22cf203dc01101b6073c03d8b3d0456590c96e8af5162220ec1cf900906c643cc59a407b82a6036c0e7835f002254241a49295055e196407f815900f62afc18e8005062600b426083211ea903fe344892a81b700443368caf163a59145c5869911a22f82062c0b7015e0e5c38b83070952498c01580110cda1ffc06280db0eaa2e2c5b085fd09d9) (ReplayFast.packedGroup 6 0x4ae48b3850b04aa00ca0afd13100cd055e24f83f300120e6412a411b839e0052073d50b0029034641795408167581400a409f86ae4554279409785123e6a03fc15503d101460dd8014809f06dc00a403b85b23e6a016c153002900962fa94f10c35006613492ae802b00ec03f8015003200b44ea401980a2013c29b401580fe014402780150462009400c820102ae00ec4f18a19144a4b7425588410f8a5d141ce815f052228fcbb792db13ed01fe027801902e62734027801902e6009450c92dd108e1cbc4208787002a26d401d89e304620d7c1564051809e0054118802500321534420878700fe26d4028805303d64cec4e6407f80320094100854d10764024027817326465d62028c04f002a0644126404f804a0b8a026c16d0f161ca495240258032174cae58231002b00ec012804f003201fc4ed880110861fd400a8dcd0241005600c803b004a01fc4ed880110861fd402785d32aa2006401d802500fe276c40088450e5a20ec88588430fea1efc02689e30d26013c42d885d0cf615b42b784ed0c1a539caa6809702ae00541368df113ae0ec40c280510165005633d804f0076009402689e309da1834a73954d012e055c422872d1076442c42187f50f7e216c42e801500320004068966b030a275a04bc71711ca158a03fc03b004a26dcac7803b004a01fc70884ec80ff08cc027404d8076009402689d50d0e1bd4027801913a619b4a2e963e809f00ec01282e313c60064016817313a900b603f801900764b744e94025868a3e5400ac0972b5200640278097005a009433d83451f3615340b98a1905b21a5c320883b049a11640a080152216027c2644025857e19ec34d80c3004a34ac1064097805a00ec04b80e709da183419940e7812e1bd41b785ff22ce05c4151811a812f00ec00c817313c5013e01680e7061d00b600c804f034605f42778097068a3e6c28c802c812f00ec00c89d7012e04820bec1a3009e0b2c01d801902ae05f44ea89d7062a1fa4025854d13a6210441d866d0f8a442c793942d1026031e20380c682fb0d147cd81e9004a4b340be81770a1e17120d1c04f09ca13a40ab81a3099e54220d1c0190a9a2114396803b13aa41044e9404f809e068c0c7817703123e6c0d9800b101d06ce02781a3031e3e6c28c81e8809f00ec27484ef02ae4c8cbc38025804a013a0d1c34f1f36068c38b815703d200ec00c95a913aa04844e9854d0cda12ac420976f0f8a276cb0c9744834700ec0d195a909ca275443089e2834700640169322809b05cc00c403b84fa00ec00c89a1009a27342c68173137d013601d89a100320134af8936e809b0c8c1038806807706cc1918019059619ec13e89bd05361b4436e884110761f143e5910b0076270413889bf2e3602cc308804d02d222040ab913f24223c9c18181c3137203a41a786830136068a138c27d137a00ec4e08459003206cc14d86dd1076442c19183a102ae109c231403b803206cc13e829b0dba20ec827867b007626fc69582af04e100ee01d8157003206cc13e86dd10821f144de9745073a4a44037922126c226e201dc03b053709f44e68369003109f600c81b3048108c600c866d1b3106ce00c8231036618e4319832328ba53c43344231803219b4337866b137a28444d383171c22397c50941b3803219b450c40e7803205cc19640798d0a2242017c20504f5006614d84530d1201e41b0827d0032039c29382a7085219c41698473005e06cc118843b059a595a118c2f50032039c214845304fa0b4c239845705a21abc11842f588a609f400c80e70a4e0a9c214867105a611cc01781b308ae0b441888230805f115c36a829b06c21a243648167005e214442791490f9620a42348157095613fc854849307720c141a183db1a6220ac059856d02fe10240da8d0508990b4e21482a704fa1b5422982d30cf60afc19a802f109a1f6c1bb81570d2e1fbc17a843b05b6580c0594377854e11a419ac2a7068e06cc13e82d30852114c188c29b06c201e40ab90e7082a10ea169c4290032039c13e845305360d8411882d108aa116421d955f02ae4a1cb2f81b301661764aeb90a52dad0b4614d86890d9234bc426802e854f10a4229801901ce0a6c3448361218a213436482a7046234bc158884f10a21ed4293827d1a1e115c21d84732746597c0d996af01650a9e13e807906ee49ca017d0fd0535006615383e304fa412c11885e9049e1b5403c845305360d84344802f105e29440d9831101661804861884f0f1a05b4168940908760064b2b842885a30a6c229868906c201e430090c310a21efc13e81570a024f2c1dc92ef0736196419a42a780f20a6c229868906c2431442a872f109e1e1c13e904b04620ac418985f50e6e0f8c2f48f9b22c20e0c12a829d054e142ca8081eb05a60b4433a908c87c70d2413ec45307c60ae413e829a83fb08140fe411d829a0c4c09540c38c2a0472012c6150049015e30a80c28023015c00842018402004205fc0bf00210b16162801084b7096c00840c98c2a0322173c2e70021005600a8010836306c400840e181c20042155c2ab00210bae1758010855b0ab400844f5a64200420f8c61503e10b6630a82d8806700cc00844b790f60042256ce7300210ade15b80108443088400841e383c600420ecc1d90021083610680108937189c008426b84d6)))) (q (q (ReplayFast.packedGroup 6 0x25e33484ec80db054c1a4882f2a1655040ce403186c600c202ec6f7182d013e1a7809b0bde011c296867b0da218342b2958d281e0fc42188d5f20f604b478786f7049101161a78178805b100c1dd40038006142c0008179000200141be85d5069e42cc12e40038002102c0018014801f207c8ed400380020df411183e9000a005c14584010d9a175412382a3101a0dd4001838708ba074422884950a4e19c479780a0800701ec0544001801e000c00083e707ca107c00a81b7076a0a042fb97a30546103c40184a501e2096440d4001800600040168447002a06dc238802309565a6a016c02d0006000400285d5002a06dc0aa8417009e033c1ff804509fa0172022c5f7000a0ffc36685d5006e091c859804505da560405c404f800a17546cb804f08ce0ffc9df404f8d9a0014b4d83ed003a0ae43478457012e568cac080e4805b003c016844b000610cc027820a80bb368c9df404f809e1482016c00f000600b402e850309ee00540db83b480bb0f9427c804f08cd00b6105800f8006000403640038722003c0278003000a017401683e680bb003c0278003000a01742ea93bf03d2367204bd50508c101761ff8401051d00b6220843d086e03cc1124003aa96002c00a81552cea39d47a88003032e06540c780d71ba6049c3a08e90801f00b420f8483002a1d1c09a80050baa1b3402e870305f20fb41ff8247277e003c29384852a9e01ba02ec6cd002a04d400285d5270a0be41f6848507fe091c007402d862600b420c83e7002a0a041ac86cd000a17540db83b5048e0a8c2fc83ff20aa20342528e11081d00b618980050baa00540db802d03d236747f180f30ab24efc1ff828e805b1a6c1429699088616fc12382a31cbe0d9410b4005802a001401681f905c6001401681f92c0a048402e812b023a455a02ec05d000a00b40fc81b703c20f5c04b8341050a0c940ad4097805a01741eb800503f2025c00a81b703c213f424080011fba12ac1a54097805a001417181f880bb00b400281f9030a0052016c02d002e02c4090834900ba001404b8a7f0cde00b4058812102f24a94bcf835702362ba204bc0b1024256a4016c02d000a025c0588349024100b602e80052bb601740028ae900ba00145f78115108e1cbc41d910b10821e343c38be501a20d040168a7f0cde0c4c0ef8015070204f45dd84272c0618f43bd92f0827b02c409082a3014d00b60588121005a1902068c05d000a2fbc5f280b111f623fc41d910b285e204c202840701a20aec15e40d18d1e01740028bef17ca13dc2cd834a81630174002834b25ba20ec82791d315d1017681b82e2800b005400283390279001609e950b00ba213439480b1000a1b7400286370cde293c539849914d902c637a813d016210aa05dc65901a20c7202ec14d06ae02c497190fd21e602ec5718341053e0d1c02e414da2aa04f2058c3630696053400a80050cda04f40d180b1033d068e002866d09f6141428383412d4a0e2456f8ae30a262b5a0cfc0052d4a2b720a6c1a7000904f609083690009045696e834a817713fc2828adf002e2b72002c0bb01ce02ec090800511d20532002c00507ae13ec27f819e817704ac05d814d06c21a24b20884f0f1a470442b8205022902ee00286f502f205342fa834f0256028e1519160800b0534002834109b60052002c361002a005c0ad800502a606ec15c8120800b001400a801702b6073c1b0868903c206ccb644005802a005c0ad85052eb604f42fa8005034604aa002c31305620d8434386c92a5e1cdc42680fd002a005c0e7815b08ba06cc69780bb000a06ec0dc80a305de08e20ddc14102a60cbc09041b3812a0d0442687db2e3607820d1c34b109a409442887f5109e05341b08689069e542409082b904b244eca7880bb04864eb208ac27b0229067e1a0815b0d2e06461a98014830b09cc171417d872e0f320bac257077d00ce1b89383006505ce1b582b482e35a6400a416d84ca0bc20afc67b0da634ec86f4157881a17bc0ba41458b9616e4b4885c8827b07ec690837282370c4c42088470f0e1cbc99d838103d60a74172411983aa075c15b82ef001204dc09240ddaaaa51cc26e40178236005a055d4870a664e9a00bc0dd0ad2005c272813d023200540aa81b91aae02ac0cf819b00b60d3c0e9413d802a568432b86d309ca147c327834c8233138c00a40e38e520c5496e833c819f007425584668193094420740c18bee559430e859f0ada5dd421f406d860e005202fc169055100ee0cc913101c500ce7d68051002a070406086970076063c0c681cb1f3600cc0a2849f0c92055c9998a6503d201b412a805f05fa06d411d8d1a80bf059c02f820f04f501b6b2e9385291e16c402f403380a200540e08fad031e063406080332cba0324171403380a200540e080c10fe60dfc0198fad0076063c0c48f9b031a120412a8f891cf238ac72d8dd702324c0403693511d9a131411a822d03d2045c17f8df480af10841f5403b8a32033a019c01500a23eb40c68033006a070401d965d00ae0b8a01dcfad0a1601440e6803309761bdc0c68189006a0dfc09e84811f1239e47158e5b1bae00ec08c930100da00247669351046a08b426284f909f60bfc0f481b515f100ce98a8649093e142c7d680510fde07a40c7818d002a07040e581cd047e055c532815f07de) (q (ReplayFast.packedGroup 6 0x114014c155005101ce01d8370808b011400a8069002e00ec1c981e906e23eb2034c001022e01a41488053075a4384088807280db3d9c131806d004101ce000805304ea02941fc809b04c601b60a7819880d31024000816702fe0de4437809b09c1013e13a82c701220412022c00103c607ec0818014807f1adc7f3804f06fe04fc00080450d72126c0928fe703c60a4c1b5803f0d4e12dc0f4803b04760c840af8014809f065c7cd4045807e000409f86b9024a0dac11d803b1fce06040f184b720ae01fc6f684111fd500fe3538001027e0fd4261846905d6584201dc00105c5009634a91c704f5005e0008349002e0b8c0fd8119017e038400a815325de02ec0ce40178166000406d801525de009401f80a72a16054c12783490556005c0b2803b1aae06e467e945b046e06fa00bc665008a06fc00b95c304ce02b2022c6590ca2029c1278349055605a436a81bd030e04dc67a95c30fe6047a01fc349014e542c01f81370dda03344be802d83d23e82012c01525de542c1a48025007e1bb40ae402580020054053815302d24bbc32c950b074e4d046ab865101b606e41278349055647641db801783d201b2009c4bf056d00060008014800719e45324001809e000481b80130816005ca85834f00060284ac8401780d20004009804f206e102c00b824d08b2135c151848d1e8a09740e28675004a0df400182b3266e3e6c1648263002e135c05490e32a8a0e1c2b683b306e9009612e826108a20fa46b383748027013c0349037012a004ca85826108320014137801704361164424821f093203c42304013812a17d4151804f000240dc0228073083212bc2598443043e005c1ae8687043643142828851109e215428687bf0fea1f2c3979337004a100c0168385070202d4009821d206901ce02282a3009e01a481b807306ba02141f28687218a213c0458849000a14b42528259083d022e027903707ca1a1c86288510fea0a8c00082551e8a112c94480050baa5bb40f9808b0ada49ac64b87c91e1e373a042c35d002e021421980a30d0e431442785d503e615b4957809d04b211f2042c1cf002e0d7405b9337000a212404285d5069e2144427884d0f6a1fd43e287db19be55842b68141255e0b5405c40b7802e131c6cd80a3800a5484050c14f016d01ce2fa83e7088e005c22b843700e61414424884d000a1f6ca9093370282559c238404589b6013c81b80950002011420c409f89b220fa04ac0a1009e01a481b841f002e11f404a809f0d3200146cd88490a0e11d407883ec812b107c0e784831d1e025423a40a18bea028a04ec4a5002e044a045c3b5002e0a3a042c5f52a5e11f48e1847480e710dc8e18446809f00042858255009e0c8c1ad875e80d720fc10f4055a5120012027c0010a1609541518f451e1e0a8402781532a164bbc1a4882f084a03ec32886590a6a05743ac8198809f00042858255054617e481b806906fa0e4c0278059086e4a2402a800508265b841ee847080b311641d4404f87fa015421b8403009d01560aa9015174a111a027c5ad080213ec00292e3013621443c1829700d637aa000c069206e030c00081b72c3e013c23884370bee09cc1f380f32c061f7c3c187bf0fea0a8c82480c1090613b41af92ac809f01a481b80c30002587c34986d10bde026c02c804f00e60a8c123835b00aa044c29385d1216655949df821b1036206440b83fd069e011c812877d08fa397448a82590ff60274217843302821834a0f8219010a0f4c00640558bee580c20184f9048a1f7c2e887830f7e1fd402a843f0c3a03042aa808a80e70164027903701860004034852d054617dc06180012c3e01cc10d9603080613e43ef87830f7e1fd402a843f0c3a03042aa821680e7030c000961f28ea33943cd87e12c0611f2027d037018600040c282a3009e14b40678418809f40dc06180012c3e061412380590896100c2fb869309ce129429385d12cf608f43cc881728ea554420c856d009e032202cc069206e030c000961f036e0a3c22c809b0bde1a4c273842d048e0d6c068867b0a5a0d3c02383ed01ca245429385d10ce20ebc3068e2d283e028423384df1a3a0f4c161851100e601641e740d1836e118467283ec819716942d682b306ba032c193402588c211c41ae82b30049033e1f38ce5083d01a60349037019e009c00e80d70046030c0e88261000a020c6058b4c819f40dc0348027019e034401b80ef01e33d9c0a992950d2e12e419b40d1a06e06dc0e880cf002e0cf42fa91c3109a1f6c2788505266e464c00240cf836e0954140903700d2009c06780d101df008c06bc2a319ca020a068c1b703a20984b2f8363000a03bc19e40cf806e0a040db81d109fe3faa034d037019e00747b3834f00d20cf40aa952524d618ec814858708da07dca8782d7003e0a940f896a720b501a681b950b0046033c00e81b703a20d740688281266e001420085d5039e06dc0e8950b00461b3406b901300d200e4428839f2d2600da06bd50b048e008a034c0050baa17d4809967b007201a43079291111e4aba068c34f0a1605e2067d0372a16008c068833d0806033c000852d00d2149c2e893be819f0cf4201802301060744a9785070d1221443fa80cf0a5a01a429385d103b5034681b950b002e4a241408001000614040b040cf969a0012058c669282d) (ReplayFast.packedGroup 6 0x13841bc4065800205fc0298291090e0eac1328f67077a0fe407a806c80bf00040b3801902fe0c2413a81471a2a121a01dc00100c2018c00c817f0dee0454184803b090d011e03180610dee0052012c00f026e045494691990129003e00080470182003c1d1801f0049011e000800f02d6553a012c0bf019a0c4c4c780c2801f003c00fc339002d003e0008025003e01d406680bf0626040c067812700160244007811101820d0ca0780731eb5003e000801f017e030c03a802503f600640678127008e032434b8103000e033418986730562041407d800f08b6017c06291ff01da1e5c82787870f1a1e8499d8ed7070607bc10281c704f60c3400a815508ca03f490f83e1106a129a02fc2470185003e3668d2f19da003c3d1879701be47fc1258328808f033408185270d1e16ba012c01f0186033405f83130002017c066898f0181007e000802500f6040c06780cd01ce030c03a8073003e011c032829d211e09ec14a80c080cb00041a780cd04ee480413d80c104123be2023c34f013600141d2804700ca07a40c6800b02da3eea032c00101360d3c0b48d7f1f4e51ccaaa93b92c220d4412d82e72b860b7413c404783263e1a00fc001069e05a4023801f03263eb2012c00101ce0d3c33d8169004a543c0f282a92f0100960008073019a01d401282151e0a030202bc41302e100ce9358014804319ac33780b280370ee41a1400d802e01cc0e781e9001a005c0bb8001003609d40d58032803700040e581cd0012003420d801702ee063c0c681cf003600cc08d853f00ae3e2470080710e75006e006800103960734004818f031a01dc006869700ca073c00b800102ee00cc29f810b00361bb40e581cd0012000c010406580020d9c11786f68043005c0e780190236023c7d7812b06d213aa00dc001031205dc0c7818d1bfe1bdc1608367042251fca878020801b00040c7818d039e07340e58009001a0f34000801b06f20bf420e8d1b0d2a08ba00dc019028e00040b3804f030e33d2006c00103960734004818f031a0f340e7800104ea046402781770382072c0e680090032051c00b8189031e0634006817d000201941d682c10632465400d8203212a046c71b8e7d1ebe3b540ee8f02801b0dfc00681c90f5a079c2374077897605f203ac4cb023e030a006c00d02ee06340e48001056e04ec8a780190d5a1a8c00581470dda34ec49c8077079601d203bc0190002051c0c5818719ea01cc0e04075883a07a2006c1c900020adc00c86ad0d4601dc0a181470cce0594141855b05be13d42278075078a003203bc1c902ca072400082b70276453c0c5818700321a8c0a384a1093a0a0c06c81a5078e01dc0d0414380020adc00c800b0a16046400b807302363eda028c1c70e71013e00c83d500a2305a01dc03b009d050601d88ae806700ec019413f807614f209ec03b0589023e01d808e827300ecaea413780760932098c03b026104d601d837a826700ec19f412b80760522093c03b038903ae01d80ea800f00ec003412580760bca091c03b21bd048601d8422823f00ec111411d8076395208dc03b2705046601d897c822f00ec99a41158076286a088c03b0969041601d8142820700ec24a40fb80761222079c03b161103c601d894081df00ec5c140e180762a8206dc03b15f1035e01d8b6481a300ec58a40cf80760742066c03b07d1032601d8386818700ec1be40c180760dd205fc03b04b902ee01d8a6a816f00ec5d040b580763222059c03b156d02b601d8cca815300ec54b40a78076318a051c03b16e9028601d8c08812b00ec62340518076014409180511fce000425d8035097a07a404d8397012901461fb803b000200540aa83d520ae00fc0b98009026604e4b78805108ee0f0a04acda103b102461ce83a526c20012042c4552ed643b42b68841262e4e9a00cc085067200ec0008085012a024400a80a302d60554b1d8019173202840538cb9000a19ac01481ff18590066301816b02aa0da405380050bb602a443394d314c619ac00c8b9081531a2456540a789d2055a051c03b197e028c1b484ec814700ec65f83630c06028c861884f10aa1e1c3979723155e2c942b982ac814700ec65f86891649028601d800102d600640b18ab502de0012048c03b012a02140488465002a58b49358005050202841ab979f2c75028619c803b0bb614a433690ed21ea20ec5cc96a3185902460488085013b000401480148123005401d80950d8e0214000809d2c7602440508b9919062ad415994750f2e1b0c14040a18d0a17fc861884d0e524b741404091813a028444f82810cda028cb22809081470e8c5c840a1807602745cc8c83185a5e8c595409d807617fc294809d067618d4bc48357000a090c14085db0cda0c2c87a8c2c813b00ec0aa86c72cf2406c13082af06ae00142ed82810ae61b6c87a884119061b0c55a4095810a025419c83e6812b00ec04a408b82d205fc14c828700120882042c03b010a022c04ac40b1cae107a045c36900760a0433682411655021601d80850002005c5cc963b170a0f9c301828100765cdc96e822b096220ec14f838e810b0214045801716f22e1413f83e6811702141b4808a81230e8c037408b87ca146c34390d9048e2134812913b083d0216140803b0816320c00b8b990eaa2caa03fc5db10fe4b12022c001002a))) (q (ReplayFast.packedGroup 6 0x1bc00c80070686113c007800d095602e48d08b7a801b001c03786890032013c00680e4809f11fc00c404bab5201ca01ec00102a24df46f8403ba7d20004274840d0006002c23581b1006b2364aa993a680570004133829108d656249d3401b80020e8a007c0070032140427f84d116ae30441ad866d225d0026235846d24ca122c27480930335001e00a80010012003c00c802b0cda4b7442087c50f9600d406884ab08ae3c9cba2839d052201bc9108005000e0b2c080801b2c3e04c200dc0010926124400d8120800f001c0488136806b0004007802b25ba211c39788410f0e19b400480350076054c1af803d055a038201ec00106be003c00c92dd10821f1433684572e8a1a3c1ce8291007a0abc94a403d80021e3400786c71052247c08e80b32ade09ea01dc001001e006496e88410f8a20ec33686c700761d5422b974501763aac1ce8291016d00ee82780e128ea03ba01ac00f005619b4004803501ce09040774035801e1d5434780e70002000c00c800f25ba21043e2866d2e8a0e741488f2701d2115c16588450e5a20ec88580b72442247c00282af006a006409b8117102650bc02580c6806b0004369800b09d2103417b83df2aae097a015c00901e602540158001001e00d433583a3014d00d6079800f01ce0904051402b80021a3c078800f0d8e00640a080a9056200ac0ef933b03d6014c07580a7026e175c40081ef108621043da8805251200a422f800501420ffc27e80af00a220f2015c0a9001e1e1c42092a4801300040078003005604dc01d8015001212a435b8035007a03cc027814101d602a436e8d2500a5013e0008003001e00ac09b803b002a002425486b7006a00f407986970b76028c1d1913d014d00f6000829f001e1b1c33692dd08b221043e2847908f60e740748961052200f403780ad021a4aa454e8134807b000400780072236035400280a504e900ee00f800f003200ac09b803b09f2013c079803d0145013e17d8018807b0f04007403b801e028406d832b01ad00ae00080030d2e002c232801502aa58b493585a32d3200142db85cb003e00ac1488081027d00ae00792f31076413c01580db23a6035a015c00f25e6211c39788410f0e210c3da85db0282401c043802b2d5e03cc051808d015100ae05b806f011a02ca006c5db092d000e0278015000200a40278003003200340188001001a05fc001801727b60cf496e883b201243cc015834306da524c1c5800503d23f2c1d28b87234201ba015c6631635000e0278003000200640068f9b006a05fc09b801500d200148cc802b071602d2015c8011076442c88d812480070004001808a801b003401d80fe801b005400684a90002059c00c804f06360a1c0a8805c801b0054015804f001a00ec00c8001001e017c27d821b08fa005c21b803d01163e6c0e181091fce060c091405f80023fcc25e808a805700ac006803b001e006410f843308ea0b3c01b405b907e009a02bc83f0435011e00780590df2032c2304043801e11c421b838d004500ae0078363000200ec027802b000a10240bf800f003213fc343800d0df6213c42687cb204a010c22e848f07721122021c001043636b416d8243049e47fc21b402b80760064007802d0c96003410d802b086e3a3c19e402b8076005a006c00d009e00046d6834f0116016c18f893300563a72006c015009e00ec006800f003210e402380571f7206a40d681af1d0a3fd47378e1309fe5bf4021854e80af003c1ab835d17ea10da023c4fb1fe900ee04e804e8073347cba2867508c100b61b1800e8043000401086b5029605440de834f002a1bdc3bb4021800200b4007813704ce008436e883b209e001c09a801728ea02da016c001005a00e435a822904ce06f42b68017069e0b5c4998047067a4b74421883b0fee402401d866300dd011e1a7893305ae005c089842f086e17ec342835d218621443fb833d007700048568671000a026cb7d812d096e07ac1ce8542805b000401c86b5037a0d3c01693890eee003400a402d80020d3c0fd801909f600b201cc00104ce08a401d81fb003213ec00b854b008e085c27680cb06ba016401c4047800207ec00c82290ada099c01d80170a96011c00c80170a964aac2414047800215b40fd801909f644d4426902528ea4aac137403b86c6005c012842f043601e421b402580760094879889f0b4221345528edb170d00ee64f85d7012d009634285fb29a6227c98840098002000c02b829f0d2e00ec023849f0792017c0048067004a37c41138291011d011e01d804700bf073400a4047800200ec29f82750d2e5ca493382910006015c14f800900ce37c4047403b80ae0194000800303d20b8401282670012526c04c82fc804b00041bc83c900060e5c0da4003804a015c000802500c600ec0028047027604bc02f806104ce000a030d40f22be128a02fc001072a063417e4047804a006401d80050002059c34b817f06f209d40a38107088a01f440e825300e6046c044403b8032106c0f480470f5100960308063003200ec002805f00da1bdc012406d8076017c0f480658f52006202fc00100c61b4c209801524d6193c332865704da08a48fd844e80b70c7c07c834f05e100ee000805b02fe059c204803b0da6587c27495fd05d2097c02981448077000401d806100be01940b380630136) (q (ReplayFast.packedGroup 5 0x6c23085010869006e00385ab003621444269025064e1684b6d401b8002001c00c96d721e60fb41d7831303fa09ea00bc00706d2001c00c80170062006c0958b590c02038c42697568037000400b8019000e00c4530800902fe0a7c276801b000a10241b1814704d6009200dc00706c64ef200bc001002a002434b800700321194b16926b000a4bcc421883b0f7e402400b8a5d158a01340178662802f14043008041279612a41dc93d0801b001c01880188013006c004800d000a4bcc41d90090bb6001cbac80170161006e00680050012001c00c801b08660f4401b401b801a00140048007003200a400d833c8053001c004801907b200340f480050956347c014828f008a3fba014c0070032006e1b1864a801b001c1b18009003604647d7800d00e5006e000816701365874204817f0032051c1bc826b281d003600b800980aa00342ed8009000e0d8c983803d21fa2bea006c009006e0034ad48007003213fc0048023001f23a4041400d8672001c00c84ff0012016c01140098002000c005800f08d6002401a801526c200a4002800100560024007846b001a000c00580070156006c1a18033267a0142015c4d3001d0026000800f0cae193c006800300161b4c148802b027e0eb4694936b077a0022007c015000200e4029804b02b20034003801924d65d341fd8005001e2214426872921da00ec68f806b088d00e6000805300960a441ce800d000e0064943800529260d0c99e801524d65904427884d0f8a1ca487680390279014e1b1800680a3003c03f803a809700340038339002a49acba68005003600cc01d90ed1076402401e8c0f0b662bb201ed3b5003100ee23884671d1e1182019c0191a3e5b5c428884d0f6a1ca4b5790ed0171006e003801900ea19b41468e86801b0004001800b0da6012c00682bf027221b43548174801b012c0198019000e003428084ff09a203dcbb9400d80021b4c025867b001a1a5413d8667007a4902006c6d30096006c01d80050cf6001c364933d001a19c42ec83a500a207ac0298667055e017413684a9009e568c22b821280bb00040018007003600ec002804b267a19c42ec83a500a207ac00581bd1231014e0028003001619649d782f70eda05ec06e88c480a307d42a28075226e1492025c04b0002006c01d947308d6195c00280030016172c209835509aa48ac0558343001e3f24006c019000e003425580b9017a303a025c001003600eca3980050cf6000c00595a90096014c1a1844f00a2003c33883a5010a01d47d44053800211ac32b800300161b4c055805304520f2c9d3936b069a451c00a4053a9322d7c9d340518002) (ReplayFast.packedGroup 4 0x8003068e000c00080050026001c01f81e3072e0042003c00300020ada002c0030982000400181d50959000e00f8003002a003c00480050092002c0038019001a0cf496e883b20125b5c577400d801a002a007c009000a01240058007003200c4099400b8016000e00280030012043c007801500020e8c1a786971ece0cc435b961112660c02007c0010746026c17e940f06f1002e00280090d2e064400384d9003201d4021800f003201d400380050086002cb6b884d0fb61364b0188e908f9002e000800700320a3c1f6801d2d4219c41d180e4800b001c00d835d0036002c00b80070032001426c80210046011c01340238016005c002801b013e001a010c0070016005c00284d900ae006a002c0010036000c0058021002e0024003829f000a086c03c842e800b00040038603003213ec88488510f06008c01390e7000a06d498982748047006400384fb107d006e0008019002e002c21b80070036005c016401b89f6110c220843d001242dc3f08043053e13b4011868500b219d496980d303d9002e00b801500121204003800300321314005846502aa5a64935807507fa006c221848308e21a2418982b10a0218040278e7720161cdc80181292df9006e0038019099a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35858 : (runProg 6 (evenMask 217) (s35858,get4 s35858 0) p35858).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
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
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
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
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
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
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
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
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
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
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h30 h32 h40 h46 h64 h78 h86 h87 h91 h96 h104 h106 h111 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35858 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3789,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 Z908 86),(R Z5006 u15 15),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u53 Z1879 53),(R Z5709 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2820 53),(R Z6992 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4298,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u86 Z1128 86),Z5365,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2189,Z5800,Z2189,Z2189⟩,⟨(R u121 Z2981 121),(R (R Z7386 u40 40) u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z514 u15 15),Z4512,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1347,(R (R Z5467 u91 91) u106 106),Z1347,Z1347⟩,⟨Z2409,(R Z6154 u46 46),Z2409,Z2409⟩,⟨Z3244,(R (R Z7599 u40 40) u104 104),Z3244,Z3244⟩⟩,⟨⟨(R u78 Z687 78),Z4696,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5557,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2698,(R Z6592 u111 111),Z2698,Z2698⟩,⟨Z3539,(R Z7734 u30 30),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3831,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z982 4),(R Z5025 u15 15),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z1948 u40 40) u46 46),Z5730,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨Z2894,Z7077,Z2894,Z2894⟩⟩,⟨⟨Z309,(R Z4350 u91 91),Z309,Z309⟩,⟨(R u32 (R u23 Z1190 23) 32),Z5389,(R u32 (R u23 Z1190 23) 32),(R u32 (R u23 Z1190 23) 32)⟩,⟨(R Z2238 u111 111),Z5824,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u124 Z3084 124),Z7456,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4560 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5487 u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2503 u111 111),Z6318,(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨(R u124 Z3307 124),(R Z7642 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4937 u15 15) u91 91),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1718,Z5576,Z1718,Z1718⟩,⟨(R u53 Z2725 53),(R (R (R Z6660 u40 40) u46 46) u104 104),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3614,(R (R (R Z7763 u30 30) u46 46) u111 111),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3876,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1018,(R Z5047 u15 15),Z1018,Z1018⟩,⟨(R Z2000 u40 40),(R Z5756 u106 106),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u57 Z2926 57),(R (R (R Z7162 u40 40) u64 64) u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4386,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1270 121),Z5417,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u124 Z2287 124),Z5848,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3102 124),Z7510,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z599,(R Z4587 u106 106),Z599,Z599⟩,⟨Z1499,Z5521,Z1499,Z1499⟩,⟨Z2582,Z6414,Z2582,Z2582⟩,⟨Z3373,(R (R (R Z7675 u40 40) u104 104) u111 111),Z3373,Z3373⟩⟩,⟨⟨(R Z757 u111 111),(R (R Z4958 u15 15) u91 91),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1782,(R Z5665 u106 106),Z1782,Z1782⟩,⟨(R u117 Z2745 117),Z6740,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3686,(R (R (R Z7805 u40 40) u104 104) u111 111),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4080 u15 15),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u86 Z1110 86),Z5332,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u57 Z2100 57),(R Z5777 u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2942 121),(R Z7252 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4418,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1319,(R Z5448 u91 91),Z1319,Z1319⟩,⟨Z2376,Z5986,Z2376,Z2376⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7558 u111 111),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z637,Z4646,Z637,Z637⟩,⟨(R u32 Z1560 32),Z5538,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2658,(R Z6518 u46 46),Z2658,Z2658⟩,⟨Z3427,Z7703,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z840 65),(R Z4977 u15 15),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,Z5683,Z1818,Z1818⟩,⟨(R u117 Z2782 117),(R (R (R Z6870 u40 40) u46 46) u104 104),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3739,(R (R (R Z7836 u40 40) u64 64) u104 104),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u23 Z935 23),(R Z5011 u15 15),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u117 Z1900 117),(R Z5716 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2834 117),(R (R Z7010 u40 40) u104 104),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z4310,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u23 Z1135 23),Z5371,(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z2196,Z5806,Z2196,Z2196⟩,⟨(R u57 Z3012 57),(R (R Z7417 u40 40) u104 104),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z526,Z4524,Z526,Z526⟩,⟨Z1361,(R (R Z5472 u91 91) u106 106),Z1361,Z1361⟩,⟨Z2418,Z6206,Z2418,Z2418⟩,⟨(R Z3260 u111 111),(R Z7615 u111 111),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u78 Z691 78),Z4707,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5561,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u124 Z2703 124),(R Z6614 u46 46),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3570,(R (R Z7738 u30 30) u111 111),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3837,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),(R Z5030 u15 15),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1967,Z5734,Z1967,Z1967⟩,⟨Z2907,Z7123,Z2907,Z2907⟩⟩,⟨⟨Z329,(R Z4362 u91 91),Z329,Z329⟩,⟨(R u86 Z1221 86),Z5393,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2242,Z5830,Z2242,Z2242⟩,⟨(R u124 Z3089 124),(R (R Z7468 u40 40) u104 104),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4564 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1470 u30 30),(R Z5492 u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6334 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3331,(R (R Z7649 u30 30) u111 111),Z3331,Z3331⟩⟩,⟨⟨Z734,(R Z4943 u15 15),Z734,Z734⟩,⟨Z1741,Z5582,Z1741,Z1741⟩,⟨(R u53 Z2731 53),(R (R Z6666 u40 40) u104 104),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3620,(R Z7773 u111 111),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3880,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u53 (R u23 Z1039 23) 53),(R Z5053 u15 15),(R u53 (R u23 Z1039 23) 53),(R u53 (R u23 Z1039 23) 53)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5761 u106 106),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u121 Z2930 121),(R (R Z7196 u40 40) u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4393,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1282 u91 91),(R Z5423 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2318 u46 46),Z5855,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7520,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4600,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5525,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2607,(R (R Z6426 u40 40) u104 104),Z2607,Z2607⟩,⟨Z3384,(R (R Z7682 u46 46) u111 111),Z3384,Z3384⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4962 u15 15) u91 91),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1796,(R Z5670 u106 106),Z1796,Z1796⟩,⟨(R u117 Z2750 117),(R (R Z6800 u40 40) u104 104),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3713,(R (R Z7812 u46 46) u111 111),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z175,(R Z4096 u15 15),Z175,Z175⟩,⟨(R u86 Z1116 86),Z5338,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u121 Z2125 121),(R Z5782 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2946,(R (R (R Z7280 u40 40) u104 104) u111 111),Z2946,Z2946⟩⟩,⟨⟨Z440,(R Z4474 u106 106),Z440,Z440⟩,⟨Z1328,(R Z5453 u91 91),Z1328,Z1328⟩,⟨(R u78 Z2383 78),(R (R Z6077 u40 40) u104 104),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3203,(R (R Z7572 u40 40) u104 104),Z3203,Z3203⟩⟩,⟨⟨Z641,Z4658,Z641,Z641⟩,⟨(R u23 Z1568 23),(R Z5543 u106 106),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2663,(R Z6542 u30 30),Z2663,Z2663⟩,⟨Z3446,(R (R Z7712 u40 40) u104 104),Z3446,Z3446⟩⟩,⟨⟨Z859,(R Z4993 u15 15),Z859,Z859⟩,⟨(R u4 Z1833 4),Z5688,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z6880 u46 46) u64 64),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,⟨Z3759,(R (R (R Z7840 u40 40) u104 104) u111 111),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3808,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z967 u91 91),(R (R Z5015 u15 15) u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1909 117),Z5720,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2846 117),(R (R (R Z7026 u40 40) u64 64) u104 104),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),(R Z4322 u91 91),(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u23 Z1147 23),(R Z5376 u106 106),(R u23 Z1147 23),(R u23 Z1147 23)⟩,⟨Z2211,Z5813,Z2211,Z2211⟩,⟨(R Z3024 u60 60),(R (R Z7438 u40 40) u104 104),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R Z543 u91 91),Z4538,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1394,(R Z5477 u91 91),Z1394,Z1394⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6218 u46 46),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3292,(R Z7624 u111 111),Z3292,Z3292⟩⟩,⟨⟨(R u78 Z695 78),Z4715,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u65 Z1692 65),Z5566,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u124 Z2707 124),Z6634,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3579,(R (R Z7751 u30 30) u111 111),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3854,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),(R Z5035 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1973 u104 104),Z5742,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2911 u104 104),(R (R Z7136 u30 30) u64 64),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z334,Z4373,Z334,Z334⟩,⟨(R u57 Z1239 57),Z5399,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2264,Z5837,Z2264,Z2264⟩,⟨(R u124 Z3094 124),(R (R (R Z7478 u40 40) u64 64) u104 104),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4573 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1474,(R Z5497 u91 91),Z1474,Z1474⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6377 u40 40) u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3341,(R Z7657 u111 111),Z3341,Z3341⟩⟩,⟨⟨Z742,(R Z4948 u15 15),Z742,Z742⟩,⟨Z1761,Z5655,Z1761,Z1761⟩,⟨(R u117 Z2737 117),(R Z6678 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3671,(R (R (R Z7786 u40 40) u64 64) u104 104),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3884,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z5317 u91 91) u106 106),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5766 u106 106),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u121 Z2934 121),(R (R Z7221 u40 40) u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4402,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1309 u30 30),(R Z5427 u91 91),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2326,Z5862,Z2326,Z2326⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7530 u30 30) u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z627 78),Z4614,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u86 Z1544 86),Z5530,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2613,(R (R Z6469 u40 40) u104 104),Z2613,Z2613⟩,⟨Z3413,(R (R (R Z7691 u30 30) u40 40) u104 104),Z3413,Z3413⟩⟩,⟨⟨Z791,(R Z4968 u15 15),Z791,Z791⟩,⟨Z1803,Z5674,Z1803,Z1803⟩,⟨(R u53 Z2754 53),Z6832,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3726,(R (R (R Z7820 u40 40) u104 104) u111 111),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z192 1),(R Z4114 u15 15),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u86 Z1120 86),Z5354,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2138,Z5789,Z2138,Z2138⟩,⟨(R u57 Z2954 57),(R (R Z7301 u40 40) u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4490,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1335,(R Z5457 u91 91),Z1335,Z1335⟩,⟨(R u78 Z2390 78),Z6114,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3208,Z7579,Z3208,Z3208⟩⟩,⟨⟨(R u78 Z679 78),Z4668,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u96 96),(R Z5547 u106 106),(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R (R Z1601 u87 87) u91 91) u96 96)⟩,⟨Z2672,(R Z6550 u30 30),Z2672,Z2672⟩,⟨Z3473,(R (R (R Z7720 u40 40) u104 104) u111 111),Z3473,Z3473⟩⟩,⟨⟨(R Z885 u22 22),(R Z4997 u15 15),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u68 Z1853 68),Z5696,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2806,(R (R Z6940 u40 40) u104 104),Z2806,Z2806⟩,⟨Z3775,(R Z7846 u111 111),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3827,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z973 4),(R (R Z5020 u15 15) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1917 117),Z5725,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2881 u64 64),Z7042,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4332 u91 91) u106 106),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u23 Z1154 23),Z5382,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2219,Z5819,Z2219,Z2219⟩,⟨(R u121 Z3036 121),(R (R (R Z7447 u30 30) u40 40) u104 104),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4550,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1405 32),(R Z5482 u91 91),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2496,(R (R Z6270 u40 40) u104 104),Z2496,Z2496⟩,⟨Z3298,Z7634,Z3298,Z3298⟩⟩,⟨⟨(R u78 Z699 78),Z4729,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u65 Z1703 65),Z5571,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2721 53),(R (R Z6654 u40 40) u104 104),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3594,(R (R (R Z7757 u30 30) u40 40) u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3868,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5041 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1977,Z5749,Z1977,Z1977⟩,⟨(R u57 Z2918 57),(R (R Z7152 u40 40) u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4378,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1248 57),Z5410,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u124 Z2274 124),Z5842,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3098 124),(R (R Z7495 u40 40) u104 104),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4582 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1495,(R Z5502 u91 91),Z1495,Z1495⟩,⟨Z2572,Z6394,Z2572,Z2572⟩,⟨Z3355,(R Z7666 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R Z753 u111 111),(R (R Z4954 u15 15) u91 91),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1765,Z5661,Z1765,Z1765⟩,⟨(R u117 Z2741 117),(R Z6694 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3679,(R (R Z7793 u46 46) u64 64),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4062 u15 15) u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u86 Z1104 86),(R Z5326 u91 91),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u57 Z2089 57),(R Z5770 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2938 121),(R Z7245 u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4414,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1313 u30 30),(R (R Z5444 u91 91) u106 106),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2344 u111 111),Z5871,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R (R Z7553 u40 40) u46 46) u104 104),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4628,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1554 32),Z5534,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2635,(R Z6490 u64 64),Z2635,Z2635⟩,⟨Z3420,(R (R Z7696 u30 30) u64 64),Z3420,Z3420⟩⟩,⟨⟨(R Z809 u96 96),(R Z4972 u15 15),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1814,Z5679,Z1814,Z1814⟩,⟨(R u53 Z2759 53),(R Z6840 u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3733,(R (R Z7831 u64 64) u111 111),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4274 u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u86 Z1124 86),Z5358,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R Z2157 u46 46),Z5795,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7353 u30 30),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u78 Z478 78),Z4508,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1339,(R Z5463 u91 91),Z1339,Z1339⟩,⟨Z2403,Z6138,Z2403,Z2403⟩,⟨(R Z3233 u64 64),(R Z7588 u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z683 78),Z4686,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1611 32),Z5552,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2692 u60 60),(R (R Z6578 u40 40) u104 104),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3489,(R Z7728 u46 46),Z3489,Z3489⟩⟩,⟨⟨(R u86 Z897 86),(R (R Z5002 u15 15) u106 106),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u68 Z1864 68),Z5701,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 (R u23 Z2810 23) 53),(R (R Z6965 u40 40) u104 104),(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3792,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z914,(R Z5007 u15 15),Z914,Z914⟩,⟨(R u53 Z1885 53),(R Z5710 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 (R u23 Z2821 23) 53),(R (R (R Z6995 u30 30) u40 40) u104 104),(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4305,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u23 Z1130 23),Z5366,(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨Z2190,Z5801,Z2190,Z2190⟩,⟨Z2999,(R (R (R Z7387 u40 40) u64 64) u104 104),Z2999,Z2999⟩⟩,⟨⟨(R Z515 u15 15),(R Z4514 u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1349,(R (R Z5468 u91 91) u106 106),Z1349,Z1349⟩,⟨Z2412,Z6162,Z2412,Z2412⟩,⟨Z3246,(R Z7602 u111 111),Z3246,Z3246⟩⟩,⟨⟨(R u78 Z688 78),Z4702,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5558,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2699,(R Z6598 u64 64),Z2699,Z2699⟩,⟨Z3540,(R (R (R Z7735 u30 30) u40 40) u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3832,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),(R Z5027 u15 15),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1949 u46 46),Z5731,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2900,(R (R Z7112 u40 40) u104 104),Z2900,Z2900⟩⟩,⟨⟨Z316,(R Z4352 u91 91),Z316,Z316⟩,⟨(R u32 (R u23 Z1191 23) 32),Z5390,(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨Z2239,Z5826,Z2239,Z2239⟩,⟨(R u124 Z3085 124),(R Z7458 u111 111),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4561 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1447,(R Z5488 u91 91),Z1447,Z1447⟩,⟨(R (R Z2504 u104 104) u111 111),(R (R Z6326 u40 40) u104 104),(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,⟨(R Z3314 u96 96),(R Z7643 u30 30),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4940 u15 15),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1724,Z5577,Z1724,Z1724⟩,⟨(R u53 Z2726 53),(R (R (R Z6661 u40 40) u104 104) u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3615,(R (R Z7766 u30 30) u111 111),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3877,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1023,(R Z5049 u15 15),Z1023,Z1023⟩,⟨(R Z2001 u40 40),(R Z5757 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u57 Z2927 57),(R (R Z7169 u46 46) u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4388,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1271 121),(R Z5419 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2290 u106 106),Z5849,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 Z3103 124),(R Z7511 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z618,(R Z4588 u106 106),Z618,Z618⟩,⟨(R u86 Z1531 86),(R Z5522 u106 106),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2584,Z6418,Z2584,Z2584⟩,⟨Z3375,(R (R Z7676 u40 40) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z758,(R (R Z4959 u15 15) u91 91),Z758,Z758⟩,⟨Z1787,(R Z5666 u106 106),Z1787,Z1787⟩,⟨(R u117 Z2747 117),(R (R Z6758 u40 40) u104 104),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3707,(R (R Z7806 u40 40) u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4084 u15 15) u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1113 86),Z5333,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u57 Z2102 57),(R Z5778 u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2943 121),(R (R Z7254 u30 30) u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4419,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,(R Z5449 u91 91),Z1322,Z1322⟩,⟨Z2377,(R (R Z6006 u40 40) u104 104),Z2377,Z2377⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7562 u46 46),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z638,Z4648,Z638,Z638⟩,⟨(R u32 (R u23 Z1562 23) 32),Z5540,(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨Z2659,Z6526,Z2659,Z2659⟩,⟨Z3441,(R Z7704 u64 64),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z845 65),(R Z4978 u15 15),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1822 4),Z5685,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R (R Z6871 u40 40) u104 104) u111 111),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,⟨Z3741,(R (R (R (R Z7837 u40 40) u46 46) u104 104) u111 111),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3801,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z947,(R (R Z5012 u15 15) u106 106),Z947,Z947⟩,⟨(R u117 Z1903 117),Z5717,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2835 117),(R (R (R Z7023 u40 40) u46 46) u104 104),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4312,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u23 Z1137 23),Z5372,(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨Z2198,Z5807,Z2198,Z2198⟩,⟨(R u57 Z3013 57),(R (R Z7428 u40 40) u104 104),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z532,Z4528,Z532,Z532⟩,⟨Z1363,(R Z5473 u91 91),Z1363,Z1363⟩,⟨Z2454,(R (R Z6210 u40 40) u104 104),Z2454,Z2454⟩,⟨(R Z3261 u111 111),(R (R (R Z7619 u40 40) u46 46) u104 104),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u78 Z692 78),Z4708,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u1 Z1663 1),Z5562,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2704,Z6622,Z2704,Z2704⟩,⟨Z3574,(R (R Z7744 u30 30) u46 46),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3839,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z990 4),(R Z5031 u15 15),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1968,Z5736,Z1968,Z1968⟩,⟨(R Z2908 u104 104),(R Z7128 u30 30),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R Z330 u87 87),(R Z4364 u91 91),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u86 Z1224 86),Z5395,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2243,Z5831,Z2243,Z2243⟩,⟨(R u124 Z3090 124),(R (R (R Z7475 u40 40) u46 46) u104 104),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4566 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1471 u30 30),(R Z5493 u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6350,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3335,(R (R Z7651 u30 30) u64 64),Z3335,Z3335⟩⟩,⟨⟨Z736,(R Z4944 u15 15),Z736,Z736⟩,⟨Z1744,Z5583,Z1744,Z1744⟩,⟨(R u53 Z2732 53),(R (R (R Z6670 u40 40) u64 64) u104 104),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3627,(R (R Z7782 u40 40) u104 104),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3881,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1043 53),(R Z5056 u15 15),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5762 u106 106),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u121 Z2931 121),Z7197,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z384 u104 104),Z4394,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1288,(R Z5424 u91 91),Z1288,Z1288⟩,⟨(R Z2319 u46 46),Z5856,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7521 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4604,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u86 Z1535 86),Z5526,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2608,Z6430,Z2608,Z2608⟩,⟨Z3385,(R (R Z7684 u46 46) u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z785 78),(R (R Z4964 u15 15) u91 91),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1797,(R Z5671 u106 106),Z1797,Z1797⟩,⟨(R u117 Z2751 117),(R (R Z6812 u40 40) u104 104),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3719,(R (R Z7814 u46 46) u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4104 u15 15),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u86 Z1117 86),Z5339,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u121 Z2126 121),(R Z5784 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2951 57),(R (R (R Z7282 u40 40) u64 64) u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z450,Z4480,Z450,Z450⟩,⟨Z1329,(R (R Z5454 u91 91) u106 106),Z1329,Z1329⟩,⟨(R u78 Z2384 78),(R (R Z6078 u40 40) u104 104),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3205,(R Z7575 u111 111),Z3205,Z3205⟩⟩,⟨⟨Z644,Z4660,Z644,Z644⟩,⟨(R u23 Z1571 23),(R Z5544 u106 106),(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2665,(R (R (R Z6545 u30 30) u40 40) u104 104),Z2665,Z2665⟩,⟨Z3470,(R Z7715 u111 111),Z3470,Z3470⟩⟩,⟨⟨Z864,(R Z4994 u15 15),Z864,Z864⟩,⟨(R u4 Z1834 4),Z5689,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2787 117),(R (R Z6882 u64 64) u111 111),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3761,(R (R (R (R Z7841 u40 40) u64 64) u104 104) u111 111),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3809,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z968 u87 87) u91 91),(R (R Z5016 u15 15) u106 106),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u117 Z1911 117),Z5721,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2857 u87 87),(R (R Z7033 u46 46) u64 64),(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4324 u91 91),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u23 Z1150 23),(R Z5378 u106 106),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2212,Z5816,Z2212,Z2212⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7439,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R Z544 u91 91),Z4540,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 Z1395 32),(R Z5479 u91 91),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z6222 u111 111),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3293,(R (R Z7627 u46 46) u111 111),Z3293,Z3293⟩⟩,⟨⟨(R u78 Z696 78),Z4716,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u65 Z1694 65),Z5567,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u124 Z2709 124),(R Z6638 u46 46),(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3589,(R (R (R Z7754 u30 30) u40 40) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3856,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1006 68),(R Z5036 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1974 u104 104),Z5743,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2914 57),(R (R Z7139 u40 40) u104 104),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4374,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1242 57),Z5401,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2266 u60 60),Z5838,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3095 124),(R (R Z7485 u46 46) u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4574 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1476,(R Z5498 u91 91),Z1476,Z1476⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6378 u40 40) u104 104),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3351,(R Z7659 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z743,(R Z4950 u15 15),Z743,Z743⟩,⟨(R Z1762 u106 106),Z5656,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2738 117),Z6682,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3672,(R Z7787 u46 46),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3885,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1067 117),(R Z5321 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2029 u111 111),(R Z5767 u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2935 121),(R (R Z7232 u40 40) u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4406,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1310 u30 30),(R Z5429 u91 91),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2328,Z5864,Z2328,Z2328⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7533 u40 40) u104 104),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z628 78),Z4616,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u78 Z1545 78),Z5531,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2618,(R (R Z6470 u40 40) u104 104),Z2618,Z2618⟩,⟨Z3415,(R Z7692 u30 30),Z3415,Z3415⟩⟩,⟨⟨Z793,(R (R Z4969 u15 15) u106 106),Z793,Z793⟩,⟨Z1805,Z5675,Z1805,Z1805⟩,⟨(R u53 Z2755 53),(R (R Z6833 u40 40) u104 104),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3727,(R (R Z7821 u40 40) u104 104),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z193 1),(R Z4116 u15 15),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u86 Z1121 86),Z5355,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2145,Z5790,Z2145,Z2145⟩,⟨(R u57 Z2955 57),(R (R Z7337 u40 40) u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z466 u14 14),Z4498,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1336,(R Z5458 u91 91),Z1336,Z1336⟩,⟨(R u78 Z2394 78),Z6118,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3209,(R (R Z7582 u40 40) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u78 Z680 78),Z4670,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5549 u106 106),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2673,(R (R Z6554 u30 30) u46 46),Z2673,Z2673⟩,⟨Z3477,(R (R Z7721 u40 40) u104 104),Z3477,Z3477⟩⟩,⟨⟨(R Z887 u22 22),(R Z4998 u15 15),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u68 Z1854 68),Z5697,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2807 53),(R (R Z6953 u40 40) u104 104),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3776,(R (R Z7847 u64 64) u111 111),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3828,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z976 4),(R Z5021 u15 15),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1924,Z5726,Z1924,Z1924⟩,⟨(R (R Z2883 u40 40) u64 64),Z7048,(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R Z4340 u91 91),(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u23 Z1155 23),Z5383,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2224,Z5821,Z2224,Z2224⟩,⟨(R u121 Z3037 121),(R (R Z7450 u30 30) u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4552,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1406 32),(R Z5483 u91 91),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2499,(R (R Z6272 u40 40) u104 104),Z2499,Z2499⟩,⟨(R u124 Z3301 124),(R (R Z7637 u40 40) u104 104),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u78 Z700 78),Z4730,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1706,Z5572,Z1706,Z1706⟩,⟨(R u53 Z2722 53),(R (R Z6656 u40 40) u104 104),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3595,(R (R (R (R Z7758 u30 30) u40 40) u64 64) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3873,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5043 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1990,Z5752,Z1990,Z1990⟩,⟨(R u57 Z2920 57),(R (R (R Z7159 u40 40) u46 46) u104 104),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4380,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1250 57),Z5411,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u124 Z2276 124),Z5843,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3099 124),Z7499,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4584 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1496,(R Z5504 u91 91),Z1496,Z1496⟩,⟨Z2573,(R Z6398 u64 64),Z2573,Z2573⟩,⟨Z3357,(R (R Z7667 u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z4955 u15 15) u91 91),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1770,Z5662,Z1770,Z1770⟩,⟨(R u117 Z2742 117),(R Z6710 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3680,(R (R Z7797 u40 40) u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4065 u15 15),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u86 Z1105 86),Z5328,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u57 Z2093 57),(R Z5772 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2939 121),(R Z7248 u30 30),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4415,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1315,(R Z5445 u91 91),Z1315,Z1315⟩,⟨(R Z2345 u111 111),Z5935,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R (R Z7554 u40 40) u104 104) u111 111),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z633 78),Z4632,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 (R u23 Z1555 23) 32),Z5535,(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨Z2639,Z6498,Z2639,Z2639⟩,⟨Z3422,Z7697,Z3422,Z3422⟩⟩,⟨⟨Z811,(R Z4973 u15 15),Z811,Z811⟩,⟨Z1815,Z5680,Z1815,Z1815⟩,⟨(R u53 Z2761 53),(R (R (R Z6842 u30 30) u40 40) u104 104),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3735,(R (R (R Z7833 u40 40) u46 46) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4282,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u86 Z1125 86),Z5359,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R Z2159 u46 46),Z5796,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z7361 u30 30) u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R Z490 u106 106),Z4509,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1340,(R (R Z5464 u91 91) u106 106),Z1340,Z1340⟩,⟨Z2404,(R (R Z6146 u40 40) u104 104),Z2404,Z2404⟩,⟨(R Z3234 u64 64),(R (R Z7593 u30 30) u46 46),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z684 78),Z4690,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1612 32),Z5553,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2693,(R (R Z6580 u40 40) u104 104),Z2693,Z2693⟩,⟨Z3495,(R (R Z7729 u46 46) u64 64),Z3495,Z3495⟩⟩,⟨⟨Z899,(R Z5003 u15 15),Z899,Z899⟩,⟨(R Z1865 u104 104),Z5703,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u53 Z2817 53),(R Z6972 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3794,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,(R Z5008 u15 15),Z917,Z917⟩,⟨(R u53 Z1888 53),(R Z5713 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 (R u23 Z2822 23) 53),(R (R Z6997 u30 30) u46 46),(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩⟩,⟨⟨Z225,Z4306,Z225,Z225⟩,⟨(R u23 Z1132 23),Z5367,(R u23 Z1132 23),(R u23 Z1132 23)⟩,⟨Z2194,Z5803,Z2194,Z2194⟩,⟨(R u57 Z3010 57),(R (R Z7394 u46 46) u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4516 u106 106),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1355,(R (R Z5469 u91 91) u106 106),Z1355,Z1355⟩,⟨Z2413,Z6174,Z2413,Z2413⟩,⟨(R Z3258 u111 111),(R Z7604 u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u78 Z689 78),Z4705,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5559,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u124 Z2700 124),(R (R Z6606 u40 40) u104 104),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3563,(R Z7736 u30 30),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3833,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),(R Z5028 u15 15),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z1950 u40 40) u46 46),Z5732,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨Z2903,(R Z7117 u64 64),Z2903,Z2903⟩⟩,⟨⟨Z322,(R Z4354 u91 91),Z322,Z322⟩,⟨(R u32 Z1200 32),Z5391,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2240 u111 111),Z5827,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u124 Z3086 124),(R Z7460 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4562 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1464,(R Z5489 u91 91),Z1464,Z1464⟩,⟨(R (R Z2505 u104 104) u111 111),(R (R Z6328 u40 40) u104 104),(R (R Z2505 u104 104) u111 111),(R (R Z2505 u104 104) u111 111)⟩,⟨Z3317,(R (R (R Z7646 u30 30) u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z732,(R Z4941 u15 15),Z732,Z732⟩,⟨Z1729,Z5579,Z1729,Z1729⟩,⟨(R u53 Z2728 53),(R (R (R Z6662 u40 40) u104 104) u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3617,(R (R (R Z7767 u30 30) u64 64) u111 111),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3878,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 (R u23 Z1036 23) 53),(R Z5050 u15 15),(R u53 (R u23 Z1036 23) 53),(R u53 (R u23 Z1036 23) 53)⟩,⟨Z2016,(R Z5759 u106 106),Z2016,Z2016⟩,⟨(R u57 Z2928 57),(R (R Z7182 u40 40) u104 104),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4390,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1279 121),(R Z5420 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,Z5852,Z2295,Z2295⟩,⟨(R u124 Z3104 124),(R (R Z7516 u40 40) u104 104),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z619,Z4592,Z619,Z619⟩,⟨(R u78 Z1532 78),Z5523,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2585,Z6422,Z2585,Z2585⟩,⟨Z3376,(R (R (R Z7677 u40 40) u64 64) u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u32 Z777 32),(R (R Z4960 u15 15) u91 91),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1792,(R Z5667 u106 106),Z1792,Z1792⟩,⟨(R u117 Z2748 117),(R (R Z6773 u40 40) u104 104),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3710,(R (R (R Z7807 u40 40) u64 64) u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4088 u15 15),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u86 Z1114 86),Z5335,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u121 Z2121 121),(R Z5779 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2944 121),(R (R Z7259 u40 40) u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4420,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1325,(R Z5450 u91 91),Z1325,Z1325⟩,⟨(R u78 Z2378 78),(R (R Z6008 u40 40) u104 104),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3196,Z7567,Z3196,Z3196⟩⟩,⟨⟨Z639,Z4652,Z639,Z639⟩,⟨(R u23 Z1564 23),Z5541,(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨Z2660,(R Z6534 u30 30),Z2660,Z2660⟩,⟨Z3443,(R (R Z7706 u40 40) u104 104),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z849 65),(R Z4991 u15 15),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1827 4),Z5686,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2784 117),(R (R Z6872 u40 40) u104 104),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3756,(R (R (R Z7838 u40 40) u46 46) u104 104),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3803,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z964 u87 87) u91 91),(R (R Z5013 u15 15) u106 106),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u117 Z1905 117),Z5718,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2843 117),(R (R (R Z7024 u40 40) u104 104) u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),(R Z4314 u91 91),(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨(R u23 Z1143 23),(R Z5374 u106 106),(R u23 Z1143 23),(R u23 Z1143 23)⟩,⟨Z2207,Z5809,Z2207,Z2207⟩,⟨(R u57 Z3014 57),(R Z7431 u111 111),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z540 u91 91),Z4532,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1364,(R Z5475 u91 91),Z1364,Z1364⟩,⟨Z2461,(R (R Z6212 u40 40) u104 104),Z2461,Z2461⟩,⟨(R Z3263 u111 111),(R (R (R Z7620 u40 40) u104 104) u111 111),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u78 Z693 78),Z4713,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1680,Z5564,Z1680,Z1680⟩,⟨Z2705,(R Z6626 u64 64),Z2705,Z2705⟩,⟨Z3575,(R (R (R Z7748 u30 30) u40 40) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3840,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),(R Z5032 u15 15),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1971 u104 104),Z5737,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2909 u104 104),(R (R (R Z7131 u30 30) u40 40) u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R Z332 u87 87),(R Z4366 u91 91),(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5396,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2249,Z5833,Z2249,Z2249⟩,⟨(R u124 Z3091 124),(R (R (R Z7476 u40 40) u104 104) u111 111),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4570 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1472 u30 30),(R Z5494 u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6362 u30 30),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3337,(R (R Z7654 u40 40) u104 104),Z3337,Z3337⟩⟩,⟨⟨Z737,(R Z4945 u15 15),Z737,Z737⟩,⟨Z1750,Z5586,Z1750,Z1750⟩,⟨(R u53 Z2735 53),(R (R (R Z6672 u40 40) u64 64) u104 104),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3645,(R (R (R Z7783 u40 40) u46 46) u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3882,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5313 u91 91),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R Z2026 u104 104),(R Z5763 u106 106),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u121 Z2932 121),(R Z7217 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4396,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1296,(R Z5425 u91 91),Z1296,Z1296⟩,⟨(R Z2320 u46 46),Z5858,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7522 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4606,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u78 Z1536 78),Z5527,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2610,Z6442,Z2610,Z2610⟩,⟨Z3386,(R (R Z7686 u64 64) u111 111),Z3386,Z3386⟩⟩,⟨⟨(R u78 Z786 78),(R (R Z4965 u15 15) u91 91),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1799,Z5672,Z1799,Z1799⟩,⟨(R u117 Z2752 117),(R (R Z6823 u40 40) u104 104),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3721,(R (R Z7816 u64 64) u111 111),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4106 u15 15),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u86 Z1118 86),Z5352,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u121 Z2128 121),(R Z5785 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2952 57),(R (R Z7287 u46 46) u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z456,Z4484,Z456,Z456⟩,⟨Z1330,(R Z5455 u91 91),Z1330,Z1330⟩,⟨Z2388,(R Z6086 u46 46),Z2388,Z2388⟩,⟨Z3206,Z7576,Z3206,Z3206⟩⟩,⟨⟨Z645,Z4665,Z645,Z645⟩,⟨Z1595,(R Z5545 u106 106),Z1595,Z1595⟩,⟨Z2666,(R (R (R Z6546 u30 30) u40 40) u104 104),Z2666,Z2666⟩,⟨Z3471,(R (R Z7718 u40 40) u104 104),Z3471,Z3471⟩⟩,⟨⟨Z873,(R Z4995 u15 15),Z873,Z873⟩,⟨(R u4 Z1838 4),Z5691,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z6895 u40 40) u104 104),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,⟨Z3762,(R (R (R Z7842 u40 40) u64 64) u104 104),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R (R Z5017 u15 15) u106 106),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u117 Z1913 117),Z5723,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2859,(R (R Z7035 u64 64) u111 111),Z2859,Z2859⟩⟩,⟨⟨(R u86 Z264 86),(R Z4328 u91 91),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u23 Z1151 23),(R Z5380 u106 106),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2213,Z5817,Z2213,Z2213⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7441 u111 111),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R Z545 u91 91),Z4546,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u32 Z1399 32),(R Z5480 u91 91),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2492,(R Z6254 u30 30),Z2492,Z2492⟩,⟨(R u124 Z3295 124),(R (R Z7629 u46 46) u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u78 Z697 78),Z4718,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u65 Z1698 65),Z5568,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u124 Z2710 124),(R Z6642 u111 111),(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3591,(R (R (R (R Z7755 u30 30) u40 40) u46 46) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3861,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5038 u15 15),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1975,Z5745,Z1975,Z1975⟩,⟨(R u57 Z2916 57),(R Z7141 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4375,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1244 57),Z5402,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2267 u60 60),Z5839,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3096 124),(R (R Z7487 u64 64) u111 111),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4575 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1479,(R Z5499 u91 91),Z1479,Z1479⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6382,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3352,(R (R Z7661 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z745,(R Z4951 u15 15),Z745,Z745⟩,⟨(R Z1763 u106 106),Z5657,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2739 117),(R (R Z6690 u46 46) u111 111),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3675,(R Z7788 u111 111),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3886,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1069 117),(R Z5323 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2083,(R Z5768 u106 106),Z2083,Z2083⟩,⟨(R u121 Z2936 121),(R Z7238 u30 30),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4408,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1311 u30 30),(R Z5430 u91 91),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2339,Z5865,Z2339,Z2339⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7536 u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z629 78),Z4620,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z5532 u106 106),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2623,(R Z6478 u46 46),Z2623,Z2623⟩,⟨Z3417,(R (R Z7693 u30 30) u46 46),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z797 78),(R Z4970 u15 15),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1808,Z5676,Z1808,Z1808⟩,⟨(R u53 Z2756 53),Z6837,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3729,(R (R (R Z7822 u40 40) u64 64) u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4120 u15 15),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u86 Z1122 86),Z5356,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2151,Z5792,Z2151,Z2151⟩,⟨(R u57 Z2956 57),(R (R Z7347 u40 40) u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z467 78),Z4500,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1337,(R Z5460 u91 91),Z1337,Z1337⟩,⟨(R Z2395 u106 106),(R Z6130 u30 30),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3211,(R Z7585 u111 111),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z681 78),Z4672,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z5550 u106 106),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨(R Z2690 u60 60),(R Z6562 u30 30),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3483,(R (R (R Z7722 u40 40) u64 64) u104 104),Z3483,Z3483⟩⟩,⟨⟨Z888,(R Z5000 u15 15),Z888,Z888⟩,⟨(R u68 Z1859 68),Z5698,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2808 53),(R Z6961 u30 30),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3778,(R (R (R Z7850 u46 46) u64 64) u111 111),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z978 4),(R Z5022 u15 15),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R Z1945 u40 40) u46 46),Z5727,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R (R Z2884 u40 40) u64 64),Z7071,(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨Z281,(R Z4344 u91 91),Z281,Z281⟩,⟨Z1182,Z5384,Z1182,Z1182⟩,⟨(R Z2236 u111 111),Z5822,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z3039 121),(R (R Z7452 u30 30) u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4556 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u124 Z1435 124),(R Z5484 u91 91),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R Z2501 u104 104) u111 111),(R Z6278 u46 46),(R (R Z2501 u104 104) u111 111),(R (R Z2501 u104 104) u111 111)⟩,⟨(R u124 Z3302 124),(R Z7640 u111 111),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u78 Z701 78),Z4731,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1712,Z5573,Z1712,Z1712⟩,⟨(R u53 Z2723 53),(R (R (R Z6657 u40 40) u46 46) u104 104),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3596,(R (R Z7759 u30 30) u46 46),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3874,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1015 68),(R Z5045 u15 15),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1995,(R Z5754 u106 106),Z1995,Z1995⟩,⟨(R u57 Z2921 57),(R (R (R Z7160 u40 40) u104 104) u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4382 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1251 57),Z5413,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u124 Z2278 124),Z5845,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3100 124),Z7501,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4585 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1497,(R Z5505 u91 91),Z1497,Z1497⟩,⟨Z2576,Z6402,Z2576,Z2576⟩,⟨Z3359,(R (R Z7673 u40 40) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R Z755 u111 111),(R (R (R Z4956 u15 15) u91 91) u106 106),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1771,(R Z5663 u106 106),Z1771,Z1771⟩,⟨(R u117 Z2743 117),(R (R Z6725 u40 40) u104 104),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3683,(R (R Z7803 u40 40) u104 104),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4067 u15 15),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u86 Z1107 86),Z5329,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u57 Z2095 57),(R Z5773 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2940 121),(R Z7250 u30 30),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4416,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1316,(R Z5446 u91 91),Z1316,Z1316⟩,⟨Z2346,Z5958,Z2346,Z2346⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z7555 u40 40) u104 104),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z634 78),Z4636,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1557 32),Z5536,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2645,(R (R Z6510 u40 40) u104 104),Z2645,Z2645⟩,⟨Z3424,(R (R Z7699 u40 40) u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u1 Z814 1),(R Z4974 u15 15),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1816,Z5681,Z1816,Z1816⟩,⟨(R u117 Z2780 117),(R (R Z6845 u30 30) u111 111),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3737,(R (R (R Z7834 u40 40) u104 104) u111 111),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4285,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u86 Z1126 86),Z5361,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R Z2161 u46 46),Z5797,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2977 121),(R Z7367 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z493,Z4510,Z493,Z493⟩,⟨Z1343,(R (R Z5465 u91 91) u106 106),Z1343,Z1343⟩,⟨Z2406,(R (R Z6148 u40 40) u104 104),Z2406,Z2406⟩,⟨(R Z3235 u64 64),(R (R Z7596 u30 30) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z685 78),Z4691,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u32 Z1614 32),Z5554,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u124 Z2694 124),Z6582,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3536,(R (R Z7731 u64 64) u111 111),Z3536,Z3536⟩⟩,⟨⟨(R u86 Z901 86),(R Z5004 u15 15),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1871,Z5704,Z1871,Z1871⟩,⟨(R u53 Z2818 53),(R (R Z6976 u40 40) u104 104),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u23 Z928 23),(R Z5010 u15 15),(R u23 Z928 23),(R u23 Z928 23)⟩,⟨(R u53 Z1891 53),(R Z5715 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2833 117),(R (R Z7003 u40 40) u104 104),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z228,Z4307,Z228,Z228⟩,⟨(R u23 Z1134 23),Z5369,(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨Z2195,Z5805,Z2195,Z2195⟩,⟨(R u57 Z3011 57),(R (R Z7405 u40 40) u104 104),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z523,Z4520,Z523,Z523⟩,⟨Z1358,(R (R Z5471 u91 91) u106 106),Z1358,Z1358⟩,⟨Z2415,Z6182,Z2415,Z2415⟩,⟨Z3259,(R (R Z7612 u40 40) u104 104),Z3259,Z3259⟩⟩,⟨⟨(R u78 Z690 78),Z4706,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5560,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u124 Z2701 124),Z6610,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3566,(R (R Z7737 u30 30) u46 46),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3835,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),(R Z5029 u15 15),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1955,Z5733,Z1955,Z1955⟩,⟨(R Z2906 u104 104),(R (R Z7122 u40 40) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z328 u87 87),(R Z4356 u91 91),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨(R u32 Z1202 32),Z5392,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2241 u111 111),Z5828,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u124 Z3088 124),(R (R Z7462 u40 40) u104 104),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4563 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1469 u30 30),(R Z5490 u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6330,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3323,(R (R Z7648 u30 30) u46 46),Z3323,Z3323⟩⟩,⟨⟨Z733,(R (R Z4942 u15 15) u106 106),Z733,Z733⟩,⟨Z1739,Z5580,Z1739,Z1739⟩,⟨(R u53 Z2729 53),(R (R (R Z6664 u40 40) u104 104) u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3619,(R Z7772 u46 46),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3879,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 (R u23 Z1038 23) 53),(R Z5052 u15 15),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z2022,(R Z5760 u106 106),Z2022,Z2022⟩,⟨(R u57 Z2929 57),Z7191,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4392,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1280 121),(R Z5422 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2316 u46 46),Z5853,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7518 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4596,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1533,Z5524,Z1533,Z1533⟩,⟨Z2602,(R (R Z6425 u40 40) u104 104),Z2602,Z2602⟩,⟨Z3382,(R Z7679 u111 111),Z3382,Z3382⟩⟩,⟨⟨(R u32 Z778 32),(R (R Z4961 u15 15) u91 91),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1793,(R Z5668 u106 106),Z1793,Z1793⟩,⟨(R u117 Z2749 117),(R (R Z6787 u40 40) u104 104),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3712,(R Z7809 u111 111),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4092 u15 15),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u86 Z1115 86),Z5336,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u121 Z2123 121),(R Z5781 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2945 121),(R (R (R Z7279 u40 40) u46 46) u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z436,Z4472,Z436,Z436⟩,⟨Z1326,(R Z5452 u91 91),Z1326,Z1326⟩,⟨Z2382,(R Z6062 u30 30),Z2382,Z2382⟩,⟨Z3200,(R Z7568 u30 30),Z3200,Z3200⟩⟩,⟨⟨Z640,Z4656,Z640,Z640⟩,⟨Z1566,(R Z5542 u106 106),Z1566,Z1566⟩,⟨Z2661,(R Z6538 u30 30),Z2661,Z2661⟩,⟨Z3445,(R Z7711 u64 64),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4992 u15 15) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1828 4),Z5687,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2785 117),(R (R (R Z6873 u40 40) u64 64) u104 104),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3758,(R (R (R (R Z7839 u40 40) u46 46) u64 64) u104 104),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3806,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u87 87),(R (R Z5014 u15 15) u106 106),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u117 Z1907 117),Z5719,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2844 117),(R (R Z7025 u40 40) u104 104),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),(R Z4316 u91 91),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u23 Z1146 23),(R Z5375 u106 106),(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨Z2210,Z5812,Z2210,Z2210⟩,⟨(R u57 Z3015 57),(R Z7433 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z541,Z4536,Z541,Z541⟩,⟨Z1367,(R Z5476 u91 91),Z1367,Z1367⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6214,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨(R u124 Z3291 124),(R (R (R Z7622 u40 40) u64 64) u104 104),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u78 Z694 78),Z4714,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u65 Z1689 65),Z5565,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u124 Z2706 124),(R (R Z6630 u40 40) u104 104),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3577,(R Z7749 u30 30),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3841,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),(R Z5034 u15 15),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1972 u104 104),Z5741,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2910 u104 104),(R (R Z7133 u30 30) u46 46),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R Z333 u87 87),(R Z4368 u91 91),(R Z333 u87 87),(R Z333 u87 87)⟩,⟨Z1235,Z5398,Z1235,Z1235⟩,⟨Z2255,Z5834,Z2255,Z2255⟩,⟨(R u124 Z3092 124),(R (R Z7477 u40 40) u104 104),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4572 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1473,(R Z5495 u91 91),Z1473,Z1473⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6370,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3339,(R Z7656 u46 46),Z3339,Z3339⟩⟩,⟨⟨Z739,(R Z4947 u15 15),Z739,Z739⟩,⟨(R Z1760 u106 106),(R Z5653 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2736 53),(R Z6674 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3647,(R (R (R Z7784 u40 40) u104 104) u111 111),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3883,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5315 u91 91),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5764 u106 106),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u121 Z2933 121),Z7220,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4398,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1302,(R Z5426 u91 91),Z1302,Z1302⟩,⟨Z2321,Z5859,Z2321,Z2321⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z7525 u30 30) u40 40) u104 104),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z626 78),Z4608,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z5528,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2611,(R Z6446 u64 64),Z2611,Z2611⟩,⟨Z3412,(R Z7688 u30 30),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z788 78),(R Z4967 u15 15),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1802,Z5673,Z1802,Z1802⟩,⟨Z2753,Z6830,Z2753,Z2753⟩,⟨Z3725,(R (R (R Z7819 u40 40) u46 46) u104 104),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4108 u15 15),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u86 Z1119 86),(R Z5353 u106 106),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R Z2131 u106 106),(R Z5788 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2953 57),(R (R Z7289 u46 46) u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4488,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1331,(R Z5456 u91 91),Z1331,Z1331⟩,⟨(R u78 Z2389 78),Z6110,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3207,(R Z7578 u30 30),Z3207,Z3207⟩⟩,⟨⟨Z651,Z4666,Z651,Z651⟩,⟨(R (R (R Z1600 u87 87) u91 91) u96 96),(R Z5546 u106 106),(R (R (R Z1600 u87 87) u91 91) u96 96),(R (R (R Z1600 u87 87) u91 91) u96 96)⟩,⟨Z2667,(R (R (R Z6548 u30 30) u40 40) u104 104),Z2667,Z2667⟩,⟨Z3472,(R (R (R Z7719 u40 40) u46 46) u104 104),Z3472,Z3472⟩⟩,⟨⟨Z879,(R Z4996 u15 15),Z879,Z879⟩,⟨(R u68 Z1848 68),Z5692,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z6911 u40 40) u104 104),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,⟨Z3763,(R (R Z7843 u46 46) u111 111),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3826,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z970,(R (R Z5019 u15 15) u106 106),Z970,Z970⟩,⟨(R u117 Z1914 117),Z5724,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2880 u40 40) u64 64),Z7038,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R (R Z4330 u91 91) u106 106),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u23 Z1153 23),(R Z5381 u106 106),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2217,Z5818,Z2217,Z2217⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7443 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z546,Z4548,Z546,Z546⟩,⟨(R u32 Z1400 32),(R Z5481 u91 91),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2493,Z6258,Z2493,Z2493⟩,⟨(R u124 Z3296 124),(R (R Z7631 u64 64) u111 111),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u78 Z698 78),Z4720,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u65 Z1700 65),Z5570,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2715,(R (R Z6653 u40 40) u104 104),Z2715,Z2715⟩,⟨Z3593,(R (R (R (R Z7756 u30 30) u40 40) u104 104) u111 111),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3866,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5040 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1976 u104 104),Z5748,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2917 57),(R Z7142 u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4376,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1245 57),Z5407,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2268 u60 60),Z5841,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3097 124),Z7492,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4576 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1485,(R Z5501 u91 91),Z1485,Z1485⟩,⟨Z2560,(R Z6386 u46 46),Z2560,Z2560⟩,⟨Z3353,(R Z7663 u46 46),Z3353,Z3353⟩⟩,⟨⟨Z748,(R (R Z4952 u15 15) u91 91),Z748,Z748⟩,⟨(R Z1764 u106 106),Z5658,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2740 117),(R (R Z6692 u46 46) u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3677,(R (R Z7791 u46 46) u111 111),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4058 u15 15),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u86 Z1103 86),(R Z5325 u91 91),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u57 Z2086 57),(R Z5769 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2937 121),(R (R Z7242 u40 40) u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4413,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1312,(R Z5443 u91 91),Z1312,Z1312⟩,⟨(R Z2342 u111 111),Z5868,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3158,(R (R Z7546 u40 40) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z631 78),Z4624,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1553,Z5533,Z1553,Z1553⟩,⟨Z2634,Z6486,Z2634,Z2634⟩,⟨Z3418,(R (R Z7694 u30 30) u111 111),Z3418,Z3418⟩⟩,⟨⟨(R u78 Z799 78),(R Z4971 u15 15),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1813,Z5678,Z1813,Z1813⟩,⟨(R u53 Z2758 53),(R Z6839 u30 30),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3732,(R Z7824 u111 111),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4258,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u86 Z1123 86),Z5357,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2156,Z5794,Z2156,Z2156⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7350 u111 111),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u78 Z472 78),Z4506,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1338,(R Z5462 u91 91),Z1338,Z1338⟩,⟨Z2402,Z6134,Z2402,Z2402⟩,⟨(R Z3232 u64 64),Z7586,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z682 78),Z4674,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u96 96),Z5551,(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R (R Z1604 u87 87) u91 91) u96 96)⟩,⟨(R Z2691 u60 60),(R (R Z6566 u30 30) u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3488,(R (R Z7727 u46 46) u111 111),Z3488,Z3488⟩⟩,⟨⟨(R u86 Z895 86),(R Z5001 u15 15),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u68 Z1860 68),Z5700,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2809 53),Z6964,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3780,(R (R Z7852 u64 64) u111 111),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3830,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z980 4),(R Z5023 u15 15),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R Z1946 u40 40) u46 46),Z5728,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R (R Z2885 u40 40) u64 64),(R (R Z7076 u40 40) u104 104),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4346 u91 91),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u32 (R u23 Z1187 23) 32),Z5388,(R u32 (R u23 Z1187 23) 32),(R u32 (R u23 Z1187 23) 32)⟩,⟨(R Z2237 u111 111),Z5823,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u124 Z3083 124),(R (R Z7455 u40 40) u104 104),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4558 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u124 Z1436 124),(R Z5486 u91 91),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R Z2502 u104 104) u111 111),Z6286,(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,⟨Z3304,Z7641,Z3304,Z3304⟩⟩,⟨⟨(R u78 Z702 78),Z4732,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1717,Z5575,Z1717,Z1717⟩,⟨(R u53 Z2724 53),(R (R (R Z6658 u40 40) u46 46) u104 104),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3613,(R (R Z7760 u30 30) u111 111),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3875,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5046 u15 15),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1998 u40 40),(R Z5755 u106 106),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u57 Z2922 57),(R (R Z7161 u40 40) u104 104),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4384 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1268 121),Z5414,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u124 Z2285 124),Z5846,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3101 124),(R (R Z7506 u40 40) u104 104),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4586 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1498,(R Z5508 u91 91),Z1498,Z1498⟩,⟨Z2581,(R Z6410 u30 30),Z2581,Z2581⟩,⟨Z3372,(R (R (R Z7674 u40 40) u46 46) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4957 u15 15) u91 91),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1773,(R Z5664 u106 106),Z1773,Z1773⟩,⟨(R u117 Z2744 117),Z6734,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3684,(R (R (R Z7804 u40 40) u46 46) u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4068 u15 15),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u86 Z1108 86),(R Z5330 u106 106),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u57 Z2099 57),(R Z5775 u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2941 121),(R (R (R Z7251 u30 30) u40 40) u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4417,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1317,(R Z5447 u91 91),Z1317,Z1317⟩,⟨(R Z2347 u111 111),Z5974,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z7556 u40 40) u64 64) u104 104),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z635 78),Z4644,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 (R u23 Z1558 23) 32),Z5537,(R u32 (R u23 Z1558 23) 32),(R u32 (R u23 Z1558 23) 32)⟩,⟨Z2649,(R (R Z6512 u40 40) u104 104),Z2649,Z2649⟩,⟨Z3425,(R Z7702 u111 111),Z3425,Z3425⟩⟩,⟨⟨Z833,(R Z4975 u15 15),Z833,Z833⟩,⟨Z1817,Z5682,Z1817,Z1817⟩,⟨(R u117 Z2781 117),(R (R Z6857 u40 40) u104 104),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3738,(R (R Z7835 u40 40) u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4288,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u86 Z1127 86),Z5362,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R Z2162 u46 46),Z5798,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2979 121),(R (R (R Z7385 u40 40) u104 104) u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z503,Z4511,Z503,Z503⟩,⟨Z1346,(R (R Z5466 u91 91) u106 106),Z1346,Z1346⟩,⟨Z2407,Z6150,Z2407,Z2407⟩,⟨Z3237,Z7597,Z3237,Z3237⟩⟩,⟨⟨(R u78 Z686 78),Z4692,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1623 32),Z5555,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u124 Z2697 124),(R Z6588 u46 46),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3538,(R Z7732 u64 64),Z3538,Z3538⟩⟩,⟨⟨(R u86 Z903 86),(R Z5005 u15 15),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u53 Z1874 53),Z5707,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 (R u23 Z2819 23) 53),(R (R Z6986 u40 40) u104 104),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩,Z3787⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35858 ok35858)
