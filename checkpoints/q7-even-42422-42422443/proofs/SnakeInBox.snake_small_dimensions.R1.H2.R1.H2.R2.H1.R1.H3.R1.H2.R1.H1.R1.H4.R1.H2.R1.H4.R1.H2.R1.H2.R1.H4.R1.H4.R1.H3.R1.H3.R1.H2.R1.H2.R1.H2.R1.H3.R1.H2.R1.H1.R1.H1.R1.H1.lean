import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s38226 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326247) (lf 999895884366217238) (lf 90117)) (node (lf 8486322024707362447494) (lf 963883579015348302) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 5973352521) (lf 8486466144289054965814) (lf 5973352521) (lf 5973352521)) (node (lf 107598678076771388835266596) (lf 1022413883442593828) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1646737) (lf 3211609) (lf 855775199403229216) (lf 1646737)) (node (lf 131403384938639) (lf 1135033558861054054) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898083468) (lf 9298194953222417596492) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224444023323630321834) (lf 127558584074344) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5570256915) (lf 95666437472300) (lf 936852087592583204) (lf 5570256915)) (node (lf 9002839869819446395028) (lf 1135026961187029036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106587207) (lf 9372081014206750490710) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389566565) (lf 8117360102938608271372) (lf 8389566565) (lf 8389566565))) (node (node (lf 120957017686156) (lf 1008905279020367879) (lf 122058542874680) (lf 120957017686156)) (node (lf 140200551866551) (lf 8264979113515059462196) (lf 140200551866551) (lf 140200551866551)) (node (lf 139103053766861) (lf 1022405086275698708) (lf 139103053766861) (lf 139103053766861)) (node (lf 2089087) (lf 8117504219226196017166) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1138823) (lf 3408183) (lf 8560172038198548529174) (lf 1138823)) (node (lf 15637749927) (lf 15033171975) (lf 15637749927) (lf 15637749927)) (node (lf 6107537483) (lf 113262180548666) (lf 6107537483) (lf 6107537483)) (node (lf 108203214782563297027211302) (lf 1022424878693253158) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 909820592747806859) (lf 3490145) (lf 7969822190140798730272) (lf 909820592747806859)) (node (lf 7583703057) (lf 95665028186156) (lf 7583703057) (lf 7583703057)) (node (lf 122609439695047) (lf 1008919573745631310) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584211047) (lf 1022435875957178438) (lf 7584211047) (lf 7584211047))) (node (node (lf 1237015) (lf 123154228576300) (lf 122058408509478) (lf 1237015)) (node (lf 135802102669463) (lf 8043591159733843034158) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 9372081019704308629600) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089207) (lf 6124994650483552600078) (lf 2089207) (lf 2089207))) (node (node (lf 6509830169) (lf 12214919222) (lf 122059079778374) (lf 6509830169)) (node (lf 13356277955) (lf 123157382692916) (lf 13356277955) (lf 13356277955)) (node (lf 9371954918371161194702) (lf 124804636295190) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 17047716064) (lf 855771900062990356) (lf 17047716064) (lf 17047716064)))) (node (node (node (lf 1220741) (lf 3375425) (lf 122056796831770) (lf 1220741)) (node (lf 12550791339) (lf 16912539772) (lf 12550791339) (lf 12550791339)) (node (lf 51132727140427) (lf 9371909862027747311674) (lf 51132727140427) (lf 51132727140427)) (node (lf 108807456308923179341512744) (lf 1022431476434206768) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 113811198697611) (lf 3391851) (lf 1044939577892864032) (lf 113811198697611)) (node (lf 12148170915) (lf 927843783054671916) (lf 12148170915) (lf 12148170915)) (node (lf 62128917192783) (lf 138552827412566) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144045712428351662) (lf 846754804666581004) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 5972893719) (lf 837765197262700590) (lf 882808892869345328) (lf 5972893719)) (node (lf 3825655849) (lf 8043708253324154880046) (lf 3825655849) (lf 3825655849)) (node (lf 12691792317210438467608) (lf 1022408384273760268) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2007273) (lf 846764700405596174) (lf 2007273) (lf 2007273))) (node (node (lf 55528894341157) (lf 981886979388424199) (lf 990910678028746840) (lf 55528894341157)) (node (lf 918844288368394372) (lf 9371954894725486215220) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123710025179345) (lf 138003608682518) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178765) (lf 990896381559013396) (lf 3178765) (lf 3178765)))) (node (node (node (lf 335889) (lf 3457357) (lf 127556100358170) (lf 335889)) (node (lf 11142049619144025096206) (lf 1135030260326170720) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 121509793849485) (lf 9371873843126332932172) (lf 121509793849485) (lf 121509793849485)) (node (lf 909355) (lf 1044959920468590648) (lf 909355) (lf 909355))) (node (node (lf 5436219409) (lf 3375485) (lf 8560280130087163756576) (lf 5436219409)) (node (lf 103916265447603) (lf 1008919572671741996) (lf 103916265447603) (lf 103916265447603)) (node (lf 123709085556881) (lf 15435956326) (lf 123709085556881) (lf 123709085556881)) (node (lf 679987) (lf 6125039685380314759180) (lf 679987) (lf 679987))) (node (node (lf 14564139161) (lf 1144009971790233646) (lf 8117459201921619902512) (lf 14564139161)) (node (lf 11585104749883086422042) (lf 9298167915131978907694) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 121510733439179) (lf 1022405085873045518) (lf 121510733439179) (lf 121510733439179)) (node (lf 2089211) (lf 999900281875922958) (lf 2089211) (lf 2089211))) (node (node (lf 88858040197222780681601030) (lf 13690830853) (lf 8117540284307098763344) (lf 88858040197222780681601030)) (node (lf 127007486173379) (lf 8265060179407863906358) (lf 127007486173379) (lf 127007486173379)) (node (lf 8302034753247350751392) (lf 1022407286104293408) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3277079) (lf 7674566193072293806102) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548871) (lf 3457325) (lf 8560117995003019984918) (lf 548871)) (node (lf 3288670247) (lf 113258758275150) (lf 3288670247) (lf 3288670247)) (node (lf 14027399367) (lf 8486511180285328752694) (lf 14027399367) (lf 14027399367)) (node (lf 134705812644005) (lf 124807321780260) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 7379454317793767374980) (lf 3342681) (lf 6789194540624220913696) (lf 7379454317793767374980)) (node (lf 8781442908838841073806) (lf 138547391594608) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12322920481182758551622) (lf 123159127523406) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7584194637) (lf 124809066823768) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013723795) (lf 100064484048940) (lf 990896382632755236) (lf 12013723795)) (node (lf 31339772796967) (lf 1144037459110920236) (lf 31339772796967) (lf 31339772796967)) (node (lf 12618104419007622332438) (lf 9298167939321234718810) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007269) (lf 122058408296460) (lf 2007269) (lf 2007269))) (node (node (lf 990895282853150860) (lf 98964972896308) (lf 8117504242315940200504) (lf 990895282853150860)) (node (lf 1144019321196298414) (lf 7600977391653600460852) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 16980386013) (lf 1022418280415428628) (lf 16980386013) (lf 16980386013)) (node (lf 210015244730478) (lf 999920073085517838) (lf 210015244730478) (lf 210015244730478)))) (node (node (node (lf 1204363) (lf 3211577) (lf 8117504223624242528278) (lf 1204363)) (node (lf 12416589993) (lf 15301640199) (lf 12416589993) (lf 12416589993)) (node (lf 6107521091) (lf 9298086856935755857978) (lf 6107521091) (lf 6107521091)) (node (lf 128108608413863) (lf 1022435873809694758) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9887797105876965343236) (lf 3424613) (lf 891816091050360864) (lf 9887797105876965343236)) (node (lf 97318457376912) (lf 918833285130780716) (lf 97318457376912) (lf 97318457376912)) (node (lf 131405532684431) (lf 9298185947122674466894) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523735143) (lf 1044959921408114758) (lf 8523735143) (lf 8523735143))) (node (node (lf 118207768879251) (lf 8926396460) (lf 122058542727206) (lf 118207768879251)) (node (lf 105015642742935) (lf 9297969756748374245422) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 1135032458745348196) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783975) (lf 7305586271203111387150) (lf 17114783975) (lf 17114783975))) (node (node (lf 123156108083344) (lf 100064618741814) (lf 990910677894529112) (lf 123156108083344)) (node (lf 14161600707) (lf 139650057355316) (lf 14161600707) (lf 14161600707)) (node (lf 1144037465621446862) (lf 1022413882503069718) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3293443) (lf 7231862348601457147924) (lf 3293443) (lf 3293443)))) (node (node (node (lf 188423) (lf 3522881) (lf 990888681219162138) (lf 188423)) (node (lf 837765199679471754) (lf 17046757502) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132727140421) (lf 1008908578629353530) (lf 51132727140421) (lf 51132727140421)) (node (lf 15638257893) (lf 124809469362224) (lf 15638257893) (lf 15638257893))) (node (node (lf 927837190414786694) (lf 3408241) (lf 8117450185926272122912) (lf 927837190414786694)) (node (lf 12282388627) (lf 102262098051116) (lf 12282388627) (lf 12282388627)) (node (lf 62127843418129) (lf 126458467762266) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312605488510795824) (lf 855765302456254476) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3825475609) (lf 11677319173) (lf 990895283926433840) (lf 3825475609)) (node (lf 11511025036863824265240) (lf 123156980039726) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564384921) (lf 124807187365900) (lf 14564384921) (lf 14564384921)) (node (lf 16443580601) (lf 8117288046444081840142) (lf 16443580601) (lf 16443580601))) (node (node (lf 125905424130211) (lf 102262098051077) (lf 127558248546408) (lf 125905424130211)) (node (lf 1026932878649892996) (lf 9371981916323250487348) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123710025113761) (lf 124805710135322) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293453) (lf 104463671181334) (lf 3293453) (lf 3293453)))) (node (node (node (lf 598057) (lf 3440975) (lf 1044949469739221018) (lf 598057)) (node (lf 11142328842320922066958) (lf 1035953265466703879) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 130306960662733) (lf 125358016593996) (lf 130306960662733) (lf 130306960662733)) (node (lf 1958125) (lf 124807724630084) (lf 1958125) (lf 1958125))) (node (node (lf 14026940559) (lf 3473789) (lf 6789194542823244169252) (lf 14026940559)) (node (lf 103915996995733) (lf 14630469676) (lf 103915996995733) (lf 103915996995733)) (node (lf 1008921229322190992) (lf 17046683760) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007251) (lf 855771899526119436) (lf 2007251) (lf 2007251))) (node (node (lf 6107389979) (lf 918833288956182580) (lf 999913478297354288) (lf 6107389979)) (node (lf 105015911276715) (lf 1135002771931398190) (lf 105015911276715) (lf 105015911276715)) (node (lf 1126021967399051466) (lf 1022418280012775438) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 68727329366109) (lf 972880883135217678) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 88859811120685952352403462) (lf 1008918475643289676) (lf 999920078051573848) (lf 88859811120685952352403462)) (node (lf 8486430125394151096454) (lf 8265069186607118663734) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811043) (lf 103364831240224) (lf 811043) (lf 811043)) (node (lf 3490079) (lf 8560009908611962896406) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 286739) (lf 3457327) (lf 990895282181603350) (lf 286739)) (node (lf 3825541157) (lf 14362001413) (lf 3825541157) (lf 3825541157)) (node (lf 14564270277) (lf 8486529194683838267446) (lf 14564270277) (lf 14564270277)) (node (lf 9003074085041039229092) (lf 1022431475628900388) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 2885787659) (lf 3490139) (lf 7674638256163890004000) (lf 2885787659)) (node (lf 1450033) (lf 1144052852743716988) (lf 1450033) (lf 1450033)) (node (lf 122609573945547) (lf 139651802185806) (lf 122609573945547) (lf 122609573945547)) (node (lf 8389501005) (lf 127558584090728) (lf 8389501005) (lf 8389501005))) (node (node (lf 10182836929063844724740) (lf 112155286667271) (lf 8560280132286187012132) (lf 10182836929063844724740)) (node (lf 11437512780695877238806) (lf 1144039658134208556) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610110881991) (lf 1026943867859796064) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443547829) (lf 7674728317161321299980) (lf 16443547829) (lf 16443547829))) (node (node (lf 1812127759) (lf 1144013269854748677) (lf 8560280143281303289912) (lf 1812127759)) (node (lf 3825606689) (lf 8486421107193269551156) (lf 3825606689) (lf 3825606689)) (node (lf 123710025195727) (lf 1022424877485293588) (lf 123710025195727) (lf 123710025195727)) (node (lf 17114718431) (lf 6789077440436839301140) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1597587) (lf 3326265) (lf 999920073622388758) (lf 1597587)) (node (lf 1400875) (lf 15436144742) (lf 1400875) (lf 1400875)) (node (lf 14698520779) (lf 125356808634426) (lf 14698520779) (lf 14698520779)) (node (lf 9076843046387410583718) (lf 1022418282294476848) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 13758472331) (lf 3424615) (lf 122058408460320) (lf 13758472331)) (node (lf 1466419) (lf 1008905279020367916) (lf 1466419) (lf 1466419)) (node (lf 8781587041621250719886) (lf 9371981930616901648462) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523735087) (lf 1044959922079203408) (lf 8523735087) (lf 8523735087))) (node (node (lf 963853893275631750) (lf 138547391594540) (lf 999917875672842278) (lf 963853893275631750)) (node (lf 7010591510958326464662) (lf 837765195719196718) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076770979996205891734) (lf 9372081023002843512934) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781943) (lf 792711602964217870) (lf 16577781943) (lf 16577781943))) (node (node (lf 11476967587) (lf 1144014369836744758) (lf 990899682912469060) (lf 11476967587)) (node (lf 55530505183301) (lf 9298122882434240004148) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332555800609) (lf 124807321665558) (lf 53332555800609) (lf 53332555800609)) (node (lf 3547567) (lf 846773496901402644) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1237127) (lf 3227973) (lf 12752224282) (lf 1237127)) (node (lf 90673421184014633310388236) (lf 1135024762163740679) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 59929625468997) (lf 9298185936127558189114) (lf 59929625468997) (lf 59929625468997)) (node (lf 15638241449) (lf 124807321944120) (lf 15638241449) (lf 15638241449))) (node (node (lf 2214731791) (lf 3506545) (lf 8560181050895361425440) (lf 2214731791)) (node (lf 1482805) (lf 13690830892) (lf 1482805) (lf 1482805)) (node (lf 101553901350691461298454544) (lf 125359358771296) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 958563) (lf 5903633720499123699724) (lf 958563) (lf 958563))) (node (node (lf 10805780631) (lf 1026916379263352837) (lf 936853187909517360) (lf 10805780631)) (node (lf 12416639129) (lf 139649654702126) (lf 12416639129) (lf 12416639129)) (node (lf 1794139) (lf 1022431474018287628) (lf 1794139) (lf 1794139)) (node (lf 1777849) (lf 8117306060842591354894) (lf 1777849) (lf 1777849))) (node (node (lf 1026913085091496068) (lf 1135009369000722437) (lf 8560226106682844512324) (lf 1026913085091496068)) (node (lf 98530627489893313900199942) (lf 7600896327959819272246) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709890961569) (lf 15235252250) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178773) (lf 122055857225750) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1384583) (lf 3178833) (lf 6493992592248802672672) (lf 1384583)) (node (lf 97318524477583) (lf 125353386180708) (lf 97318524477583) (lf 97318524477583)) (node (lf 121509793800333) (lf 139651667968076) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941675) (lf 124808529936464) (lf 1941675) (lf 1941675))) (node (node (lf 11879587985) (lf 3383707) (lf 7674638258362913259556) (lf 11879587985)) (node (lf 101716973625493) (lf 917548) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107619411) (lf 9298167937122211463254) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 999887087601975308) (lf 2023603) (lf 2023603))) (node (node (lf 12684894349) (lf 12080685108) (lf 999920075367219248) (lf 12684894349)) (node (lf 1126003273486450858) (lf 7527091336166825705524) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 53332555817037) (lf 1022425976594284558) (lf 53332555817037) (lf 53332555817037)) (node (lf 1711436586065690716) (lf 936853185627815950) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 127005338443943) (lf 112159112429644) (lf 127005338443943) (lf 127005338443943)) (node (lf 1646665) (lf 119858981978166) (lf 1646665) (lf 1646665)) (node (lf 1859747) (lf 1022424878290599968) (lf 1859747) (lf 1859747)) (node (lf 3227941) (lf 999890386807996438) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 990896381693231126) (lf 1138821)) (node (lf 7046897705) (lf 14630821978) (lf 7046897705) (lf 7046897705)) (node (lf 15638143177) (lf 112162668904506) (lf 15638143177) (lf 15638143177)) (node (lf 1892455) (lf 1022413883576811558) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 3342685) (lf 8560081971703559094304) (lf 11476770955)) (node (lf 3288702993) (lf 11677319212) (lf 3288702993) (lf 3288702993)) (node (lf 114912858267791) (lf 8265123242996786741326) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906676941) (lf 1022438074846249028) (lf 15906676941) (lf 15906676941))) (node (node (lf 1243022086067363844) (lf 360453) (lf 999895885439959078) (lf 1243022086067363844)) (node (lf 105015777091751) (lf 139646433361964) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441649815) (lf 9298194964217533874272) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800631) (lf 999920072951300108) (lf 8523800631) (lf 8523800631))) (node (node (lf 1318945) (lf 837769595309211702) (lf 120959031279708) (lf 1318945)) (node (lf 175925618933792) (lf 9298086853637220974644) (lf 175925618933792) (lf 175925618933792)) (node (lf 122610245099727) (lf 1022435872601735188) (lf 122610245099727) (lf 122610245099727)) (node (lf 9408965512754617893054) (lf 720657306387431444) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 172037) (lf 3473723) (lf 882793492458504218) (lf 172037)) (node (lf 3020251147) (lf 1106032) (lf 3020251147) (lf 3020251147)) (node (lf 13893197963) (lf 139650460008506) (lf 13893197963) (lf 13893197963)) (node (lf 62129454243913) (lf 124807321878576) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5301985295) (lf 3260777) (lf 936853186835775520) (lf 5301985295)) (node (lf 3959840803) (lf 837769590141796396) (lf 3959840803) (lf 3959840803)) (node (lf 1712209) (lf 119861129461846) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 1044959922616074328) (lf 16040911023) (lf 16040911023))) (node (node (lf 1253401) (lf 810743599498428462) (lf 855785096081768496) (lf 1253401)) (node (lf 9076653869361651826838) (lf 8043699246124900122670) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348809) (lf 1022399588180606988) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023609) (lf 990869989521309710) (lf 2023609) (lf 2023609))) (node (node (lf 8338730055520019054755) (lf 12483338298) (lf 972891881472720976) (lf 8338730055520019054755)) (node (lf 11953940561512599404548) (lf 9298140896832749518900) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1585320401323032608) (lf 1022435872735952918) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3227913) (lf 7969822183543728963604) (lf 3227913) (lf 3227913)))) (node (node (node (lf 204807) (lf 3211591) (lf 114361960628250) (lf 204807)) (node (lf 1433647) (lf 1026943867054456839) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 113263388508236) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007725) (lf 1022431476971077688) (lf 1007725) (lf 1007725))) (node (node (lf 3288473613) (lf 3252619) (lf 8560226086891635212320) (lf 3288473613)) (node (lf 11363716797751741530148) (lf 112157702848556) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 114912858316945) (lf 139653010145376) (lf 114912858316945) (lf 114912858316945)) (node (lf 974931) (lf 999881590043754508) (lf 974931) (lf 974931))) (node (node (lf 12416393365) (lf 95666438012974) (lf 1044939578966605872) (lf 12416393365)) (node (lf 1531963) (lf 8265123225404600696878) (lf 1531963) (lf 1531963)) (node (lf 12765696388745191309338) (lf 1044959917515800588) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1040507) (lf 7674638246268285353998) (lf 1040507) (lf 1040507))) (node (node (lf 1368103) (lf 1144016568860000314) (lf 8117504250012521594950) (lf 1368103)) (node (lf 127007083520195) (lf 9297996782744185028662) (lf 127007083520195) (lf 127007083520195)) (node (lf 15101272273) (lf 124809065988122) (lf 15101272273) (lf 15101272273)) (node (lf 3293461) (lf 6789122477532624715798) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1384581) (lf 3342673) (lf 7674584212968361459744) (lf 1384581)) (node (lf 105015105904807) (lf 1135032459483644004) (lf 105015105904807) (lf 105015105904807)) (node (lf 8117504253868195217548) (lf 1008918474234003532) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859787) (lf 124809335242844) (lf 1859787) (lf 1859787))) (node (node (lf 1204243) (lf 3506559) (lf 7305739405685070168100) (lf 1204243)) (node (lf 134702322458773) (lf 117655261069356) (lf 134702322458773) (lf 134702322458773)) (node (lf 14698569923) (lf 9298185951520720978006) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 999890386136907788) (lf 1859763) (lf 1859763))) (node (node (lf 14832279693) (lf 963869282075574279) (lf 1044938479991849016) (lf 14832279693)) (node (lf 16980091067) (lf 9297978767246163886132) (lf 16980091067) (lf 16980091067)) (node (lf 1567305453124927564) (lf 124809469083662) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 16980484285) (lf 1044939576684904462) (lf 16980484285) (lf 16980484285))) (node (node (lf 127005875364007) (lf 1135019265344110668) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047028807) (lf 12214730806) (lf 7047028807) (lf 7047028807)) (node (lf 64328208785445) (lf 1022438072430329888) (lf 64328208785445) (lf 64328208785445)) (node (lf 3162407) (lf 7305703369191469744150) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90119) (lf 3375405) (lf 7674674279463350894614) (lf 90119)) (node (lf 8486322024707295297670) (lf 1026933973664432206) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047094345) (lf 9298122883533751631926) (lf 7047094345) (lf 7047094345)) (node (lf 130307766132933) (lf 1022418281489170468) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1384601) (lf 3227993) (lf 7674593220167616217120) (lf 1384601)) (node (lf 131404458745999) (lf 1135033558256893959) (lf 131404458745999) (lf 131404458745999)) (node (lf 1695823) (lf 1135019264605814860) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 124807724646468) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 95666571690028) (lf 122058408493092) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 1035951066443415596) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 8412724223781565628506) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566517) (lf 846777894411108364) (lf 8389566517) (lf 8389566517))) (node (node (lf 120958896832660) (lf 1026919680013271092) (lf 1044939579503476792) (lf 120958896832660)) (node (lf 140200551866543) (lf 8412553066105004310580) (lf 140200551866543) (lf 140200551866543)) (node (lf 14832853197) (lf 1022407285298987028) (lf 14832853197) (lf 14832853197)) (node (lf 1720444884832141422) (lf 999913476015652878) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1204359) (lf 3424567) (lf 7674737329858134196246) (lf 1204359)) (node (lf 11879653541) (lf 15033491552) (lf 11879653541) (lf 11879653541)) (node (lf 5302214723) (lf 8265069188806141919290) (lf 5302214723) (lf 5302214723)) (node (lf 131407277777095) (lf 1022425978204897318) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1155085) (lf 3514795) (lf 999900283083882528) (lf 1155085)) (node (lf 91882494582086001678942224) (lf 1135002771930857516) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 113813078204559) (lf 9298167932724164952142) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523751535) (lf 1022438074980466758) (lf 8523751535) (lf 8523751535))) (node (node (lf 3691175955) (lf 125353251864620) (lf 1044938478783889446) (lf 3691175955)) (node (lf 105015642841255) (lf 8264952088618760306734) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804653068487) (lf 1035953266137808996) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023655) (lf 6493929531958414721038) (lf 2023655) (lf 2023655))) (node (node (lf 6509830161) (lf 1008906381015384118) (lf 972891881338503248) (lf 6509830161)) (node (lf 13624713411) (lf 125356405981236) (lf 13624713411) (lf 13624713411)) (node (lf 1008928926708973774) (lf 1022405086409916438) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3162371) (lf 7674566191972782178324) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1351813) (lf 3408193) (lf 122056931065882) (lf 1351813)) (node (lf 11745452171) (lf 17046683653) (lf 11745452171) (lf 11745452171)) (node (lf 44535388921869) (lf 8412697184591615311930) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282128667113555558440) (lf 936845487771353136) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 783705509597364358) (lf 3457387) (lf 7305793446681575456800) (lf 783705509597364358)) (node (lf 12148170899) (lf 12482723884) (lf 12148170899) (lf 12148170899)) (node (lf 62127843434513) (lf 139652339056726) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129454063665) (lf 7674485122781442850828) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214797333) (lf 918829990421299246) (lf 891816092124102704) (lf 2214797333)) (node (lf 3825655833) (lf 8265069182209072152622) (lf 3825655833) (lf 3825655833)) (node (lf 1549291054346862616) (lf 1022413881831981068) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 2007257) (lf 855771899660337166) (lf 2007257) (lf 2007257))) (node (node (lf 88253503491431971867082756) (lf 1008908580038639674) (lf 122060287754328) (lf 88253503491431971867082756)) (node (lf 8412634141899923931268) (lf 9298185932829023305780) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101321433) (lf 1044959918186889238) (lf 15101321433) (lf 15101321433)) (node (lf 3195149) (lf 122058542579732) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598033) (lf 3490125) (lf 972891874627551258) (lf 598033)) (node (lf 11142328842871013457958) (lf 1135030260460388448) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 121510062301381) (lf 117661435084876) (lf 121510062301381) (lf 121510062301381)) (node (lf 811051) (lf 12752224355) (lf 811051) (lf 811051))) (node (node (lf 9731956877) (lf 3391869) (lf 1044957170078908448) (lf 9731956877)) (node (lf 101716973740197) (lf 113257214492716) (lf 101716973740197) (lf 101716973740197)) (node (lf 1008921229322191048) (lf 138553901154406) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 111830139851395718072385586) (lf 6493974566855176880140) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6107127827) (lf 819754097288069172) (lf 999907980739133488) (lf 6107127827)) (node (lf 105016045559987) (lf 9298185929530488422446) (lf 105016045559987) (lf 105016045559987)) (node (lf 122610245066955) (lf 1022407284896333838) (lf 122610245066955) (lf 122610245066955)) (node (lf 2056411) (lf 8560117990604973473806) (lf 2056411) (lf 2056411))) (node (node (lf 88859811084653856798556166) (lf 13691297868) (lf 999917878491414608) (lf 88859811084653856798556166)) (node (lf 127008023044291) (lf 8412634131997808754742) (lf 127008023044291) (lf 127008023044291)) (node (lf 827491) (lf 1022408385615937568) (lf 827491) (lf 827491)) (node (lf 3293463) (lf 7969714098252183502870) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 155659) (lf 3522861) (lf 104466222333974) (lf 155659)) (node (lf 3825541159) (lf 1135020364721520718) (lf 3825541159) (lf 3825541159)) (node (lf 14564270279) (lf 1008906379606097974) (lf 14564270279) (lf 14564270279)) (node (lf 128108474179749) (lf 1022424878559035428) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1138699) (lf 3359067) (lf 846773497706709024) (lf 1138699)) (node (lf 8781505959783715651726) (lf 138547525812336) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364581849158054887438) (lf 126457662455886) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584194605) (lf 124809335259228) (lf 7584194605) (lf 7584194605))) (node (node (lf 14161207443) (lf 100064618266668) (lf 122058542710820) (lf 14161207443)) (node (lf 31339772698647) (lf 1035953265466703916) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110882003) (lf 1026940569324912730) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007221) (lf 936853185493598220) (lf 2007221) (lf 2007221))) (node (node (lf 2214813719) (lf 98965107114036) (lf 999913478834225208) (lf 2214813719)) (node (lf 139650796044470) (lf 112162266251316) (lf 139650796044470) (lf 139650796044470)) (node (lf 16980353229) (lf 103364025933844) (lf 16980353229) (lf 16980353229)) (node (lf 1720444884832141422) (lf 1044957168870948878) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1335435) (lf 3227961) (lf 999913476552523798) (lf 1335435)) (node (lf 15637815465) (lf 15301927012) (lf 15637815465) (lf 15637815465)) (node (lf 6107521035) (lf 117660227125306) (lf 6107521035) (lf 6107521035)) (node (lf 131407143297191) (lf 1022438072832983078) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000834017446539126980612) (lf 3457381) (lf 936852087324147744) (lf 81000834017446539126980612)) (node (lf 11879694480) (lf 927840484519739436) (lf 11879694480) (lf 11879694480)) (node (lf 131406606491791) (lf 9371972923417646891086) (lf 131406606491791) (lf 131406606491791)) (node (lf 7449927759) (lf 1022435876628267088) (lf 7449927759) (lf 7449927759))) (node (node (lf 118209782161559) (lf 7516553223) (lf 999906880556400678) (lf 118209782161559)) (node (lf 135802505322663) (lf 9371756733043346669614) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571270) (lf 1144039658134306916) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783959) (lf 7674521152677973508110) (lf 17114783959) (lf 17114783959))) (node (node (lf 2617548835) (lf 1135007170581987382) (lf 122060287737944) (lf 2617548835)) (node (lf 14161633475) (lf 8043744285419708792884) (lf 14161633475) (lf 14161633475)) (node (lf 1144036915530088654) (lf 1022418280549646358) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3416479) (lf 8117306064141126238228) (lf 3416479) (lf 3416479)))) (node (node (node (lf 319495) (lf 3547567) (lf 122057602236442) (lf 319495)) (node (lf 26941055082509) (lf 1026938369496236037) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 9298167921729048674362) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257865) (lf 1044959919931719728) (lf 15638257865) (lf 15638257865))) (node (node (lf 927837190347636870) (lf 3441009) (lf 8560172043696106668064) (lf 927837190347636870)) (node (lf 12550824099) (lf 1135009369000722476) (lf 12550824099) (lf 12550824099)) (node (lf 62128917192721) (lf 14630649946) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312605488242360368) (lf 7231790286609372577804) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5972959257) (lf 11678031918) (lf 122058408591408) (lf 5972959257)) (node (lf 101717107974297) (lf 125356003328046) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101272265) (lf 124807321583628) (lf 15101272265) (lf 15101272265)) (node (lf 16443449529) (lf 999887087736193038) (lf 16443449529) (lf 16443449529))) (node (node (lf 125906229436579) (lf 102263507779642) (lf 8560181070686570725444) (lf 125906229436579)) (node (lf 1630279) (lf 1135006070466281524) (lf 1630279) (lf 1630279)) (node (lf 15101321377) (lf 124806381305882) (lf 15101321377) (lf 15101321377)) (node (lf 3326221) (lf 882787994900316182) (lf 3326221) (lf 3326221)))) (node (node (node (lf 79791760605869320014184452) (lf 3457359) (lf 122060555386906) (lf 79791760605869320014184452)) (node (lf 105015240155307) (lf 1035953267681312868) (lf 105015240155307) (lf 105015240155307)) (node (lf 121510062301325) (lf 126457528238156) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941731) (lf 108864268427334) (lf 1941731) (lf 1941731))) (node (node (lf 10805715085) (lf 3506557) (lf 846773497975144484) (lf 10805715085)) (node (lf 99517816152213) (lf 15033172012) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008921229322158224) (lf 139654889193596) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007219) (lf 7231844329804901122060) (lf 2007219) (lf 2007219))) (node (node (lf 10805747853) (lf 918833289090400308) (lf 8117540266714912718896) (lf 10805747853)) (node (lf 9224227824150620029098) (lf 1144009971320356910) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1126020867820241098) (lf 103363623280654) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 14020088513050675347548) (lf 990895281644732430) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 96218610196643) (lf 1008918473160097799) (lf 1044957174105440348) (lf 96218610196643)) (node (lf 8486466154191170060422) (lf 8486430115492035936310) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876195) (lf 124807187529760) (lf 1876195) (lf 1876195)) (node (lf 3522847) (lf 855774099220496406) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 548883) (lf 3506479) (lf 122058408378390) (lf 548883)) (node (lf 7046766629) (lf 14362386518) (lf 7046766629) (lf 7046766629)) (node (lf 15638012101) (lf 9298194941127789690934) (lf 15638012101) (lf 15638012101)) (node (lf 8707908163813707907236) (lf 1022435873675477028) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 5033271307) (lf 3539291) (lf 7969786161343779700768) (lf 5033271307)) (node (lf 3288719405) (lf 810743593928343596) (lf 3288719405) (lf 3288719405)) (node (lf 114912858300559) (lf 8486466157483194499150) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389500973) (lf 1022425980218163268) (lf 8389500973) (lf 8389500973))) (node (node (lf 1243006692703223812) (lf 112159246352428) (lf 6789194543922755797030) (lf 1243006692703223812)) (node (lf 105015777091763) (lf 1135033558256893996) (lf 105015777091763) (lf 105015777091763)) (node (lf 135804653084887) (lf 9298185957018279116896) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023543) (lf 999906878811570188) (lf 2023543) (lf 2023543))) (node (node (lf 157232310468630) (lf 1144013270325116980) (lf 107764891746372) (lf 157232310468630)) (node (lf 21475295280) (lf 918833287546896436) (lf 21475295280) (lf 21475295280)) (node (lf 123710025162959) (lf 1022425976996937748) (lf 123710025162959) (lf 123710025162959)) (node (lf 17114718399) (lf 855766402504769556) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1597603) (lf 3359035) (lf 1044957169407819798) (lf 1597603)) (node (lf 3154485291) (lf 917509) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 126456320278586) (lf 13758980235) (lf 13758980235)) (node (lf 9076870067985174806694) (lf 103365904982064) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13758505101) (lf 3457383) (lf 1044938478381236256) (lf 13758505101)) (node (lf 3691421747) (lf 98963563118636) (lf 3691421747) (lf 3691421747)) (node (lf 8781650092566125297806) (lf 1135020364117442638) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449731119) (lf 1022438076188426328) (lf 7449731119) (lf 7449731119))) (node (node (lf 7896026202252887867526) (lf 138546786959367) (lf 8560262118987189125158) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 9371783754641110941742) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061472918) (lf 16845865059) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577650871) (lf 104463134310414) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013838499) (lf 918836587491065914) (lf 122058945577028) (lf 12013838499)) (node (lf 11953832472922519257092) (lf 8265123228703135580212) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 53332555735073) (lf 1022424877619511318) (lf 53332555735073) (lf 53332555735073)) (node (lf 3383707) (lf 855780696156143636) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1368199) (lf 3260741) (lf 114361826410522) (lf 1368199)) (node (lf 11068532859376786292748) (lf 1135026961187028999) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 51132458639373) (lf 9371972912422530613306) (lf 51132458639373) (lf 51132458639373)) (node (lf 1049465172316979368) (lf 1022424879901212728) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3288473615) (lf 3539313) (lf 7969930276531855818784) (lf 3288473615)) (node (lf 31339638464533) (lf 981896874993221676) (lf 31339638464533) (lf 31339638464533)) (node (lf 101553901350691461164236816) (lf 126458870415456) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 958547) (lf 846759202713157644) (lf 958547) (lf 958547))) (node (node (lf 12416393367) (lf 1026916381478387758) (lf 972881984928546864) (lf 12416393367)) (node (lf 12416622761) (lf 8265105211006091182126) (lf 12416622761) (lf 12416622761)) (node (lf 51133398212635) (lf 1022435872064864268) (lf 51133398212635) (lf 51133398212635)) (node (lf 15638143161) (lf 7674593210272011567118) (lf 15638143161) (lf 15638143161))) (node (node (lf 8412526037914533249156) (lf 1135009369605242938) (lf 8560262135479863541828) (lf 8412526037914533249156)) (node (lf 98531217785703672605851654) (lf 102266795671606) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101305041) (lf 15235268634) (lf 15101305041) (lf 15101305041)) (node (lf 3195157) (lf 1044917583901573142) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1646727) (lf 3211601) (lf 6789140497428692369440) (lf 1646727)) (node (lf 105015240155279) (lf 1135032458745249797) (lf 105015240155279) (lf 105015240155279)) (node (lf 130305886822541) (lf 8486466156383682871372) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958115) (lf 118759873077336) (lf 1958115) (lf 1958115))) (node (node (lf 14027071633) (lf 3408255) (lf 999895885305741348) (lf 14027071633)) (node (lf 134702591025317) (lf 16912449580) (lf 134702591025317) (lf 134702591025317)) (node (lf 14698602707) (lf 9371954913417183887446) (lf 14698602707) (lf 14698602707)) (node (lf 2056419) (lf 6493992581253686394892) (lf 2056419) (lf 2056419))) (node (node (lf 14832377997) (lf 12080021511) (lf 104466222612536) (lf 14832377997)) (node (lf 1126004372998078634) (lf 7600878312461798129716) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 68725987057755) (lf 936826794463068174) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020088513050675347548) (lf 972881982646845454) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 100617059360931) (lf 112157702848519) (lf 100617059360931) (lf 100617059360931)) (node (lf 4899528773) (lf 123157516910646) (lf 4899528773) (lf 4899528773)) (node (lf 1876069) (lf 1022425977802244128) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 6789194535126662774806) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 122058542596118) (lf 1204357)) (node (lf 11342766245) (lf 14630838362) (lf 11342766245) (lf 11342766245)) (node (lf 8560262142083443769540) (lf 8265060181606887161914) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 57731273252903) (lf 1022418281623388198) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13624254603) (lf 3318163) (lf 846777895753285664) (lf 13624254603)) (node (lf 7583703085) (lf 963865983540641836) (lf 7583703085) (lf 7583703085)) (node (lf 131406606508239) (lf 9298140911126400680014) (lf 131406606508239) (lf 131406606508239)) (node (lf 16980484301) (lf 124809469526084) (lf 16980484301) (lf 16980484301))) (node (node (lf 12147925139) (lf 1089580) (lf 8560081975002093977638) (lf 12147925139)) (node (lf 105015777091735) (lf 1144052852273938476) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415255) (lf 9371981940512506298464) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798679) (lf 5534689832924518449166) (lf 7986798679) (lf 7986798679))) (node (node (lf 270361) (lf 927841587856785462) (lf 14899724476) (lf 270361)) (node (lf 175925618933792) (lf 9371873829932193398836) (lf 175925618933792) (lf 175925618933792)) (node (lf 140202699612375) (lf 1022438071625023508) (lf 140202699612375) (lf 140202699612375)) (node (lf 2089213) (lf 122055723008020) (lf 2089213) (lf 2089213)))) (node (node (node (lf 303109) (lf 3506491) (lf 936836688792256538) (lf 303109)) (node (lf 3154468899) (lf 16912449541) (lf 3154468899) (lf 3154468899)) (node (lf 14698504387) (lf 8265105217603160948794) (lf 14698504387) (lf 14698504387)) (node (lf 62129454243881) (lf 1022424879364341808) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 81605370723237347941498886) (lf 3309929) (lf 972881983854805024) (lf 81605370723237347941498886)) (node (lf 3959840787) (lf 918834384642424876) (lf 3959840787) (lf 3959840787)) (node (lf 53331750412365) (lf 123159664394326) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718415) (lf 124809469722716) (lf 17114718415) (lf 17114718415))) (node (node (lf 1677910037) (lf 819750798618968110) (lf 999900284157624368) (lf 1677910037)) (node (lf 9076653868811560468630) (lf 8265060175009817395246) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691792317210438467608) (lf 124803965206540) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577798361) (lf 122055320354830) (lf 16577798361) (lf 16577798361))) (node (node (lf 1351717) (lf 12482723847) (lf 990906279982235728) (lf 1351717)) (node (lf 11953940561512800755716) (lf 8486511179185817124916) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1585320401054597152) (lf 1022438071759241238) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260681) (lf 936852086518841364) (lf 3260681) (lf 3260681)))) (node (node (node (lf 598023) (lf 3260743) (lf 118760007204890) (lf 598023)) (node (lf 26941189349415) (lf 1035951066443415559) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510062301387) (lf 8265069198701746569292) (lf 121510062301387) (lf 121510062301387)) (node (lf 893003) (lf 1022435875017654328) (lf 893003) (lf 893003))) (node (node (lf 5435957261) (lf 3449251) (lf 999917875270189088) (lf 5435957261)) (node (lf 11363716797751741530132) (lf 1135019264605519916) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 123709085573321) (lf 15301738596) (lf 123709085573321) (lf 123709085573321)) (node (lf 974899) (lf 8559964867118130970636) (lf 974899) (lf 974899))) (node (node (lf 14563877013) (lf 95666572230702) (lf 7674728336952530599984) (lf 14563877013)) (node (lf 1414197357163462698) (lf 981880383795314734) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 104576584816600607743361050) (lf 1022398488803180558) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1007707) (lf 8117360104038119899150) (lf 1007707) (lf 1007707))) (node (node (lf 56628540153895) (lf 1144016568389681159) (lf 8560226107782356140102) (lf 56628540153895)) (node (lf 118211393167559) (lf 9371783759039157452854) (lf 118211393167559) (lf 118211393167559)) (node (lf 123709622460577) (lf 124809334456346) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326229) (lf 846764700942467094) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1646725) (lf 3424599) (lf 8117306070738196004896) (lf 1646725)) (node (lf 96218744414351) (lf 1144039658604183652) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707800064226900869260) (lf 9298167931624653324364) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859755) (lf 14899708003) (lf 1859755) (lf 1859755))) (node (node (lf 1543675923) (lf 3539327) (lf 8117396144929766834212) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 1135024762163740716) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14698569875) (lf 9371972927815693402198) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 846773496364531724) (lf 1728691) (lf 1728691))) (node (node (lf 14832607381) (lf 981883680853491719) (lf 936853188446388280) (lf 14832607381)) (node (lf 16980091061) (lf 7600896326860307644468) (lf 16980091061) (lf 16980091061)) (node (lf 12839492374438441861196) (lf 1044959917650018318) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 16980353213) (lf 7674728318260832927758) (lf 16980353213) (lf 16980353213))) (node (node (lf 6715398561535624495238) (lf 1144026464464650316) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436416069) (lf 138550679928886) (lf 5436416069) (lf 5436416069)) (node (lf 107598678076773038304280644) (lf 124809469231136) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211559) (lf 7674638250666331865110) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155655) (lf 3391789) (lf 7969822184643240591382) (lf 155655)) (node (lf 1384489) (lf 1035941173053407310) (lf 1384489) (lf 1384489)) (node (lf 7047159881) (lf 9298140897932261146678) (lf 7047159881) (lf 7047159881)) (node (lf 130307766132901) (lf 103365099675684) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1646745) (lf 3277145) (lf 999890387479085088) (lf 1646745)) (node (lf 7010555477762724118670) (lf 1144040758250029158) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523139599) (lf 1144026463994773580) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584194661) (lf 114361960783952) (lf 7584194661) (lf 7584194661))) (node (node (lf 12013707411) (lf 98964972404780) (lf 1044938478649671716) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 123152819290156) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104419557713788950) (lf 8486511200076538052698) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7852564533) (lf 7674674273965792755724) (lf 7852564533) (lf 7852564533))) (node (node (lf 120958896832652) (lf 1026919677798285319) (lf 999907981276004408) (lf 120958896832652)) (node (lf 140200551833775) (lf 837768494254080052) (lf 140200551833775) (lf 140200551833775)) (node (lf 16980353243) (lf 1022408384810631188) (lf 16980353243) (lf 16980353243)) (node (lf 1720444884832141422) (lf 8560226076996030562318) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1335431) (lf 3473719) (lf 999907978994302998) (lf 1335431)) (node (lf 12416524453) (lf 15301640197) (lf 12416524453) (lf 12416524453)) (node (lf 6107553867) (lf 8412643141396086767674) (lf 6107553867) (lf 6107553867)) (node (lf 135805324288199) (lf 936839988602601510) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 42334217707533) (lf 3375461) (lf 8560118000500578123808) (lf 42334217707533)) (node (lf 97318457376912) (lf 1144009971319816236) (lf 97318457376912) (lf 97318457376912)) (node (lf 122609439694991) (lf 9371954909019137376334) (lf 122609439694991) (lf 122609439694991)) (node (lf 7584211023) (lf 124809469542470) (lf 7584211023) (lf 7584211023))) (node (node (lf 5838921751) (lf 125351036813319) (lf 936853187238428710) (lf 5838921751)) (node (lf 105015642841239) (lf 8412526041208705155118) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976533143) (lf 9298194966416557129828) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023639) (lf 855766402102116366) (lf 2023639) (lf 2023639))) (node (node (lf 15100813465) (lf 1026920779524898870) (lf 990906279848018000) (lf 15100813465)) (node (lf 14161584323) (lf 12080513076) (lf 14161584323) (lf 14161584323)) (node (lf 1144037465621479638) (lf 1022407285433204758) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3195139) (lf 7969714097152671875092) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1613957) (lf 3440961) (lf 103365904564250) (lf 1613957)) (node (lf 12550758563) (lf 17046741118) (lf 12550758563) (lf 12550758563)) (node (lf 42336231399437) (lf 9298140900131284402234) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282160193960348811304) (lf 1022435874480783408) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 927820697673220230) (lf 3285391) (lf 7674728328156437577760) (lf 927820697673220230)) (node (lf 12550856883) (lf 963872580610506796) (lf 12550856883) (lf 12550856883)) (node (lf 62128917192781) (lf 123159932829786) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992464) (lf 5903624713299868942348) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3825410069) (lf 927837189676056622) (lf 936852088397889584) (lf 3825410069)) (node (lf 3825639465) (lf 927837188266770478) (lf 3825639465) (lf 3825639465)) (node (lf 15101272279) (lf 1022418279878557708) (lf 15101272279) (lf 15101272279)) (node (lf 2007225) (lf 7231844330904412749838) (lf 2007225) (lf 2007225))) (node (node (lf 88255274378863047984037892) (lf 1026922978548154426) (lf 122060556189788) (lf 88255274378863047984037892)) (node (lf 1026930679425286276) (lf 9371972909123995729972) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123710025179297) (lf 124805307432986) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244301) (lf 8117504222524730900500) (lf 3244301) (lf 3244301)))) (node (node (node (lf 335897) (lf 3359055) (lf 990906273405468698) (lf 335897)) (node (lf 11142328842871013457934) (lf 1144037459580928096) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 130306155323589) (lf 119860458373196) (lf 130306155323589) (lf 130306155323589)) (node (lf 614443) (lf 15235268796) (lf 614443) (lf 614443))) (node (node (lf 10805715087) (lf 3416479) (lf 6789149506826970382372) (lf 10805715087)) (node (lf 101716973740181) (lf 1135020364117164076) (lf 101716973740181) (lf 101716973740181)) (node (lf 8265082710607389065360) (lf 139653412798566) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023669) (lf 6789122472035066576908) (lf 2023669) (lf 2023669))) (node (node (lf 3959644171) (lf 837768495663366196) (lf 7969930285327948841008) (lf 3959644171)) (node (lf 105016045559979) (lf 9371972905825460846638) (lf 105016045559979) (lf 105016045559979)) (node (lf 9224371956933029675210) (lf 1022408384407977998) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056379) (lf 104466222268430) (lf 2056379) (lf 2056379))) (node (node (lf 88859811120682653817520134) (lf 13690830855) (lf 8560262142076933308496) (lf 88859811120682653817520134)) (node (lf 127008023109831) (lf 9298077847537477845046) (lf 127008023109831) (lf 127008023109831)) (node (lf 843875) (lf 1022413883174158368) (lf 843875) (lf 843875)) (node (lf 3326231) (lf 8117288050842128351254) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 286731) (lf 3359023) (lf 936852086653059094) (lf 286731)) (node (lf 7046766631) (lf 1135020364855738446) (lf 7046766631) (lf 7046766631)) (node (lf 15638012103) (lf 9298167919530025418806) (lf 15638012103) (lf 15638012103)) (node (lf 134706081079461) (lf 1022425978070679588) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1006739467) (lf 3391835) (lf 855780696961450016) (lf 1006739467)) (node (lf 8781505959783715618958) (lf 139646903238768) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322920481182758551566) (lf 13825343566) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8389501029) (lf 15235530942) (lf 8389501029) (lf 8389501029))) (node (node (lf 945853788350218387) (lf 102263507337260) (lf 8117504231320823922724) (lf 945853788350218387)) (node (lf 11437512781245968695334) (lf 125351842578476) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 119311441748167) (lf 9298185953719744233562) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549861) (lf 990896381022142476) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214813711) (lf 1135006070465789959) (lf 999917876880801848) (lf 2214813711)) (node (lf 139650796044462) (lf 8265060178308352278580) (lf 139650796044462) (lf 139650796044462)) (node (lf 1135030266232520908) (lf 124807187431444) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 17114783967) (lf 675621309711040532) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 1597579) (lf 3277113) (lf 8560226081394077073430) (lf 1597579)) (node (lf 15637881001) (lf 15435874309) (lf 15637881001) (lf 15637881001)) (node (lf 13893214411) (lf 119859250413626) (lf 13893214411) (lf 13893214411)) (node (lf 9076870068535266394310) (lf 138003608813606) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9887797121270128132100) (lf 3359079) (lf 972880884343177248) (lf 9887797121270128132100)) (node (lf 97318457376912) (lf 12080021548) (lf 97318457376912) (lf 97318457376912)) (node (lf 8781650092566125297862) (lf 1035941171509903438) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449927727) (lf 1022438075651555408) (lf 7449927727) (lf 7449927727))) (node (node (lf 118209782145171) (lf 9060614188) (lf 999907980068044838) (lf 118209782145171)) (node (lf 135802505322647) (lf 8264961095818015064110) (lf 135802505322647) (lf 135802505322647)) (node (lf 8191327264458147414166) (lf 9372081021903331885156) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783927) (lf 8117243010447808053262) (lf 17114783927) (lf 17114783927))) (node (node (lf 2886000675) (lf 1135007169977434119) (lf 122060556173404) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 8412679166894570913844) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1843297) (lf 103364160151574) (lf 1843297) (lf 1843297)) (node (lf 3482023) (lf 999890386673778708) (lf 3482023) (lf 3482023)))) (node (node (node (lf 581639) (lf 3178821) (lf 104465953128474) (lf 581639)) (node (lf 11068262641749675245580) (lf 1026938369496236039) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 59929625501773) (lf 9371954898024021098554) (lf 59929625501773) (lf 59929625501773)) (node (lf 15638257833) (lf 103366441852984) (lf 15638257833) (lf 15638257833))) (node (node (lf 1187857) (lf 3457393) (lf 8117459193125526880288) (lf 1187857)) (node (lf 12550824083) (lf 1144016568389681196) (lf 12550824083) (lf 12550824083)) (node (lf 101553310987325458780586000) (lf 138553095848026) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13577312604388730732592) (lf 7674512144379207122956) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5973155865) (lf 11678048302) (lf 1044938479454978096) (lf 5973155865)) (node (lf 12416639157) (lf 11677859886) (lf 12416639157) (lf 12416639157)) (node (lf 15101272217) (lf 1022424876948422668) (lf 15101272217) (lf 15101272217)) (node (lf 1908953) (lf 6493992582353198022670) (lf 1908953) (lf 1908953))) (node (node (lf 125906229469349) (lf 102262098051079) (lf 7969930296323065118788) (lf 125906229469349)) (node (lf 56630687899719) (lf 1144013269855240244) (lf 56630687899719) (lf 56630687899719)) (node (lf 123709890961617) (lf 124806918242330) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162383) (lf 936831191234068502) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1187975) (lf 3490127) (lf 1044956066809085978) (lf 1187975)) (node (lf 97318524510351) (lf 125353251962980) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323533) (lf 13691125836) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056429) (lf 124807858847814) (lf 2056429) (lf 2056429))) (node (node (lf 11879456909) (lf 3539325) (lf 855780697229885476) (lf 11879456909)) (node (lf 103916265447589) (lf 15301640236) (lf 103916265447589) (lf 103916265447589)) (node (lf 1008921229187940496) (lf 8486511197877514797142) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023651) (lf 7674566187574735667212) (lf 2023651) (lf 2023651))) (node (node (lf 12684894357) (lf 927840488345157684) (lf 999917876343930928) (lf 12684894357)) (node (lf 1126004373065261234) (lf 9372080992216517935150) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1126021967331868874) (lf 124807187382286) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1711436586065756268) (lf 122058408312846) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 100616656707747) (lf 1026932874152804428) (lf 100616656707747) (lf 100616656707747)) (node (lf 8486466157489772093574) (lf 9298086854736732602422) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1892579) (lf 124807321747488) (lf 1892579) (lf 1892579)) (node (lf 3178789) (lf 999889287296352278) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548899) (lf 3522863) (lf 936853186164686870) (lf 548899)) (node (lf 3825606697) (lf 14362402902) (lf 3825606697) (lf 3825606697)) (node (lf 14564335817) (lf 9372080996614564446262) (lf 14564335817) (lf 14564335817)) (node (lf 9003056068993060733092) (lf 1022438072698765348) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1812062219) (lf 3244381) (lf 8117360113933724549152) (lf 1812062219)) (node (lf 62125695688749) (lf 918829986595848236) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609573945543) (lf 963883577471844430) (lf 122609573945543) (lf 122609573945543)) (node (lf 7315497005) (lf 1022431477776384068) (lf 7315497005) (lf 7315497005))) (node (node (lf 10182836929063844724740) (lf 113258623778860) (lf 846773498109362214) (lf 10182836929063844724740)) (node (lf 101717107957927) (lf 1144040757645852716) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881943) (lf 9371972933313251541088) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800679) (lf 8560172032700990390284) (lf 8523800679) (lf 8523800679))) (node (node (lf 157232310468622) (lf 1144013269854748679) (lf 114361961513040) (lf 157232310468622)) (node (lf 21475295264) (lf 8265069185507607035956) (lf 21475295264) (lf 21475295264)) (node (lf 140202833862871) (lf 936830092997951508) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114587327) (lf 7969669061156398088212) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 792721498568917018) (lf 7158066364012550996100)) (node (lf 3020251171) (lf 1089648) (lf 3020251171) (lf 3020251171)) (node (lf 13893198019) (lf 12483166266) (lf 13893198019) (lf 13893198019)) (node (lf 1908841) (lf 124807187660848) (lf 1908841) (lf 1908841))) (node (node (lf 918813498284261508) (lf 3178857) (lf 882809991307231264) (lf 918813498284261508)) (node (lf 3959857203) (lf 1135006070465789996) (lf 3959857203) (lf 3959857203)) (node (lf 8781650092566125265038) (lf 1144027563506401358) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718439) (lf 124809469689944) (lf 17114718439) (lf 17114718439))) (node (node (lf 963870386017198214) (lf 138547525812268) (lf 999920074696130598) (lf 963870386017198214)) (node (lf 9076653869361651925142) (lf 7600977388355065577518) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 1022395190134030348) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023657) (lf 882783596853805070) (lf 2023657) (lf 2023657))) (node (node (lf 11476983971) (lf 927843786880041018) (lf 990900782424096838) (lf 11476983971)) (node (lf 97926681079912863791333380) (lf 8412697181293080428596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332287299617) (lf 1022425977131155478) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178761) (lf 7674638249566820237332) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1630343) (lf 3342661) (lf 120958896275482) (lf 1630343)) (node (lf 11068532857727317475340) (lf 1144034160575987719) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939109294114947140) (lf 1035930176393625658) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909421) (lf 1022425979412856888) (lf 909421) (lf 909421))) (node (node (lf 5435957263) (lf 3359091) (lf 8117504229121800667168) (lf 5435957263)) (node (lf 64325255864357) (lf 1008918473160097836) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912858317001) (lf 15033303136) (lf 114912858317001) (lf 114912858317001)) (node (lf 958515) (lf 855766401967898636) (lf 958515) (lf 958515))) (node (node (lf 14563877015) (lf 1026916379263352839) (lf 990896383438061616) (lf 14563877015)) (node (lf 12416622745) (lf 8486466139891008454702) (lf 12416622745) (lf 12416622745)) (node (lf 12765696388745191374922) (lf 1022438071088152588) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1108019664322756792) (lf 846773496498749454) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1026919682161262724) (lf 1135009369000722439) (lf 999920076709396548) (lf 1026919682161262724)) (node (lf 98531217821732469624815622) (lf 8264979114614571089974) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709890896033) (lf 124807723647002) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227925) (lf 6125039690877872898070) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1187973) (lf 3244369) (lf 855774099891585056) (lf 1187973)) (node (lf 131404458762415) (lf 1135032459349426276) (lf 131404458762415) (lf 131404458762415)) (node (lf 130306960629901) (lf 8412724216084984234060) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958091) (lf 124809066807384) (lf 1958091) (lf 1958091))) (node (node (lf 14027202705) (lf 3441023) (lf 8560081973902582349860) (lf 14027202705)) (node (lf 134702591025301) (lf 17046683692) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134467) (lf 8486529212276024311894) (lf 14430134467) (lf 14430134467)) (node (lf 2056403) (lf 7674584201973245181964) (lf 2056403) (lf 2056403))) (node (node (lf 14832607393) (lf 12080701492) (lf 936852088934760504) (lf 14832607393)) (node (lf 12685107381) (lf 100067638165556) (lf 12685107381) (lf 12685107381)) (node (lf 68725718605901) (lf 1022431474152505358) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980549869) (lf 990896381156360206) (lf 16980549869) (lf 16980549869))) (node (node (lf 127005338427555) (lf 112159246647372) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436416071) (lf 125356540198966) (lf 5436416071) (lf 5436416071)) (node (lf 64328477483045) (lf 1022431475360464928) (lf 64328477483045) (lf 64328477483045)) (node (lf 3309861) (lf 846773497035620374) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3473717) (lf 1044939577221775382) (lf 1335429)) (node (lf 11879653543) (lf 15033171973) (lf 11879653543) (lf 11879653543)) (node (lf 1663051) (lf 918836586081779770) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798918) (lf 103365233893414) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11476787339) (lf 3375457) (lf 855785095008026656) (lf 11476787339)) (node (lf 62125695672337) (lf 981880382318559276) (lf 62125695672337) (lf 62125695672337)) (node (lf 122609573945487) (lf 8412724217184495861838) (lf 122609573945487) (lf 122609573945487)) (node (lf 138554371768524) (lf 1044959921273897028) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 12147957909) (lf 360455) (lf 999900283486535718) (lf 12147957909)) (node (lf 135802505339063) (lf 7527082325669036064814) (lf 135802505339063) (lf 135802505339063)) (node (lf 122609976631495) (lf 1135030259722092640) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798647) (lf 666610811921399822) (lf 7986798647) (lf 7986798647))) (node (node (lf 270353) (lf 12214255621) (lf 127556101046376) (lf 270353)) (node (lf 1597507) (lf 117659824472116) (lf 1597507) (lf 1597507)) (node (lf 140202699612367) (lf 124809469132820) (lf 140202699612367) (lf 140202699612367)) (node (lf 2089185) (lf 6493974571253223391252) (lf 2089185) (lf 2089185)))) (node (node (node (lf 565253) (lf 3522875) (lf 990879885126008858) (lf 565253)) (node (lf 3959808043) (lf 16912523388) (lf 3959808043) (lf 3959808043)) (node (lf 14698504331) (lf 963872582355566650) (lf 14698504331) (lf 14698504331)) (node (lf 62129454227529) (lf 1022425978875985968) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 113809185431691) (lf 3342697) (lf 990896382364319776) (lf 113809185431691)) (node (lf 12282405043) (lf 12214255660) (lf 12282405043) (lf 12282405043)) (node (lf 62127843434573) (lf 125358687682646) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114718383) (lf 1044959922884509788) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214797335) (lf 819750798753185838) (lf 8560118009296671146032) (lf 2214797335)) (node (lf 1515577) (lf 918829989012013102) (lf 1515577) (lf 1515577)) (node (lf 1549291054346977304) (lf 1022405085738827788) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16577798329) (lf 1044913185855062030) (lf 16577798329) (lf 16577798329))) (node (node (lf 55528357404707) (lf 12483354682) (lf 122059750883408) (lf 55528357404707)) (node (lf 125907840311491) (lf 1008905280094470196) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101321437) (lf 122055857823766) (lf 15101321437) (lf 15101321437)) (node (lf 3293449) (lf 1044938477575929876) (lf 3293449) (lf 3293449)))) (node (node (node (lf 204805) (lf 3293511) (lf 120959030493210) (lf 204805)) (node (lf 26941189349391) (lf 123154228707424) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912724082829) (lf 8412643151291691417676) (lf 114912724082829) (lf 114912724082829)) (node (lf 892971) (lf 1022438074040942648) (lf 892971) (lf 892971))) (node (node (lf 3288604689) (lf 3187075) (lf 8560262115688654241824) (lf 3288604689)) (node (lf 11363716796102272647188) (lf 1144026463994478636) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123709085573265) (lf 138553766936676) (lf 123709085573265) (lf 123709085573265)) (node (lf 811091) (lf 122055186137100) (lf 811091) (lf 811091))) (node (node (lf 12416458905) (lf 1135002772535476270) (lf 7969876242132420296752) (lf 12416458905)) (node (lf 1414197357163462682) (lf 9298140893534214635566) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 12765696388194831515674) (lf 1022399588314824718) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1007675) (lf 999895883829346318) (lf 1007675) (lf 1007675))) (node (node (lf 56628003266595) (lf 927853682350473292) (lf 8560262136579375169606) (lf 56628003266595)) (node (lf 127007486189767) (lf 7600977392753112088630) (lf 127007486189767) (lf 127007486189767)) (node (lf 15101272225) (lf 15235530778) (lf 15101272225) (lf 15101272225)) (node (lf 3162391) (lf 855771900197208086) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1253521) (lf 3473751) (lf 6789149504627947126816) (lf 1253521)) (node (lf 105015105904783) (lf 126452763590758) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707854109071898132620) (lf 9371954907919625748556) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056395) (lf 15235530940) (lf 2056395) (lf 2056395))) (node (node (lf 1812111379) (lf 1105925) (lf 8560118002699601379364) (lf 1812111379)) (node (lf 9002857885867424759972) (lf 1008926169741606956) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 981902380672499858) (lf 9298194958719975735382) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9224480056518695862450) (lf 7231916387398939181068) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832607373) (lf 981883683873701940) (lf 972881985465417784) (lf 14832607373)) (node (lf 138551150198964) (lf 102266661453876) (lf 138551150198964) (lf 138551150198964)) (node (lf 123709890977997) (lf 1022399588717477908) (lf 123709890977997) (lf 123709890977997)) (node (lf 139104664395965) (lf 7674737325460087685134) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8486285992611741450374) (lf 13825515598) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286981) (lf 139650191573046) (lf 5973286981) (lf 5973286981)) (node (lf 107598678076773038304280612) (lf 1044959918857977888) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260711) (lf 7969786155846221561878) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 286727) (lf 3440941) (lf 999900282412793878) (lf 286727)) (node (lf 2751782949) (lf 113258624057422) (lf 2751782949) (lf 2751782949)) (node (lf 13490512069) (lf 8412724203990356328502) (lf 13490512069) (lf 13490512069)) (node (lf 134705812644037) (lf 124807187562532) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1646761) (lf 3293529) (lf 8560036935707285307424) (lf 1646761)) (node (lf 8781505959783715651750) (lf 138546787516421) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523106831) (lf 119860592590926) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389533805) (lf 124808529952848) (lf 8389533805) (lf 8389533805))) (node (node (lf 14161191059) (lf 98965106622508) (lf 936853187104210980) (lf 14161191059)) (node (lf 1499191) (lf 1135030259721961516) (lf 1499191) (lf 1499191)) (node (lf 12618104419557713690646) (lf 1008926170815397978) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2072821) (lf 104466222252044) (lf 2072821) (lf 2072821))) (node (node (lf 120958896734348) (lf 1026919680147488820) (lf 7969930289725995352120) (lf 120958896734348)) (node (lf 105015844192430) (lf 9371783757939645825076) (lf 105015844192430) (lf 105015844192430)) (node (lf 15101305037) (lf 1022413882368851988) (lf 15101305037) (lf 15101305037)) (node (lf 210015244730486) (lf 999917874062229518) (lf 210015244730486) (lf 210015244730486)))) (node (node (node (lf 1597575) (lf 3178809) (lf 7969930271034297679894) (lf 1597575)) (node (lf 15637749925) (lf 15301910628) (lf 15637749925) (lf 15637749925)) (node (lf 5302214667) (lf 927843785336537146) (lf 5302214667) (lf 5302214667)) (node (lf 135805324288167) (lf 1022431475763118118) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 9887652990688889487364) (lf 3391845) (lf 104466222415904) (lf 9887652990688889487364)) (node (lf 11879694504) (lf 837768490630152236) (lf 11879694504) (lf 11879694504)) (node (lf 122609439662223) (lf 8486529207877977800782) (lf 122609439662223) (lf 122609439662223)) (node (lf 7584210991) (lf 138003609075782) (lf 7584210991) (lf 7584210991))) (node (node (lf 84023517546404981246148614) (lf 7516553221) (lf 990896382766972966) (lf 84023517546404981246148614)) (node (lf 100617327796375) (lf 810743597954924590) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068439) (lf 9371981942711529554020) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023607) (lf 7231799294908138962958) (lf 2023607) (lf 2023607))) (node (node (lf 15100813457) (lf 100064484524086) (lf 122059750867024) (lf 15100813457)) (node (lf 13624729795) (lf 138550545711156) (lf 13624729795) (lf 13624729795)) (node (lf 1144037465621479630) (lf 1022408384944848918) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3260675) (lf 8560009907512451268628) (lf 3260675) (lf 3260675)))) (node (node (node (lf 122887) (lf 3473729) (lf 104465416192026) (lf 122887)) (node (lf 12550758539) (lf 17046683655) (lf 12550758539) (lf 12550758539)) (node (lf 51132458688525) (lf 8412724206189379584058) (lf 51132458688525) (lf 51132458688525)) (node (lf 13282160193960214593576) (lf 1022438073504071728) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 7600842263877932630150) (lf 3375473) (lf 7969876233336327274528) (lf 7600842263877932630150)) (node (lf 12282388643) (lf 1008908577555300396) (lf 12282388643) (lf 12282388643)) (node (lf 53331750395921) (lf 125358956118106) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577312605488510992432) (lf 6051198665889813790732) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5972893717) (lf 927837189810274350) (lf 972880885416919088) (lf 5972893717)) (node (lf 3825639449) (lf 119858445107246) (lf 3825639449) (lf 3825639449)) (node (lf 14564384969) (lf 103363489062924) (lf 14564384969) (lf 14564384969)) (node (lf 16443580633) (lf 7674566188674247294990) (lf 16443580633) (lf 16443580633))) (node (node (lf 88255274414891845003001860) (lf 1035930177802911802) (lf 1044956072580546652) (lf 88255274414891845003001860)) (node (lf 1026932878448541828) (lf 9298194940028278063156) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15101321425) (lf 124805575901210) (lf 15101321425) (lf 15101321425)) (node (lf 3260685) (lf 792716001010728982) (lf 3260685) (lf 3260685)))) (node (node (node (lf 598041) (lf 3408207) (lf 122059749982234) (lf 598041)) (node (lf 11142328842871013425166) (lf 1035953265466703877) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 114912724033677) (lf 123158993305676) (lf 114912724033677) (lf 114912724033677)) (node (lf 109412288176133264657432618) (lf 107764756799556) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11879456911) (lf 3441021) (lf 999890387747520548) (lf 11879456911)) (node (lf 103915996995749) (lf 14362001452) (lf 103915996995749) (lf 103915996995749)) (node (lf 941365585509941392) (lf 16912449648) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007267) (lf 846764700271378444) (lf 2007267) (lf 2007267))) (node (node (lf 6107127819) (lf 837768495797583924) (lf 8117504237917893689392) (lf 6107127819)) (node (lf 103916399648939) (lf 1035923579323858990) (lf 103916399648939) (lf 103916399648939)) (node (lf 1126021967399051474) (lf 1022413881966198798) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2072701) (lf 936852086116188174) (lf 2072701) (lf 2072701))) (node (node (lf 88859811120685952419553286) (lf 13691314252) (lf 999920077514702928) (lf 88859811120685952419553286)) (node (lf 7896134315035445444742) (lf 113261912113206) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 811075) (lf 1022418281220735008) (lf 811075) (lf 811075)) (node (lf 3408159) (lf 999887088273063958) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 548875) (lf 3408175) (lf 972880883672088598) (lf 548875)) (node (lf 3288670245) (lf 1144027564110495822) (lf 3288670245) (lf 3288670245)) (node (lf 14027399365) (lf 9371954895824997842998) (lf 14027399365) (lf 14027399365)) (node (lf 9003074085041039229124) (lf 936838889090973732) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1812045835) (lf 3473755) (lf 7231916398394055458848) (lf 1812045835)) (node (lf 8781505959233624260750) (lf 1144052852273938437) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920480632667160590) (lf 138552290541646) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7315693613) (lf 16846143678) (lf 7315693613) (lf 7315693613))) (node (node (lf 1220629) (lf 102263641554988) (lf 999920074561912868) (lf 1220629)) (node (lf 11437512781245968695318) (lf 1135032458745249836) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 119311441748119) (lf 1135026961187209306) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549813) (lf 122058542514188) (lf 16980549813) (lf 16980549813))) (node (node (lf 2214780943) (lf 1135006071204577332) (lf 999920075904090168) (lf 2214780943)) (node (lf 139650796011694) (lf 8412634130898297126964) (lf 139650796011694) (lf 139650796011694)) (node (lf 123710025195735) (lf 124807321649172) (lf 123710025195735) (lf 123710025195735)) (node (lf 17114783935) (lf 5903633724897170210836) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1335443) (lf 3309881) (lf 8560262110191096102934) (lf 1335443)) (node (lf 8560118009301034123428) (lf 15436128358) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13758980291) (lf 123157785346106) (lf 13758980291) (lf 13758980291)) (node (lf 9076870068535266394278) (lf 1044959919260631078) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9887797121270329483268) (lf 3408231) (lf 990895282852692000) (lf 9887797121270329483268)) (node (lf 11879645328) (lf 963869282075574316) (lf 11879645328) (lf 11879645328)) (node (lf 8191291231262545068174) (lf 9298194954321929224270) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523735119) (lf 124809469624400) (lf 8523735119) (lf 8523735119))) (node (node (lf 819738705199775878) (lf 138546786959365) (lf 999913477626265638) (lf 819738705199775878)) (node (lf 135801968320663) (lf 102266258800686) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 1135033558256975974) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 999881590177972238) (lf 16577781975) (lf 16577781975))) (node (node (lf 11208532131) (lf 1135007170716205110) (lf 127558248530024) (lf 11208532131)) (node (lf 1613893) (lf 8486466143189543338036) (lf 1613893) (lf 1613893)) (node (lf 53332555800657) (lf 124807187447830) (lf 53332555800657) (lf 53332555800657)) (node (lf 3514795) (lf 6789194534027151147028) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1171591) (lf 3195205) (lf 122058139172890) (lf 1171591)) (node (lf 11068532859376786292772) (lf 117656804786262) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 51132727140365) (lf 1026922977138868282) (lf 51132727140365) (lf 51132727140365)) (node (lf 15638241481) (lf 124807187726392) (lf 15638241481) (lf 15638241481))) (node (node (lf 1140973581) (lf 3482023) (lf 999907979665391648) (lf 1140973581)) (node (lf 6863008549520194945170) (lf 927853678659469356) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 101553901283135817486237712) (lf 139652607492186) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974965) (lf 675616911664529420) (lf 974965) (lf 974965))) (node (node (lf 10268893333) (lf 1008901982968873006) (lf 882809992380973104) (lf 10268893333)) (node (lf 12416639145) (lf 138550143057966) (lf 12416639145) (lf 12416639145)) (node (lf 1008925627905540248) (lf 1022425976460066828) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1908921) (lf 7674584203072756809742) (lf 1908921) (lf 1908921))) (node (node (lf 810740302977712260) (lf 102263641997370) (lf 999913479639531588) (lf 810740302977712260)) (node (lf 56630687948871) (lf 9372080995515052818484) (lf 56630687948871) (lf 56630687948871)) (node (lf 15101305049) (lf 12617277466) (lf 15101305049) (lf 15101305049)) (node (lf 3211535) (lf 990874387567820822) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1253511) (lf 3539279) (lf 127558247841818) (lf 1253511)) (node (lf 105015240155303) (lf 125351842578439) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306960629957) (lf 138552156323916) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941707) (lf 114361826566224) (lf 1941707) (lf 1941707))) (node (node (lf 14026940557) (lf 3359103) (lf 7231916400593078714404) (lf 14026940557)) (node (lf 103916265447573) (lf 15435874348) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728595) (lf 1008923971792142422) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 8117288045344570212364) (lf 2023635) (lf 2023635))) (node (node (lf 14832378005) (lf 12080021509) (lf 8560262124484747264048) (lf 14832378005)) (node (lf 1126004373065261226) (lf 6863008549512073887796) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1810525) (lf 1022424877082640398) (lf 1810525) (lf 1810525)) (node (lf 1711436586065756252) (lf 891817189354029070) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 100617059377319) (lf 1026932871938015239) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486466157489704943750) (lf 117659958689846) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859779) (lf 138001461280800) (lf 1859779) (lf 1859779)) (node (lf 3195173) (lf 7305658333195195957270) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309873) (lf 972881983183716374) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 14630469637) (lf 7046832169) (lf 7046832169)) (node (lf 15638077641) (lf 7600977394952135344186) (lf 15638077641) (lf 15638077641)) (node (lf 9003074083391570215076) (lf 1044959919126413348) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9597722763) (lf 3277149) (lf 999895885037305888) (lf 9597722763)) (node (lf 7583703087) (lf 927837185984806956) (lf 7583703087) (lf 7583703087)) (node (lf 131405666967751) (lf 9298122896727891165262) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980484325) (lf 1022435875822960708) (lf 16980484325) (lf 16980484325))) (node (node (lf 1243022085866012676) (lf 113258757996588) (lf 7969786164642314584102) (lf 1243022085866012676)) (node (lf 101717107957911) (lf 138546787516460) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415303) (lf 1035951067114553440) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800663) (lf 999913475881435148) (lf 8523800663) (lf 8523800663))) (node (node (lf 157232310435854) (lf 837769595174993974) (lf 118760008024152) (lf 157232310435854)) (node (lf 21475229728) (lf 927840486801653812) (lf 21475229728) (lf 21475229728)) (node (lf 140202833862863) (lf 1022431474555158548) (lf 140202833862863) (lf 140202833862863)) (node (lf 140204310257855) (lf 8559964871516177481748) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 106501) (lf 3440955) (lf 104464342319130) (lf 106501)) (node (lf 3959791659) (lf 917511) (lf 3959791659) (lf 3959791659)) (node (lf 14698537163) (lf 138550948364346) (lf 14698537163) (lf 14698537163)) (node (lf 62129454243941) (lf 138001327194160) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1171471) (lf 3211625) (lf 891817190561988640) (lf 1171471)) (node (lf 3959873587) (lf 1144013269854748716) (lf 3959873587) (lf 3959873587)) (node (lf 8781650092016033906830) (lf 9372081009808703979598) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 138003609223256) (lf 16040911055) (lf 16040911055))) (node (node (lf 963870385950048390) (lf 139646903238700) (lf 846777896827027504) (lf 963870385950048390)) (node (lf 9076626847213796245654) (lf 112161863598126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 1022398488668962828) (lf 1777753) (lf 1777753)) (node (lf 2023641) (lf 936826793187557390) (lf 2023641) (lf 2023641))) (node (node (lf 12013854883) (lf 12482723845) (lf 122059079794758) (lf 12013854883)) (node (lf 11953940559313576148996) (lf 981883682330198068) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1585320401323098144) (lf 1022431474689376278) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3211529) (lf 999895884231999508) (lf 3211529) (lf 3211529)))) (node (node (node (lf 139271) (lf 3162439) (lf 14899707930) (lf 139271)) (node (lf 11068532859376786243596) (lf 1026943869269082208) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 100344827939107644646129676) (lf 1144016568390123578) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 893027) (lf 936849884207251512) (lf 893027) (lf 893027))) (node (node (lf 2214731789) (lf 3424627) (lf 999913477223612448) (lf 2214731789)) (node (lf 64324987297813) (lf 1035940071326973996) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085573325) (lf 138553498501216) (lf 123709085573325) (lf 123709085573325)) (node (lf 974947) (lf 7674521151578461880332) (lf 974947) (lf 974947))) (node (node (lf 10805780629) (lf 1035923580733145134) (lf 122058542809136) (lf 10805780629)) (node (lf 833265998702641304) (lf 963865985285799982) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 12765696388745191374874) (lf 124809469067276) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1024123) (lf 855780695753490446) (lf 1024123) (lf 1024123))) (node (node (lf 1026919682362613892) (lf 1135009369739460666) (lf 7969930297422576746566) (lf 1026919682362613892)) (node (lf 98531217821735768226848774) (lf 837769593765707830) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15101304993) (lf 124808529051674) (lf 15101304993) (lf 15101304993)) (node (lf 3277077) (lf 6493974572352735019030) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1253509) (lf 3260753) (lf 7231862355198526914592) (lf 1253509)) (node (lf 131403519221903) (lf 1135032458745249799) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132676) (lf 8486511192379956658252) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958059) (lf 120958896332892) (lf 1958059) (lf 1958059))) (node (node (lf 7674638256168252850316) (lf 3473791) (lf 846777896021721124) (lf 7674638256168252850316)) (node (lf 103915996881045) (lf 1035945568885194796) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134419) (lf 1026938370301657174) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 7674593209172499939340) (lf 1859795) (lf 1859795))) (node (node (lf 12684796045) (lf 963869282075574277) (lf 122058408656952) (lf 12684796045)) (node (lf 139100906021045) (lf 8264961099116549947444) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725987057741) (lf 1022435872199081998) (lf 68725987057741) (lf 68725987057741)) (node (lf 16980549853) (lf 122058542530574) (lf 16980549853) (lf 16980549853))) (node (node (lf 127005875298467) (lf 1135019265209892940) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973286983) (lf 126456051843126) (lf 5973286983) (lf 5973286983)) (node (lf 57731139018789) (lf 1022435873407041568) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326245) (lf 855780696290361366) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 999906879482658838) (lf 1597573)) (node (lf 12416524455) (lf 15033475168) (lf 12416524455) (lf 12416524455)) (node (lf 5302231115) (lf 9371864826031473524794) (lf 5302231115) (lf 5302231115)) (node (lf 108203214782563847118798886) (lf 124807321796646) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13624270987) (lf 3408225) (lf 7674674284960909033504) (lf 13624270987)) (node (lf 7583703081) (lf 1008901980485435436) (lf 7583703081) (lf 7583703081)) (node (lf 131405666967695) (lf 8486511193479468286030) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 1022431477910601798) (lf 1957999) (lf 1957999))) (node (node (lf 810731505810817156) (lf 1105964) (lf 8560118003799113007142) (lf 810731505810817156)) (node (lf 101717107859607) (lf 98967723868206) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976631447) (lf 1144037459111051360) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986667575) (lf 5903624714399380570126) (lf 7986667575) (lf 7986667575))) (node (node (lf 794657) (lf 12214902838) (lf 122058945560644) (lf 794657)) (node (lf 4765294659) (lf 119858847760436) (lf 4765294659) (lf 4765294659)) (node (lf 140202699579599) (lf 1044959918052671508) (lf 140202699579599) (lf 140202699579599)) (node (lf 2072801) (lf 6789122476433113088020) (lf 2072801) (lf 2072801)))) (node (node (node (lf 1155205) (lf 3350935) (lf 122056528363546) (lf 1155205)) (node (lf 11745452195) (lf 16912449543) (lf 11745452195) (lf 11745452195)) (node (lf 1679437) (lf 9298122885732774887482) (lf 1679437) (lf 1679437)) (node (lf 62129454227497) (lf 936845486160740400) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 113811198713999) (lf 3359083) (lf 122058542678048) (lf 113811198713999)) (node (lf 12550840499) (lf 918836583665713196) (lf 12550840499) (lf 12550840499)) (node (lf 62127843434569) (lf 14362214486) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040714415) (lf 127558584352872) (lf 16040714415) (lf 16040714415))) (node (node (lf 3825410071) (lf 837765197128482862) (lf 104466222546992) (lf 3825410071)) (node (lf 3825655861) (lf 9298077843139431333934) (lf 3825655861) (lf 3825655861)) (node (lf 1549287205854838808) (lf 1022407284762116108) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 16577667257) (lf 6493974567954688507918) (lf 16577667257) (lf 16577667257))) (node (node (lf 55528894308389) (lf 963872580610506759) (lf 1044949475510779984) (lf 55528894308389)) (node (lf 125907840344261) (lf 9298167918430513791028) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025212065) (lf 124809469149206) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326217) (lf 936853186030469140) (lf 3326217) (lf 3326217)))) (node (node (node (lf 204817) (lf 3342663) (lf 14899724314) (lf 204817)) (node (lf 26941189316623) (lf 123152819290119) (lf 26941189316623) (lf 26941189316623)) (node (lf 112713566560397) (lf 9298086866831360507980) (lf 112713566560397) (lf 112713566560397)) (node (lf 909387) (lf 124809469427768) (lf 909387) (lf 909387))) (node (node (lf 5436088337) (lf 3219847) (lf 999920074293477408) (lf 5436088337)) (node (lf 11363716797751741415444) (lf 13825065004) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 123709085556937) (lf 139653278580836) (lf 123709085556937) (lf 123709085556937)) (node (lf 811059) (lf 6051252709085342334988) (lf 811059) (lf 811059))) (node (node (lf 14563942553) (lf 1135002772669693998) (lf 8117450194722365145136) (lf 14563942553)) (node (lf 1414197357163397146) (lf 1008901981559586862) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 122610379350227) (lf 124804099424270) (lf 122610379350227) (lf 122610379350227)) (node (lf 2072827) (lf 855785093800067086) (lf 2072827) (lf 2072827))) (node (node (lf 56628540203047) (lf 927853682484691020) (lf 999920076843614278) (lf 56628540203047)) (node (lf 118211393151171) (lf 112162400469046) (lf 118211393151171) (lf 118211393151171)) (node (lf 15101206689) (lf 127558583386138) (lf 15101206689) (lf 15101206689)) (node (lf 3211543) (lf 7231844335302459260950) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1384593) (lf 3178841) (lf 846768000148488224) (lf 1384593)) (node (lf 105015105872015) (lf 1135033558256893957) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854107422429315212) (lf 1026932872743518284) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1663147) (lf 127555966140515) (lf 1663147) (lf 1663147))) (node (node (lf 1812127763) (lf 139646903238663) (lf 104466222448676) (lf 1812127763)) (node (lf 9002857885867424759956) (lf 119854284357676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 1144031961552912470) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 7674638245168773726220) (lf 2007157) (lf 2007157))) (node (node (lf 103364831641740) (lf 1008905279020367877) (lf 990896383974932536) (lf 103364831641740)) (node (lf 105015911309487) (lf 8043618184630142189620) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101305051) (lf 124804502077460) (lf 15101305051) (lf 15101305051)) (node (lf 9335178535360133824700) (lf 7969930266636251168782) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8486322021408760414342) (lf 13825531982) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047028805) (lf 8265105215404137693238) (lf 7047028805) (lf 7047028805)) (node (lf 107598382910851810972958756) (lf 1022408385884373028) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3309863) (lf 8117360108436166410262) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p38226 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d2627983a907cd4cb63b185690ace19d4996534781e606a49a2c08509d54d0e16682cb25a14d0641e884b112548e63ae91fc911748e4445531d8e3e4c7299fd1ed267b03c40d4487b91b621ea99dc8a310d94ce607a8088a66f212c41e48b3919e22ca99ac6b301720a4c13248ef91de20cc3c2c7590f0a1b6c1ad533391e223bc3c15331a4762382997c6c705220a1a996c6ef0f314aa63ae92a88ab71d740b4920706ba19942ad532b89e21552994c75d02d21562993c0f509da021c15753258df21a02991c8e5113d4b3e3b283830d7a1a0421e843b259e0dca432c8f110c920462f28810a643039c06252cf85964b3a98fc6790dee15aa98ec12506214b1e1e7861c91432284963531b8c6e1b1a98cc12520314c5e1498396a62b10b423b531388260222988c76523ee0dc48fc82cb059a4b52987d28b00d547de3b2867f048a091c8fb482b91b220aa417c89b105d492e27885048f671ecc40148c38d46492a333c8c30ccd4c363ab87170f0d4b4e3b286fb05960b34969856ca6171d942b386fb06e51eae3d588e2a61312f4364476b8eb61084348876aa60f09043405305a5a21a02981c76504820e0c35e87990de20dca925c75b1142492c96352e9a5d221ea980c841072d492e44587830f661b3c92552ff91e2222a963c75b0ab2155c32f92c68f131d643c452fd8eca091c1b852fb833e16e297cc3e523e54bde3578788a4631d9491852f58eae1a4c149877125e70e5c978c8e311ca210a977c5b9248f48e443248a18eae23bc47987b30f56238444692468f5f1ebc45042ab8d464912153c2ab00fe0a9a976c0b7096514ce0f5828e8a5b14cc377852ca5d71ac492252e991b623d2973c439086a00d2972c81525c71d6438a86a90f0918862f28620a5c317b435b83e50e5e18ca96fc2210436184296ec5ed0be207f245fc7b3117e199a448c7af11214ade3b292b6a5b723843d9888b11de48aa96cc4250d5e1d6436786d30f0613a42aa52d791ca223296ac43d25a710ec01a52d1886610bc01a44e989d22232967c2cd00694b3634588ef0f66231c965c29b0d8d4b2645888f4a58f1b643c152c58bde17c401a52c38e2e1e0a430c8cf10c14b0625c84b2a57f1b1c95ec8e311ca232295dd201118d4ae634592ab0d8e203447888c6a56f0de43bf476b91e61eac44688ef0f6623842ba876b0da6155295ac6a30f054ace14d86c8a5631a6434052af8bd61c3434b8610a55b09041454815a53623ba3d8c7b110291eb63ac87ac9163236c45852ab84660a5413148c19182199a408c3cf0c411eb6119878b11ee1eb4408829304c54aa615b835aa54f199424652a582aa04ba3c1c7590f054a8e84692a19fee062c823529f847a0a5c131529d91164a6e47888e0a533233c40852979022233c47b529581960324014807d02614a4e0fd86b903fd4a46081811ea51f014c0fd86b9249d4a36035882d251723143dd528985921bf40858334a50f0e841f452858086086c0d781d2860b0c6c1ab42fb85f61bac182528389e6159a082c107020a1bf2940c2bf06d549fe0978733026149f615e8334a3e71cc48f9527b8de21bec29545138a16144c37e5279a4f2422410c9098a4f3085410b90a4a1bb49e486e840321a549e6202840121b149de0208159011118ae2f6862b0d0149d60d781d0a4e71c2c17f52718bd617bc1e1526ba16e0fe486050cba4d6432c1fd90d8a4df1a6432950c3a18643441f990caa1870fe41ff90c2a4db06d4124526b88060ffc862526982c2106493052678d6e49962168680a4c7085c1099070a4c3014c10f80888a470e1c35e838a8a3b148c28e86fca4bf102424a84eaa4bb01542068088a4b719240e952598f2a425a92bc5ed0ec21ca437e525586ae494e38583028fdf237c3f7524f8436493a928c15d0351493e02981af03fd00060078003000201ac1e887b510af237442b524d89be0222925c8e10ee549263ab883310761ecc3d788e11122491e2ab85590da6196c3b9455b8dc2156a922c7590e321e2a921c4170111235647087b3106623541ad86630dc5195e32b865d0dc60d6c46b88db106d490603e854ea47f1afc25b523d8e4a151c295520f89e61d8c907856d08760fa291dc8f1106548e6478889c89d31eac47944e389c6020427451f5a3ea15b291bc4bb0b71484e2f187050d1e484a91ac33f072948ce15f83028c1f17ac307523186da0dbc37586710efd48be39986fca45b1d8c218856aa4571d6435784250f061b642aa52298ebe1a6c218877f0dd215aa913c8fb072e21263d88848a44b480444e5223877a00d2910c76309e6166421b8564a43f1d8c2798599086e15b290ec7030d261db290bc759243920d63ac92170f66238490888350f5623cc90ec7870f121b3c32a876ca4230d7436a9210a43723cc90cc8e51069485e3ac883311de0d7436d8786a42b0ad41ad521383821802908c35f0cba1db2906c7590f0e23cc3d5888d08421a5490686dd0aa9483e21b84f30ad948363ac86b104661e14905c66711e6230647288c0a4130e8420387090789481e3ad816906bd481614986b107261e14901c841240323c447751ff8d261dc28fec7190f0d47ee3d788f8a3f315ac37d8370a3ef15ac8fac4f909f600d28f9c5ed0d7207e431951f1874e0fba8f7c72d0f31329e35086a5194d47b603e8083055d) (ReplayFast.packedGroup 6 0x4dfa467c22926c123363ae934c918b1d6c99548bd8eae47fa182c153060922ee35392aa9173014494a4533847e14ca456c75923f922a607682ae86bf1d741af45fb8bc617ea0e2c03b0389071e01d81c6838700ec0e143b9807a0ee21dac03d07690ece01e83b2876f00f41db40ab806e02aa056c0370159029e01b80a6815300dc05440af806e02ba093c049024d045601c81148177011c05d41e38096078a0f2c04b03c9078602581e083d3012c0f44119807204621ddc03d0775079e02581e6822f00e408b41138072044a1e9c04d07a50f5602683d487a301341e843d7809a0f5a3c3c7590f0d187e2f2861e900b239440248a791ca229a451c8f11159207e478881e802f231400b4853918a214a3fec8c50ff91fce46287f28f8f23143e34877918a22e242dc8c510ed2146462885a9097236442847d591b21f52405c84b10151fae42587ea90c7228c43147e991461fa2333c8cf0ccd226e46788cc9037236c40d489991b622a241fc83f1131215641f8854911320fc45e4879907e222242fc83f10f1213e41f885e902f226c45d47ff9136205a3fcc89b0ffd1fd644d87f48f4b237c3d247bf91be213a3d1c8dd0f451ef646e87f880d71efc03547b78f7a01aa3dac7b700d51e9e3da806a802f1e9c00b47a98f52005a3d2c7a5002d20f641e884b27a323ec3c1488d82d20d74370875906be199436d86610f0623cc472888d0ab94bde3ac92f686b71d741ad435d8eba0d721b0c75d06c11dce3ab87728ee31d5c3b845598eb615622aec75b0ab915563ad85548aaf1d6c2ab45fd8bc617f22ffc5e30bfd18062f18600a777013c9dd52a580a24a92990c04f26414d2602a9348a4ff014493f528f84364a3a949c05325254b7e2f592dea5230104948528780aa4a1a9e7c6af25854a0e3b19282a5031d949405275843649d20fdc05303f507f602981fc83ff014c0ff420380a6080a1f5c05507d50fbe02a83ee87d301541f443e780aa0f9a1f6c05507d947c602a91f08f331d843cc51ef8ec247ba100c0530401074602181d08ad31d8c2b445678ec6159a1b9c76506e515b63b1856c8acb1d8c2b2456b8ec615aa914c581245106e62f881b8875b17bc1d640c7809e031a065c04f019518ce2f6863282630144098413380a204ca09bc051026d04d602881348193013c06440c3809e030a062c04f018902d601f80b4823f010408f412f80a204ba308c5eb0c2118562f586148c6317b4318462f8bda18ba316c5ed0c59073e02181ce83af010c0eb41d38086074a0eac04303a90f0e02283c2878301141e043c7808a0f1a1e2c04507890f2602283c886d71d941b5436d8eca0db21b7c76506dd0dc63b28370a43b1d5c90e46138bd6184a30bc5eb0c2d1dfe3af877ea77b013c9de531f8ec64c7a96ec05325b949c60229270a413011490447a38f46005a9e6c5c50a9d4f2e061809d2793027c340411180d604443e987b6a78f4f1c14b829b15454f1e5b48293162d4f161f585ef07521bf29e1c6fd021a47ea9e0c67b048e091437e93bf89ea13dc01a51fb8cf647ea9bcc147007a4de28fdc67901424b1287cd115226e0c2c7fa50e5867e22ac0e090f90c364392436c6a90c3d1e2e3ac86af091a1e2c8fd886ca77b03a424993bb813e03129dcc04f00a60a229dbc68f0382093a9dac0550a594dee20f84bb09194db638a871719f93f961a88fe4a07304ac81c5323805a10e49b6454b8a964dea81ec42d096540e62a4852c9fcb0d3c0444fdfa16e3d0c24390b89e8b3d147ef819120713d2681e8fe503223d22477c5e50d5a1c7447748e3a646238a477c1df0c3d20ce3ab88ee8f671ecc41953b38e021a343b6c7570ed94ec616c824f103a20264678808a75f17140d453ad9b1a381c1698e4ea7570dd49d4c04100861c2c919529ba4060e5290ac23d25511dbe3ab876ea33b08f490a48ef8eda4a6c4775193a3264672435c8cf10d5464e2fb9192a74f067c1ca53a591da21241c952e58eae4b943b653a38a1a1bf2455c1c111554e660e09398a7430b3c37e53918e164e429cfc2bf0562274c9cec75d047a0d6a9cdc2bf06ea0c0a455c68f0bc61c14159833f0bfa0b6445588cf10394e6638285e30d1e0a4c11985fd049e22a446d8806a70f0a4c9c3539785660cfc1865395852624c29c9d29910714e460208043057a4e42406c8f110194e461a68300a71f081c7175373a6e601aa9c6c06b26e602ba9c5c07500f20a929c4d23b10814e1e1198262a70b0b141995355919e22aa30ec6a90c391ee646c87b900d51346268935500d54e0e45488db11cd4e060a98088a6ff09bc0fe537d90fe1f7646e87dca6f71534044536182ba4d823ddc7bb00d54de69ba811326ef22043e9c8df0fa54dd61fe8542a6e71f0c3db53718ae615d4633536f999a335c2b88c6ea6db0fac25b4b79856a0adc5bc536b861e23d4411c8db1045235e38286e391b6235c371488391b2220a3e6c8dd0f994da61c58286a6cf08dc954536590e61f0e46f87c2a6c7057c9b0c0f101114d7e0798088a6bb01ac0e287ef0f6d208690c88208f771eec08988c50fad4d6e1fb93598a864a2e035928b11094d569aa87b8a6af10040a585b50a86134c441935591b221d23f8c8d90fe14d4e0748088a6a3480c1c9534f82c202229a6c23706bd4d2e09f814d0a094d061af93410ab9)) (q (ReplayFast.packedGroup 6 0x4c963b282410d7e4c941b854b7857e52dca12c37106da1c9ca1254b78eca0afc38583710cf61bf2a5ac765058a48baa4fcae3296e2a82a4ec71f024a065c2438508a92352549868b56a913525497b8b4496d32da4659546b82a204d2a27c0e50191059e0b38ccaa66b1adc0fb86329a0f1ac43c14bb783223d0a250c79b0b7a15bc5db859d0b36160c3ca94611a0e12846734d07a8c215bc47488e711d64a6441187af1a0e32846778bbd266a52ec5fc5335960a0b14a56837316be08c499a4d07833e16e464684bb18d92da6641944f16d131561628334976f059c2b78d0f1a0e067c3ca8c550ade2fe4a308aff176e22f4978923498ab52b45ad92f515fd15661209488898f084c98744a1a8da52420cac2c507020db20b3c56f02ce131c2c5819528d615620cac1670b12131c2a8889111f206540b494b50b4a169c62b92e30f1222b462a86b1293e2fe20cac89111f2224c99b81670b12131c2b794b5032a2334a4b8b18832b15442d385a51892315c0ca88ad25c61e242508bf918aa1ac4a4e54bd8f8e1f5aa5cc07d0559131e0b38589098d28de1d484fc898f52d40b3875f0aa215bc2d2858b06f252f46748cd50e0e1c942638bf9058a0dc433d86fd09de155421089f513e251da263c19f09fe22b438c88f511f223ec41187af109216e42db840118da10842638a39146e28d4519855528ee1b8415f94b9174915662ac842118d952f61bc875f112223e43bb872519d222b43c48bf90d620b14a56895912b651daa5cc33f272e0e64187820902824c3ca5c537da6fa14fa0cac7870db20652a5dc1250e3e52ca977d44f033e12ec97754b9910a14faa5bd44f15b152d63cd81678b7a059aa56c2c506fe52baa41c7170f0d51360b4944291431a443b8416799ce52b42b781671142059ca56856f28d651320b3c1670f41520636c865f0aa9059ea41872d070252d42a882c506e60914120836d02fa05ec0ba9461054e059ca428ee9211a3e8406c82c5060e1634a40843f11da02a442487c5072a20ac19e8145042a0d2419982d320ea086c0e754b5a95a15bca26548397f2520c45688f30f565202a59c33f05660c3aa56d4ad19cd52c61199456a95f09041b954ad912223aca4054ab869a524aa40c56f290152a647c88eb0f121e1c32a86cf0ee5529e0b491f8a94b309c25d8c1ca94719dc1b954a1858a1bf2a4bc89311224cdc47c9496a93f0f94a4ed1f31661526e35b872f07ca18b2a4cc1c10e0a17f2450cce928d62282a4bc7890f0e198436d8360a92b1ac43c45493857a49caa48d4630ee5523e16381fca8f70af41a682fca89b51eca268556961b1a343498b0ca91b1af41c18798a907520c674548b86ea0afca139460a90716f4a4154638d22518aa44c3752501520e5fc87952905521e5c984bb172d520e2b79483290b067c66a5483a8c252044768849246a2e92a40c8bd15e151861ba9460a8ff0afc9e09280a8fb1094359848ea8f715642128c8ca8f31dcc40a8786a8ef4f041b8541d8d6e5072a3ac7110c1d51ce384940aa8e3025c01a546f8e4618caa36c70317492d9e3588b66a8d705a461a54698d5e49129e5c6912795519e0a7812ea8cb077c13154638d262b6238ec5e50e3a1b8aa30c2bf06d94ae635992b8a8bf091c1b7545d8c6a18baa2dc46f0d015166381876ea8af02e43598264a8ab062c80b5453826e04241b65451856e4c72a27c0b90d664deaa26c59f289713c465f5449824a1c7c9255447884a02e4359848ca88b0adc1ae5443a4920d72a20c155026950fe21685a2a87b18d4308543b8cca1572a1cc07d09d950de15f82fea86b054409754338d320f12a18c6bf0d0150be3c392250b6d50b621885830ad550ae15f86fca8531dbc47185b6a84f0dc4a12c241071d508e34687010ee550862c5877e832b067c2ab889311224bfc3f588f9113a065497187890b7202dc670869f09720f94258523186f248c2a0fc09d0195502e391940aa83b0f94256541b874a0f02a0cc6930ed94ba69748504a82f48042aa865f0f05502e32492df8c5a18c433486b925be502c0fd5415902a1db2a09c8e124021e22a08c6b90c59503e0d981cea81b073c30a540b835e1842a04c2b52805501e1d083e6a80b062c28254038eda4cc41ae540191d61ebc9a653ff8d6a1ca420584190c594ff60908530a7f708840fd53f982b20d5a9fbd2d70aa94fd63858356a7e70ecc42a806aa7e30de41c553ef8d320efc30753d98d2e4f629f6c153025d4fae1ba8370a7d308a41ab53e78f6e1fe40f053e585160a3411f81fe86d709041b553e3a79615629f0c2b506b94f7e10c820b10d94f7601680c2a7b7049c3ee87a6a7b31c3430748c58ae2108446253d78ae24d8294ec55724924a748fc53d58aee4f4e3488772a6af10dc9ab53cba53a1dca9c6c0e901914dfe278857526c310842aa53578afe15929a6c19f0b6d4d0611181d6a65708ac3295323884a1552967c52d0a5613dc09752c781ce032295cc2330ccd12be33a84aea5570e841f552958f461e9a92dc0372719484612092cea41f1d749a05205844a496a8ffc04f279547f60109322a3eb0a5495c46598ec647d232bc6590cad47e63ab9210a33b1d6490248f181be4d5a472c71b258d1eb635887ac91bf015490748dd8eca47e2436c5e510d9236e3ae919c8c3b179430e48d980a6) (q (ReplayFast.packedGroup 6 0x1d52ac8c3cf279e23dc4358488ab1f22444758770ab1b1674271558ba7120e4aac4c7610e5a561e15e86fcab0b0a6c1c95583846e0d6aac0c1af03f555fe1d7847e914f229c464557d82be55ee07981a8aaf3202c46955778586046c17f55758d3211dc23f860f01de19443278088aae718dc2fd55718dde1d52ab7c727069a49f2ab6d2bb0f0555ae0ad854ea8ff1d94a3f556995d62ba42b98af2aacf138c27680e9096d541e084810b0e751d1ea8383c08e771d1c39d86fcaacb0b4c0e155638266558608581090df9557e017802b01ca054406181f3025d5526aa487a6a1030554840555d81f60452aadc6690cea11eaaacd46f0ca51206240866f08f1118623a84610d01555e16082c706ad5556165824506e1549e1f9839f0226549c1d9555381be21d4266848329d9554606b8037028604643eb87c7261e553e00180a8aa9b186c0f183d72a97213c4005265878a0f0434c9264aa931ef40f082590185551e01b80db0f4d551620984930d02180c23283c28c4b189428b83eaaa8719c433f847ca6bb0bc408f41bf837e0eda937c7110c2d1f96206862924de49941f444b5909e1f92257c4af09694096026804920491ffe35a879885471edc3ff82a28fdb012c01d81ab26ba078c3de87ed0f4e18f40e246238c461fb2aa0c3b310aa1f2aa9fc0f509d954f623584ecaa7703bc2755539810e020c2a75537a9a613b2a5cc083297154d600881e0aa67549c089553182be06a2a97c7c5015140f635d903caa5b19a433a847caa5747b40d45529810a06a2a93c8550fb5549691d884107294d7601d86390c6e4d72a91c08700fe13aaa90c6370769547e04181a8a9bb1a1ca6e551d87f21ee2a8dc0870559546691a92f12a2f1a1ca8ac7030ed9544e15e94d4aa231cc435c81f90c5d543e1cd86c72a1b226c42354fb8e1e1dfaa69c45d08da1a0219cc2110076012409f930e86630ce43788330a4d7051c07d8503024d42d630183c48c471ef40f1445981c6534a1f0c45921760f841f88623218249ac20183ff217242d41d083c129f6541e2a784d707cd540607d8112a9f7116485d8511217d0be6113802f020a0be4a7cc60903a5420628c8130a0eb1a647a1c7090c2137be27f854e862f0c8418b86fc8feb0c9c37e47e38fea1f22311c4590e9a42ea22cc40107ee42e485b87e301d23d0c22c94f92a01116620090b90fc603bc77480e91e8603d4846807f07fa42d41fb90b70742101486083f11bda37bc21f845908ca13641f486190c4618a4340908129f6541c0d590752a0b182c1e254fb849641d430581b103a11f8e3f18fdd07fa42d41fb90b70742015420090b9080a43041f083f11bda37bc9898221044e08b4115908120ea427484681ab061653cc21f846708b21194774824b2a0a3d0c24c83e90c4653ec340550580c601a412f808d2a0a0782a80c40521820ff485a83f7216e0e841f883c30c1641d42f98401217201a41f484e70c3218a407780f521023ba484681ab04be5402a85c4630781542607e8112aa03092c0f195010389541e031806904be02340f1950581561f0c3fd47e387ee42dc1f8840121720ff485a83a10fc642faa7bc64907851f8e24a852507cd0f861f090bb080242e41f8807d07ee42dc3f194f909d553d63e981128fc70f8485d83fd216a0fdc85b83a1080242e420290c100ce018c03483f107820f1421f84d708ce17cc30583e707d23ba483a84ff0c3218a484081ab29ea3e840a781591fba427418581e50ff61fe43e187e3024e002c05454f587c242ec1fb90b7080a43041f883fd216a0e841f48629210206ac20090b908b237bc6f684650c461a0403e810f29ea0b4c84e81531fba03eca7b8f4329f7027406254f580ce01a40e394ff02310f8603483f102aa05840ad8fdd213a3e842a494f529f642e41fa83fb080642dc85a90c125560f84314861921020c2c1e285f30c1641d416981ab038e540e0f295018f7a1fb2a7fc7f50fb153eea7a874d29f553f618581ab03c953ee93594f9892a42faa7bcfa100ce018c21f84671dd2023408994bd015153d62a483f129ea42e403e85d909d553d61f883f507f642dca0390b4a9e70e841e054f1811a02ea303c607078953be3e180a8a9db025c07180c48f0b480491d8784a9d7210c420921924021e12a74c6f90dda0cdaa72c75d29ca539e333883911ee1e12a72c6d70dbe538e3c194e1a4360d6aa6fc22303a5537695f8772a9b708940e854d98566535e19f82d8a9ab1c9c1995313808a4c4aa69c0970169534666985731991533e279852ea99b13f437e54cb8db60d6aa64c0d301a24242a63c0df01aa3cfaa62c039007a00ec7d454c38412079aa60c4011d6152fe1148b68a96f3a84714861b1d71527e18d81348c8f1edc40b8646a92342548b585b522cd522611e8264a8db025c06152ab880e4aaaa31c1ab038532ce2da93788eef1ddc38683c508ed320e30793ef25552da6139859981ce0a92250c19f0731059e0b3857f19aa059c2c2855f094252fc2cc8b6919ce15bca36876f11c248044569491295a2fe25b4c375296d16660b38585297e160c2b7859916d2518c6418cb30d5e12ec0cf8789244b48942dc54638ade51b4a4494ad17f21c64a319478a913522447987ab0edd2da615f837506e20904a4488f711e621ac3d58b69117a527aa5fc4a119d1) (ReplayFast.packedGroup 6 0x1824b6d56e1894e0312b6dd14d041a4a1688a8319227d18261a68e351c6e0b2492a8ff5040a00bc0e986090dfa13dc822928502ba4df60c5908aa50b49547fa806900ca081407c80310c921d4c327914707d6450c281937ca4ab081471a8e3724aa4a1489b831f064244541068207229a5b6c8755285a4aa5b8471a8e370416084410c911521d6453419796e4a4ab0814942913702a649541ab56e98046006c207935eadcf215c1ea84ff02694a1610890eb0432453471a8e37040a00bc105911503fe189cab0870b25095b969429560adc71d2cab056e1820649540849272adbb06a42d69378a4ab5b8c8a696dd040a38d471b9255063e1cc488a96db040e43aa92ad6dd021638d471b9255222a081cb7090eaa4ab054cb71914d2dba040c08482051c6a38dc31396db24a95b8eb6e810b1c6a38dc109821921d644dcb70c72305c55b76102802f2dba45341068219222a592489b56dd9c6a38dcb6e870b2ac15b7e0628f54adbb040c08486e50e7a0bfab6dc10b005e558417194f8adb307fc88a56d79eaa5b560c69044ada70f048a056d18742101c1e056cf8822153ab64c16f2d924522b66c0db089602a2b65c5cb03515b260b58efb208a036c22796c7811e02a2b62c72b0b3e5a2ab61c3f507a15b061168088ad7f057cb5ec0e503515aee0b58efaad730c7cb5bc21f06ad5ad6ab08130ad670c9419686fcad63102c1f3431d820604c2189c31d06261bf2b57c22724b95ab61058207226e0bc4875551d809a5472b55c70b057e144a179c01b00460222171c2f305c61bf2b54c45301515a9eab0967a89cb105407984e4ad4b1c9439183eaad4701341cf93f2ad43105c2e984ec85cb047c17282f50df95a7e1d092ab07ce5a7635b862ead37050ca8440998132026c3405699882a055428a854eaa0b104ca8256978436574ab4ac07f010e02d401683c08f7700e43dd56938072051c20087baad2300fc0758088ad1f124c24f8680ad1b10542ec84ecad171aec3cc5689895e10b4256952d0d7e51b2b43c59f29195a1611b8784ad071c6419f93510f055a061d283c6a6df5a049b78cc50aee3192b40d37126dd09de25184a90d0109b613682770d0159fe07e95268fc702b43f19462acfb03f41698114a68b092c055425780fa4d12126c24d0cba095a942c609250959ee0aa8515026159e602583f90c361edcb3bc7f903c959d607e9673828e044c9bb853aace3147c0858130acdf129c1f3524181024902b36c1fd2cd700ac0615669840e06ac0e35667813a09b40635665880e129ca03524381ea490ab31c03d07fa4c3aa85c40f2a1559862c281849b27361430d8d92acbf17dc668565d9c6a0e44727565b9d1216d47435659869a57c2b2bc05100a653a2b2ac0e7055a09cc13894d4aca703446ba56518d8637d2b27cd81028e37dab26c7c503421ee2b1cc10d258958d6b1a8e9d07f63ac29c7d639271e385ab25c14b02863662b24c31f03fd591e3eb8112ac8b038ca36564381ae590604780a6a9bf17ac2f894deac7f03840698d74ac7b0c2c5ba563b9ce216d473a5639842608346ff5637807a00ec705563588060ffc74a56338896496ab17d62f0f6958c606b80df1aa158be3e98118ac5b11c41e3562b807200f46c8562985e257c2b13ceb10b6a3ae2b12c04b008e3592b11d6231c9608247175623842e083470c560988165822b10cdfb1d5e16d475a4d7d9b26140c6be561f81fa4de2b0ecead0d86391ab0dc3f50f6957c62f585f12be158662fb8df0ac2f214c3f04db5809a01246da56158dda1bdc2f685ef0a6214bc24a83e8ac07584c6fc96031bed584eb0985b50b663acab09cead0b623aaab08c5eb0be2089c0e9560f893a53b2b06c5eb0bde0f12b05c8170f6d58262f685ef0a220faab03c33d07255816231840f0785580e2d78df4ac03385c6cf82d31cc10eee0358855077557fe20780ef08ce13b2afec5eb0bda337c674863719c957ee2f585ed00e601c432955f99cc20e447254a5f9c0617dc7294a5b9bf239741c88e4694b317ac2f68a5914b618dc52f55f783fe0a1aa9ec0ef2a7957d637686f90bda17c404181612be707f419b55f1844a074aaf7cde71bc20b4c6c055ed9d4a3ad42818dbeabd717ac2f695e9810a020c329489391264cdc1ae55e781ea13aaaf2c70d0efd578e9b39389072d4df61ab830726fa049aaf0d28b0a75577e0aa8519026557763859290abb70e841e255d990a62212aebc437096514a629085290df9575610f81fe8feb49fc3fa812ea523053c94855d3835e073a592c7030e022c929fdc63327f618b2ae8c617044e183a59ac4c509822cd2784cf092206092c8a555cf81da03d423d55cd8e721d1437e55cb81d611f2ae4c4310afa15a2969c6fb25a5571e33f8245048e1962ae2c38123dd570e0929030ab8310c42b255bf844a075aadec727066956eea0a878291cb179447255b982a204c2adbc6fb0abe47dc1b955b5a8324af496547ed84261fb2ad9c59b0f3156c60928fe6ab5f054c09a52d38ada10f496955ad89e614aaad5c3e50e5e14aaad4c7ab0ed9528639394a0a4cf17b493355a7875e17eaa50c7652941569690092e2ab47163c94155a183fa0ccaacfc6370d424b2aacec1252015566e14d824eab331cbc31652cb8d164b2a223c44704a5565e11381d6ab2b1a8ca7255938c92)))) (q (q (ReplayFast.packedGroup 6 0x1eec089804d008e000c00487d722863d543e3885301ca022420391412d9a5b5c1d956d3adee5bbc195914d096a451c3138fb101f2422cb6991450b6a5bf49bc9140adfb10140df80f90f76013402391431eaa452c2929664ada705fc7d896f70656453425a9147080a189c0df80f9005203bc3dd804d008e450cb698f54adf7037c06880d7228a3d54b078efaadef0334b77802300365bdc04481512116037c06880d7228a3d5477d960f22955bde06680852dee451406f908b2d96452ab7bc08500525bdc77d80cd2296583c7aa80d121165be62e481a8adef03340678f55018a5bd624e914aade7102424c83e6ac2f452c2929616addf0cac8a684b5228e10143138fb1037e03e40188ff500921eecb7784ff0a06452c8a19617ac2e10248a280db01aa3bec7aa84a729d95bbe20282e2add703e417156e3909e01aab70c40f2db3119c1e056ad84fe44fa30cc6190c365b62b3fc43f0151598e2f985f703a643aab0bc3e7092a59bc8a280d51ea9502e07496d2896b12d4845940b1fea53de0c59044a81738d471b8155227e452c28a8135065a1d0cab053cd8e861cdcab044b58c4e0cac8a68fb10046006c0af8609228a502c7fa8049279a450c25a808901ca4a1225ac0f908224504a7b80db1df612d4a9354f7880606fc07c87baa79b452c205815f0a224f32a05c15f0046006ca0591430816146404481a70a9d502e822832b229a18248a2815f0c4e3ec401c81bf0046006c018940b22821044b4880891df60334047951d0f8a02a421f83c0a81701348228403007206fca058efb011e036c9b996cca817411425a967e8c4f3ec409d8147028a3fd48a3853f226d182620a86268a7f38d471b853d8e7e5b8a25ac4492d590cae7d88023096a0cac0a18147211618248a3432b865603e47d881130fb621e425a80312cc64504209853f0a8614f41fb840109fe450c8a296db08ce53da29fd663228212d4a058fb1037e03e42d6853f2d2657fc8a2453f9f6203e408987db10f21d0425a80cd00c6585c29f56639f6203e408987db10f21d043eb84b5281606fc1fe966326ea14fc0669617ac2e45240d181732115585e2d68e351c6e16bc8a591450e6a558492f8ff50a06450a25acfb12c2e3bec7d880f90046006c08984b5019a018c06b80db019e422c8a28f55082e189c044914702a25bacb709142add73fd43ed88790a0614fab70c0292da7126406244b59df603e47d8940b037e00c43dd83f12dc210fc25a83fd2da512d67d88efb2dc210fca0580f9037e1eec1f88031228e5b4c1f883f307f6450c8a28627096a422a1d8c43f07e217cc1d883c322815b8607c81130fae1f1c054808f2089502e024940b1fe9182620c8608adbb120c24396deadaf112477d96ad82e64522b0bc147028a451c3a99136a81700bc018804d0096502c8a19115025a103431483eaa9f301343dd540b809a012c8a196f1222949567aa96e1229548167fa8e351c6e541a313c15f01e60bca25ac40d0062452c288966f2dad0cae3a6914685f3049c25a83d485eb120c06241bf837e44dc10c914d042243ac1059115040a00bc71a8e3705ea0be431381ff065644fa17ac1bf226e08648a6821121d6082c88a8205005e00c471a8e371f6254148a082f503a653e42f9920503fe07f4164940b0e7606fc89b820b222a49547fa8e351c6e1bbc944904504fe5bb2a05c205037e44dc1059115005e07fc16483070432453492a8ff500d200a4011801b006238d471b91472816450cb6d93bf0e661474297540b873e49acb0b83b6a40b06fc89b821121d608648a6802f040a0bd432481d28c13057cb4842f5837e0b0c93942e38a7e53d444041bfa4aa3fd41719143037e0b4490282f51f62502c3a9914685eb48140df82c30c1208140178e351c6e041c17a96ad0dfa445431381fea817140c03480652aba1f6c43c853ea40b4534017860905c64814102820d222a1c8c0ff41bf85c61824102802f2dba06fc8a68213041a43ac88a81d3281607fa0dfd6dd05c6450c30492551fea01a4102802f006238d471b8753228e140c0df85f32dd607fc88a820721d654148a0839f2dde3ec41db884d10ae1f741ea81db24d55bbe39e8104abb3576429d56eb8c12502a0dfd2551fea081401780311c6a38dc0e990eb040e44540ff86190c4e04147d896eb073e01a428183d510b21f4c3df81beadbb0b8c304802f0dca1d24902c205229a083488a81ff252618b2171c205005e48148a6821321d60b8c384870b03a50b8e1028609005e48148a6820d222a07fc391821321d638d471b8105039e3ec41028609005e48148a6820d222a07fc39181fb042643acb778e351c6e0b4417184f7208a5b743a89146adbb49547fa806900ca03e4b798081080e10248a091452aba1f6c43c85430b6a5b7484556f3a4aa3fd4102803105e60f9c05f96ed83223d52902c60924aa3fd40348065040a006c0178e351c6e1cf420687490ea65bc40829147222a3ec410390eb2de64814168955d0fb621e4b76853eade749547fa80290046006c017803107d20fac9df852f094e4a12b77c74f2ddd5bc631481feaddf0d54102802f229a084c0e790eaaddb49547fa803109fe452cb3792859eaa064482246098c1243ac1039284837f01a403281bf2ab95bae8a096e588260f12304c7270c115b6e20683ea8c13) (q (ReplayFast.packedGroup 6 0x1a64aed436b858a0daa30cc6852ae5181e279859b0ac914fe0e090ea8a7b04eca80451d8a3a501a1d8d27f2ce21bf2195c5250261079e0a9831b025d06fe1e096d1074612b200ace351c6e18647fa8015279a451a00ac01507ee079c8a140158a7a18647fa81031f620cac041807f037e03e400a9143009a452c3dd96fb211606a430c8ff5002a450c8a5853d009a040c7d880f9037e1eecb7d85cb2115005629e86191fea040c7d881bf01f20ec400a8f55008e1eea00ac0310656021c00a84ff2cde452a1d8c0310c32585c7fa40158a7a18647fa81031f6200e419581bf01f200c400a914303ce0ec48a68221044e08b488a90eb226e012c16981150fae585c98744cb8f865b1a1d8c6191fea0ec48a381031f6200548a181e70a7a5baa1ebc5f719790ec631a8015228618647fa81031f620cac04380311c6a38dc29f8519226e0f9c1f596a50d6e558431792090e121c2c10d914121d617dc1698bac83cf18647fa810902160cac04180870062181c8a281e7229a10141ff9147228214643a341e7806218647fa810b0212181c8a280630a7a040c7d89045065601fc07c80290442089c116911521d644dc16981e7228e04543eb87c70fe659a41d896c707fa3bec233914083cf186490240158c323fd4084810b1c6a38dc00a83f707f2451c39d914c802b452c30c8ff502063ec401c81bf009a14f41958015222a086c875821f226e4114b3e87d7261e01fc01496fb2116079cb6e937d2289079e30c8ff502063ec401c81bf009a14f43eb930f2df6422c3ec882f0fa2215c1958015222a087c89b821b21d60b4c041807f00520f441cf914129f20d247aa8307018a04d42c981a8802b013429e86191fea040c7d880390656020c03f81bf005200547aa80c50186120c12c9545093a45143fe90eb044e453430d83d710ba215c3fc881710fe1e9c0f383070c8a04d426585150a82451a3fec0151eaa0cac03f8029018a551424e914529ea44dc241853d0c323fd40818fb1010e03e401882d3022a1f443eb88570fe61ff4b3491410be60f12aa2d4f5226e14f430c8ff502063ec4822832b2a9a089c875967d0656553411390eb0c323fd40818fb129ea44dc16980151eaa01fc01480c501861afc24183cb010e00c471a8e370fa21f5c42b87f307a259a41cf85f3228244fc1e1827d085a5514256554da9ea00547aa832b00fe00a4062848303b214f430c8ff502063ec40df80f9005e4534117861b07ae216442e87d3102e045416886430be60752a7ac0151eaa00a4195807f018609640628483037e089411690eb229a06acaa64015865601fc01480152dba45148a5937d2daa422a9bec32b010601fcb7c40158c323fd429e81031f6203e49be801507a253d442c537d809a14f430c8ff502063ec401c9045065606fc9be83d707a2186c1cf914d2282089c11690eb226e53e498787d72cf953e6195807f0052035406791451df6119e23380b4a6fb18647fa9045012a013429e81031f6200e41958087037e03e4018885910ae1e943d3839f01aa033c8a091452db23bea29ec6191fea040c7d88e351c6e051c0a291470a7a44da942c0c50186120c12c954c8fc3582c32146198c3213fc195808701061f848a3914b0b86153a92ac3e72d3a0faa3f0c7e12089214e04688528fc318648a58503228600c4195808709fe59bcb7646198c3241140c887e12dea3d5287cc08300fe06a2429c0cf015118668a28619027604fc0a08fb1226e451c71b8e350c4d214634c86108c33411430c87e1865601fc01481912dbd1866241861922824114195807f010e00a40188e351c6e06447aa914b227e030c25592548c3318648228049037e03e401e84b50fc243e409346198c323ec4a7b908b01b65aea3fec39f2d85186630c832b00fe00a406292848c3300e4024832b037e00c49be87f30c3212d49879141080645341108227045a4454875913703560b4c0e385f32dc91866822937d10a21ff424180d51eaa018c195807f037e00a430c80c3227e450c12c827f10a65b0c88a801503c14df607c9646a4ab09f493250f980920cac03f81bf0052064430c8f552286030c1fa96e310a704841eb96ad222a43e430d822d229918960d581e0896b00f41fd930e86570cac08190451fea12d49be460988160222303c3f108060fd48a691431c6a38dc1fd84012282181c8a344b58656055c25a860905e5181e30386250df9182682281031fea0394b7644b5896a4514195802f07e218248a38419081610448a6914322820e7c08d816f02d65b248a48efb0f8a113c42596630769189e39f874b02091826040832b02063fd482280290c12450c30cc19124a9182619581031fea05041f88081096a451482280f9005200bc28186272282104c8a6860910ae1f740938191060e3d5430c80c509060f5a313c1031fea140c1f8808100520e7c30488572dba0f42304c7c12d9112d6195815702063fd4011801b0c1203ccb749147011245040a083f1082e10248a691430a060e7c313884d0969189e19581031fea03e401788570fba0f5409383070c3112d6195802f076e17cc2fb90eb0236074a195c1bf01f2008c00d8fb10656453431384b5228e1014b7796f72da60544429914501e6022420494f92285214eb7796d302a25bdc195914d096a451c20286271f6206fc07c80230036) (ReplayFast.packedGroup 6 0x3e22946c34908064a32beec1bb049d2fae3528beaafb718d4a8857b380a60154319435f852e1a9c1af97b329112d6e04381fc964f2c9c1498ab295ff2bfc1498b5aafb30afcbbe57d783be22ea9b2d36509995f560d781fcafa70dd4b8955ad8e5656b2ac2d41925e25612ad1c57f2b455f461c890bcaf9f1a6430757cd81fa0452309c6990c25528e162838129465712451c8e511461b1abe5c1d923e95f2635286c6af8f08dc90347a98ff21ea2b97c2c72e5d5f1621b85910ad14e86018803327415f0e121823f00695f0641c9206a8f71c2ca3d435f847a0d7abdfc3af01461202bdec38d227d5eee27986fcaf734bfc91d855aaf6f00cc1de973eaf6b0b2401a57b3831a0e5abd8c7310c615e9e35297a6af5f1afc21b8680a40b1a6c90257ad872242cabd5c6bf09595ea64048252af4f12f4362558bab165c02bd2c459030151763539299113622eca2e92caaf474a6444d82630d8e51760ec945caf431ad4394862eaf3f10441e0579d8b2e5a2abcdc29b2bc55e66a768184af2f0a6c1cb5795847e07d40dc57938902101c23c57918d7a0e148f7578f89661074333578b88861b22937d26f2f161842bc6c4df07895e2e20983c0af13135c216847ca9df53bc3da578781da02d2bc2c6950ccd5e0e11482a49edb404c0c78f6cadd7428cb759006a6131a9498457819eae063c7fb577f8706571e120836ea5a7571c9698370a4471c44911445f88be11cc340577d870652babbdc7250a5d5de645392caaeef0e8c1e3577588220f12bb9c6a70d8d5dc6324976f8e4618ba911c6990c1e488c308576d839600d21b5c37f06d55d26b9f974907815dae1d183c0a84f509c1b6576980d6217c26657678e121924a39974f8c22185420383a10d320f025b5cb6b2e9e2c62bb2c4030fc15d8e0ad811e87c701541f18034aec3087c0fe575f8cea15b2baed275050e0a3cbadc2232ba15d6634286372b3e229ca4c48a39146231ababc15502615d5611582ae96d70a6c1498b6aaea703d41575751875613f2985d30b0cfe15a2ba7c29715495d3637d856aae970a1c990828ea4f749ec9528534ae935cfc04384132e8f073c30857458d16094aba1c48108fa011496855d181ce0abaad0c71100660e9493795d105da5682ba0d5c725a60dca911c1cb24455cfe30b95d1039d5cf64598620a7ef4b0c27893f711e55cee9659739917e231ab9bd29910495cd60fc971906760ccc018973382a604c2b98c6350d8d4aa638c920124761e0c33092a8ae5f08fc0f981b8a5ab10c42b442c38df60b0c96a856cae5b15fcb9551158d4e4452b95d72b0ace15a427d843d00695cae27c843b0ac94936270924cae53046c0c157278d0a5c7c3d99700ae4b1a8c14d9682ae470a4c11993b6ae4308f49d9933125515c7e0e082372b354cbe35c951103f218d4997571d8eda238491d871925521984add56d991c21984b6c571b82d21e243c386610cbe1b649075719a3e65444b8bc40d07cd4c6e14b931aae2b1db440ac81511595c4e2bf9310ae23487440a9494ae1f0b141b8570d8d620a5cb85d2270f114f8e210857527c55c2635386b119d15c1e1198295243a4edcb82c80b11d95c0ea8a933111b55c0615a9582aa6f03bca9b55758e1255d23f2c2210fc951de3b29476a4171d6490554158d0e5052a15c3fd28551476203851c85c7051c17156a387e65a8a3f1c2070fc559e6106967885cb056417247778d361dda9e0c76527814f1602a93c4907b1c6441e51478d0e451a88ac68722295aae3b296aaab231abcac856ff8abe4c42641c699190547d635391f4ad931cacb64484b8086212a9afc05126bd59f60a2967ca68b03649a2569f880e5a7ab7ec143022555961089564ad770554b5d56fb893a4e320e9c22703a548161bd9204adef053c18e56998b825a62b78c2212de113962ed84e4ad0f1cacb435463840e518aafac1552be94d760ac935caa270d34a8948e58d56239299ac731266953c606794f0adeb088c0e854c981aa5322a63c0e1298d527e0a9949ea7bf1c549ef4b0d8d0e2c32436c71510d9187638a861c91b3087446c56ef845222a2b56c0e32d59560610d9580accf039cb3355db880e576ab76c4112c191ffe39487fea51f06bc9475287880e4a1a93ac04324e920f641e92a8a417179490592e2add7063c7b056e9852e4e94a8b550185865402a0ad41524895b7e66a868b15d55b7699b88ed0edd5b6691d835aadaf10c42c18568adab195432e94e2ada71cc431956c98d6a1ffc2928632a69f08a49a756c384460abab5dc51b026550ce2d7943290a30f0442883c4ad5b025ca7686bf01855a963978630acd301240a087b8a8eb073ca3a81d0acc708342fb81ab03890a0612182812791585e35f84b083a7182c0e9560b81fa051c089484ba4ea5a5c38893ee876700f442587b900120ecaaf2c6770cfe12daaecc27d0d01119e0778466a48708ac9215573887e5b42aa6c22b0551551607984ecaa030b0401a54f9806607429afc15126bd53d615b831110420d6aa19c3fb089250aeaec83b2a80f1d94a15537d85820b0c97352058b1653ea8a3c29b2832450e95e86c8a22b0a5c363428d88120fa2142c28d0cee0a12132c6a704c938de2f286a1117d32f632495108ffb1a5caf2474791f61e2239dc5690ad613cc2d44645a86611f223cc47908fa))) (q (ReplayFast.packedGroup 6 0x10c438858c18e521ad4c60982aaa1b54341cb58c1b18218ba2abc1690aad4cc64669331276564ae9b39389274d4bc6a0c92f1262d64a685e879521bd4ae62f192b8b24f649c23b457d886215f423b592782fa11eac92c67f08ed648e86d944f1f0d648607080db04a5505e97f9416b147628c63752b98d1e4ae2c8fc3df09596166c2c93eab23b1a8c966591b8d461ac45a65919a4025132c8bc2331181532e9718c32a66b627c1f2941d266a04b4973544d8f121e1c33094ca8aaf155c370944cb22b0204a945193a32643faa73c7590d5e107ca7359138fe620b2c88c12103b221f643e8508b21f08ccc86c29504c94af695e93d2b2171304c115909833e4bd2c83c59d32095c7638c971cb20b10dc2b6590391d6529aa14c19f28511886026804b0c4164062be922ca6af16449ab58eb884a63aac7fc8e911364452c7ec4f102d21572a17c19f285d63ee2c19220b1f31aec25658f7895a63d620583eaa46f067c91b58f38e4a1d529eac7ab27a963c607882aeae170a6cb8552bda57a608ac77c029026163b63809418ad83105cb6058eb8d5e4fda984c29b261163a631a9498b1cf08fcbd758e5852e0e5ac71c1b5066d63863518788b1bf0cfcb7458dd88960932c6dc7210f31123e435848eb1b3012c98758d7826a04bc3929560b1ab1044022804f01ce4d3ac69c14701fa044228bc517095d6346016802b2e91633e46e858523ed633635294dca8630904a18532389e24c8a9b9d3732c85632e44d8838b19303ec3dd57e1afc24d9ac63c4210ccd62ee95796970c5d188e1038622b0b70de4c2d57fb87fe5feab8cd8672e315ede34c97b6af5f1d8cbd746218e2a1882a4cc68f293123762c2837906e21bacc5d88dcaa93012caa45285841a4a12c62c1430f7560ae394982ab18712e423e58b9810a62e2c60d5812e9d62fe34b976cb17b1ecc1ad58bb8cde1dfac5cc07d09cd62de35284c10d894cee35086c490274cec40958b5875e18d49ec58098b266022c59d21927394c263449308b13f1cbcc4f58b187420f0a36ec6dd27ad62be26086c8b15b131434486c8b1571a8c36258a98ae615dc56958a78096012418858a58cea11fa62ec4c1098a31725c4c4c517115c6e21c84b2911b223490d971ab14712f464758a18cfe0a22311c1ab0c46071ac4fc3e50a6962763578b96b13703843da571d856e5c72c4cc2f1031152c614a94b0b12f02c4219847c877b1a6496883bd006951f60a78132877b0ef423b526f817251f2388c71124dd6256b6a95bab12708cc14a8250b11b008cc465891821204dac47c675051150563519414b03b607409b47738d0e1dcac46c06f023d508634d9420b1171a2414a978b04a162261ef83acaf0b183cb6892de907b08dc41e573daac204da43ed73d10f956b62cd95aca8ff107cbc244e989d24b0a387c70f06ee51fac43c6a32585621693a8336b1070ad416e58458d366112a71c6b1047a538ac40c4f3296953ee1bd94fab0ff19fc14548a5a4762292c3ed2192e0161ee359841f117d57062c195c0b0f307cc19958778df65ed421d856cb0eb0ef41d65873887a15b2ba5c1f32e9518863548620b0e311f462d58498e226124180586f8862181ac36c6850ccd61ae07280c4b0d32c343b94d1d98f6328c25e8d1c977b2ef45c658678b365e42bdac2c72f692ef65de84bd1729619639586fcb0c75a1440158578d2a615a937d76d24dd0b9e17386fcb0c3486433188c0a8cb08cc1499464b0bf13ccc2ec59b0ad9616e2c2837130b319fc2b543038086010418158578d5e107ca72585584921a02c29c6bd2b6561462ce968aab671cacad9584f87ca1cbc35b93faa4171aa49055781af024232c26c3730de21e62c25c293296161260e681cb03f9611ec1a8b0505262d7ac22c5810efd5c76b6a971ca5671a2c95957c3a63e5f0c2b558438d461a1cadd584186ea0daab6ed6dd11b560fe34995bab07b104cb06522986f248a2983c7610d7a4c1ac1dc4310b06181ab8cd7910b3a5c62a8dc0812a3560e63ca8372b06f10c42c1942d263e5f0e27c84fb2f861a02907c42502d2483a8b2c5b322c960d614d8297153d60ce35d95c4903f207c4205831833e0e5aabfc0a32afd60be1bc836ab05b15bc9a6434b857a04741a582feb0571ad43165829852e5dcac13c4110791609646488c711a64864406835f90920d7ac11c2970d4e1b22bb6c0450086185a937d76d24dd6086395852ab03f01b401a581d89f650b2c0dc43108f960660ac811eb02f09049f557a98d26506414982332f5223a2c0ad23b2e01604e09684f7021960464739418b01f1f5443a578da6625c0246ac47d2f1a11fa32bc757056e1c7c32b88d50ed96036161980b8cf21bf2c04c4d70bc1601e392870b057e4f049f542c385820b0a36fd5010df90c7638582bd069a55bc180811d0639198e33186df06b5601631a97fcb00710dc2b447c986921f2405458018f461f02bffc6c323915fe620197f8affb1c9c385834d0ea95fee2fb83b4ae9b09041b982cb059a5d3433a843d08765d2c0298034aff3036c9b280a8afef1c24b9f57f58e121d52ab8c6e92ae14fae15f93eaafe7100c3dc57f18d7e12cabf7c2332b355fb620184cc8f9320bc3e457eb87fa5782bf4c33f2b095f9e391862cafcb012c0238266afc71bac3788754afc34cc4a0c57df8322) (q (ReplayFast.packedGroup 6 0x16b42e58dfd029666dace1c085010e0d5a6c9cd931b3d66fe3d085f905fe66fc042808706ae67062f585ef240a0f1acded9bd1d3d66eecdd8df2b37f58342fc54c1a98210142018eaaa983530475c56058bd617bcb0259bd9d62186c71359bb9bc6186c6fe59b9887e0f1acdbc0df26b166d6042960cb36717c42f581d0abe30bb4af859b187fe101474b596382b2658acd7c5ed0be25752cd6c3e91d2566762f585f129b517e62f885eb29b657f4cce8ce90e9e66b4afe85eb0bda385c74e8cdf19ca33ac2fc86a12b6a2bd2cd6c5eb0bda0deccb459ab84525d4acd4d5f91bf9669e144838eb34b587c6e559799a5665e45e642f382a60bcc0f348a5a9322294b8059a38b1611facd0cd4d089e3a52ccfcd491cd2112c738599d8e9e3a02ccdcdc30316377accccd3d1bca092c6f0581f8be217bc03a981eb32f097c0cb59959b9637341c88dc49abf36846af818f1b89664e11081fcb323371c6e5824b1a75663e37c86e706fa05b4180598da6de39e2cc5ce471c2a092c6aa597d8422085470059378bb655f2c6ccea30b663a7ac66c5ed0bde14641f5565d9bfe17dc710563b881e58329d2d3a5276558cea57837cac331bb437c85ed0be20cd446c94e8abf358646f04e1bac7637aa65bc37306f9329e081809725892f0633c866b326d23fe74f8e930896353a16cc2b505b10bfe17f834d0bd617b4cb448a38cd61b9c0b881730efd21e60b9847685ff0bfca118ca70bda17acaf58ce90e9a2f0465b85ad0ba6175c43c8e451c623794720814d01be10042a188851146194c10282270442380470c803b31b1228e2de85d30f3e18d43398679081a12b445148798bae174c2d683070bd617c470d887901ba0a7c1c8993311fd21e62d68df51bce37dc2008215029a0d2441888790a85386e2eb85d30b5a0b44b0882a1053e23fc1c895ef02f637aa680c22125b923fe7018e5b1bce396401d814b0802150c442930f009a012c47f8e551c36088492e4cb78f422f043bd8ca72cba0bfca1195eb035237aa5e0c2ff0e9a329caf58ce90cd61b9c65b879f0efe2f04afc8d00978317ac2f68b091a2a346cbac837b1781508e2f585ed247b020403f86529a03391472385b10b5e3794abd8e4099f713145844cb785fe33ac2f685eb0c6a33a457a8cdf19ca1c04658c6a12b6932ae1a4991328c5329e2f685eb05fe08ac99588b181020aba451c6f70bd617b42b785bd247a22c46938d2d1956329c67d8687114522c64588d3119621c04c6648b18d0a1a8436388cb119222c43d59423196e239468055f985362bd217fc6ed0dce1d54cbf879f2bfa0bfc7308e1732fa57e46fe815f267a392c5b58d7b1c96034c02382110ce619ec1458289065206a46e1808101e603ac09f960d1d62356474e9635049658caafcce6105fe385c10883070dda1be42f685f1029257e41538e9104b2236419b8e2f035607843de882706920b449489600b2fb65f4b5f9989abf237f2cbed97d054d66161bc8c3285ff17ac2f882ff03a966063aa85450f410bfe2f585f12dea0bfacbec6ed0df209cc138833285ff17ac2f881d10df21b9ccc082ff2aee0d2ccbe80430dda021c038807f04360ccc19b9985330f59746f55985a58a17b42f7816b23f60e340d4813101820fa437686f70b96177429559838bd617c4b7a598186f665fab0ed61d1d7959466fe96511bc965fe37686e70eaa1e842e195fd1d7d65f61ba997b8df219ec1b8597983822c62c5ec237056a0e44c5e93b6b2ef17ac2f89932b2eb38542fb8e98b2e719e42f5866b0bde103cc0ac47d078d4dce6f88d4d1baa035c0a193729033605440c59718a3212b271cce511c720e446f6596f8d6e0f94b69596d882a13aacb5c0f12f054d4e20a9352b2d32ea46728af519d25d6466f596785260a6c4ac5965882606facb1c2ef06ad48bebda922eb2c3479c7c4848723bd657e39584f332ad657635d842d096d4f4e96b87ab27ae1b4c9e9595b80e601bc2a747298d6a1ca4bd950cd831e433424390d4b2b3102c20a84acb22f0a5ca869822ad5f1a4cc8b55df80865aba782c40b2bbe146401883e69def3bdc7858f050632087c0fd53978e324e5acabc05100aa14d2503ca09140e00d293dc6f124f5655639297bab2a71ccc16386fcb2a31c2432498c0b29f15fcbe2573784da47faa33c10328cd182602a860884d34c74b9b8268b29b617c33a95b2b0fb61f447946ad91b61eccb914267833e48d2130c2670cc20982131c6ad04c5652e36b8666b29308dcca3c6b110654f4e2ba93d2b28b1e547f3545fa8be030aca1c18d1eed650697192c910d964fe20483eab27b1b543b646ab8e361aaa36fc70b0ec619e421e86deb0171d8cc05856cb01b1c2c3b184f30b361cacc06985eb2775bdcc42593983ee5b4ac96c4f909f619bcc96586d8bc661b2c9bc0b108fd5a8607796a0b197236cc659828a9c308dc419c833326e1b54a7059378f061b3c41952158d0e1db21b0c6d506c10e9e319862f074e5c5a131d21503be4e4c13159358e1656040fd821f05f964ce11381d0a6670b2c1228372a5e31ac498b92f110821b3c99948119eca429c0c7900a8d571aac408543d8ef250f436357bb8ec65eeac4ac6e10db21b4cb6cd6d5312a5b643b65931a3e607e42538284b25f1c2c0218041060148ce38595770236536c919592d887a) (ReplayFast.packedGroup 6 0x6346b74d2d966638ec0b088790fa61f0c33c866b1d0635346ea88a302e63a6423b931f2c1634b49b74e839c7259046ea4e398bd617c412594da96673a0c71c8b331be138e671c926b9ade497e0c68dd49d0738e46b78e691baa05c40c68df09ca319e4335817d08ee116271cc22916d23a0a599ce691a9a058443c87c302ea375474c99a12d8d21e674a80d501b6037c6b78d4d10f237c20b0c16105e766bc18c8e8282c305846a6803f1c420bcc6d9813b298600e40258b330f6a043c37b86f91d06497c71d80d31ade013c04b9638966717b42f783f10f9e0f343a98e9d07f23a4c1f484951d350f361f886ed0df21bcc2f686e716663a5a0b0ce2105e636cc09d94c3009600e437686f90de617b43738e39079a02140b0815d1d2e37c406b87b50f9e2cce1fb9615166538e606687b50f9e03a4079952a8f9f596c74a43cd9c420bcc6d9813b2986012c01c83cd1c764f9c74d43cd85e636cc92f8e8285e70f343e781531d06394471c8e3b24d655346a682f31ade09cc0618029025d553671c96ef1c750bce3e78e831ca238e471d82f307e2054c1e68e21009600e406781350a8e3a5c0a3954c85e749ac11482f2a4d717b42f7808101ce03d40768d6f1d2a3534a788483090e66b271cc153079a388402580390ce619ec2f685ef052208249358289026a04bc01495fd1c72020405f80e501d20fa46f88e951d26050cb0d4e39879a054c33d8673052249ac1448135025e00a4afe8e210412012c01c989b1be2050c71c87b4b137054c1e6867b0ce60a449358289025e00a406281352bfa3884104804b00721bb40d4859331363a5c967814709321ed42008e94b137164c33986790bb665c2afec6ed019a038406e80c51d2a37c424e84990352176c967526babfa033406c80d31a9a51b46b74e399c7249aaafece2100721d3c74e8e392bfa2f22728c153079a3884025803904b2394471d820904be35bc09780290186033407280e91be23a540a187b52cb71004b1a87531d2d394612c82291c4200e43a78e510ea20ab474e8e97019a051c5e456378d8649aab15c5df035157f60a387511d2d5536a6187b4879b0f3418d8e82a9b7536c70554c3841a49ae3a78e9c9cc3382ccc18e3a879b0c1c710804b0ff61f7c01c86ed0df21bcc2f686e71b660cec09d80fb024e13fc92f8e3b04123a6c93593e70102033473093c50f6a35bc749825f079a530aa95cd6f031e37c2935c13b01f6049c27f86ed0df21bcc2f686e7010a05849e28e9724d63a4a730c6ed0df21bcc2f686e70102033407493c51cc21ed29f3d3e7288737c49f8c18b1ba94f9e0d485c50b923a5c74a84013135497e114925f16d235ba92fc18f1be23a6c0ae80f12d952f26025820d0f69209e413925f067a1bb43738bc90ea9070e1a499130385497e19e86ed0dce493e0af8754904f03c441382592a99209e4138139029205346f88e971793177499e48279792209c927820b3306012c705963703564f9a413c827060e0c2ca338db2a49f17ac2f683f126563a74b1a99b107f203d42ec8e9324be3a6a730ce9507ea3a4a413c33d3306209c1858db31b22382c0d586e7028a58ac105804b0dda2f2472887a70f7a078cbaa8e9d0c363a4c730840b0ea939862f685ef07d6149474d4e518bd617b41f88e3926563a7271cc3f133620fe4717d8cd1d25209e6c881450416382c0d582d303c21ef44138348822303ec0884d2d8bba3a5a5e4cbc91c7637346b780d51d2a34b46f880cd0bbe54aa6e6cd271d0534b60688e831ade349e13982a6979f09cca364bc981ba03646f88d4d178b05c473448798cf219ac43c845896db0e4471d4b33a78a3a4a588c0d101ba359a17fcb11031606346ae410185fe04045fe4b2bacb637b238ec5ed0be208740ff45f982be4cf2080c10127e25d542fc410185fe2cacafe8b6d02020e2a2fcc5f932fd040671781010e3a17ac2f68375156e2f245e293b3338a23a258dd92f13252c561d987c49623368c0c88d608e3b4fc40808bcf0cf619cc5958e2f05fe17b41ba871d249e4da238ece2f27e204045e783750bf20bfccc785fb871638e2080d3f10bf217ac2f882d1020234b40ea99c716350406afe81010bf20cfc730410196660b44b0886350e9a1c0c3ab82b30bf217ac19f8b151b9a380c72d8d2716221a349d988e911ce23b49aa881b0e3a21242fd82db02024e9c9bc4d27867e1c0c168958532f12db6339867b050e67347484b6582d215cca214b33867e17e417f838b1ca12cae6938e2f16660dd455285eb16ca17e42f881d5338e2caa599cd2727e22db42f58b650e022cccbf08aa4a7e338bc1bd85f93392394471782ff27e15d56a119754b39338bc2f699c9067e2f22ce4c5eb067e0de4ce459cd8bda17c4ce5c22103fd38be7178e64b3932e1c55b8bc526ce20e4ce2cbcd1136567a717d97b05fe0e2a70fce511c3e0c2c6d84d3187160a3a693c2ff04b267141c48e650bda17c417f8259040667141c48e1f03be17e4728833f1792349c1bd8d309a4f17b417f85f104b2080cce283891c3e17ac0ef8d272e4238ba58ac5ed0bd6349c37c867b06e217e41ba8bc9162a671e19f81c11c05671617f8259337f19ec37c838f06e538be61981df166517e6cdf82ff335e1d3ccce938f0bf25bb4b0683f1081e57f47178e171d723ac4025803b1d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x40c6d196ed1bee36cc6f083cd1bc606ac0738dfd080608a493b84071be6140c9424df19b6637841e68de30356039c65396ed1bee37f46fa8403042600ec02780450be217bc6f88d3d012e00d40818da3028255241858ded1bce09ccbc14df19bc6012c6e28dfd1bea100c6f08213007617ac2f7808f1be21ed43e1967f078d37c6b768df7029a05046f38da325220bbc6f54ca79bfa37d42018d81194e34f406d8df11c1605140a38de731aa37da705cdb31bc20f346f1804b1bfa084c01d85eb0bde1ed43e18dc533725b1a6f8cdf5194e34f406d8dfd080636cc6f0821300765944ccc892b1a7a36046e296410f8a37c43dc4ca79b02329c6f8c1471be1329e6fa8ca701c23794b2282731bd9329e2f785eb078e37f46d98de1042600ec6fa8403194e4c3c44284712dda37e42018df70b5e150a653c5eb009a329a6f8d6ed1bed375637686e70a6e1d526d9d99d1b65373617b96109b8f0f0c33c866b01e6572a5e2c0e52a52583208ac5af2ce902ee05385ed0176120c9438bc52c1a103c08a85cb190e029a645c5c52a612f162f68483250e37cc2438bc48177029c2f580bb1916329eaed8df29917029cb1d80a70fa2322c0b88e6c9917329c5b640bb814e02ec5e2963b191605ac0b78872991760f4b1d8eb107f20f2c7438d970cf219cc05b84b10bda17c46e388d9337a17b46454dc79d62011c05b8e412c7e085c6d996ed1d56051c6bf87bb1b6e03e40f34db3adda364637686e70ea935fe09d98c89adf05440d44d4d8bd617b49954bc5ac7637d22cac31f335d02ee05383f50b2a2f146fc983d097203542f585ef2c1a0f1c21f84711a7a023405487c10f961f3442f80bb099e0964a8d9650978b16545e280a69a5b3acc2818dba978b12e42f585ef178a0f1c653c8730b0e321ec8a960c978b05cc0b88e788b2b12e41fa80d5008e029c335856f0b2a3714439816b1afe2db4c4b960d008a17ac2f885ef00e6021c2098411006a07446ef8dd901f2371c0a382130f7521ce33c85eb0cd617bcc0a45958ade19e41e58673016e12e425886f70ad616544398573190d21ce2ca85af0b5a15bc33c83cb0ce602dc25c84b10cd62db423e8c8f0dee19e42b583cb0ce602dc25c84b1114621ca5b6c5eb0bde0f1a43cc7950b4d21ce17f8df71bf614542d145958bd617bccdc83f501aa025426688710f9a02ec12c88730f8602a40c888750faa12e433d86f92dda21e41b88deb1cfa35246d78e651cea0e3407581510352582c2ca96f71b1921e62b786790bd619ac2f7981502e237dcb0581771b01209e346870125c91f462f595da822b3abc2438ea4814f029c08a85c31d35053e20598cc814f029c08a85c71d35029e6ea88271be2053c0538d9100821f420a7c115104e053c6f88e9501be3a5c200814b1d3216b40538d911a9a668404780a927e21f146d988832dee13fc2a04827822a172c74d47d1a7e206346d98d6f00a2329a0a7c1150b7a3a6a08ac0a71b2204540bd8e68822b029c6c881150206053c43c8bc51a5a3a6498f8b6c822b36cc3e88e99014e36444138115288534b637686f700a201542984bc590f23a6c28a8db3288621e474d85151b661f4474c80a71b2219e437b856b02292b6e56d98a915a9045633c866b0dce04525b6c0410cd64b1408f8bc129f64dba599d4d119c521e60538d912dee36cc3e8931f014e3644b7b8db30fa23a6433c866b0dce21e46f8811582d605b408a4879814e3644b7b93f11b651f4605387d11b21209e0538d91263e1f460b79442822b11fc08a47c7809e51c20b0c103258904563bf936e821f17b42f7993e814f029c0b08e53042a084473040a7814e05847298145021e36cc07d87d1022a21e43e347d182c2394c2f585f105a22cca3e3c0fb00923a540b08e53028a00e42f685ef0fa21f5c3ee930f07e258d41fa8e9307d613fc093830706166734710410f821e1f5c0b08e53028a17ac2f887c71c16375407e811505a207523e3c10f0fae0584729967d1ba9043e0538879021d0f3610e827125b9043e0538e95021e0584729814500721bb4373930f009a3a4c1e6840b081a1d521e6c039014e3a5408781611ca6051498780471ade013474985ed0bde0fa42538e9a85e705f4cc3410f87e210041fa8e2f1d2d029e0b08e53028a043c01c86f90dce0bcc6ea80fd014e0b44180811533061f5c71d87c71ade011c069930f072237c407985df0352057c0a883cc8f8f058408786f90dce029c18099831c76394c2f585f101d20e446f885df0352020c0e840a782c2394c0538df116da37346b780a724be37c2053c1611ca603cc05388271c421c74b0c81512c55029e71c8e0b1baa03f40b08e53028a34b408a87d70f8e38ec5e28d4d0496029a71cc5eb0be20752053c08f01b2029a696c1611ca617ac2f88b3385a6075470547cf84b20a9a179c5eb0bda081410c8e9d082e194a0b0c1610f8637543e78d4d16660bcc71d4b3381b238e4b2042f3966637c4179815d1baa05843e9933d0bb6582c74b4b339baa1f3c6a682f302c21f0cb218e39335638ea3e7cbc51be2375474182f32c1e3a6a179c03905e638840258879166638ec1048d2d1be2050c935825904be35bcb228d2d05e638845998e3b0412012c3e780391a9a38e49b9526b9d2a58dc3e782a31c7239a46a686790cd6649c22c926a9d07) (ReplayFast.packedGroup 6 0x58646b4830b182133b60688a592d3235e25e5c06300c2205c3214b1780a61c749a796189623034452c828d092a35e2587c4990519296604b863b14b24c82146c5ed0bde0a3252cc097093a2962585c2730185296631d80cd14b1299e20b8d4c94b3030c1398e8c8fa30e7c1e8463b81ba2c4452c80df1c82583c7244619840a085c10987d0878f0b442f585f105a6075470840bb81ae5a6ca5e96c6814f029cb7680a7307a02ea0d1c5eb0be2588cb7a938e8177068c1e3820d1b2202ec30c81a3078e084c31d8d908fa317ac2f881d11c0118eecd783192cb2382230cc6191b4e062c6e446198b2a588c2ca9983271d0f1e0d182051b2217ac2f881d1271e66bc18c8e9085eb3ae41098e128347029c30c9605298202ec2f585ef03463aac75c80df05ea58b4b0683c71aa60204043843f1bb25b1c3e5885f09a61b0c1578e4485eb029c2f595db1b220cf45878a670346354c05d80a70c32581475580df29822db431d843f1bb25934b6341a381760bd40d180bb05ea16d46c880a70c325814a6087d116da052c19e85eb0bde58b41e38dd714ce354421f84cb89961ed217ac0a70bd617bccdc80a70c32581405d85eb0bde2c5c30c80a72c0a53046c882f50fa22f2c5b680bb02960cf45858a6719da1ed403587c310be5b1cb02960d1bae020404384d30d860abc6e54ced96da02ec0a5833d14ce01ac42f8cec96172c2c0534ced814e58146a88d4f09a6121c3618d351a86039c11482ae97972db405d814b067a029cb0285eb0bde0f1c238963114ce1ed403587c310be13346a896c71bad299e01c803b006e299c69b4b6d90e616546da4b17ac5a58c217ac0a70bd6576c05d80a70c32581475880df2c4e052ca6085eb0bde3aa40268b0f1ab200dc3da806b0f86217cb0683c7010210fc0548853099a022c17a8d7a961f029c30c8b0b8bd617bcb1647d18fa2029a53fc5eb0bda194a534c22d2625299e69f96291a89058602881608c33029c2f585ef2dca029cb1d861894b3037406b8d429163052c09e8db88c3302ec053961329823884cd98619190e29644588d771ac6382c0a5803b042601ac42f8d751c4217ac2f7960d0102101c1e3843f09a613341578a7e916322c46c88dc7014e388405d81990bc2063c6e98da10f2a0c1418d948b0715296630c8d7b1b8e377a458c0bb0c32321c6c880a71c4266cca609613116229646bd8eb91c2e392c023814b0076083c98788850a823a440c784ff293e370a52cc6731162029c71099b30c3202eca6096130cf22964b068407096229a45338c870bda29fc74f8eab1c2239040a5803b0426578414d83cf160529fe3618d67090e38f2534c5eb0bda327464f8637194122c60538e211162583230cc0a7008a013cb068619258a025ccb94873809a012c711462195aa31e45c68c752eb231da30cc0a72c1a18643108d911c4221ca46ac88d1a1121ce04086f70df219ac37387a10efe670415799c310e6043433c85eb0cd617bc6f84873805219cc33d8305063e0a1c06146219b22029c3e8804f2c1a02040228e210ce61bdc33d86f90be217bc3108097006a21cc3ca80c311aa0abc14399af063e043246ac0bb014e1f4431088730f2a53b4b62804f0bde17c40228097006a584c30c879b263e17ac08188d53336299c31b8cd094cf02ecb098cd491ab17b45998ced1a5a3a8a439c6730cf212b4a7646219b66029a30cc0bb014e066437686790bd619ac2f785e10c32040471798148c33029c710960d01761f443cf96130bda18643108d2f116221cc2f585ed1a4a29fca608b1308b20a6c21f8e4b1c8a390471e863f0296037ca8e95528c4302ec053960d0c32020471099b32982584c2f585ed055e18845338a691616348c14d8e4b1c8a3804720814b0a86084c06f928a8c43364430c833d0e0217b4577958519c118666c892e311ee23cc40487ab0c324ecc0538e21009e011433c86f70cf61be42f5866b0be217bc1e388d5312e028c01a862132f60dcc0bb8375060a0432310c5eb15da30c466d823705365d1230cc0bb033217846c880a725c623dc44d9355009e5834042879f008a530433c86f70df219ac2f885ef0c4218ec23e9897006a186408d810d29da164cbfe81348c3318645e5959f1569186638292130c322c5a31dcb6d014d188605d92e311ee22cc310889b0d52029c710960d0f3e02043e896130bd634a45398b0f055e4b2c14d863b1c8a390471e814b01be186caf08e190a0666bc18f8da89c5f1e54bce94ec9c43021cb064e0b809a1f446b84df182ee60526eac1491cb5371e0c680ba994f081496e938e990f037cb294bc58dda1be42f685f103fa07fc13f83348177029c65380bb178a321a6d9d63b10e5321e07286730cf217accda960d2bb6103ccb994ed2d9612b25e2cca70bae029c5e280bb994e02ec0538db30bae321a6d9cdb30b9635e26d9d9b5035217ac2f780811b8d329e05d80a70bd617bc6b096e52c7637f46d98de1042600ec02780450bda17c46fa8403194e5bb46fb8df11bca59446ea80e11c161fc4b348da302064b1404b99991c42087cb244e219bc6518c16892909c1703846e287c510ea38847058df89c4317ac2f7962d078e34f421f808f2689382eb768df70bd617bc2d799b909a537c6b7686ed0dce1d54653804f0bde17c40228df51be2036c69e8097006a)) (q (ReplayFast.packedGroup 6 0x244603a801f00f624442cd859d0f2a0f9c4fe84eb1fbd2dd621684ea96b70ddc9d44b1b82923ee2588c993057a2c6a537c72b299d29661be817e93e7271431589d2934b269431589aa924b1a343498922922301d400c88bf8b3a0312429c5e3117e200c9db47f787d214d23f8c6990e125db23e3c7330e160af4bdd462b8e1a62fa181c37b0e160af4181460380a6013c33f8675051d1706429848726c902ae06c824b2cc61fdc3f888550f8a5fec00780aa87a30e7c035884f1bde0f422ccc04b008e40947f88f2f0c561f1c5888ed90b321a6493a8b171fda40cc1eb9001049624ac49285c10bee40ac232901e8b33011c79790250b3240ac17cc0e905f116665888ed9204a166481985c113e629645ad459994de2c4476c87c70c56011c797804b1fe208843018605203e3fb42258911049616648004b5b96223b6481289f3089653cc80f4a6f96223b640258ff1204a49d458b8fed2066170453789f30bee2964c58901e962f088420686290ca52c460238f2f0f8e591252cc409080e40ac225901e9147101cc5847c780963fc402387c71e5d18ae0238f2f00963fc431587c784fe406a315c0471e5e18ac074902b01c63b64073900100fe012c7f890250f8e0804ac086291fda40cc12585c112551f1e0238f2f0c5603947f380e72002012c7f8901b06320e44803462b808e3cbc0258ff1204a37046df87c70c5612a48ff45c18b821b0c800462b818e00b4015809d013e18ac5ad83e88f8f011c797804b1fe240946e08dbf04f60a0413b80c48b83012c7f880471e5e139613883d7843a166217cc4090932139a146d565014b53fcb3e406185a63ef2008c0d1002201846d181711b5d018e24a828c80c3004403080d102d605dc6f540618022034437b86f9021a055c17c86f70df204340308011007e017c066867902e605c4451856b00c6035406983d70bb610540528a67162e13940c88dda89cb029c1d785ed16664dbc21f8bc1258a01546c98055014e03eca938e6c814b06446e5406382ae05c46b640618022029427281711ada004403080a509ca05c406a83d700c639d21ebc1911bad018e2f885eb2dea029c31d810f14ce018c6c18d7d07ae367a031ce6d01f6018a272c0d105f30bfc6e240a580221bdc37c810d02ad018606880611bca37dc6c080d301c203ec6b08df5161e37cc031c5030149018600886790dee1be40b988a30ad604340ab806100c635dc28184e480c713fc06a80d31c82391408785031c79018603182f909ca03540698e410c760182272cd671ae22c44b1f42f98dee018c37683cb0a6201840698d5b01f602946bb4157807e17c42f787c6814b018c17140619c8a361c72380fb2ce633042b98cb88023034402f80a709ca036452c81570c76043c0088e3d1bca36a4722850300c205bc6c380fb2a4e02945734061814e0ebc33c866b08fe3044723401182ae296431d810f0b82034406680a7075e17ac2f68a6716ea0044183871d24a2368c6fb8dfd337637cc2818bce80232dd42e084e5019e03440668011079a49446b0401196ea055c5338a590c76043c2e080d100be018c03080cd014e31cc9288df71bc666ec6f9839f0a060f5417c885d002259da639cb750b82034406692511b452dd60ab8a6714b2364231dc6ed0dee18ec29841578b82139406c80cf01b6034406686f90dce37d46db8d751c820f3471392511cb2586418581a902ae365ccc183011c220b4c5ba4a5998e6139406d80d11bea057c2e08a5898e703342e0953118e5297e05383af0bee597452f830b1b49321e24e952298e710542e084e5019e03440668d6118e612742754c7381a237ea5e7ccf5330657e22e0c4e501a22f3c63985db0b8237ea639c0db01a217746fa4bcf89ca036c06886ed0dee2f3c298852f0b260a342e58df4979f139406c80cf01a2029c5e78c871a1231cc6768da30b921754af68c111b7531ce05385ed1bee35dc72285c90baa299c1e695ed1d6652dc2298c729a13029c1d786790cd6174c23f4ced8b5a036406780d100be018c05385df1ac237946f98a67079a0e7c28199bb07aa215c29dc87f0a75321e5e784e501b6034405383af0cf219ac23d8df51b6e3a7c7558503190e16fc7574c87814e3ab4608c45318c52f3e27280cf01b617b42f7810f07de35d42538eae9623043c31dc4092c2913962728d4f1aae34e469d80cd0322352c69a8b0f094e354406480e104e6350a272c63b014e0e7c69c80d11a7a017c6ab8b111a6a13946a880e11a860f346a08c11179e16b42df85c51aaa354c22485032855304669b8d390df21b9c0ae99831a8a586469f830105a658f25e7c0d114b234f2272cd5701a234f45888d350c76017c03184e5087e34e469b80fb2a4e029a272c49d1a7234dc07d84e51aa6140c1714b119aae034469e80cd01aa034c6a88d430b9206a453386ed0dce0574927463b9a72034469e863b0a06355c6a985c501a234f40ab8a59819a06a231dc0a7073e18ec6a88d5701a234f40ab805f019a029c0b78d5528664ebc6a9463b81a234f406681572df2355a068ca5901ae18ec0688d352c62352c13996fb1aad296606f8a590c76321c0668bcf1d0d296652c863b14d7299ccd58d9094b3034452c8b111ae2029c31d8a671af617c42f596f51ac617dc01f80cd0bda10546768d5d162e359430d8a6b269e) (q (ReplayFast.packedGroup 6 0x24a448089152a2e23a43ce889b3216248200dc9710e0624444848077003625644a286a5228e13043ce894e8037097431a861312e2006c353870300ee00fc02291472e0e12e450184810982161c52b401b84ba18d4309891100ea01e4156801900ee031c4b8801b003a007c0218a0714da659c245c1c101723d3212ec07b12e2097424589292732358a245c25d00f625c418182d713ee24c49cc87f114e90b5ec7f951684bb244403b8971060625744ac89450e061a94ada890084b7271c31b89c480f701dc4fe807b1222256435289710606257438184bd228e240203dc25b121201ec25e84bb0f3a297203dc075122201e4154807b00ee10fc2738019018e25c401f82d704ba092c2458ec285af1a541198075122201e415486b3083e01ec03b843f09ce25c418180410086390c7da90f11c7e0b5c460947f119223a4364876d1511096e181892904b624c2245c911008200fc00e80431d9a3bd477f82d304be3bda12ec07500f601dc21f84e700322444063804301723d3a12dc68912e21d5c381876d097a1a24359841f00ea01ec03b843f09ce242400c8911018e25c400e807911d22384435889b0d921b1431a825d091635cc1e5987b3056096c0fe8f5284bb12f4344891100820074021807904ba097cc3d8e251d0a365470781fb06320b4c72b49238cfe11ea48dc7030ee501de03b8909888a2a341818a91122225844b8951711d2226c88a8635008601144848a7b0e121852484c445122225841818a912a2e23a44049723126d01de03b885300ee2444cb3892880ef24243ce8303122201d403c82ad00ee29840d4819f24b24232484c6bb12e2244400e80790e421e7448d86872a2e23a4476889b10920e4c1cb833d067e067c4a789a32e0644544e18635120a2424c1581fc92371e744b8870314ba246c52e891100ea01e4156897100ee010402181a9033e3e74169907092370e4c9d2884327aa358a484c07700360e04ae282c506560cd2482c72d07024e12429c91132ce0a5c480462b884215c49944263847a098a181c79b060501860309178860711143cf8a650c5629ec488896100ea01ec49b938b0526241442981c11326481418193a913f613b41c48a8d098a4542482c445126e18ac53d891112c20dec1bc89930d5a2762429c4451222258449b82932716010c87547858d1e214a222c94b088a262448493910f0a241446d933711f663823c2c94b088a08f41ac8989052e267c31586b10d165a14aca8803118e1074ba29823088612e448d878513d9246e01f80450d3611ea484c44506b2252c4c48297122201d403c82ad133e18ac358891b0f02010c022838921da453c48488c712ca248c41e89a492cb1a142fb9828921311144a586b124025a1448444459296262414b891100ea01e4156899f0d62246c3c08043008a11145ad939113e624341c4899721da453c97585f725991116222894b13120a5c488807500f20ab44cf86b11236350c482890d0f3e24841bc86850082010c02290eb1f62450416985f7033e543a222c9890d16252c1198297122201d403c82ad133e1ac43ac803f008601144b290eb1df645047198983038217dcb9d841d088a25a434d99a29307267c488807500f20ab44a58989052e25940208fb1008643ac31586b113060b4c6914965933e246c4b28d3906f227ca4b2c965133d34e64c4894b2e46359c4014989922201d403c82ad133e18ac4a586b10eb200fc021804514da34e44e58b5b131224a4119868f0382659c77990ef21d6214c3bd8779088a107423f89f09a73267c3158a6d129634e44c486ad125134e64a586b1272234e44944d6d8d0a1ac498d92bb25c528f602180452eda185434197309373113c8ad499f923628f23c2c94b04661ac44b489b3276e1e14401461380860114309494b9222252a484c91112024bac484491b937228d46ba8d6d057e64bc19e899f1a5a246a6bad3911adb28d46b688f30f56545c4b84d6db1c228d26b3d20131c126e6488894b146a1a1c4dc823d328d359690094949ac729b43f889f09ac323846aed23b3231356e47b889b3155350e498862b124534ee19e93a49a7320f44d34d2fa6ce4cdc47d88ac9a5b0a6c9a882aa9a53010c02286990c2d348e9a887889a131a8c3634c738ef6173c3d04a2f8d464b2a488cd0918e64e444888971147a246c90e88e911c24d5490092e3145e32f4a8898e9144d342648d8d0918e64e444b889111a4628bca888a350c6a1a8cbbc94989a4731cc9c8897112224b8cc3e982f137134263158a2699eb01246bf4c7398e624440218045133e289c3848a350c2a18d448d8ced8d464b2c95d82aa98e7267c67a899f19da23d4479881b2432246c63998ed147931ce9b38c7303820acc38294d699eb22b44884ced91c2480448888ad133d31ce4b889b918e64ea24b2c37912c931ce4b883771371304602493da979f1b6495a4b7596ea11fa46bc5e311ad2ede341868d0d0e5db45364a458d0e1dc250fc18d1ee1286634893e2942706447f349e3a06e2edc7ee4911948a244450c879d0f3628d450f8a3d0d0e067c2b989e31372155eac7855693c75f644b89519295a267a488c79b147a28d403b80750f3a287c0cf81a90036010c02289112f22267c097951912e21c2cad88a1309e629bcae0874d2d1a278c30a84c5144e41e486c85f72189) (ReplayFast.packedGroup 6 0x11443bbca1b0ae62902228c04f00aa06b40f4802700e610b43bb877f244229241bc8a1b111a26f21e1c7070efd07a6334866f096106b6524899313ce288c4ff86af0f161d6402a8053004e013c039843f0976107c1e1894f12ae4dec7c18f7d1ea635cc7bd886710d616a4228839f07e6230447b84ff035a51a4a4a92e307aa552c0f44957897601444ab8959033e3f824abc4bb129e10fc037806d031e25844ab8453035243124b0c06d004202d24abc06f00da06a477649538dca1ba4298494f809e01444c14945809e01448148f81031e16e248bceef21aa112c864478b8f16253c4a2896d12a623cc3d5921d122d254e02a88ad292a4b8c502899b23e6251a4a2ca2312ae26244a289530b662584037806d0b5225c24a9c945144601bc036899f0b52254c0d490d6933f255c4c48960928b26245118957009e01444a285a9130613044fa899789e648b24c4ca230f16013c02885770976260e8148f8100de01b402a8996929f1e2c4c18691144615dc4a7806f00da01540278051131212ec8148f81132f06a48664989936a35843b8498393fe288c4ab806f00da26244b0c4f3245a279a4a7ca2312ae264c4b089df129e01bc036898292c30afc511878b0bd6255c02a80510aee25844cb85a91402477c81887170a0650ba4cbc70b32a925863c58a230aee255c4a2894f8b5213ccc2c478b8bd6288c4ab804f12c21c2c4b48a0d129e0afc4c989f90976107cc0b895f01723e0c3c585a90e265eea4c9c95708621cea4a7ca2312c225a42f58957141a01bc0368055009e06a40cf894f1fbe16a43e3838a92c325843fe8a4092c3288c4c987a11446255c037806d00aa01441bc89bd1aba265c44e81a91316067c260894f0b7616a429b84f312c1265e0368071056a4bdc479921911b65c041ad82310e7619d448182af2771264e504819f31c223ec42483970536245a4c4c5a9130725144a989718352253a4b4c69729f525961bb87fc92c31c94298495d8e9a4f624abc5a712ae288a4acc06f00da06a24a9c04f00a2254a4abc06f00da06a44ff804f00a225144a789538b663e0c0c7902a929f015402790d71e96121c867494b8b5e435a4a2c055009e65824a1d163219e0e448c24361846e0d843b6493f864a1bf249dc1ab051924de25584a50d010c06385830092631454a2049298e8a1ce4ab0492581ca4942293c1532ce20c5c09781350a4e5582490c0a71a96112c743491580324a2498247ed80325b02151c2090092050420287ed054501ee1fc807a8f53012c3d481e2899700dc265474b806e036c3db473f87f600f406f81490f69033e01b80cf0f4d189e0ad84110a9e1d2c39f87530c4e0b949ae84f510a124463938754921b0cc4a478334921300648f692429203067c91298e091df1dec3d04853882a54fa3f8c0d72d8d195e1fd84032395184e01c80371d89128625098da898f5b142cf84a184fe48fa245ccbd28e5122620f86a50911111e12f9126888b1a2cbf7430399be229466f81c10d1e18d43568b5106062074404971f19d10c0e66f870505a253645fe951132d109760a993f531ad096e18d83050e16635a03dc03b098d01e612180c1014101d626284bd18450116120828680871ae465e97712d2e5d9a01fc01900a24e0200fc03107d500768dd8f0d089646c200dc03d08960fec9f9401980ea006438589110086011400e893f003e24ec00d89530c2a00fc480895926ce192441c895711361a8451e401b80ea244400e893f003e24ec00d87012fc2240203bc4ef0cad007600e803f003608f400c870b176e0c0c9d9876d0daa4e7441c889b146a289c3538a3c803b007403a890c803b01ec4888293003601dc03a8019003a01e412e89c50e024e9419e992f057a07ec4e586a72b6a18d4bd0825a84bb01ec11982930036097418193b314d90c0e00c88e111da48ec424835b07260ac419e992e84bb08cc00d869300320974ac2876d067a2384c97923b05620d6a12ec07b00361c04513407b80f6010c02280190e16185431a8d2904660a4c00d869300ea1d5c4e589b30d4e28f4ada88c90da21eac40296af088e1dc203dc0190526006c349807b04ba5f843b689a711da0af44249607325d0976021804500321c2c30a86350daa4e7441c93910c9222cc4d388ef14f901ee021804500321c2c30a8635052601ec00d407780ea006c00c870b088a2444021804512c2276449b829300ee29ec30a8a8d0c6a01ee3538a3d2b6a232436a98b280ef111400d801905a201dc69d8b1080ef006c03a844513b224444b09721136101d69d58018808323a43b8403f9222659c429892880370064385804100864e6c01f830313a6007c4d58079122200740fd895d088a2a441318a812f42192400d8a88807f0c0c488939512b9007e9c8801880370c0c488895d052e244403a8079055a0c0c00c939114ea1a1400d8635060624444ae844515221e7453098291192234c90c8849003e0cf4250401f860624444ae8019273e64ba00dc303135601e4488801d03f625742228a912f422a0431b81df22350066181891100ea0064021807912e201dc063807b055a097431a801b12ba2a2450589f70c260a5c53a848b1261006e03d801b00ee27744f8891112861a1c4b8951711d2226cc1184c113d21e74484401b84ba18d4488890900ee25c430989250036)))) (q (q (ReplayFast.packedGroup 6 0x1e1c3c4889129012cc615e82fc951f00e40a180dd0f4d2a1e0ad96ce9467088c17e49f191f21e1c47c87890e2e1c6436d88f931c24b8c670883b0cc21ac4357991b17f252b41ad89f0944b2e145649499189d285e370835c93e327c45984a118f021e824f8cc2717ae4be461e499d846e1a8c14d98632e8925be36a92149293086cbea48fd813202d2467c3972712236a453c4172acd206620b84ec8c3f1cc435b97b332de0f94a4d81f70442187c53d8439283a12dc20b80e92072022230fd49b32de08840fb83e50e621adcbd98d930a56627c0968155144e36a425b42d98e0a0704c5e881905b10d7e343877111d22384476929924760d7a300d2ab096117fe14a97728aa71d6cc634457885e0eb21b0c7371b6d0b7e34c87650d02091cbdb803485bb00dc01d803d00723eac76384711f51096e345825a8083229c22b8a33145a1a1c3508041007600e41b087032a2e180447488e711c22894459889b1036480438482df05ba36cca6c833d05621b6c4db899d0aa618d4c14861f129207641bf94d48aa724442a2879d14224b0c521436193c223f434386a1006e00ec4b7870b123217fc14d8a25049a1a644018809101623a4469877125961b242b7863509724fbcc4b8d3902360d844db837513620054467818286c348ec3438757046e0d842a98e36925f08941ab445788ae229a493c4bd13e1115e50b8a2d08ae26dc49787150d524b8c4799219124e1b541ad82371231249ec1f89f5124d24be3ce8a4288af23f46c18037007624644b78703243a5ea44738949103652b4a6c899c80831a442ba804108ad229e3cf8a87125e229c51649fb853600dc01d824c914f0a6c01b803b13f623dc404824c8bff17fc453959e8bff1a142ff49fb8f3a4b8c54748e593f623926e0c12525d249126dcd8a12c2d36de082976288af00dc01e84210aea115a6d9c03b0072620a2ffc03b007a18dc2ff46018d1a4ecc9c18600808321840204601807600f4380860084b700dc01d989282c3054c12d4019803205826d4c01926a5369600c980c8dbf006436f4609803218226d0c019245d365600c97409b27006499a4d8380325f4a6bfc019319d0ef600c83bc9afb00649694d7b80325ed26bac01930ed1c3e00c870e9ac70064be14d6180325d326a5c019306d350e00c98069a770064b9643e380320f8a69cc019244534a600c924c98470064b9542c380320b0a5dbc0192e252d6e00c935e962300649be4b0b80325402548c019269d2a3600c924295130064adb4a81803255d253fc0192dfd29f600c947694f700649df4a7580324f02537c019278529b600c91fa94cb00647f2454b8032152a530c01926c5233e00c88ce94bb00649a14a57803247da51ec019242128d600c9310944f00649734a1b80324b42505c0192589196600c8658940f00649304a05803249a2501c01924b900d600c80348113006404449b9940626e48b3844b22bd26e622989b894073c0477f84491df928061f983d093fb1d84c3249fba5924f3a4fbc6f70dde1bd4374973c93eb504c90a49f38032105499c49f18d224af21b0c69306c127b637d927a93d300bc91949938d0a264a03dc04d00f5189eb768626891312f424449df8eca50c24eec41714fd0e9e33a83a693b317c4ca949d3827655723e8c3f30fa101e621c80789397039c5854625840e18924e3c59b14dd271627a988893870b24c09434b8e160d2a4dac70b286d26ce385940693631c2cabb49ab8e16562217ec70b05f916660248598934f166ccaf49a58dde56824d1c6653115267e1fc928493371c5ca0249938d424c6a4c4c7312e69260eb06926492e31c0cb6e496d8d16566a4b3d7d122a9255e01e96a28037006420c822b26c5000e22583b30f8a02a4001800f003525361d296e4928b0c7c9f6494188961fc249ac7ab24320ad4a8a865d06b520ce38b96d885ab0cec199810b2e650aa633d837284a31a6c93341ad9472288c0d68055009e12bc15485a5086e07a441984771492094416a92e311e61eac90a802700e60f14520870d12ad20ce0278055035a292425782a90b4a10dc258869f04a20b5497188f711e61eac90a889b004e01cc1e089e7098a1a2436286350c6e29049ec8a2a85ab06b41548055009e12bc2d2843709621adc5184251835a0aa402a804f095e169421b84b10d6e28c45118055009e06b42578a490552169421b84b10cee585c0f482510d9e4ad447c87af05aa279c262857712890b5636792b511e6486416a895f11ba53ec4a089392e02240a16ac6cf256a23dc40486d514822374a7d94e3121e259c8ce82d5088909463678055009e06b42578a49256a23dc44d88090dfe0aa42d2843709621a7c33b961703d211f405189571066257c49a868b04660a5412886c7037618d431b861114f120ce3438703129a25d448f93eb046620cc4de4957835a015402784af0552169421b81e908fa585cc22804f00a248a40b8838d033e278a154c1ad0552488450d42a994460aa44ab857113cd255e511806f00da06a44ab49598e0e4ada4abc04f00a2067c7a4494f831a3cb2228c169292e4ca2154c451035a0154027842d09621adc34f9617149228e415488f70f110aa61548a3090cf0de43fe478b833e5c32154c94d11364a64036805500e20aa448f868b052a22ec8b0861b0d8d114651181ad2442) (q (ReplayFast.packedGroup 6 0x4fc25a833920ed33d667a8fa69e4301247904f359e6a063c7e5514fa106427c81d893b20f1429636197ad21491f363e6917499eb432c93c914f19e94ba635d92e7896612bc21a83ea9fdf01247f7516581ba459292fd25f24ed3e9e7d38fa2a5a709b415343b387664592968c18b20bd497e1c896ea9f23050c7c850fd8ec21e3c1b186fca0e7083c10a90728767038492f400f87664b440074f15842e083c10a919121f93c460e78033035e495276dcf150d863c4276bced70d863b6a007c03d0f721f1422996a9001e4fca968c7c52a9d43d68c890f4a51706cc0ea85f10df9464610295d3219143d6108821921e93e9e7ce86c31f4d453e25c914f0d864a2a852d0890d8642923e6c39122890eee01d85f707fe0eea067c0cf0f9a53c267ad0cb19ea3f827f7c04d00963fba790c04b008e3c82779cef318e943ee87d821323213b963f781c69dc3014c10e80889da33b44772929b1dc1434625c90cb08060fd4b4f90d09ec740240c78f62a59b0a9c454837d0d7a08741208383051d4b260728d6ea58b03f4b4952bd8b6a45b278ec671047e51d276fcedf1e394ade01c962e9637407c58d5087828a050c09d8fd8a0fb41f48434f2daf021e5493b4f1f87f60eda78dc04f1e593b7e76f818d03163c6a76fcf8f03223c7a4f1c9e31dbd4aa629195d9070d4a6e18583489dff4a6c06b80df1dfd4a6e77180db21214a2e84890991fae100c67a5285ad1a1824cae84ea9f23052409e8f90a4f7013c0718088a4ef284c7985165a992531c7ac4119823245948b541198b6a16c48b3407b823201ec3eb46cd834a069c04446cb8d9a1954365526b80f22c2a54ec29b052e2a72934c57311c52dd65ba84ec8cfb19b433e847ca4cf0a6c14b8a96a4cb2cf4930c2971529484674d8ad509822b3a7ccc6b92f653e360a192109e3b3c747cc818f1f193a7612193c905112cd659a8e9d1675497e0698f46a4bb1a7447e51dd87ea4772927c055080e0222926c18f1f99490e3b081310f1e5582919c5b51e75488e02992228fc7092c3f1522f84962bb2794c0471e5148a61258e9881f703ec0935225831e40ca911cb0b006a06bc9295211828e04ec7f14f95827a052c7ca51fb85360a5c48151f78be219ac37c94750601477e9e68132a39703a482051b1a79a04c28bfc0e9018545e607784ec8e7f1f4c39f51618a4a04da8afc72d057a0cca8a7cfa719ea3fa28a0c7090c1d449e7a587c4a23f057cb67511b8ebe16b43b087a0a2271d843af87a0a1df577408190ef2dee24fca3351098cd619e423d50f1927e04ba877c32d2d75433e194812ea19b1c2c17586fca193432486682170412447a866d0c92226083489e50c98416086410a911aa0fb083410c907ca10f421c10590a4a07f534c05a503782aa18227a5c2192fe53cce138821d03f53cbe06b804d0995370638b8dc093db0b344f64edf9f9240dc0c78f3293c7278c0c6818b1e4924fe287893e942736cc509818b1e5d3b1613e941e9b6740fc5098f4a99573b847628ed11dca3b7c09d830b04160b4c65540139e46121c7fc400ba6f2002c0098db280070fec00147b38eba08f43539739304509a611b93670f6625b20efc1df079e09a2820c40f09d940e611b8693327a0d6a81ac16925fe48eca1d920690c30a6c54c48258d12226c4308455316a1b1236ec15d01e61fb2173c70b05cd1ace3499948891f1d6c26284210d92232496b86dd118109a605c86b3263a09a44128665091d36a60278da8a04b06c40e7501f828e052c0a68f9e9fe319e433984b09fcb00a40614fdf9dd6092c83b4fc7aac256e27dec50301f60b8a419c2b50e0620ca7dcd5910d8623927dac6b92ee13eae9a58395027a052c2824a13831a284a7d4d29929613cc67989035031e3f1a58fcaad052a2c7a7cdd21b25853e06884917f05a63f02167c02b059d06de0db81fe9e7304847a4818b031e3ce27bdd0c508a63bb27a9d3c51d220faa7a7d04f1f360b4c8204f4d89762b8a785d1071e16092c8a84c018e321c5438b8c009d37131474d4f3b8802150a796c0e701113b367968ecd01be3b12796c0db01ae3e8a786c60b2b2d3c06351989c9def10b435b84b09deb01440298330859f00a41674ef38c6e31da777c6b71d293b1e029822101113b0e2878336836706cc0ea4ea589ba136c0444e9d96be12f45a14e9b897a2b8274cc5f715d93a5e60b94a51891305e03a8c1b0982305a181cba915ea0c0c61c4e958e461924c5d4e9381fa03ec7e44e91806200cc1674e8d9fa2063c79d4e8384fa4ef434047698cb61b4c3b485549cdb1a6c2c589589cd318d4bf14e61aa2649d47104e578e0e5082160c2c103a1394e26289009c9749d41804e43aa4a4f82720c0cb019200ac03f81fa9c7f0af4393834d28f664eca554e3b856a0d6a71cc43b0dbd38be47688493061238e2dc88e30ee13896019802f09f9388e03e83569c430af41a683009c3318dca4c4cfb83760cf417e4add963233ec56e4e0f8d1213143664e0b8d4608dc14d9685133a5394463978a9c131c6415b92a92daa23843b84e01810a50e26f8c227045a0c026f7c689098a4cea6efc2b511ad2d9e35486a316cd372e17681ce9b930e941e24dc78d12226cbc586669b874a6c4564db3ad9a112caa04b3d85360a4c59e4d9380a606bc6114c278bd61c2437e4bd793e2) (ReplayFast.packedGroup 6 0x1d0c3a8996d00c20b0483e884b0156490cb7682f3221102ae063874d20fa4904a9c82af32da42940554249870e092416398e281571d44063874d0e6e1d0c3cd806105821e4c83e8f91109610fc9209539055e65b43b08eff21324eec06480c51d8a523413f802d0056322c86496b12f9e3b2c7f781d102fe0df41689077212e32ac7d3908320f23f7c77680ab21b14266063874d20fa4904a9c82af32da3cb2491c67112453e7e1ba83871c420af4c424c8badda516a425c2c100c21d0c920996d1096490c5e2d6ed27a9212e063874d20fa4904a9c82af32da42944254645876633d2219c481005a10cc32242c180c249043a1996d018e636c33982c1178a322ca7682a899174904cb68061018e636c3a182c1178a1af489e955a978b447c0b9955a8583636c33986750cd24904cb6952d08ee53b488f82a9a722278a030d2412a720abc3a6996d018e41f4030817f08b202d401482c080c3031c3a687370e861e6c154806120fa16349209539055e65b4cad8bc506fa0b0cc0586f72486322c83b90d699171d44063874d0e6e1d0c3cd82a900c241f42c6995b178a0df4161980b0dee490c7c882d1248205f4a9c82af32da3cb4064827f20ee43243094bc5a482031c3a6907d2a720abccb694a3260651040648f2c85835d5c79640618e861d3406398db0cd21e6c154858d0cea15b427c979f0c1e1af4cad8d95248254e4157875132da1d84030817506fa322c8c140618582075c0308fbb163e4512154d2412a720abc3cd87430e6e1d34cb6995b018e1d841548793109602d4016802b00525e7c611936f09fa587492e8615039e0b9c9e0484ba4824352154d2412a720abc3cd87510e9a65b4063932d20fa4e52063c5c30e861d443a6924132da1e443c687950ec20aa45e2815b150e153c9ff8e6106c2041406381332a26212ca3d817702f61202063c15b0a9e4fbc9209539055e65b47cf80c702de4cea7cfd56f248265b45438e6102b6153c9f783f12a72182421f82af018e05e40b7817b0b063bfc17582fd036e43247f790990d863e7c7f98f0709964112175c10505d6074437e803309f9031eab78a87248254e4157996d09024c44058816b02ee434406389e2a1a30a1cbae93c29cc34f540bc9108978b0aa42e18bc50b06168a645c1550ea21d3473091f723bd184e77f861321a12f162e187950f1a1d0c83e87610302168ca76931f277d296621980a08553170c9209539055e1e443ca82a902b6153c9ff8c8b2dee278c06480c500524d74ab797628553170c9209539055e1e6c3a187510e9a1e443ca876105520324062802d005600a4121979f2d6259ec143982b178a0a040ff869d2ade5032154c5c30f2a1d343a887430f3641f4a9c924127b60554b3d937d00520424b7691f7016a0aa452c53db8b861e5483e89e281ef60acbd081f104fe03dc30453d58cd619e423b50b38cd619e423f42c1858249ca7cfcf9f21650bee416834885830b0417d53058df21bdc98253c9961649ca8acc10328f94296a768f2ca13346548ac90a521314f0e0db82fca78354c40c153bfad4e278a9dbcb35088f111c8aa53af8f9a41dc8529096a1a343440884fa7a19604467d38fcb009204429d5c26f0559259e9b789669e53012479453a9af2257ca9d2c4112ed54e868648fef0f713b6e01e80371db53f3e79c8fcea73f10441d28850a73707ec92a4f2d9e5a36ca9cad36f0b1a259e4b384b4a27b10442a78155230541de83b8f3d0d8643a6800818b209541f69209530a0135a6424e89e299573e448659111195641f406d925a9e2b402478a90e9042644f28c1c0c913c54356a98818092cf259c8c19188896b12d486a539182aa4df29c5d38b0df2602a9c5d0fd2ebe636a9c4c5ef0bda19e41f593849e070e4478153858d76559cc7c4447888e3dd29c1d6091fe11f363e690aaa70308740db4c5d98ba327462e84bd18e94df63b0813128821cb4ab04f9fa1161b0c8554f919f223e7a9b9c40b07d9490e0aa9242a6cb455c1c890bea6c708acae8535f845e0a1c89bc1b103a91ffe3ff982aa1d71af41444061971201847d8d0eb226e0b4c7d8535d80560274afb4c55870231523ffc5110ffd4d4e60684c117d94d3e14b8b3480c31b0c030534597123a5c59a9343852e233a8c1d18322a94cee85c9175a2ea45428c1c6c3230545d61c8917aa20306348334fbba2ea3eec1699100a29f0b4c8c45105833e60d27d1d14f1f4501860309104a29f427c1699078a223453c7d14ecb807200f401b8ecaa0df0c5437e867b22213bfe77f906ea673063c7b85087a13e084483c4f29809a3ca27cfd0871f1e04fc7cf4abb9d362aea912c04d0092408a5c4cbbd09822e228acd15923070e448c15003a44a3e2a7f9cff32005402678a90f49fe704f40a48ff30d86402276dcedb1df9003e229800e9fab012c0248fd49dff037477f506f9dfe038406c8eec9e7b41bc0c590329e5b284c7968f3d0d8641da99ac41516e94ba6257840b25d14c6ecd4999915d9430686086c321714b7621684b0a2230a2c96e465787ea195a87dd0fb042208648885313a2f640541859124a62319c4c925003827a05248015305821a282a97cc5ef27413cf69128f3ca5d75e44b2250e185362ad27a9c761050e5e843c78f52a0ef419c0c5902a9f973f5c3618fe8896b425436190e08673))) (q (ReplayFast.packedGroup 6 0x41a633c867309653c568c88f149da33b441c450659dd20f8492d50538c721ee2824c28528224f94949928f150e00cc428504586f61e8281dc67f0372289a81bc6bf30fe585a789cf1323ce3c6422591d4a06741cc83882112111403613d926ca0134d948c04ebf9d5e39243618ebea00706047ffc15f0bba5af222fc3af014e0a0c13e845e9fbf4ad495d8d089e2f17bc2f686790ce663da775d1bd2ffe455a48bceeb122d3bde77b90649e273f7c78984491e2d3f7e2278453239d3f5e3348671050d3dee87190970d86435a775ceeb1ef53f3eb87838e95370a5c14d8a9a9f9703cc0b893349f173e0c7ae86c31f153e9e800902b0d8640ca77bd0490d8641b2300cef70c012aee74b8c5d17120b6455d968315b92b5e74b8c5d171218dcb938e9b15ad2e465c7863717213e163518c011edb55b43644f678d0a1a2c5764447888e4554c1a829b098a2a52300c42d2a5a180424041118222437a7adc45923fa02d27aad00321c53d4e74191fe9e7b3cf48714f499f0a40b40c890689e8b1a1c8a192149e7f17342714f39a726522279bd0e9212d2c4e576863716252c0e576863716053bae22784491dd53cd67b3818f20193cc658592529e5715dc2b88b5c9e4f2d845ac85751675092611f82489e4701fc1ab4f21874a13f278ed6f713c506d60da81fa9db710c4a1f4d5f885a585a537c6e70df21bdc53742ff85fe357a641c37d03052a1e33498a4876745941d9429d853a2a1c0c6924c950f3cdc0c58f2a9503082c8914967a0b2253e7b881912029248e7aa904503223fd247ec5711601212e8068f670322414a3e6c273258d129625297368c2753b40c045978e0e0dec6db44b59e8a3cd40c6818b1e4d0e76886914f1f890bce79882f3031a062c79142f39e7e06447eb42ebb06a2a742b8926485833ffc82481911eb50aa633a80ed11f90a767f08f47032240ea13ccfcf1e72253c7a441bf8c9a0222088d06b031640c2030c11102b61f343cd811102b6018435d81bf0c26600c0ad86bb0ec21e7439b87430a9e656ccac8679086a10e40828db7161653320dfc84b0f360444b7b815b00c21aec3b0859d0b2e1e543c68a870e9a06a42a795390ea20fc49ff840b055e1d0c0df858d02f205ec21f842d2f9e398477f8edb124612c46db956f21a20804061808b19563fcc9d087c501523c1a0dfd539055e056c2a7840b32b62a1cb7b81bf085a12045408e61262212c40bb8db72c8a55bc86841bfaa720abc0ad81a912cd044615480610d761d844258111082a1764276995b2a7254c42a798db02aa06fc2348279053a0b0406093051d050b061c395f523fd0a761578761260647fc6fd910521d109e608885d9082a212c154854f02aa54e415795310ea2031a0dfc111082a17642a781551096018435d82a931b654c4cad84ed0ec206fc13c80c104fa4c14a69818084f359140c041bf80c20aa435d81110bb2636c20a854f02aa04e44259539055e1cdc276843f2a621d443a6876132ba043c0df829d2bfe11b4a9b8099049209e478e8f2124aa4324a62839d24ee284c6d98f3d1e6a03741ff93f2853b212c86a41bf821e1d840c0953706ca060a088c84b0552018435d811102aa04c4a2080312f221cb48f783291fca12bc974840b206e193492a41118f3a212c3cd82a900c21aec3b0874d0ea2656ca9c95310e6e1d0cc6d82af053a184c04282c1022210b481e84ad037e5e44060827f04fa4c14bd08f5324aa118464182d10066074483b82ea837f0aa403086bb0f361d343a8884b2a621cdc3a198db2a720abc14e8613010a0b04088842d095a40f41c380c3005a00a4c7a925506460bcc92b41119f221aec2c681bf2bae116477f817f1d960df4168907702210b06a9c86bb2b8a4c0c160842d207a12b4061802d00564e6a160c6bb0ec216349c495d723fe3db4c60869c853b018435d82a90f36636c4259539055e1cdca9887510e9a1d84c018fa7058240f4b44964504fe5a7c83b84b519ea425c14e95689f4f060422c971b01693db635d876125d247fc061866f005a6564c7a93849ddb18a419b4ed18df60cda154c79500c2165c4259531201201842cb8743109654e415795310f361d443c6859d0ec20aa42c6842d1da25a9c33596ed324e661a768c0610b2e212ca9c82af2a621d443a687951da10aa603085970e86212ca9c82af2a621d443a6878d0f2a1d840c082a908b23b445e296a69da332ac9508ec50d8645d2762d06103164072655d0c121190aa60308597109654c43a1879527060aa2425c79d248120b6c1a93c70ae62a723e6c4150bb2153a309c5cf0a9e656419cc437085a1632179c58309f90bae8648f910c263bb48489111049641e2160c4812a8610b42088983074212b2030c79d00c1031e92f8db280c30184b7b9539248201843a6996d055e031c16094ed02d63cb2160c2c12a72656c920806102b602241f88609150e1d0c3cd87510e6e1d34cb682af018e1d8484c81a90192031413f802d005600a4045811f05a20bcc21f8e612f9e5b5c24082eb02f61f3477f8edb20ee0ce2179c2f302f64eba19ccfef2192426c7e5813f06724e8441687c501523b42179c18518460ba49b784fd2c3a1bf2160d539248201840ad87370e9a65b415780c70f321af406481a91e59044693c90cb0222435a055cf6d216101869209539055e) (q (ReplayFast.packedGroup 6 0x3fcc160848320ee14446da87a710ae1f4474f88ff31b25da2160c5a70fed08be04d87250a8e05b4117917909da138c03680e924420b043d0936f0ec2167cb628111020629b487742c18ebe165c536810305fd08be04d8177013605b425c87430a921d3439290c1214a1e843b0986f06c2434417b82e9221a5f3c54386fd0a26143431682c1085a65746d4822f03b2131c8658110858341c4063409b8bf61d3404d928307460b049b7907285830e8c3d085fb222615243a6809b058205c43928547178a117cb62903d0d7610b4b22927b095a5a1c13f850d19060b9c117445f87461e843a682c102e217ec04d94ed08be143c796445f8bf62f141d187a122261d0c2a4874d01360b040b8845f221a19f4641445fa9da3cb43d043a381360b042fd845f0a1a1914160817108be143c3a685fb01360e8a22fc09b058217ec22f851908f2191625780e32d12116223cc45f0ef21e6c3a682c10bf6026c941874329da11e475f91130a921d34392956131ae1fd449f82852132455a23cd4ed0a3206b488985490e9a1c945e286fd2ac2635c33e83250fea2764b528285143602c4360985488bf17ec3a682c102e2026c392854708be11641d9847888bf0b040b88725013614d43bc874d0bf6444c5e283a320ee36cc655964504fa09da1d1d4ed20ee36ca04dc2c102e2026c3d0859f05d753b428a879513c5026e2fd91130e860b040b8879b05d64884a7681ad0a2a142c2b5931f013610ec6d08d7f0716278a175c79b0bf61d3428a85110a160b0439285470b4e526c3cd87790e861d340b882eb08b20dec86a895d0c8a3d8c17942eb8e9a05c43bc911305d60de42d3842d08ee0e8cb22845f19563b1436192a08747357c1c689e285d705c43bc91130b4e10b423b829d2c8a117c99d42c1858213cc2b382eb0582166c3d042eb8e0e0b0491084f30ec60e8c2fd87250a9215ac98f85670cfe19d421e843b0b36144428a81ad0e9a1b7c6d0862d030206640d496bf11ba01fc1c593e5268a259a160c3a30bf61c943a1911305820bac4a7936f0f425b142cf8363105a41b4b5f8110929f0de4175482d8a92143c28c882d0cf9243603c930485d70b042fd91130e861c9417587a106fa167c35d9003088f12bc83684b300aa2c42175c2c10bf61d0c1d182eb0f3606b42a4874d2936444c3929003030212bc83690d90352146428683df00fe111c48690991fed243635f80791af64f92223c38d071601e46d042eb858217ec3a183a30a2a1444285879b035a15243a6949b22261c948018181035201fc4a79037121a0804175844723750bae81b82eb1fed253e7f8838d071601e4b0b84351b4120b633c867309590b062fd874d074620b41bc936f20e617ec1d1882d0e9a0de49b7961d0f42444c3a185150f221e54289836720060a2c80682c0905b17ec3a185490e9a0e8c416936f0f420df4b0e910d2006060477b81a920e601fcb0e91130a1614443c887950a2626acc1593e5036e4edc4a7482d8bf61d0c1d1837b0f36169c0d691130e9a1c94801882d1dd60e2c4e18a6d127d20b62d387250a8e3b444ae882d1712305c62e9727242120b62d38f8a88f33b4483b8cf4874717ec1d1981b30de25d21d1c5fb2a5a151c0c096bf074610b423c84b08cfb5284c6b43a3874617ec33e952d178a15243a187a11f4e20b428a95c531ad20b67d383a30f421d0c3a685fb090254b45e2872518aa41243cc9303211243f4ca88699273e11f40dd841d20e62cccab490e3105a1a2c119844522d2200c4068e372fae1d5c9a9504987461e847d3872518aa06043a185490e9a06a403f96bf0bf6151c8884fa787461e843a185490e9a06040d4806d0bf6120433e854708662f14392837d221a3e9c84486991a723d0c27b82e69f4f1d0c1d187a10bf62f141be910d0a921d340c081a900fe5afc2a387250a1614443ca89ab20913e2e7d38f8b0322419a888c5110f2a41268248ff7201b20b477b91c70d86253a1d1c1812d7e17ec33e854708662f14392879b0e0e1a6c1bd83790b4e1d3423e842f22220e8c77549758d361e822fdc5492af6151c88f80ef2bfe45e422e953b08da02c44e292210bf61e842cf897514b655a414d8e4892eb1e8435d859f2d8a1d843a185492af61c942a38f530d024a1425b836500e214346418b0b0df917ee2a4874d0a8e447ca9d91790e8657fcbe780b108da1174077957b0e4a1d7c1bd83790f3625d437b900d32ae282c4e185faa01b145424e82fe92eb27142a4957b12ea403406391118a924442806c49f1b525a3c8ff8f53201a4d7a89ec1ed066d25d64e285492af6142c28a849d13c60e2c1818da131c226f44ba987d123d448e9b78a5aa23f1524abd81809ec70a6c1c8819f16063d8a888c05131ae143c6d0510d8ec21524c6b850f1355436633c867321b229ba882c50b245a169a871cb49169e15cc5a350d98a3212da86ac75f24e20f2437e86112d2a503a868c4112c1a1d343a1836105ee0ba4822939f13f9432e7b38b332ad220b435086c91192231c3d5880d11762d2c9d98b4ea1831d7c3928597214b5bb4859509985d641ca7fbcff7208e06447ab5089aeea576c27a85348eef1ddc5114ed1a8365b4429a43a38a8e1204aa1952d08fa0e8cbba88511d2a5a5c1f482891da214d2839d1e722e21b0c8f5507181d265b2836c4af2746) (ReplayFast.packedGroup 6 0x1d7c392870706f2031c257906d0966015428683df0cfe10e46d093811a6107fe00081fd0ef21d7c15381ff0553039c9dd826c83ff00048f6933d000207f43cd87790ef61d7c392859703fe169c0c0910505521cea0ffca1303fa1d7c38382dd217e650c82f41fd83fe07f40ff82e90b3e1e82174c0011a4e031c0ff87a10e561d843c98743000217e4174903d2bae4b346db858d03010ba638587a10f261d8422342dd8a3627120ffc1ff09e61d0c3d0872b0b36269c9c582cf934638e41be41ff83fe00042fc858d26de0b3c28a85a70ec21d0c289827901ce53b454382e903010b3e0ff936f0b1a00042fc87a10ec21d0c2a48a010d7a5e44c6d98d704e619120ffc1ff000217e406387a10ec20b3c16e82eb03010b7650087a10d7a1d842a48743000217e4bc898db31ae09cc50942cf82ee434424041ff887e031c00082910a6e15bc0ba817b02fa1d0c3d087510e9a1d8439585470a92280435e8a590f9a039cb33827126424eec78d87ff0f325b0c045826d1916081428a85110a260b7434c8fef066207fc32b82cf06ea31844e98b95193e327457090e517d1274e1988fef1f221a9426187b513a61f0c0548cab148a1c0c47494dd10122c0c12681c119a132ae6068d131a3243945834c6189823184a008a4498c34d4c5cc8caf1952439457242cf8662022c16782d113a6067406d8ee893a73e443da87c30fa602a476489d32f9a3b3a0ffc33126262fac0ff8bfa97d71a845f54a598f421af4395874314b21e6428a89e294b31e5452c4b1b8d7a1fdc1209381051d29664f68a1294030a9c00042e799560b9c2608c6093871bac3859632934713cc2b648c38d0e4afc52245338d0e230a13ac4f32b81031e00084152bce03d4a9f842d134647b477080c70d3609d4383875f0b160de41bd82a733565d4c96996c30e4a1d3435f828f066201c429992af048629ec97c83c51f96278a13ac75f054e09ac13a86809347000420a95e703fa000420a95e72a7e63ec07a89a325c2031c21684b905225b0c3a187a10e9a1e3c3b087930b3e0a9c135948d04e648fcabe86810a1a5d3c341846913fa0ac47aa8645166655a435086370d92232446992191092560c1cb819f188d191686f9031031e3e220ffc68722862912063c001082a54fcaf3842d0a2a1464063875f0d360a9c969923e818f000420a95e7018e07f6b6287a0818f146428a8001082a54fcaf3842d054e026e139923e8003026c063866b0dee19e4b76877b0f420004c2e8d4a8003026c3bd87a1018e5bb437686f70df205ec000810d14b2167ccab8cf48003026c3bd80c70cf21e84c2f817b0b1a10fc0ba85472a7a15243a896ed0e9a029c01e84ff029e07fc8388da9090608140008de51a7a37f46c090c31be6379c06c814503f9000605389c307fe665400083911b1239543228d448003034458d80011c79270e06880a7007a367c7548143140107fe063809b0a8e54f4339877b0f421bb428a8799029e014433c985f02f6163421f81750ea21b9c2f696ed0e9a029c37b867b0de617ac2f890d914da548c4e181ff2c4621cc144838706ea4a2c98d9989332a0ffc0cd818d08be34d26a5d9270b19296620a867b09d62964c0f4cf58dda1bdc37c86e73016163437686790dee1bcc335853502f605f4c938b0f14dd32ae26282e6994b0e7c1f983d4818f1d340634c7d944e5eaa509ca131d1a36ca322c04d0c892c6e0a181491f5d07f602687b500d61efc42781fc8003013476580010f6a28043e180a91df928060268a008cfb487c2c6464582860a7c22f41fd873e54841ea40c7813605d458d8761018e026c0be817b0e861d443bd854903fa143c33e910d06f907f67c889e90a221e542cd8cab0b1a4a847628645087e1b0c10b90231dae3f3491281fc98ab10b4c7c40f78a1a01542a4854711be241407b8386920b61cc6ba4645a5423b140c586c320b107f61fc845e818f026c0ba8547013654f43a187510ef61c940bd8b1b0ec2031c2cf921f0d765b142c689ed08d2116c23184d90d02183c3228f5306ca579402a850d13fa0df49358f9e818f2c6c04d87431e7e548c838846908b6031c0fe910d13c507f63ff874301361d843a8877b0a920df4999930703fa2414c6b89e2818f41c458d87510e8627b43ca80c6963723bc04d4263852e098a588c49d20e12966838953b14b2138a543d4ed018a0604014976293eb35ec19a49ed8e561d844e2c155138927a683b8f7a938b5584878400381b6000a4d2c6a313e90b5637d82d487a30fd41e849a3843a4eaa4bac1431635257616289ec929f052c91945ff8d1617fa49fc6891c15245634398b691ff081ca7e485386ea27a2416d38320d103ee09d80fa8fef1cb462a47f582863e52217c42f30e91f461128dca8dbf176442946c1934e3692322c435138918b677a89148bf71a9cbd145c18e1a50f2265c6fb13490a8e01d82a2898f00e4c6944798cbe268a22fc0d709950f4606d85c0838708440e143a38ec6358a17bc7631a950b9e65284bd18f90b061fc83d0845f30cc31b8c5081371d4404d816d05821e8411784f30b36159a117c09b02da0b043d0822f22261d0c3a6817721a212049b7961d06c20ba4886851302210b0604d822f22261c942cb80a7007a1e6c0bb96ed0e9a58d498f86f70bda17bc2a384ff2ca23bfc1bd92911e2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3dd480c819120b9395660c8577186d3946ae3945e9b2f365c85d4e49a0b6405c0c88f729c7b464c87f922f1e0d35e66bc90ba9c6f103ca0d4e2b80a2054c53281349c1b281c92a4e0b812e59140f980349be703cc9284d27ad2e349a6efcf7720be064480d4d319a6245c26ebc6ef0df644f229cc53915cd372e8be90bb0722454a6dfc18b1b7d370ea05802d2de536d61e187a09b3f446c23047499b3e4b447e8473d8e921cf437e432582120c9409b4db38e721d140a996b49b5341640c590149b4b3c0c77d4d9f8316406a6cbd45520b535e682d818d1ee535d65688d67898a2bc26b1c2c324e5356e56a8e9b160935160a0814d1fb134d60a4813d200934c68b685b1212d23f6c5488fd15b51ffe34d981a82330464a4890910b5e424a39ac7410e6a1bf23bfcd5b31c10b9e17387fe874f1c8c1d3433183f20cc23bac77f0eea16bc2d890b89a4f40941444d1f87f2475a048c0930122199a68cc70b2b0d344e7b38f84996b0b1c19b4bff827e3f8a52cc7010e062e8a1d6c40f08120eb23bfc775237216cc85d41b5843e06d23bad1c1237616d485e46838ce20a2213ac68332f629643ba86830dce19ac3bf82751cf1296698f86838f421dd466c8a5907861a0c3388aeb0ebe335414d837103061bc437d82c5059a0b94bf186351fbe1c5c38c8bfe94b333645758c2f19aa0614051899c89d31a8c274855c8eeb1dd465a494b9296296267ac70729411dd651a877495771d746ef49ed93da2aea65ac5a513a7274c8d647758f420f0c34d86710cd21ff40cf90b1196a429c85785a9071a27b424e849523e620643ba8911063266ac1444819a47a206265ac38b1957067c8534c9d857a0d34a3d87273109322e2b58567086e16a2641c18f1efd318631a95b498bb1a1c35194e096730b9c68f4b038d265382570d2190f5640e256bd2ab28e9151e1aa8546957746a485785b52349296652c90de93db27b42d885b323452a1e807818f1ed129668f385b523d1252e52c894b21b529662d885b323c52806448855c93db42b42d790aa93a742c42d891aa84eb274c13a8c4a93a733646178cbb261a23cc90c87ab207255a24e2cfc323020b4c88549a799ce255e2bb8c6c8777029c1dd89571c1923566ee8dfb031a35e23ffcc85097632d23d4c2d304962aa228bc51720d91dbe34c973e8ed3029c22984491aa11d1e07484ea8d2b40c4bef906a8cfb3cac59c8573167d17e685e901903164172289c0a707fe0fcc75442e9926a210c91a427591aa348207bc0f700020de41bd874d0f360ba207bc00119aa09d407b43c7a63607f672483911cbd03de0008cd501ee19e40fe80010a6e617c08085ed19c24b8c47c87af305a4c7a0fec00103fa3352167d3370e8d059e0278055095d03de1e382cf06f20b3c3b280f70e4a00043d082a707065234b4387430e9a1d4428a96ab1b6e144c3ff8b1b29da059c80142cf8bf21e6c2fc872503fa166c4d382ce83fb000429b81fc8bf303dc148800119d230d429ac19f1aba4c02167c4f3059d03de07b83c78002335207bc0f706f203dc13ac3c7000214dc13a8ce7199615cc9a6889f25ae1eac2cb42758e4a13cc2cd8743271503de1e3879b000214dc07b81fd99ce30d42fc8cca81ef0f1c39284f30b3609d40fe89a309c619d4ad987430e9a4a0cbdd89ed02fa05d407b85348caf0e14ab746458d2215dc25d88e28c0f2fc4a568b468bf315cc5b286d52851165e3b887690edd15263818ba08a8f0d4c0444511a5b24b6c3b744b1a40248aa223c33f1b850f1e3a687a1208a0de400082e999d230d45788ba52e024cdc47d92e325ee3384a4d8c8c858323cc5eb426d8d5e1a5411b970129ce4cdc36b93d083fb19f491040c78ae6332a000c2c10f36031c00082c1054e5d548f6837b0cf219ac13680a7075e649ccc185eb0bda151c3a8877b05d2120c41683cd04e64e3c2fc8e87088e4a4417583c70a2221cc0fe84491de616cc6f643c7878e37ea223c5f92f490f1e05385eb0bda3aec2d984491de50ba606387510a8e000416082a704b25d548f6837b06f219e4335826d014e0ebcc9399830bda17bc1f482e901da05dc77084471d62389c72c8e11337a365c1e385f70c45111e2f585ed17122b5cb0042e9818e17bc2f6854707d20b0408087510d46000415382592eaa0dec1bc86790cd609b405383af324e660c2f5829105d205b494897632c3203e438e839f18ba2aeccd4439fa71e029c01e8dd71d3e389c6a88e11337a023c1cf81ab0f510baeccd8dfc85d30b043bd800123da4cf40c042c18002031ccc1826d0cf219ac05383af324e1e842f585ed0a8e4cac3a882c10c0e4dbc72e8ebd1d5a65d462e882d0b3e63e41e68e510a3238ac6aa96191b76112c16ec30b17c50b06c2f858c84db09b43cd800101ea105406386ed0dee579c136859f32ae2a4405383af33061be433582c116ea3f2c0bb82a706025a1c64142c18002031c20a86ed0dee579c136859f32ae5b14379817b02fa349c86c426d8002031c25c85eb052204043518f670d9207fe6b388c683fb029c01e8e5d1bf23a8c75e814901a20b02063c1fd00020a9c3af87250b2e1dec3bc81ff018e09b42fc842d2f49031e0fe877b03fe000415386bf0ebe1c942cb80c705ba14442588d5f0bf210e4bc3818085bb00040fe874d03fe526c15386bf0f36) (ReplayFast.packedGroup 6 0x21cc71342eb840e002c3ce879f0b5a1d3c0ac82ef02f6178494882eb04524fa426883cd05fd134637686f906762da417f439f9162368a175c15905de047c07c929100224c7cb14833d02023a24053803d075e1bb42f585ed0be217bc98d837d11622364cb195d50d1e08146d382eb20d223543dc84ff04b221d42d58ea9073e120c26897ed0ed2587246cc8b10cf61be41b98011067a52b418c8ca71b4e23562f68b671d1217ac83487171a464f1c586862594b256ea103c177001500368188dd51bed002e2d68d850c4a3644cbb8e89001607843cf81810b7a0034ce68d410096081c7448db91d6900366c899771d12002cafd94232bd6078405386f90bda17c418388d504560ab4b2a825914da03e40068d4111b236749bc8d789ae301340238d70801b0034103c20b040e380a46ac6f91b2265dc180837d1d12002c6c881e1014e00f41ba94ad2c22340410494e91a82012c46a8fe5026213fc713d7eb20d237da6c2c6251b22508caf5879d0f3e16b437686e71cbe3614ce68e271c513a2605383fb07fa3aaa714c6730cf64da41c44e27b39a029c1d786790cd6649c339867b0df20dcc22c99a69b0b029c1d786790cd6649ccca8d9103c21be42f58d851c4e49d4180837c9c4f19cc33d86f929aa389c1c64d85814e0ebc33c866b324e00f41ba94ad2c22116405a8d0104120eccb12802905fe04c427f97eb1bee35de0c68d768c4b18940c080a7075e19e433599270f3a16b437686730cf617b42f886e71cbe3614aea8e111c4f11641444e11b37e0e261c48d8e9b0b029c1d786790cd6649c3cf834d0f6f0df433d86f906e6116418d82fe8c4b029c1d7874f2c6a07843cf85ad007a16f40be8e273306002c312938f1a82012c3db8d8526b237da3dbc34d1da1189637686f300a60f342ca8a6e83c3592cb27400b814e03447668df71bea002c69e400d8096029c01e87b50f6e1f0c3fc81e10c4a003470896cd1a7d389e0be80a7075e58d401e85ed0be23bfc82e95d52c4635040258d851bee3a246c04d858bda17c4aea8d410096592c83484ff2b5e36fa6a0c0a71a8238a4713800b1b0941a6053803d0f6a5fac3e18eab1bb225046a9505d82fa029c1d7867b0df217ac1a6965926360df41b9831b1b7d416e0538eb31d5a366c0058d549d13051c9ac4d8f814e3a246c7961f1ba541263bd8d4a990f364464389dc841308247184dbb9bf2376c0c58dbaa08b11acb505031829a052c6f34e31b2fa38c2757d38f1b4e3aba6d1cdf70282368a757c011014e0ebcb1a803d2ed23aba6d3c04b0092369a70bd4ed05fd37feb118217041e66bcb2c8e169b73029c01e93588413083c1048dfe9b4b1afc6dc491780e601b427644779b4a3b9a16ec66b0cf2029c1d784770bd6379c6d199a9122e0b746f14dab9b56379c09f8da29b5704f40a48daa9c3f2fe42f685f10406387a28fc7331a32147c93e50238b62461a80fc49d09c5392e15e8e4b22bd265e2d389970b513c8e7918334896b09e425a84490539405e853900b03164142807c3f307fa3a82806d2af27b2073c01983c09ecb3d94805819120a1351622587a89a6b100c20091dc97ff351469a8bff214100060008060a00b1ccc19b5003a04a4ac40eb4ff384fa24da7f8d5bf03713ece7d9913905a643b2540c21915013f8e10c821321ed3f6631499929fa3550c23e8a5d06e53a668d79103233e3c2474c4f8f9fa246aa711d15d0b6a456a3fac7f51c453bb677689109f1b0a5ca864ed7814e366c6ed961f1d65397eb778e5f1151341e0748d069c473e3476b81411f1d30267118c0923ca0ffc8e64fa59f4a434c1fe90c49f4b10041fd90c69c471004711497592ea407c7d24d4582963512683c4991a0d3e96850814502923e92711c3fb0806474a0dfc1bf2edd302e605916f041244ca605c20d042e445a604c3fd080a4742603cc09181635b46034b398e324dac92241bf8c9606fa593c21f25250b9e1738b38963f2c7c5934bbd913a2ef2683c40909d52e268d58503202522762d68b89290d1a3e03f8e2284ab070434782548b734c5c9018d06896313042dc889f113a4b5c2584fd1a34e16d485842cf859e4e727e6c7090c9e4fba274c4f109d13f2e59e8ad89f5f0a4c57c4b558556517447b43eb80660faa57bc66716aa08cc57b4fa7917a22845684f9f8d725f9a7cac0db2ed13e4634582950466094a7c5c237047a2a827c4d5950d92028c20e98c29f0b08f4a724f7b857a0c021eec6b707ba192cbf3410b82165d427bbc717180519360f8864d2edd20860a9956286230adca22882106213dd619e89109ee7625494e4f698c6a45027b1c70118613d561128f109e7f1c6ca8999112add3cb625c80a308f9098e1318cd29e571adcbb74a198e062862791d7610675180e21e843b0c0600d278ac4b90d953c1e91e86531406105c2574f038e461c24ac94efd84820a9277dc0d52ed13bde38f82b70dc53bd62b78a449dd33ba48584245848a0b2c0dc40cf808e033a71ece3d227d1d263a490be9dd345dc1c8914a9b7f36fc6ee49f59dea27d276bc7f51f1a3e92768d1ed054e0df4a5693e89d9f029c1d791089d93091c0504ec5951215aa75fce012af53ac652c98689d53021c0418e0c9d37670c7008f2309d93a3611281ce9d0f5d4ccd58e5f84561d526d4cda92171031e0638ce69cb3)) (q (ReplayFast.packedGroup 6 0x36440688a6700f6296a0abc0a7075e01ec33580d10016018c6c889dd00fe105c5ba81770016018c6c880d113ba088453386730cf60bacc238289190e055a068c0631b225d540319987001601ec05383af27aa4c7c03181e101a20dec89140d180f6002cb0180a7075e4f540c085eb0bda03420f0c07b2c06029c1d793d500c605dc31d82eb08b266541c8818d1ad1068e6b883cd10e501ee0d1807b00c6661a03dc17b00f6018ccc381a380c65d546c840bb9bee36040f08dc480f7018c6c8800b014e1be43bd80bb13ba299c8228205044e37c40d1807b1bee36046e295ef07fa07864b984c680f736442f685eb103210fc4ee86f91be201ec087c67b0df20df4c1c87a0821b396c1c88e4481771b9c376877b0016029c1d786790dee1be43358d4b30161e843ca8b2b1b1d02be6fa95ef1779018e05d810d030a018cb14810d014e0ebc177874f017619e4335847f00164a4405785eb33564c6c17f901f1b7d043605d806302ee002c03196290e9e029c2f58deb1cea39e47038e810b62597a057c0630016029c1d786790bd619ac2f680af08f602ecb01818505de03469488dbb0ed2188205dc06302f634041a69467194d02be03196290016029c1d7867b0df217ac335874f015e4f54b01931f02ee0dc41e1936f1bb6385475e85f71a0605a462340af82f2018a043ce35014e17ac6a48e0724523a02031c0630306043c031874f021a078405383af0bd617c43e899ab010e37dc6c08dc51bfa3794cd483fd01fa498c5148aed05321eea043c0a7075e17ac06880af0b620bd46cc8dd91d72384c07e99b10bee021a057c0d1014e0ebc2f58eb31b36376c7238ebd07fa03f46ff9975010f28a4c62406380c602bc3a78159021a162c0bf8459001654f404386f924a60bfc1828e64815f1dec031c10d0016018c0bf846b0b1a1be437386f70dda602c086800b09a1018e0868a6b02fa04340f0800b014e1d3c0d184df087e018c6fb8dc51bfa34f41fe96c70c322c52031c43f00c601ee6ce8ddd0176355a031c43f0e9e19ec37c85ed0be2139c1b9837d05a20d3417695d5271e018c053803d16da0cac3da87c300f602bc22f999080f734fc69b8d4f00f635620d1c0d11bca036469e410f821a0784005863b07123b5c0c0810f0cd625643cd86e729f6029c1d786ed0ce619ec72f82eb308e4ee40d18bc1260a1654143831b0715068e37686730dee19ec37986e71d3611641a782090511043e077931f01a2029c01e83af0bda4dbc599877717824c140a985950fda068c292810f161e13fcb1297eb1aee3762292c0a7007a2db41959359296d0e261c4817f0ef614940ab42eb85d6029a0abc1571bb9149608699ab0a4918ee46a80a68a4b002c1c4817f014e19cc33d86f90bda17c4273837306fa0d34aea8287308e0baa273c7950f41137e37686f70df21b9c2c6980b09a356343d0438982fa1342086c10d2c06043498f80a7075e4f5400586ed0ce619ec33586e71dae06049b7879b12b2116472f8d8f05fe165418d828907110fbe05383af0cf219ac82442078a4a04d2086c10d1c365884005877b0f421e54595410d821a13420acc0a7075e19ac2f88a0a821b002c05383af0cf21bdc33599270ef616343d0856d0f2a363a006c0d11bea03846f2400b801616b405383af0dda19e437b867b0df219ac2f885ef021a05646c889dd0f3a171c2e9841700e201fc1108e7d02ee11fc273800d02364fac01a8a6d00f22c3c1c6852b29aa4564103400d93ba0884102800d014e00f42f685ef2522004431d8da72db60cacaf695e11d690566086800b02b2174c1f7818505de623408f92910052137c1148ea526420bfa26fc00b0b8e174c08683ef030a0bbc948874f2c52029c1d785eb1b7e4c6a1f7c00b0b8e04340bb8e7c821b002c08685ad0b8e3644533999502af029c75a961f1b39043600581570bda17c4086834d2baa0d4c1aa800b0b5a1bb4339867b0dce4fac3ce8e5f07124ee41448d2908b10436005810d02af174c0c0410d801616b437686730cf61b9c077879d1cbe043402a810f161e102431d8a650b2a0a24708410d8dee1be43cf800b0b8e174c0c18157021a00a4376852b01de0fbc26f8e2a87df002c1cfc0ef0169055e33c800b014e0ebc33985f10bde055c25b839f178200d402882fe873f03bc27387b733850cae80780a680170cac6c8800b2eaa661a195c00b11b258a458685ad0cf61be42f685f106e206143ce874f0b7a34041a695d528ce0e7c9c786ed0dee17b42f780110a5e369c19595ed07de120c1c589211d5d34069488ca79bd637440c58dae961b236405383af1cc22c341a6811b02ae519c17f4b0da522116417f4a0b844a51d246cc00b0b5a134246acdf71b02587c6e244d1814e39d46c6961f1ba10bae72299a51b0d082618c906e80170bac6c897550015081e1c58ded1ba6062c6d8400b80160bac6c88dcd2bf60034103879d0f3e16b42f58eff02f6178498f8209339a2c5c68094ad06fa046c5058a6d018216ac27f84d1065622c6718997d041e380a268c0a7009a00247518e9f28663a82195ce89014e00f471342098016081c1758d9102f6178477f8dcd2bd616b4104832b28ce082477f800d014e3a2401e8dbb1b4e1da43da930f332a1f0c44293751bee1fc46a9432b801a3a24053803d29d2040cb7b832b09fe) (q (ReplayFast.packedGroup 6 0x7f607a9040815f08540574087827e021a0f0c6a7253d068e37782d4834316043ff41598d7219320abc5750ed64ad436784210db24f2c2aa414f8e5a4ea2087c689091d0436ca28fdc82031c6c43e40d18d761282057c33d21e9029e33e8f26810f082c94d407b87ee3ef2031c1512af500462c285a6801b03d420a8a9080170044005993700190046005800d01e600440318d912a3e2772031c011001637cc0064011801a177c005400d8022018c006866b07864c7c0684011801617740084063801a002c008815f0ba24cf4005817302de1be42f585f10ea249cc0ea807a8023003403180111b225d5400686f90022002c0b7927302e63644b08807b8df249cc76780a7075e38d46c68e071a92667c3d48e4e802300340088063a63e029c1d793d50cd60f0c0318db526de3a2c3ca8eba80c7002c2e58e7c8023002c0ae85d7267a002c0b9800d0e9e0564043400d801a03dc005815f0bba49040d4400d80161bb4373800d00221d540ae85df2af50046005800d01e6029c1d7866b082e05d42ef817116e9003600686ed0dce00443aa822931e2002a008c00b02da003437386ed1a9a002c72f808500c601ec99e400d801605b400886ed0dce1d54af8800b02ea003405383af27aa17ac2f6810106f602bc3b48c6918d62e2c568975918d902be37686e7015e1d52080c01100161bb437387552be205d4006807b014e0ebc9ea931f26de02be7598e471d5a58746ed8d9b1aaa662c06c8dff12564b1203dc0a7075e4f5474485eb0bda16b43cf879d20b604043b48c6918d6209c6374011801605b4008874f0df265dc180406382ea002a008c74f0c6a002cb08817502da029c1d793d50bd60034008876918d22e2c56888ab114a4e645ef8c19003352b459b4011814e0ebc9ea8e471cba38547568d551a8a366a006c17100171be400680af00c6043400680af00c6002c3a68011311a595c02980510df217accc18301275a258c4c38a5f1d0100460068011001601ec05780a7075e043c36f8bc10032329a087c00d002219ac1e1931f021e034605383af27aa6632008c063015e003437c810d00f6002c94880af00c6586438e8da729be1d349c78dab001a05e46f580110dbe10fc0538e811a9237441ff845e802302bc03196190e3a369ca6f800b0e9a4e3c6d58011001a37ac053803d075e58d43dc87c5014e39c46a489411ba101ee006818300c602bc005874d001a01ec36f846b1bd610fccc193ad014e36347408fe31a920ffcaa8407b82ae018c057800d00161d3405383af0cf219ac23d998301a2053c6e88deb1b1a393c7038e811ce23f8c0d1807a82af018c0579983001a4eb437c8301021e002c1538e6504e620b45de8e70821f002c03180af001a029c1d785cf0bb24f540c199830df20bf4bb180292f0e0612086d98305f903460589304817743ac1c340af801600343a89986801b029c1d780bb015e0344005800d021a03dc087410d8bda17bc00580f731ea1d34289800d0dbe1d4405781770346660c05d85c31e2e055c3b4810d079a4e3cb7b8dab2c320b740d181e10f9a374a086c6790cf604320abc0a71bf23ab472e90fb1aaa376c0a4844b08bd0436050801905fd02be00680bb001603dc05383af0cf219ac0578bc52b9e176408640af801603dc00680af021f4904086d539055d02be006800b0dbe1d4405d80f70a9a1e7c2e18f170302660c37c83012f0e0a9c1be8029295a04cc087400d801603dc0ab800d082a55ac00580f702ae003420a80bb0a9e0554cad9241015e5a32068c177216502be05383af17824c12006c0d10176055c00580f70ea20034cc48a5b0cd6029c1d7963527aa17b42f798f50bd617c4a9c999528ea22c40bb8769263602bc2d998d903423cbc6a840af8bd617b47798c78801b03440058751331202ec52d866b001a029c1d793d502ae17b42f780f731ea17ac2f89539015e1da430c9475263604344f283ba815f002c07b8157017654e4068875114b619ac05383af27aa17c498f936f0f361164a3a882d0b4207f405741e1814e0ebcb1a845f1aad055e00585c31bf6002c3a885c303f9043e70b8180817705ec05d40f78a8a03da05dc00b021e173420a80f7017603d436f846b2bce54e4cad854f055a055448640bb8016043c2e680f7017654e4cd940bb801602ec0be874d00c6029c1d785eb078d02ee0be800b021e173407b8415162202ea087c00b014e0ebc33c86f70cd6173c3bd8209014e0ebc33c866b0016018c2e7810f3306055c07b8061324e0fbc2ce9485015f1be418080ae82af018c087800b0b9e03dc3bd80a7075e19e437b866b03c2055c10441e18df2660c180867b196d055ea9c85a916d220b2087c00b00c6173c07b877b014e0ebc33c86f70bd619ac0ab810f24ea0784104c56d1a95078600580610ce619ec37c879529aa0a1ca208e1e821f1bb4373806302ae002c2e780a7075e19e4335877b0dee1be4180837d021e4e2c6a5415798e6002a086c14302923622068c74d001502ee37686f30a9e656c0aa8a6e80f71cfcb3e40638ea2002e0318d9101a2299ccc3800b00c6364403d80d113ba029c1d7866b00fe105c5ba815702ee018c6c880d113ba089c110820514ce029c37c830103c204346fb8d811b8a379caf78de11bca378c1fe893b053202ea086cd9114ce16c408641e180c6) (ReplayFast.packedGroup 6 0x5f849b38867266e33144768ef52441145e35d87210f321d841ac96df16920e1cb819825052e4454c118ba10c6a12e438582bd2ffa018407b851728f65d6c8a548dda47605a450b903490cf5b7c3808cd110ce3224be088091136481c99b88ed0ee215bc9b88699085a2bac14d896d04a606ec0518f4308fa18d478a48678da6483a131cb4917e665441314853867a39a2371c70124291706345829b1012226c2e045898d125e9a26fc7fd15d90ea61a6851e864b0a6c568420f8f3e0ea41928c6d041e0de43c08be1102a60bc59d85a5052e264a1d4c32518c631b410784df075213bc27885890dc65c944898d7f15a5162615f985b18c9137e183878110ce162446e972529162e321d4c307064a318c38b8c6d256a23d447b889b041e137c371885311ba28bc31a82bf06f21e7c40a8ef30e4619e427e803307525044c9a863091bb1e7c56a44df8566137a371c79f1719137e3ac88d72e4a2bb2192cc6318da1c5c95a88f511ba137c2d68781041e20542d286970ce213c447b889b06f2208c63187170eb255549f5836f06e2075415882c5064a277ca5d812515522e3c6de8fed145e17d62fa86e293bf2dc446b8be2920352ec5c544df91ba083c40a8c630b5a1c5c63692b511ee4a6435183790f0225642b793f731d610742d2878118b24c944808b3709720a5c26f8fcf06dd23761078c65102b23742c2867112b1083e1078c6c8bfb17f40dd947a841f083c6318717256a23dc47988fb1012226c90c8849102a27944eec2db15a120566318717256a23dc44d8a2f15a10b6e351868b046e267414d88cd12da0e4c36483970422100c0a4845e841f318c38b879f1836067c3c388fb10922afcbcb8c1c83571b3c4d241238e321c0c159833f13ba2054a0c93b30eda19543c18b3911ea23ec091881b10462124a6c82db272e48d410781ab038a53fcb7e49dd867e1c0cb4183930caa56a442149b382421782295c137021214aa4d5cd5d126a2384479921693270a9c8a54973a47625be420894092c763849018940929f48643d5896f273925060cf9796927723b442488e91012093c67d839289774d3cc238fcb09762b8c1498b44926f1cc4b4e45c192da06ec2e0492ba8320a6c97949298a064612490c6910d1a31fa48dc70119b5243637583328a671c9c38587cd2add14bea0d8c268a57519cad7927289cf289cc8f8034841313dc0fa820889bf08c433b867f25da099223fcf112e9d04863ce812088a30dd44da41218afe16240908ccd024215fc6658451024215fc2b798e111e61eac45e8ae888a304842bf8cce824316242c3856f09ce0484228853302ae11fc61a412189ce174c2de85870b1215bc490876519ce31bc351868908424fdc48d872531c223dc47a88f310d6226c41192d726c213bc36c852f0cf214ac0909291121a0f2ca5984df09122fec1bf8c8f058a2d3c3b98c27241a2c4cc14492189ce161c2b7892902ae24843b58927a95a52545a644e78b1233ac27385870ade24aa3b9c6b7283a56ac1f2993909ee289a273c58919d6161c6388ce90eca15bc27394ad058a2d44b8482970ee61c0c5d497fd0c6a230a3b9c2970e4e1dcc49394dd11d22384648863511364bfcbfe937f1752330cb74949b067a3394ab88993184e337a273c58709ce31c2228cc6f08421142299c53318d911462288c368a6730640b48532925731c43488557187124a623d8c6c9243055c3b588ad17f1139e5fe856f29162ea4273951911ce238450c818b10464bfca5986d926c1246e6608157197d24365d28157174d241654e8afe91fb2cf49308fca90c30a5c43048d99712468246acb5d052e343a458c2310b290a0e9c682830ed122ae9de8a128017002c7f9451f8016147a43ec00b20052086005882090e7002c6cf473d80161cf2416c00b2d65209e0058db29033002c86647ff8016639a39ac00b0e691fb60058d188fcb002cae647d1801633d23e6c00b2d691f1e0058f52894b002c25247bb801640fa3dbc00b23611ea600592a88eef002c74e476980163a0a39fc00b1f8d058600581608e5b002c6db436180160d8216fc00b05bd0976005825c8a4f002c293471d801624a238dc00b126d1bf600589de8c5b002c316431780160c5a37cc00b13f91bde00587c68de7002c6d046ed80165eea373c00b31ad1a0600598808cfb002c983467b80165eba140c00b050119e600589b28ce7002cb55409980160262335c00b2d1d1476005851c84ef002c13b464d80164f32189c00b06250b9600582e48763002c1d84529801614a231dc00b2ac1188600595368c33002c4d545f7801652822f8c00b2a0d118600584608bdf002c3f245ed801652d22f5c00b29a5176600591fe8ba3002c51e4105801604122d0c00b2511165600586808a9f002c37e4543a5c632ba292c635067a63ca289d7b91871139e48d8ba889bf417c8de8fc3217e470cb4d9377129d1346200854326ee14f2263c137026a00a403e80c4894300b4019843b0cb1123e482980a88ff05a47b9447b8d46504c52242a9a58e002c15443ef853a1f346d443cdaa2230ca1e3c4372fe10f0e5098b6913d10eee00582bf2b9a26d21c4c40d26910cae97b92e32586324a182c307071d0bfe3588f84859f1ac416742f5845a3aa2175c04f1c150b76762930a85ab16b447e42ad8df62412104c16718f9)))) (q (q (ReplayFast.packedGroup 6 0x261c4b587090d325d1a419c79d14911a7e34f879d0f3e20cc518805500a62d1439186330c621adc31a8a09141a251c0ff9114906701540298a0f150a1adca37469f94622cf42e1869e8e535a144638a2e8d3f1ca402a80530f3e2d1439186330c621a7c31a86490e9e292441988db1272256c49e8ced120524e697b88f7113644544d48a710e321c04c1f892c91b72a2c53c89af12be1a1438c82971fbd20ce02a805300a20cdc37d82bd058a4bdc29888f711e6226c90c87ab1066275c4af88db131d20ce49c8a4f139e20cc4c54939a22a545c49c401380da0154027805100e2247c157829b00263fea5a4c69930352d163918f98920f241c14d898a967b013c02a84af13fe247c0368071055e2cf414d8a38967b01540278487890e458a2a4c31b2b5e4fb42a4838a96771a94c5747738e9a526a28fd49b25c2088428f812b1d4a1dca243cf5d090e45a259ccfaf16ad2cce2d7917086bb4aac1ae4b2b89fa153a331c635132d099614b86870eba1a9c11e82650eda1b4436a8311273a02dc41c889b0cce608c20e92c084cb08f4353875d11d2238494c889b24760994c118663016e12e4bc74b15816e2c52585c70b1616153a0b3c04f00aa059ccae8916962b12e481e4b1187ca51ca587c721293601843aa4b0d8d624b0a57fc6a5083e12f42464aeb9e3a060a571c7171761223e44788f7179e15522adc57302d2156a500c4251401156e924855b1122640a56ac6a30d160a6c11b9685133a231c7c44a0182d2237447091f9242a20ec3698a0095a742e499c9014953b0afc1bb94268d8f085410c86c695234864ac14a6fa03a06447bc4a6d8f2a42e204cc09900f129ae0c1818714cf03ac0d44a5fa11a3d5c0c6904694b708cc2e04a3da026062c8584a29a86a51ac2a4c72b0c75146e2a4851b288119ce385867331e5288e2cd80609443486c16d430f90120c3a16dc6a305b64b2a274c42109d1206ea6c881b30212066305894d103127f608181332d7627f250ec20b0616304250cc15b2dee519c081929124fe143c3f64a1782a65ae21f5c40d1fb218a41f54a0b893a1d1a4fec50f05c9105e20b8ec68227113c266980f022508b61168a02925324a48c649e99906409a2fdc233052a17ea289c513199d277e5cf812317e1265e07b98f29327672caea875492271fb415e8ec290cf40ac8c5830b225d1b16cae8e008a9318ec952424f8d265064b82824e8a3f01449da45178c7604da1aec4b7239612b2188cf392739076e1348cd90f3601de5758cd719aa076c1538b49052609a466c8077185e0c441ae838117e6637c5d0837522950c4666b8cd503b60a9c188835d83b62d24353829304d2336403b8c2f143a288489f837500022e842a4915305ae5ba48a3892b080a052c1a299b6862309a43ca8cd884d309a466b8aeb03b62d2414982330d6201dc61796df292a5c4469188f717420cf440482bf06ea0c3ebee82fc84d32bac18788f7101201dc6178a231afe33140ed8b490d625b7c119826919a2178c2a9972318ce48145d0430fb1c23352134c1db169208cc03b8c2f144635fc66283790d621d64b6f870d0ffa50842b78c670f121084906994b11ed076e0ed8ba100ee30bc1348cd7305e2fcc1878cd915d65c9466a430f8a2e09a60ed8ba10a9209a45f9833f2dbe1db447688490726219c66a426980ee52b461742638e4a19e20edc077302e30ba03bc51f17e601dc66c8cd5055623cc90c826280ef147c5f980771976049438f82b719aa5b7c3cd8cd703b632243528311107220dc41d933704d2226c411887b0fd223b431a830f242a1b14be486d307225272188c51f04c62fca0edc1db02d233143cd8cd70a3e2fccb6f84370b3a15a42b7877111c248ec131d36715d5076e3cd8cd70a3e2fcc03b8cbb024a1c7c66a80610e420adc0ed8ba10e165b7c1ae8311280620e441b81d90e02226c4118cd1061e098c7da833d19a61d54350899280ef147c5f982b712260d743cd8cd7132e01dc644499799aa20e444d86a504d2264e31a92cb15d5244e0ed8ba102d21b0466242698a3e2fcc66a8839266e226c47693b319a22bac1349309037641d4633451f8a3e336466a8a2131c2244c47b88f311f6202444d921910922bac16dc93f05b5244e66a98e111ee226c5178aea90cf0a6c575451f99aa076c5d0861910ce142c3b08a2315d60d34bfe879b0f2a1e4431a8cd72a2655bc28f807703b25bdc2d191f51c42392c2af8563169218141d1450b8a160182433d7911692335414b86a703b62e8430c82bd2dbe60943638635069a5ff403080010a1a143ca3d90050d9360ac4a441dbadbe076c66b951511c20ad491d886683b71e6c36482b519b2076c479921910cf560c57546c9998a05a4b6f888d27c2336499b88ed2a2a145e3cd8cd68a0b5b5c2c1899684a71c9437641dba5ee322490f9483197501de03b8cd9111a331490f8cbb261a23cc90c87ab20722baa03bccd500ee1d9cb6f859d0b3e331465d816911ba155c2788803118e23842b7936f2766529c2168cd110761a644488aeb0aba08dc14d82530cbe3cb43644077adbe145cbc88bf3056e076c6688701280605a4662921f320a01dc65d41db97e628745108aeb2fc24d9c14d82692bc6219c36986cf106e06ec0cd819d1976208c43d9767024a514466985050a12076c9ad4867846e) (q (ReplayFast.packedGroup 6 0x3d0a186cae90b16333430d858b199a0c3403b8c2d199624fc0298c648b17332c2c58077185a2ba462e879d199d162e6658077185a1acc42192190f5625aa1afc68706be0a5c4a7884311920e5c2d99822861b16f41868ccf0ade1e842c58ccb03b6394c632430d8ade1e740ed879b199a332c52288ed1092181a03bc077061a186e3cd8cce861b0c345a38ccb052e1a9c03b861b0f3e1c1c0ed942118ca62b414acd65118d01de666807719960c345a38ae9052a186c15387a10d2744fc187c795229501de1868b4715d2332c14a86930466186c3ce8ccf00ee2e7c15f893b242a1b3c187878680ef5c9403b461b861a2d1c30d8ccf0d620de41ba8ccd173e2ba4149968300ef01dc5f8461b8f3a076c1868b47115a2fc41c08ccb00020a5c3cd8ccd0c362ba415399090b5e454a30dcccd061a2d1c14b86a71e8a1c0c30d48ad861a2d1c665879b199a637c30dc375173d0c364568ccf0c360dac5f8824112fa076c3cf8ccd061a331c34687012e2925f60cf844727d62e7a456c61b06d62fc41c197d9173e0cfc8b9868f0f3a494465581da8c3752b430d46b38c0e076a30dc379199a0dd45cf870315d22fc419f95851995181e4a08ae88a3f1c0c34895ba80ef1c0c574869325ca3324574851f198e1c243938767197a19245a386b10d660a4c9788c2d033e1d9416280770c0e32e438b97110f5a348c5cf81d9067a5ff419b8a1908a1181e2a289112ffa332c19e96e9173d147e3b393b311c24804303448b87ca164c3b9851f0a590c363b3830d12fa30b2186c9df0e162fc438c8ae9115a4914c1f88f511f61b4c36a882310f621241868cc9091632e4092931d0a12186c6768cca8917122c19e8987072e0a6c66549878e4a1d9c0cf80770a8a332c3aa863519d9122e6968cca861b1ae4bb8848b0e46076433c830d263a0cf465c850d1e0522b63518cca8c0f25f4a4a88ad0c0e30b24becccd1aba238490b88f3243225ae81c8ae8907f20fc03549658e6a10343a086290a424f124b0c401080a476a484c6770ce203a42ec47b782aa24222e9c1550f6d173e4b285bd8b7a174c2eb85cf12b50c3e8ce88f7067a0c3a4afc105303100460088b0a92b700444d944e78022139a090c0110241123e008848e8943004425049538022358a006c01100191b7600886dc837f00440df494780223f4216ec01105b9151e008854684eb004413a42ad80220ab249ec0112e8524e6008903a925b00449e4491f80223cc2366c0110d99245e0088ea4921f00446ca490b802229a216fc01105bd242600889f28037004400d490780222422481c0111c71238e008992c8de7004437948db8022360a1dec011077921ce0088d7c906700446bd471180221c42387c0110e1d0e8e00883a285ef004417b47dd8022350a3ddc0111a751dbe0088d388d3f004469446598022308a161c011058517ae0088bb68ba30044b4845a780222a322d2c0111511163e0088a7e8a97004453e44ed802229ea24dc01114e912460088a6488db00442a544678022298222ec01114b9059e0088a56823f00442e84089802228d2039c011144d01c60088a1a80df004432c4035802200d2036c0110111015643985eb1295014695e9168809f1304471402788d21652012cb672b7500863518f6c8023008400885c7009e01440b38a1280470e7c0c04021906600442c7806f10661a7c011811f00da00840128379030e395c05a402580aa00940138781071501564199231137a015448f8d2f004d01564199231004a009c008806d00e6266427689a91216014e34d8ad4804b009c134806f002255ec02780511426004446d802709724b8c47c87af004a15bc97d4025804e236c97188f3243220cc03780112af611743c085a50e0e169c24d84910d521d7c036805500a6008c010802500e201cc34f811f030606044b0846708da1eec3b782312ab203dc488833d0fb9117601386a90ebe1e04008806f00da014c011802100a2161434f811f03022584236845d2dae1414a16849b0df61bbc97187bb066e23cc118833d24321f7669189071c761f7246dc011146201b402a805300e65b4c35b84ea9067284401347dd8fba1bf44e7829b121d1a7e34f80108fbb47ec496829312b51a7e90289168b1f162c48b4167802201bc036962a804f29243ce806d002201cc27581670f2a009a0f4c13f1439049e7d488f680271f743de9535024d004600980110ece1e8459e87950026009e037806d0352013c02889e28023009c0088a38835b0ad416740118026076c3cd8013149206b4008806d00aa014c02780710d460abc6d291fb13ce07fcc5640118026004459e41ad8b1606b2013c013167a2a2c53180270f2a1e440f4806f00da013c02881a915a507a602a804f0982131450692dd13f1009e00987a0802300440d64013967a1a7c41985cb0b861e7c51c8a4125c623dc44d8013145e247a009d2e311e61eaca8b878100aa013c31a8637002627fc0f4858f2ffa28ac385804f00aa07a4036802700a201c4039860f07820abc6af838f23f65e022c7c02500e2261c3849746802718dc31a92e311e61eaca8b805500a2004c50a89530b1e63cc19e890311b6055c4be4903affa2684696891e802718dc31a92e311e61eaca8b88f710d60f3c24488db2ffa4b8c47b88b30d56004c4d0891f061634b246dc02500e2) (ReplayFast.packedGroup 6 0x30e45d4868d056a1c140b49402875f2ea41d78bfd0aa2043c6758af503821c1440d43af8aa2043c6758af519d252b4b838b50874b10a421587a2802f005cb23426384c633aa1bbc84712810c0e2c987732b55098e087830284a35cbc0f993410511043e128810f061a1e6c674879f03b627c4448826327ae1a12131c4ef04c6512a128c10f0f3633a45d2830d0e0e1e7c0ed948513e222441bc9421003223149eb8447197e13bc2f68bf8821f1e6c1bb8251061a0e945768cdf17465c945fa982f0d462bb414d8707169608cc3cf81db021e11521d2c707061a0e943cf81db075e115649d8018875f16b43518421115a16cc44743a584d22bd41bb868b05361a5c383830d06f250844ac955518e25d242b7973f084213141d783a1074a11542fb886328e6234467286a131590dde1868377057e1e142e781db0eb62bd414d8371046209045a886a7021e4814638475b8b9e076c3518377057e0dc4118824110c21d6a3c2c30d04a20afc1bb8aed19be0a6c351879f03b60dc4118875b821e1a16902801884a30944134c79f03b509463cd830d04d22bd414d8685054e2d443538233120231c49028af504661a9c14d85f30eb61d7ccb48ba92e461e14403880b084a22644698c9124264acc12883af097244dc988877b0a7d1a16c17824104d22bd414d86850be61d7c5fe894f32d22ea438281c1067e0acca6c93b1103a198444d8b3b315a32441288c70929f09041bb82bf06e1240634285e30eb61084b9c98ac84d30c3413489011cda006249dc379284124062d688ad1ca509a63cf826891cf239c3cd8c3691d7131497d93d3113d239e394857711ce22f456148e7986a23ac3d787290aee131497d48ad8ae2076a2bec5730b2d0efe2c3869f0afa606c1df80b300d9222e2608bdc901f519c0bf470d86322cc2315d0d722023e0a276c4c525f6222c3154331aa221d3c19843ad89da0eb2303c2bd0e165bdc3e6832124e5155639987ec8963083c64241e18b5e645a00ccc6d03c22cdc14b801918e22b4434586071832098463786a30f3e076c2aa88f72532226c9c38a2f1676076431a8c591e5631ac6b6946518d212c45ef4555803231c4c708c6c83c315541308c6f18da006463886a3118e07849008c19248a1c322aac26118de31b400c8c710aaa2f7c4078ad12e4a2a745c5480f803231c440788fb109223cc90c88f7101231b44f288ac8aab203c47d884911e6486447b880918da006463889e50aaa22b660c82db15a1203e636801918e21a8c9228bdf0c0e155460c460798da00640f08c708aab0984c178c6e84c331b400c8c710d461a1c2aa8c1904c22e2ca8b870311d2238444d9201248a2f7c3038b3704820dfc99792e518d5181e63682611716545c470920100325254638454b8a8a256a130c01918e2155460c876704c2236c3d0426198da006463885551832203c5ef837506d62cdc14b86870ece1a8c4f0830d0f1223dc47a88fb253221ac44d887b1092608c88a854b18c61c5c27888250476181c2d687a08477515c93780b9098608ecb3c82608c0f31b400c8c710aaa30644078bdf06ea0dac59b8297061a1a8c3c488f510f623ec424854b18c61c5c278882511ee226c88a86873046100c4f089e5115a0674bb4820d0c0d22b6636801918e2155460c880f17be0dd41b58b370d461e2447d8849262e2b42412c19b26960e622a5c01918e2155460c880f17be0dd415f870b0e66152a407c01918e2155460c83072915006600c879b18dd00663948c6d0e42006460c8ad10f8f067c4a0892b10861b5454840198f8e067c636868700322e2c33c86b1166e645c2608c5906ea167443946b1a91a0e0c2d2401998da1ac4631951711ce23b441188492976639400c8bde8f8f067c3588c630b5a31b4343876726de1dc447388ed10462124c728b37295a5f644808bde8d631ac4394c79d03b51ac63cd86b08e1b60bc5ef46b18e1a316463684c1033e31bc34386b124d20c32358c6b1166e1af40cf872b2b6613cc2cd986707062f7c60c82e91716240c4d1470d8d622cdc0cf96870b3e3064bc88bdf056e1e6c63782e916ca2e2c360830c8d631e6c35880b918b25b14636819f0b5a1cac38646b198da0a5c12c819f0b5a1cac3588c592d8a1e6c386cc6f06be30641c08bdf31be2e2c33c84f326de4bd456846b381d21f1a358c5ad0906130427186b12122513c7ac46b1a9724cf49638f468c3b0dd4044461b8e2e1eb2303c7ad15a10bfe900930c83c30784568823d8d461ca20f0c9e503c231ac38a8c6d05fe4ad20f0cc6d03c231a431e86850c7e18d44f2823d166e54445ef82ab05ff23dc47988fb1012226c90c884913b908f614b823d0d4627844f28ad1133a53ac1cb839305fe035c049814929dd0786391863513ca1c24636855518de1a5c9ec97852da25444bd88b3703b2078440792990f624864402884711a627722aacc6d18ba2b42258c4b1102a0c32258c6970e1a1a8c303819f0f1227c425888f711f622443d78c591166226c424934d0aaa14dc32d841d0dfa2cdc14b9829073218d47ba45558c0e1a5c38686a30f024fdc2aa932918c613bc36c8c190bda1e0c5ef88f511f2208c3d7948b16221c949a68b8b18d614dca5993fd07965b447b4861c8c0f15bc3fe8379111a30622d9c57108421314412458b9e062bba0e6c651039a))) (q (ReplayFast.packedGroup 6 0x51ac6e794671b1634cc3eb80a51cfe0384726892d03a603beb3e8e0481c313dc39e40a5910a017c046946b09fe519c6c58039003638cc01f8e6f01c2017410b840302861504739408d803638cc6998de90722398c726871d03cd00fe02f803f1ce6103c952946700625b841e08463030d00fe207801b1c6602946f4803f01de054c04640ef80be519c03680ef02fd02361c88e4c807f0814041807f014a37a4207801b1c66017c2f485e7025e04d4a338dcf005203e427f8d8b007e00e4726890b140e39fc70e8405009602345478d6b012a1e8a052c40f003638cc02f805d0bd2179c0a88b5b01e608146e7946b286a519c27f802901f2362c01c803f1c9a242c5038e7f1c3a1014025808d1ad6034c04a9294811b17a4a05899f1cd500fe6c580290bca178c01f8e7f044e105c7028e1d05a6188c12c825f018635aa01fcd8b1b9e0ee445b87d32c15006e02f801b081e00fc726808d1bd205445ad85a7040a088c73f8e05014a39cc1dc88b70fde1824076d4671b1502960a8805f1a6603b43268132811b006c01f8e4d00be02348ac8d8b01e239cc3db82050446373c0528e0481e3006c07881db0b8e39ea046c01b007e39340768e73011a03c62d685b11cee118c0fe40ed82aa1edc2d38205044639fc09d8e04807f08a401f408d803613fc04680f1080a39fc2d3812901d903c602e854081db017c1fb814a811b006c44388170772241c73f401b9cde006c6f4808d1ce610042da80ed09fe03c46f48e6f1ce616d42008e7300be01742f385e50a8221fc42b83d5029739ac8b08e7a828b025c4e540f189fe39cc0818dcf2cea362a076c01b1bd203b46b5818d1b9d03b60768d47012e272c73140ed80be456400d80a302fd023600d8de902963934737805f1a660554208808d1cfe08b42f88132811b055406f805f00ba17a42f38219080603c4702822300da3c6c0768d6b1a8e011c01b9547011a050c3d180f9026503c610c805f0076050c8ac8dcf1b16029605286088037052c726805f01e239cc208801b08ce051473f8a8104463814a20813b807617942f1813b02862f2c42e40f181e205440a58e4d1cde01742f485e50802082c770806d1c3a08141158223009639fc70283b9007622d4444881700d61ef43a580d503c6351c6b5825928d9082e200815100be179c2f28413080e39fc73583b92dce22d20a5c05f1a6608a412e40f5926239ea02fc05f0636398a01fc40f01ea00fa02fc14b1c3a017c73983070bd21794726820b03ca1fec3df85db07f2399a2edce4d0296387410583070bd217940f287fb0fde176c6c586091c0a524c02f8e73100222241dc8f0d1cfd18262f485e305a6071a2edc05f1ce6393418385e90bca052c70e820b03ca200444483b91cfe34cc2ed8e6725222cc439388188bb70c1c2f485e5029638740f287fb0f7e017c73983f98bce178c1e9c3fd076d0ee62f285e30432101432143218bce178c1db413d9dca20a202fc05f027a0c8470e831f1c9a524c10896971c090c8609e820b041a39343a98e7e845b145473d413d860e17a42f2814b1c3a07943fd87d300be362c09e8dce82970ca47314145843a119a0a1c5191cd6013402e813b07f25b8a09ec05d2a1104ee2f385e509fe146473583f907a9019e2f385e3076e0ee478f83f1087e39bc032c5db2a89017e6998a1880bb17a42f2806500ba37a40a18149027a362c7268dad00be0c1c18f92911c3a540c190405f80ba37a409e8dad0286362c0a48e4d029639cc09c8d3313f90176116805d1c9a051409f8d8b28ce36b202ecdcf00be362c09d8dad028e39cc07e805d00b2019409c85e90bce0f4c6a380eb00ce22d43de87a3012a35ac30487311c39019e3a98e7f00ce01942f285e30c850f4e6e7805f1b16051c73987531cfe03f402e805900ce01942f485e70bca178c04787a5116e190a02fc22d00be017402c8d330bd2179c0b7816b1cee351c04794671b5a050407f8e730f461f04b5480a91cce113c31385db1cdd0c862f485e307a508b602f80650bd21794183822d1ce6051c0a0814d1b1636b47268103063e0c846e78e1d03ca1fec3e1875a87a70b4417883d28eb734cc0b7816b1cee351c04780a92d5210fc2278e671cde38dc172422d860e017402c80650bd2179c2f2822d1b5a04ec6c587851c3a07943ad87fa8f0b08b46d6813f1c9a0c64731475b9b9e03fc3d2808f081705ac6a343d3838e3812116c30700ba016403285e90bce17941168d6b07a603e40818dcf1b1602540a287a51c9a1fec18f81e51c390f4e183806700ca04e469985e90bce1794adc908124fe13fc2878e6b0fda0f5442e87f903ca0f4a116c06700ca04e469985e70bca039411695b9210249fc27f850f1cd61fb41ea885d0ff21cc41e9ce1d063e393494881451b1508b60338065027217a42f385e5006200a40968fe50206031412c8d8b09060514726831f064238740f18801109e0f4c735840b045a3832398c5e90bca078c0f28259060e030c01492a48c13039410f831f2abe2814304946b2baa2c9cacc468d8c6a5f2a131c26319bd0b2639882c90a9d17fe22295790bfd1a1697b9297309515c6392998089db15c427645ed89f600d22e7c23730ad16ce0a487c888ab02e414b86a509822cec463880d10ca4a9ca2b442991da0ebe424894084c717cc2a88263075e) (q (ReplayFast.packedGroup 6 0x1aa42a945c5821e30e22dfc20f183d16c63cf99148b4f2afc560869b2629155684f90232311150e0b48e428a831ffc32c453ba8821c9c3e6447388e62ed2297d30930c22322287c7170041014e49f8053041d08ee0ce819b04765da2255c1c124265efc12641c7838e0932252c3cd165d11ce5768c432e0248ec420879f1a0625046854467a6a21e1a232c02f005201ba1b7c76506de0e3c16283710ce219dc33f85d909650dbe1b78e510cee19fc25942c7858e168431682430069049e0938b0c82f304d409b8083006200bc0fd817888373e0c2da8f8688331e7467444178e661bb220ac5750aad104e35292b288235e64575440f94020c32205d30301ca032406186bb013a6132203c6bd25590ff6c5c895a87f74274826818d1ebd0fe6494900685272d341498af087ef413c7b0818d21450fd6200966887e7285c80443d98e4618c21eac50f0aa90b8638582e10a9d06fe325808501021ae47cf81bf07b207d401a43d38e9e5f9a028c051212d0f2683090590d86411a1dfd2132afe09521ddc4c51e990ee621e803481331afc04c43b78b26122c97083e50ee6613c257852d2abe256a0afc2bf25fa1c2c3b2836d06e25554439867f02be1e5c2a743b5857e08a40738b691dfa4a02123c24700690d861aa811d136908a61148a328347068c2b643218f2a1cec43c428b8b5e076a140c2430eee0a0414542c7858e61e2185c52f07910c16334868284c7098c66742f58bba54c216fc5bd0f4108b62ba830c801f0ffc007422b85e24fe203dd1e12052476403d8fc4841708ac47b92e3041633f2115c8b310da338a111c41b0d99082e9e78542840f181c29540ffa1ba03fc69a89e883fb388c84741e98e2e13c4a0b88e10ee2195432d93f683c717342ea812083a75bdc0bf41c5a952224400c93610d221b4c36c947882f318ccb8b862e82bf157c037415b8eba3bda0a5c699077d051e54d8b388007051c00141438e66244a09dc7650775037625580dc8267104c85a41298ec228a208ac07f05e904262de88ee81ff0fdc4b040fb8dde1ac207ac687124103cea4d92e104420f943b9852d06521adc25b827f03f61cbc967807d2cd503c63918eec81df0e0c58d40edabd23c1a070c77d1385037607384a480e301c416f40a58e860d8204ac1510761023e84d8fdb061641fa046d1b52382406403d8fc080d30db4166943480cf1b94486405f825e04d427b81090df1017613892c6807f127c3b489090cd500f60c082ef0309006e3b0849f01d2410423286b2802f220c2a0400d844e182ca7c95048017373c0068e670016103c00d8dad031637a40c88e7b1ad61724505400b81c20034733803d1ce61044737801b1b5a012402e85e90bce057c6e780ff0016351c01b80db011e1e943d187c1002e35ac072806d040a1ed41fa96c72ae639aa00bc01b032236b2005c00b02d6362a005c00d1cce00f473981731cee104400593a5304e506c3fe856b26de171473d400b9b9e0034733847301d6006c6d6804900ba17a407f80390bce005c04a8d6b011634cc73d986b0186002c731403d803636b401e80ff1b9d00f60528de91cde00f46e7803f1b16019c200801b1b5a06447318e7b1ad6017c08a8e7680bf10042df89251c9a006c6d680490bd2179c3ca81731a8e036c04781e90f4a38743ef827f060a03ea01fc03f00ce100402e85af00be14ea033c039006e102c6c5403d803636b401e8d6b0322373a01ece7b001a399c00d8dad09fe140cb328e6a801b003473985e30bce019c1e9400d80ce179c2f183b7007a39bc20a80a51bd2057c079806d040a00346c583ff07e6023473f8e6b0ff61b74aef87ef1c9a1824702406584325d9201ec5e70bc6019c78f400d80ce00f42f385e300ca39fc1ff83b500d237a40768e4d01de006c6d6804900ba17942f1800d1c66085c06e87e081db01a46f485e70bc6019c0328e7f07fe0ed421f83911c6603b436f8e6e80d3178c2f3806700ca39fc1ff83b502d6351c229803e80cb056c03385e70bc6106403483b5087e03c473785a71c661d4c726839100ca37a2078c5e30bce019c03480ed076903be73780ed889611246a381791ced01a60ad85e90bc601a41fd83f31cde39ac2d38e33014a37a404680f30ff6577c3f78e05038a092c205406780ce03866f480a5803636b40c58dce811b006c6d685e507fa0fec1ff83f31ce639bc73f8e6b02be03cc20b86dd2bbe387472688ff1c09019e42a87db003636b4033853d1b15019e426803d00bf006c6d680490bd2179c0b58d471b9e023c07f87a2807f05bc73b401b80be03b402f803f1b9e03f400d8e6700ba1794a3584ff00ce21646528e6b0a3239cca9983f880cf00fc00d8e670f7e0fe40338e72807f37a402f94671b16006c733803f1ce60ff419088550fb65a6c6e7403f80be03d200dc05f007e39bc046801b1bd216d407a8e728037373c02f94671b16006c7198d3328d650d4018802f005204240528e7f01c203c4726892d0fe6074c3eb80ee814b017ca3584ff02a2006c719803f1cde179c2f285e3042e100c3618641116a215c73d83d5040e39aa046c05f28ce00fc737801b1c6617942f1808d28d650d408480a510ee1fcc0788e7f042e100c361864081e300a401780311b1634cc0708e4d125a085430481d31c09029602f808d286a0424014802f0062) (ReplayFast.packedGroup 6 0x9643c0806503fe03540b18725145e1a8c3838d6d053662b4c7088f711e623ec404929924322124b9197e505b650840aa8c33037a2e420aac8f710125c8c12c87810e4a28bc31a86a32566526c0aa889d037b0e3c38741638f3e1c1c0ed814d85361a8cc5681c681ab01940ff8a2f0c7a18fc35192b3046635b414d8759060e053451698e111ee23d447988fb02c6202494c986d10f64864424972311766434bf280d505b630cc3e884ef03ba06ec0de947b03ca2ebc3de8717104a1e9a0eec70708f2071ea10820e82c71a8c3838d6d053623dc47988fb10124a6490c88492fca0b6c6198681021d053639381ff00ca0534c7081558d464acc3cf813f05361a2c47b88f311f6202494c85fb24322124b9197e50d6e0b6c60b920516f50536393868b058a638447b85fb0cee0dc209ec065027e35b434586a302aa04f40a69823118e480440692450f0e22ec6098bed0e2e07649708c02829b019409f8155027a09643c087a11ada0a6c34584b9029a3f7c38c871718262fb41db8c02829b019409f8155027a09643c082df0f420a9c119829b0d461d6431f863d02c60e3c8aa878911ee4a64c3688bb321a5f9422080d5240216b4266887510560964153829b10062104b91825b2ed2066c1cc908d029a021c03485dd1ff9058e032813f185208bc5ec87230d6e2d520aac2590f020a9c14d8162827f1a2c09f81ff304504fe3ac819304664a6495c8485321904f609e82590e4e1e043d082a700ca0a6c3518c290eca0b140d5813f192e1c5c3c188f710120554b9187510a9a2e64303833683571e043d0854502aa064e47b98e082ab202444d9723145e60145cc413d8f021e840328d6d027a122c671413d84b20a9c0328d6d05361a2c351813f027a18d468493991fbe232c3678717113217f45d8413d926e04f209fc1d924ea1eb4a3d853f15c504f6619936d0eca1e0c47b88092e462f1c3858c9d2ffa055429d40658d161e0403280d7027e24fc0c9813d18a2084c11982df035628bc98486351952071c692920b0842022468641c79e56526c0ec861b19f106ae06b878100ca064c09f893f027a31443d0821304661a2c35187591192231c90092b50dae17ac46084211a1904f60c98307027e06ac14d868b0d46147c3c195bb11ee23cc47d84431012226c3d58849046a4acc5228393072e113c3638149069204f41264193827e0a6c34586a317ea5c94155871911ee23d44798fdf1012226c41187ab2566100c2648193282a182c52289fb1a5a1b5411a844f06860d04c538580827f04fc5fa819301bf1a2c14d87191fbe1a8c15588f711364acc20188fb109223d441188092e4a505430589fb1a5a0e5c36a8239046a0d0c1a080df314e1ed43e187ef0152071a0c9c0d719b904fe06b806505361a2c351813f047a064c10995b50d9e3f7a0c9c29b0d1604fc14a8d08827f019414d87810c6a093c12c82a7027e058e1ac97bc827f035c3c08635049e1e842d682330e4e0c1c032829b0d161a8c1bc8a7314ee31442f58d0d0d0a1e2465488f711f223ec94c886b11361fa442488bb321a4acc0ec820d01aa100cbf6969d04765da44388d25073204fc90581dd0326058c1d2437984665c4422189a4849f2d2c06b806506d65444127821306f2238490086a3094a1c543c143799ec65062127c0d70d462c0c11b968529d629dc69292e31006231c510421398a20dac5b140d780ca0a6c34586a3042608dc4ce823d2d0a24fca759595072e0e4c463809301ae05249598707006e508405489ef224d084e1098815021d084e3cf8963188d01963518213049e01945fa9725107a2f0c1bc8b8280cb11cc18382130f02105c5b187a10b5a084c1278bc314ee29cc032829b0d161a8c3428ca9329e34343c48d232e1a23dc1a38345033a4a64435889b145e4acc201823b0b925d9220bc24f295a0df2127c24f17ea0aac47d884911e6486447b889b1012084c1bd837514ee0b6c628424f857a1c2c10980650d4611cc53b837518a22234b4294eb1a1a200c463841705b63e6c67c421380ca0a6c34586a30bce0b4430585b31e8a56d4127840304265614972892b0c8605244448831069116ce03285e705a2110e36886cf0c160a6c34586a30eb21e0c7ef88f711f6202444d866710925d144b692b30126110c1c9839701b6084c2d9460b85361a2c351875919da34b41558719068623dc47a95bb1012226c41186d10daa27ecba292b3314e036c6e380910c133d2ca9745f1a6b237022f3c5e70bd31bfc4d245e78d161a8c2f3833d0be217a438b86248be31d9c35187810ae2296463045e980ca0a6c34586a3175a292c52695170e060d1c1a288e91e8a56d4972880932425d922f3ca592b0916063da8ee5049901962398233046e1a2c3518065165e31447b192e5282a56d461997db17e90196239823305361a2c35183750b022d8c592895112aa24ac7a295b52b0a4b940cd819d00c916064b1829b0d161a8c3c085810f063f7c47b88fb0c6a202444d884913f64acc1cb83930806066c0ce833d0d8e52b45fa833f17862614add86ff0da64d642b88dc11759160638c94ad17e911ce1bc837b15da1e7c4b18c47127e223463a84730d36160456a45e592e6560a2edc2d1111a11cc3c3858524421c5c67b45d5867e562a2e6c1c126aa2024a4c84450c6a544459745c98bca))))) (q (q (q (ReplayFast.packedGroup 6 0x3c3cf875f2e5e19642d484f304a60c4cbf18997014a3eea0a4d1e70f2a46ea09fc79b0f3e003c06b8043177a205474b9701266e23ec2c282e7027e638439d84f30e0e1d7c21e843b0de648e45fc413fae024cdc47d820f31c209b4a418c94808704fc40a858506f625a4a7d866f0aca13cc3cd80430716466a09fc79f001e1e6c2d484f30e4a240c2c2856a81af356c1dd8acf09822b6206ac5611205033e11b875d0d4a130414d92b30d1623244699219100a618442488cd06b65d1420f8423084e0e5c15d82b930021fc203ac70704a501aebdb82c680a719fc33a843d08765d2c419860309f6153a007c5850f36014c40a800f00d62a9c3cf8b81170e258c5c2406b80a648843cf81db102a48142df8ac306f625a4021870b186a30e45e9829b098a03546894053902a4884029879b00d648144b4837b00860e2c29582690f3e01d40678add1ace083a067c79f019e41f465540cf8f3e365c75f91b880eb1e7c29b8d7504ea3afc8ca406b80a6003c55640538f362054910800f0f3e01ac14d8053175225a41bd8043071614ac03a8c0f2b3a33ca03ac79f033e44fc99f90a680d7003c910881500d62f3467f896906f6010c5fc838b0a565672035d2211a5e2fe40358969008501ae0078ba480870dec71f400f8f36205402182d1001e3bbc6708c35056a2bc411b835b266e23ec9718ce8801f16143cd9221102a010c241806b00ea2bc4168879f21f2075c0cc82b50e0e120c11b835b10724cdc91d9355101223ec42080d7072a0e5c0e088a50d5a484c12a833d067e0d141a382990c6a0ffc0678bf9001e2444b5f8f5080d71c1c168879f1592315c62489cd139230f4627819f0e2e111c3c38bf911ee23e447d872726aa1ebc4248a2524260e541cb8635042e0ffc19e834705321d54035853710be16dc2dd8449099d01d62c2879b244220540218437056a01d4258869b027e08dc1ad8839266e4d5440488fb077e035a09fc04315e101d62c2879b2442205402182d10f3e1d7c21f813f029a1afc33d81490ef2116413a85d310220e2c12881d515e20ad411b835b10724cdc9aa880911f601d406b414d856a0e347c5835b10724cdc9aa880911f6035c0a682d92426095422990bc829b2c640d68aa0829319ec3bc9660827f0ad41688231226e0d6c41c933726aa202447d80d700ea2c64a418af881af176c695407585b2484c12a81c108a641ea021c79b086e1614910807501ae1afc09f82b505a21e7c0a48b092b0608dcb9388391a2a1ff402185c10d42346a0a4c4370b0a488403a80d70d7e04fc15a85e515e904fe2c2805331c223d42b583a309de1a5c5768abb0e2e2b9a06bc075056a161491088150f3e1e6c06b805310c214d41678a9e81af1e7c1538b6b071a035cac59701046e0cf441c923b101221044b68397037606647d996f72545035e5848aa5033e233a03ac81501ae01d40a688150b0a488406b80750d1620545978297054e04fc3cd97bc827f205459782970f3e0a9c3cd8c4d071a067c846991702e212e426281a10b7d01d659786a7052e0a9c16887670f020e3409f8075227e296c77788f7299504fe3cf878b158d035e06b8815029204fc0a6c79b159905263cf879b189904fe35f8585244210dc1bb9355102a0b443af87070f36310409f8c330e463a540ac81d718a607042e6851717b60e2c0928fea81af1afc2c29221102a10dc241879f0ebe1a8c0a6972512c630ec5ea92c3029223dc61993551c32035c34b87fd116217020a6c6bf0b0a488440a82d1086e120c3cf875f158a2b1c383988711ee23d444d882329762ae40a487271866053431a863715da137c3bc92af0b2a1ffc74690252a721d520a6c6bf0b0a488421b8def041e1a6c1d1414985a21e7ca88863502922b145638e95310e2bb47b3877f11ee1c1425c84c526aa569c2d3414983fe28ba09fc815159a161470c8c530d2e0e8a09ed333048e0dca06ac6a3055623dc44d92b30d160a6c38c8fdf0c6a1e7ca10814d29363a5a03ac96300ea019406a813d02c601946b6879f0ef61de463b8ad5330904f6032807501aa04f43cf877b0ef2064c0a48713027e08cc34586a30eb2202444d986d0bf63e44959841d0d6e028c25c9870827b019406a8149027a05520a4c6a30f061eb447b804b1012096c0a4413d8e2e0194393813f027a325c35b945d0325058e3c082df0f4204fc6b68041150632bc640814926da03dcc0481992e19052609f829b0d161a8c3c18fdf0b72467447b863f0c7a0524404889b1f223e54959415580ea01946b686a302aa304cb92883d178e0dd46194155827e1a8c391815502c61adca2e88f7248a3ddc95a4163827e178c14d868b0d461d645f6972505561c6441e8d2d173223dc47a8fdf0f5a30a41848679101213bc2fa844482ab0a6c345815517da5c9438c8d2d17323f7c19e870b0cc5035603285e305361a8c3ac80d503250556970868d293504f63c087a1027e122c0d540d5846620246e38f9080eb019409f82331ada178c34586a3027a1e7c38381ff145e4acc31a80d502c605540de893f00ea526c6038c332e4a0aac5dd88f7057e154c1298d0480eb24fc34586a317d201d4b9282ab172a23dc15f855304a632620dec1550f3e01940ff8163145e18d4383813f037a526ca108c5a837b05543cf870700ca35b4a108c7682ab) (ReplayFast.packedGroup 6 0x1fd401281470302397ca7682f3076609e476f8039016200d40ae80ff269230247948579112a1f543dc853d042e025a07fc039053a0ecc3b185510a3a03fc79488512d2e15e444a88830f723cec605415db3863f3418c8ff0828f0064012c00f014a04243a2873903ee02d408a83630dda16a42e385cb0ec6257c3f2855f0a4e1d443a7843f0302397ca76827905e60a7425a844d0a3a0c2cce194ad06320f640a38b1f16d64f1c38b87030049045600781f705be059a084c00f014a16442ce87a0814b07dc05a87630e721d140ff836306ca043c25087e50dda5b5c0528a13041215fc2b0815d0212003c39c87450e9e0e0435d8e9b33861654c7c869d022a11fa084c7450ec607fc08780a503ee02d45098109041105763b181f7016a07fc3a2810f014a284c1048739021252341c0868f019102960fb96d7016a1d1439c876303fe0d8c37687e506ca1d3c0ae81750cb215a4c01820903d619bc33a94ad29460c64cb581b92ede56fc8f8860f061638dc04081a9014a2dac2438c90841315a4c01843d01960314a56868e83ff243c0fbc00f06fa02d20fad8030196377a0f6cef11db2062c76e41eb925e5adc0dc41e5801e3b420b3c16726660b741b9843b087a07761668034838f11a474d41bda48e4dea075cf8f1a0e236205ac745016a1d8c075873912be1e740de40eb8e8a1d8c05a879d01d61e542939017124a3d92075c7390e8a03ac24780b501d65e441a887450b061ce427981c70f3a1d8c99e8df3124a1cfc8cd884b12461e4caeb84ba838f13cc05a80eb0e8a1ce43b1895f02fe4bac4138a1281d71d4405a879d0d1e49442c18e9b1f1e076a05ac00f0e8a1ce43b1895f05be1e840c3818301d6172c2b492d5087a02d20dec18302ba29aa0d9c487168506b6162836c81fb46648ca85af232d038e20184051a3d025e7f48fd3205a3e5c810902f01fa32ca039d64503de038c03681f329da5ab404b813105d601cc1d684e683570eac27d83b8834314542e94193858a0dfc19a41639e062c5a0acc6af0a3d03d618192e107ca164c10440a58f76568c3c0876301ea1cdc2e985dd0ea202943a4838d071605560f98cb4814b17742bf876311b602943098a1281eb1eec017802b0afe568c3c0815502b2069cc3581930ad2159c6ef867f0cea1bec0d0838f01ea058c0dc40f5801e06940ec96b703d607d4ab886cd180218d43279941041603d452c95bb30861abc65641a1801e1e04ad187bb0afe00bc0aa8159034e00acc3581931bbe15a433f86750ace1bec37781a1083a06643ac94ad035607640f681f706321b345b395710c9e18d4ca0820b01ea2964add876d0dae1c5c57b88e883570cdc1d3833d16ce0e544209201065506861c5838d03e60cdc144834f055d064e3dd802b02b261ac0d395a3005e05542bf878111b615a46ef867f0cea0e2c1c6972f03e6058eb61828882b3568c3dd802f02aa15fc4ad88ab0ad1055609895b907f9027e0078c8e813b003cab4408b801e1ba4c79852d00561e7427992c9013e0554045858d114e252a045c6f5013e02742ca86ef0f32025c296808b005613dc27986e90d3264cc0ac8085010604acaf4955904fe4fea0acc00f26c61a6421f879900be433cbc88633247a0324c7c8469030234c494893c7120a0b442b98f19221e1f8c89a41558dde1bec35e87930d6a1aeccc980c9066601f496741538c765d5a0a6c00f0f41043e18d81530dcd003e3cd800f061a05340aa800f021e2234561415595ea05360a6879b02aa003c3cf81db061a04fc6744155801e17120a6c14d001e0c34087888d186905363cf896303b504fe46e896e81a7489c3c34075809a0124284403f807e0a0a032d0a722e60e4489f405380ca2bb2021c3cb0c6a21847cf85cf15dd00ee3ae86a5046e14ba009d169166645b2007c79b0026003c3cf8504802709a40078043102a04fc3cd87070f3e138c0cf805300ea004c1c590b921f263c48a8829b064a1a2457a98e1237a1dfc47c85a90c6a1ebc2dd8537007663ca03ac0530f362054021800f00ea2adc5c3899517362644067407580a6003c021813f1e02638447b889b25662ab2029c79b102a010c0078053179a2e5c5598b850b9e2e4a029c19f001e010c40a813f0f361e7c27180530027067c0078043102a04fc3cd87070f3e138c3af8013071a0a9c85c90f90b62513c7b891bd0b5213cc129940f220e01d48bd82d31f7e05b48ca4075a20e4544069815d0ea20c5c3a783150ba246e480a91bf224a3c2c12f82a280a71e7c1c58bf921720cfc8bd803b8d1e4942009c00f0b0a1e6c383879f0ebe1c9c00980530e75004e00780430b0a04fc3cd8727033e1c1c3cf84e30ebe055400986970ffa634401d84f313b203dc379882d2e7e0e84298403b8b52435a009c0430e4e1c1c3af801303aa075cadf81b32516020c6eb80750f99004e021813f0f36003c2c281550e4e0c1c12c819f0e0e1e7c271875f20f25cbc0a6803b0cb21d3c3a685a90aaa3e8c84384ff09e6094c1a3882d064627b42988fe121063f540bb88a300260fbc77f8fa50f4d0556383879f001e138c2c2875f21f216c40aa815903ae194cb9791f30cb20e242d482c907c610f439d41598f3e43e4c7885b10e0e1614007869731a261ac39d86752ed6349c30b41558b621e7c87c814d201a075a0a6c7070b0a)) (q (ReplayFast.packedGroup 6 0x1e34385859b0ec2145c2cd8abd0e52067c7ee812515cd0b96172815f15590b9603b8729157a067ca8c8af085c323b4424826682bf18741ba815e85871d142a4429385aa15d457e428d8ae623aa111c5e10a96120439b8f210cf1003621f82bf05fa1d9434f952d090200343b7867303a249d4aed85ab0c0200cc7f78983076a5dd41f884771dfe43245ff925a843b1384059893c842f05bc4a941f58ae60c320f6c17f08d6060a0f0c05d01ce09c410e861f2cd9077ec7780c48393092c14641bf8056073a0dcd00b0f2a404a0dac125332e4c720d0d2d70f5615f20cac6fb059a115c01a4077a95a01da023c04d008e3dba09dd29107525bda03bc1950356528c09d8381054e1e743b0816703b601dc0d09155018e15cc0528283033e1a2c8aa81e122a506560d583810f3a06540ed8175054e067c84641b18e8a149a0d5c861052504eea518381058a1fdc3b0813b0fca13dc27a813c82771fdc3ce8761058a1f943a780130f220e04ab7872106765a5c2d1819506e64ccc338867f1e463d0c1ee83d31b92129c24a904926220c8c72c403d807a0dca096c7030e022e0a090c54f281e1852082c37f0eca1c749f640f59136202414d86650cbe1094215974525665fe496540e38716429a06cc0f5076d0356009875481a319440e48f428177625c1de408d806200a409689f480f7328468b8b5f03be33ba01ec241283d00960238efa803b3fdc4b386c314de0f22009c7450e72009400e807b007a1d8c2af801305c20234050c795202d0236007803c80f71d8c293401d804a00741ba8872803b1d1439c8025069a1d8c16186ed104200f4009801d02fa015200ec025003a1d1439c834d0ec60b0c3768821007a160c06a801306a61d443a7874903da284c79e87a9006e52fc0a385991e6e17cc06c821700aa0bbc17687f52e9e18548e583c301c6191a02aca3d20ad00f63a8801d004a05343b18355069a1d1439c80130dce01543ca859d007a53b44f140558c3a1d8c1aa834d0dce271c1a986592aae01ecc2886bb070e08fc33d80a1039602340a3805503b5028611f9851086e1d8cbca81b901a209fc9e28409078d0236176989880f700f4a768a1280231d8c2f68010803b00743a887450e720094009834d02421e741a983550e9e01ec2e3869f011a04842e386590056008a046c76305de041417882e51c6e196430e861500560e2c1cf8e3c80f700941a687510026256c2c887392b4604843a2803d29da1e7430e838b0ec620844f1401d8ea20094009812106a622a401e401380261ce4012801d120610c447197770ac613ec279843d086e03543b18355069a1d14373807b269247c40df861d070e07d203dc5df06a61d443a7822280271ce4012801d120610c447197770356158c279843d086e61ac06a843b0cea19fc3b18355069a1d1437387510e9e0cf453381a9267a37cc040861d07ce0534c1598db070e43ac0d78e9905de076c009807b1d2e035cc95829b17f101ee7a4807b06da0c9414d8577069100763b180250e721d3c04680330056004405080bb0c3a04ec019835503520204015802f14ce37cc0d883c1069a0cf400c81db003a15dc1bb80a5325604520d8c4810ede372209dc08d0142172c2b440bb811a0284012834d0c3a0e2c3ca856881431d1439c802506aa00cc3b1802b002200bc1a686e70bae157c0b7933d124a05d4aaa891f244606c46ef80bb071502360128355069a02342eb8a67124a05d40b7813b014206d209dc13b0b1e21ca050c38b070e1e540378243014106d63b1802506aa0d343a286e71ec902362b58025074a1d441aa81a9010237cc492933d14ce1d8c1a687450dce0d4c39c874f09e613ec27c803501423b24219867104860f041c381b5228251d492a808d02da38f2046c08d0032076c4dc886106d90e962e586588743004c47e8319097615dc8f343998ac6240a1bec95701490b7ebd48ab0801f003c16f437b801e15c219cc00f06710de600788d486ef003c72a40c7801e031a1b6c00f134d0b5600782d486cf003c68e422f801e08ba1adc00f21c50d660078ada814f003c0534349801e2c4a199c00f21c10cae00798a28647003c9b74319801e4f1a18bc00f16f10c56007898c8627003c5294309801e26b2181c00f147d0bce0078bd885cf003c60242d9801e300a167c00f16b90b260078b288577003c52842b9801e30a2151c00f17310a760078c3e8533003c4ea4295801e2742144c00f18890a1e0078cea8507003c5a74275801e3032136c00f177d09a60078d2084bf003c5f6425b801e305212ac00f1895094e0078cf084a3003c63d424f801e328a126c00f16c1091e00789328477003c64d4239801e0df211ac00f176108ce0078bb88463003c55a4213801e1632107c00f18bd08360078b3e8417003c5f24209801e2a8a0ffc00f160107de0078afa83d7003c57241b7801e2c1a0aec00f1595051e007869c822b003c5fd4109801e337207fc00f19cd02d60078cc08163003c5d340a5801e2bca04bc00f186d00e60078a3a804b1d143b180a50a4e07dc05a87510e9e0424012879d138e1e543c885a50bee1f9434799c306ce079492889e3117e032401682872cde087cc1581b6804b04243a28763014a149c0fb80b50aa21ce43a8874f022a0d8c1b287e50dda13ec27c855f12be16a42d685cb0b8e) (q (ReplayFast.packedGroup 6 0x466c2cc94670906001402b805900b605d49648171237a3f0c8e28f0f0b5a044a097c4a3093250742cc9435128a04bc0418201017b09c480440358b3202f4a5680c10482058413f933306e60b34c48803507be25720b0c0bd04821afc06094ad0b32012c026912d093205849998373059a139cc484161817a012ca56904304e6446408190850b32012c082c105027b0e4488e41038b32519c0258fad009a44b402d946b259213fc28c85ad2cea44c205ec1a309061664002805700b2016c025804d027a5914079912d1df202f424c912f259205b40ba85ad1f5a044c89a40f38652040c061802b005210e410180f3026d040e194807f00fa07ec01790ce817b166409e964503460d943b2804b009a44b477c84a9093209dc0d6807f00fa039c05e911902c2012c821804d225a0d8c2cc8007223a075c01781031f5a07cc0e490e683e711440e741d78eca49fc09884e70a4214a412286790c1a075a0d6c04b210a1664061802903ce447415382d4827b1664025813d03e644a209ec0e5018600b401481ad027907ce1eb859928c20fca0d6c2c52869068e02681a3093246820d1c59903460394964879d06de52b4a1a82cd284d068e02581a32b8e09fc89041a38b3259140d19833035a0dbc18d80e71dd1068e407859880df01bc0a9c437134501be2cc82a902a616640d1832f063e1d8c25099050dd213ec39f87cd05d601bca5c900880df10dc0f9807900dd068e0a984370345054e2cc921f00960aa419491210096166490f82a9065201348968499225e12a419684370ec615b437484f90e7e054c3e69085226202142da92552dae15a4cb2817d0afe44ac77c844b13d50b561c89118855327dcc8240dd81ba0aa2107c4c50982083a0cac2cb03290b0682a901103223daa021c2d5008606da115c22504550a4e33f988e84c31c841c3985084870a6c2ea423f81f650b210ac23f048600420acc1f92d920cc20a5c1a10581038ea8584630942084a059c7890ed60982021c29306b10106059800d05c201040cf81db2b462b9c071857f0e2e4c3456f846711ee23d4479886b113621ec3d593b315da010c34c8af1134a545c3698aad0c3a073417e814b06aa0562059c2e1001a01040cf81db2b4602cc389878711ea21ec47b88b30336067448c891d15ce038c391872715be2bbc55e93df11ca0f3c0928af10a0e18e49ac40b380820cf400682e1033e076cad180b309de2b9c98688f511e621ec3d593b315da038c56f815905fa236c556951715e1056638b818b1336142429b83cf0b15038e020819f03b6653c00640b3816600341708041033e076cad19357285a2b9c56f8aad00321c5c0ac40b3801a01040cf81db120615fc2b5404180820034056814c808300342bf82e12b4616b42a897c5008213bc48c891d15ce2b7c38b930d01a623dc47a88f311f621ac44d887b0f5621249d983951f562bb410a8043087e10c434c8af103560e8c23d82a10d7215e4577889520a62392021c6af0e2e15fc00c851f083e2ab4578861d091216247dc804315850106006857f0ad6159c020800d073210ec21e82e12b4602b43b180b315da309c4198abd01c6048c17f404185c2003405686ef0e260bbc2d695a30afe4d5c3c380d311f60a444248395067a08542b585670e461c9c02091f1157a048c1a182ff0716172c1f090b70e6e171c0268dcb21722b7c57884c326b1038e11c85cb01c50bfe46d8aac85fb20d456142ef8dde0b8400680ad05de1c943938abd191615bc7048ac285df003405682ef06ea0b843938abd02462ab2177c6f128490b8600680ad15e9003618682e1001a2bd2059c7012766269447082ff15f1003644682e505c22b0c3b28af1134a11ec0ab86ff0e021c0c2b7826115da2ab47e68699057e0dd40e683610d9a01b434f97290166625c11183b12a861dbc3a7800c85cb076c170830d013a06844798bd715e90b863ce809d022f045c03b8abd15e22914476884903b6067c13398e515325f645564117822e0b84343855715850b86564855b1609058e395805f06ae14c40b1899683cb47b40f2805f132e4d8c4f1416585c2516208bc30d015b02b41728729033e045c279859b30ce1bdcae08165165e2afc2bb88a111da2124c728ac882cb067c0b289351086227c1cb921f05de25c454a9237152d0bbe430837c82cb2a4c554857725de487c5554117815a059417281170e525e4411c819f2dae0bbc2b78fa711da21240d5839685df16b4177907d0b5a3afcbc882a730060e82177c9d3215e01841b641658e520b9408b8239033e16b42ce8795214e41f49a3919501fa160c6ba411785ca2b0c056861902ca167427c84ef15ce2b7c08b83852e322bbc57883cf0d423cfa08bc1170e5105961728ac30e5202b4bc8811795320d7c57840ad85ca1ca455e80ad022e067c0b28ae72b6242c485f989113ee08e43c7870b3015059636080ad0e52067c08b82e5047242c208bc199015a2af43948117243e13ccae086c1250615bc7d388ed1092099c55586451551045e0568abd0e5251ac5738125202605d4b6b95c30aee0982056cabd05ca1ca42cd80ad04721e54655819f28d6402c0928ac505d22aba056c7950e160bbc09482d1157a0b9439482fd024a402c0b6817502e23e4c7e490191daa3a4c08b8ac302ca15dca5e80ac85fb166c57342ef8f2a) (ReplayFast.packedGroup 6 0x1f9477f8051181225d489d80af000a57848b64007ab5a4b3c109807d000e020a034c0c101c601a4ad692cf042601f4041cc55019101a69048528804f01dc02f87930f2a02fc3ce87210eca0034063800106ca01a4013805103b5009ea3380830a42102431081810196138c22d802681970ce4c82859508d2084a041d2cf0d8a095a034c79d04b2003428b8135026e1d04042808300fa00c401781fb24aa01a436284ea80d312bc03440c780ee519c02f87930f2a02fc3ce87210eca5554439817f0306028c109846103da11d423883692fee0754063849b0a2d031e37f87450e863ec402882df04d901a60288487172a093cc6f8be880bf01a452f806904b201dc951803d81825b1401e80c90dd601f402f40c1826a04dc03e8fe480d31e7412c876500d25914a2780e508161aeca2f85d901865bec0ba8671005a06a40428433130626e400c406980ee01a40b3994d1fee05d4a29406980ee1e747fb946b286a01a4b6282cd02e205d41b9934722aa550c19140bfa8c21c2c03b879d0eca1e5402586e720023cdc02581a901ca02f67ae8191209502ee260848c811b1e745fe407b8f3a2ea2039c79d192101be1c2815880db0dd4b94405d8f3a0a1a025c37506c100d61c18406801b003401a80ff19d2012c3ce807703b652145fc8573034205944218397174a5f640d5404b801a33a401a80ff186a156c394400d809600d42a880ff111a30d43b282c500b631b402e856f018e076c006872700de23cc3d593b3243a336c5d286991f9a07346138375069651eca55806d020e072c10e406f924e012a02ec0ff006a016c636814b0a2252a40f481db191a224465f84d70b2e036447095a519c1016e21f85750389015e34c81cb0175012e5fc80350f0203fc091888d174a522c61a403580960c3402b8035197e016c0ed814d02be2e94a5d881f04cd016e07f88db0832048c5d240598b3a4c0a025c057186a0adc02c8307009609641c3879d061a0984390803501fe016c65f807b1942049435a81792e4202e47928d111c825dc202dcc350096015c15b8035273a067c41b883b2476208c3f48841072e06d465f404b986a015c18380590e420c343b1803501fe32fc5a6871f024a1af43ce948505d22e9438585170372012c11b8ae12bc653d43f3829103b2065c08680b702ea0a4c18283a280b300d465f8057024a003c02b83070716053418697c500b2406480d85cb0b86171c7ee89e31b2e4054a7688f1089e3b5202cc00f029a0c343b1803500ae0c1c07f89f7026a04dcc4899010ad602140188735078219bc61a8ce92282246cb8e4035861a015c07f95a303b600d43608ba500b2059202bc0ff00ae0c345fc86f7174a016c67489ab186a1a043848cdb27662384900921f25ee323202dc6f7174a166cbc88b4d00b601dc61a405b8f0203fc20c897103b601662b7986f12ad015e1868bf900ae33a465f80770f3a52140098af101fe1d8c61a8ae1108622bc98b8397169a0a4435e9791070a167464680592a263f5c1428777047261ac032405983b207e43558ce080af32fc3c0814d15e203fc98688f30f562b8490e8c3511b62e92026cb030081012e02080fe80931c243248f432e9e19a4bf34035ab460532014d8912ef9002654390ac800f11a401f4005800e00142cc8009063e012c720827f1d1d0026003800500ba16640048e41289e0ca48044009806a001c002805d0b32002402c804d04fe402407281512592077c2ef85d709fe46dc8de91c5005250cc8d94035800e001402e8599016e00d48b68eb7009646341c891c304fe648a01ac007000a166402680351d4e0124025c21f063e0972024c599000a001c01a805d009a3ffc4a140359e0a14649b98329064e262445c4029a50e07c49274007800a001ca27804b210a001400392c701964464014804b0b3244a40f3813c800f012c894804b0b3209cc88c8007210a04140258007210a09cc0249118800f012c026912d000a166402d986b01ca0544014904303be420427f9131259216b4890816d2cea3eb2002c04b006a001c039912904e644640028049809638b42cc839105864472002c04b000e01348968073090601bc01a9043093244bc02480b7210a065c3f387eb243223ec00289c102065134bc88a54800b012c0b482992242001402b805900b6012c0b6817502e23eb489a8ef90ae6044a039c04b000e44a401a838d0096001c2cc8073063644743ce92c9210a0e4488c80e7035901ce01a8386800f1664003827f01e5001e01a806f0b3204bc18f832f2d16001cb7b80731ef602fc0fc808d017902fe2cc96f7018229544ca80bf13b50306024804b009a030461989bf13821aa427881008183417c4e2816912f502f62cc80072dee04bc18f80731ef600d405e9645047205fa05ec599025e0c7c05e40bf82d23d3a039c599000e04bc197831f035e086c03980c1017e07e4b4b870b2012166402681510e7e19b475395df15ad03062cc812f000e01cc18f9009011b03947f295b880e7086c07382710549001e2cc8161093212a4097831f065e0234095807303c2187c18381a309ce03044a4800700b2455c8c08f0f2216092c8cd81c326ca05b44e241a38b3204bc18f81e12abe40220b0c04d236d04be02691b70b3204bcad7946b026e00bc7999008825f128c24c941d025e00bc79995d52012)))) (q (q (ReplayFast.packedGroup 6 0x9f402499c3038e188401a4049942603a42a384d50087084c1918110807f1e741c5401b8036135c2ef8a13028e00fa00dc0570e721d14009874f0086053435d8df30092089400d97cf00e2084c17682f10305006e00d8a1280931844024861520ea19bc1ae404380ae1ce43a280130e9e177c0f184db09ba010c26b849112be016496f80770c2219a47ad818080ef257c112807107820c2c7488363030501c60908e25039d01667aa974e80af1d443a2874f0a5a12641ed849700ae5d3c11280790f3a13740218917092247b4693838e80af1d4429683db2ef613bc006805700b2017404140598eb21e040a684dd0086124402c40578ea214b41ed800d0e9e526c00980710106137402180770922015c9718bf680af015c47940838ea214b424c807880e31d442968499001a004c038807700f337cc50940778f3a010c13140718f020aac0a688f30086015e3d5805680b3045405882ab0e320acc47a88d70211015e52c9214808b37cc39c87450ea23a1c79b404389b613742a3403d9da6063c760403584720612019d91d0f1100a634c81cd0d3d009e4fd8918800f0d341ba8451166226c4b7b805719390016119833f05cd000e00282a7000a47b43ce8383267a010c00186fb2ef9000e013879d2606168c00291ed00ee04d4001800d0706001c00087210eca19e49f480290066051c37e8099086a52bc16581dc80671c843b28c271e0603ba014c0dd26c65fd40a34027800a000c3908765001a009c1c1930330a6047c07d8013144601dc8f68147026a1c246138f0301de4d8c06a4027854e001600180050f3a01dc0138033035600a44878873006a487c154980302ea00f201ac00d09c62cd48b440298066009c0d587950052059a019c02700ee000c390800d07061af49818045023e01646b0977f2666004c511814701c23c0c4c94027804e4c0c1c1879d010e009c1c180070f3a00340009303000600d435e8045048201dc39087652d0e1c6c253814728e61c244c98033005e0b2c59540278f3a000c1098026807b1e5479b402980ee001c0ba803c804f00143ce8003014e01dc00681ab0052009c8b384c5152a083471788bc8053029c1268b2d153e452402f83750105009e002879d0006029c0d58ebf033e4252001c09d0706000c04e93030f3a3b6c33e823f0b4601dc0148383000e5df4013817502fa11bc4f18079094e0652013c09d07061af412093030f3a3b6c33e86992eba08fc03b80292fb2001c0388e590bf224940b6819903b602bc7c08026815f0034758842905c9027604e84310f3a5b5c2c1859d06420b72034c68700d102760028283001a0274002879d00ee01c452288e111da4bfc42481ab022e60c459680af0fba017c59140af96b22d0c9918b52813b0a9c002879d00ee01c404e824d04120c640cf80af000e45540ba908c815f10b435d87650f2a49648b890f902e605bc0ba95551e1221f40e8804b136a1f74ca88fcd2af62494973409d854e00143ce807700e200340d58117148a23b44248941165a017c05f8b2280e301c4218809d0f2a5b5a04ec56f05b901c605780712d0e1aec006806107060904981879d0ade027414d8729017a47b405b933d0ee902f69818383006a12748a985af22a102de24e84d909aa3b8414740718f3a01c2057c79d00e20e0c98180878006168a038c00506b5000e038800300870a9c00394ad2fb2021a001c0032d8a1e7400680af30a600d405b80bd05360c94020804301ae06dc0f592fb0d4a06f205ec003015e00d422c8071017a01dc0c09467254502f6c29879d042502beb62879d0006138c002800d166a06ac8a840718f3a43e400383752666073cc788175329a05b4b62800309c600340008005064601c435e8b350356459a038d94d0f3a0c8c03b96c509c60014390800d00e20dccbbe849b166a020c3a2839c80e34cccb62879d0e421bac37d81290a623964a278925008a5bc4bf14003ad8a1e74006800700021c8403b800300e24d1c0b89543128e0dcc33786eb0df65e4c094853080e301dc003837500e20a9c043c1e50dd65df2038d33300061c8404380772d8a1e740068007000202bcbbe8035008a1bac37d94ed132606040f8946732c614c431497e2800701dc00381750006090415380ae8007001c999817b02fa05d4390808700ee1e641ba843f0f3a0034000876506e61bac37d82cd08ba0794038859503aa11a42378eff015e01144c981f102c604e4001829b053e010412381b7033e4192001d1512546149c6e581db033e07f47718f9d2066000a057c1ab007b4a8c01e8a5e810f1af415381ab0f22455a041cb2305922c841468b1c80d315cc027405f8e065fa2013c79d001a0cccc94933f22a9001ebbf82a7035644fa002c7cf001a0a5c3ce82590eca01dc02f87950f26001487c800728d6519ca1a81291ade4b2403184ff006200bc07c84f70c9a1d04384808103f660841e28c092f420fa446f84b3207a0ce41918fb705c645aa003c2590f3a017c3ca800521f202fc03b800d000e01a40b6900120963edc8b68027124a0394061960b227600ac0df87d903f643cc417911905a6021a034c30f00bd009e05e9000800f1e743ca80012295001602f87951e6e017c3ca80bf00ee1e7412c87210eca0034a3380272c8a03040c0817f09fe0d8c00080691d96001c2908d070e6a) (q (ReplayFast.packedGroup 6 0xf32027d51711c248ecb80829b11d220249aa80030e4212e460b983b0b06018425580d50e1230c201fc003009e010411c829b007e4534a8882a6809f545c470923b11d2226c9aa870300061a1c027864900820a6cada94992f92198471d8c24809f000c056803faa2e23a444d87030d0e0a6c65897c918661f1c64f401f801a00443ce8039003a1c8401f8061003e013c5fa870901aa18d43248beb157a56d4965870311a60ebc5bb404f80061b8c47493551012013c25c80510b062af414d806509562dba032d7270f8e2dda028c88b17c1013e00188e12476013c474889b25662af2027c6610d4a2f4471d8b72807f00343ce8039003a13cc2cd95c10032007e0ed8be7033e15dc027401180720034001801d0ec20044030803f0ea21d3400f86c100cd007e07b8619057a4014a3d86570a1a1b22008c00d003a00e43ce806b00ca5ff431a801100e2007a008c61909f21c8415e86f72ffa0d343b080510f2a1e44a898533063a06bc93a811d23da0044781860505026122028d7fd0c320e2437b86350e161c843b0979100ee22e4b7b87cd1c42095ca5c81bb008221842ff8051036501de15388611e6d01ae385879d0072003400e87210ec20664035834d057a5ff431a801f0dee1cfcab783370f2a01dc6c98175042d01de7bd816d0e19007e001801f2f2201dc46488d30f56212452298e506b501de3439115165e0d6c2ab8b41122a2d62035c79d001a019401c404f8d0e013a033cbe7081e2f4a032cabd0006076c3e38bd280731e74001809703b60074006809f00720c0c06780a48093012422a40598d321c247e687210ec21af41c29867197a004c1f682c709f210ba024c65b0caa197414b80b928ae204c05d404784aa0a2415c8b2f09820a5c22a94470cba21bc3d89456805b084c19184e30291007e2d1876110f20ea200ec00d009200743948635003e1d0402380770f3a016401680b1003e1d0431a8047005a01dc00182b50bca07fc0b4823920a1011e0018047012d018e34c806a808f067c00180632d8a1aecc6d802d00ee000c3ce87210ec20b9414d804718661a8465888c30e0615cc5bf4047866264c48f687cc803f18d4016807700061e7435d83850f2a011c032801f049a09b403c86a7052e609415a86890d960c4458a8250803f1a1c132801e80cb2cbc5c082d704a9011e03b8635070a000c3ce819f008e0164031cb2f1f1a4452023c19f00ee00b41c28057008e04fc05893430411015e0018096808f0de416788cf0465007e5918b5902d21c0ca04401d809200b40018239008e167c0308721003e0074bf18056803b007c023879d069e1e5400e98f12ba2204200ed0171be6249400e401f808e1d840d880470b3e01843ce87210eaa1e54033808303f207bc00f98f11152074a00fc065259235bc03195b90102007c81b4083854e218403280152b7101f6492801b0785011e390968b005a000c11c9791010500b63b0870b069a186401697fd161e018407b850b028651ecbc88948805b18641a6807700061e7435d87210ec200b4b62859f0c3e13d41c2874d008e0ca4cc989490a5a00ac124870d1ef617bc0b68042808f00b4b6283850c3213dc27a859f0c3e0af4023866f085a10e449c8711044e48f406180ec808f1864016834d0e420af419b85210e9a5b141c2859f0f3a1aec25b84ad01d2030c04581da805b0af430c834d00ee1c2c3ce86bb0e421d840239791005a0cdc3e6863b021601f451b84fd27ba12da016d7910e425a2c30c86bb06520fac04384fd2ea200b425b917f0959021e11082bd069a00bc08d814f1ef6192493a404780c20af430c834d0e160b4439087610f2a544cade8533063a168409d89650e7e042c03e8139069649d4b6184fd0c9218146e584cb0b2a09ec1fd804714be0a6c150829f07220b940db8539256e3e8203bc077243e004c0309571320d020e1538861061d01de21b859d0e421d04232874d00265e4435d8761055a268c03b84ad096610349e2864901e204c403e85d92dae051a03cc26d049a632c12a40778c6a1674bc8879d09722184365889b108e0e5c038c19f03b50126006800300921ca45e987c7008101663e382e48093003400182f30f3a09d4390805905ce1674038820b05e609d40cf8abd2f2e0a6c2f2884705620c5c44d870b1c1e1bb431a804901a901c617980592dae0b9a02cc13f1579015e3ca8334809301840a6401780e21d246ef80e505ea01240a685ad2386406c8de814100b21d246ef80e505ea470c80d91c500e205342d68049237a005c28191b70802417c0d2803701b6113cb6387c50f960fd442f820509a6280c02b40178e92377c07282f52386100480d814120be59d47e1816b1e1e036c22796c7002e1f12038c79d0e92377c0729531035201c43ce91c523860a2c8de4071810a1e743a3849f31b5015e8e291c31dd6406c8de905f239213940a084012252015c02ccf0f02d613447e14057806e036c22796c70f862f22024c5df0299011611498f0806b08ac0c440018f3a000401a403f8e160f5428d4035806a1d840c18a1900a900d603085150141006e00d87650ec20e2c1a8834f122e053200dc00d00ae006c1a8834f122e01143a8874f2ffa053400183851be608e454d983501d602aa00dc0350006006c0a64035802600fc0a686bb1be60e1c50984930f52) (ReplayFast.packedGroup 6 0xa6c7fa94f721150026000828700560dd4523804b11b6290c15f87650052161c21f8041053616b438582a7076a011411498410ab201b4ba982af11522ff4373826f0446033401c85c30012002c4958f412156023c38083d10e9e00d466f974f2151002e00586870eae066c79a84011e764d64440888506821f0c42d83930152133442386a5012100ae014843f050e010414d868700561dc447488e111da202444d923b109230e45238513046e2334ca78393072e25b4ba28c910336084420984bf08bd00ae0148587087e0a1c020829b0b5a30e45218a47046e00ac648994f061a05a4be393311072337c40486992e8a028cbc4402b85362b844218397033a066c1c988c90d0e1a945008413097e1b1c41f857880530a1c0208687000200640118029329e30e4648841f007500a61438687061a105461c402380820a6c385876506ea0afc46d822d001e008c02586e722920ed40228278800300a401580010f3a004415b8041004b17940ed40018052004401582b7004a00043ce802d04da1794118402d8022090c19f81b7033e4e9c2a18845104652ec0fb983b03fd00ae0148025012e00445be805f008100a60128c39029a01ec1439517056a238491d958300810096001814d00520104012807b00be0232012c003005201042d6807b2a2e23a494c8025329e01cca5694b116a10096014951711c24bfc0208727058a000c3b2830d04c6309c2778025045a4d82012d51711da2124474889b2532000c521829b0d0e0e4c1a28347295a2d4488a984b321e608c20180248053000c143402386d60a9c2de914880371bfc19e863506f5004e151825f2e4a07aa003c58700960dd43b28207193a00a40034001802600042d6814c8027000402e8268800300fc3ce802304aa09d40008253003600ac092801309c600bc0168795009100b613a8253024a138c0178061005a0064a358a6d026e00c409a808507ce131c13a8253024a093c01780430f2a4162021c761143e06343cb8aff1ae63df428b88690a021bfc0ad402fa05651ac263862a80271e7401182750002094c092801b00c21aec2ce843705520984c6d801300863afc01783cb07f2026c80083911fcd010e35d859d31b600acaeb82731ff60a6c0db402f9d7e4c9c0db829b1ff2370c93b402d89c600b2011c02311ce0062016d02728d6131c83190d3031a3dfa011c79d003600040118e0109c63afc09a859d00220adc0cf85e52b6207da011c79d003600ac000802d070e148c011859d2bae004400982a904fe219a016c115056e067c2f290b928d601240fb40238f3a006c015800100c200443ca80b5024a40aca3584c70045006e00d830c8047419c86b818d0835006e000801b053a1e7400c84ed04a5006e008801911ce0adc00c842102d2224cc7e40018f3a00fc00d84e3005e000402780190d12008c0168387008e3a143d9824d09da0b3a016c41f084208ea011c0130b36462a00dc0012d8a00fc1c34001809e1d84016859f2d8a5e4402880010e160c8c109802300863804373801b231d010e38591890e9e0d4c087807d0d290006027802d0b3e5e4402880010046010a000c72b1d7e380402c92cf04260002021c0512d8a167c3b080630d1e1d14928810f0085018e19182132311016675f8e9b05f20fda028c59f02a500b6028859b005e00b2028c02f009e138c8c580130059013e00881db00320cfc0cf804f11ce5e6c3608230809f067c00c88e72f3613b40ff4049824a405201ec781029900e601e8ee6805f083c1b3402b805660ec25c802b005e0124027855f00a2016401c8795082100e625c802b0092013c2af84f90dd21bbc006806100a2035401c816b0df613ec3b1809500b200bc3ca818729da0b041458e4880b3003403080590dd21bbc06a855f005e000c3c88795002608e40319835054e297c45c92a280a3013c024855f001a018425c802b005e000c260805100b21e443ca86ef0dd208e406a801300c60a9c933811880c713e437786fb05ee085434c894d2eba12040bb830080b3157c0b88481169264546e44051801a013c024855f00c212e43ca80fc809f50b40154049adae00aa01fc307002100e6218847d02661202017c59d2dad00ae006802383b6131400c401f84b60b9c16c84e9041500763ce801d0f7600bc2bf801f250656e200fc01f0bd61eec8cd838b071a1c9c0098154803f00743dd857f02e257242b385690cde177c009801f034e0344366846d0c9e55c200fd6811e26006200ed5a30f7600ac2bf801d329e007c062807f01d21784006874d07861d2200fca13003b5bdc2bf87bb005e5d5c2f087bb005615fcb6b80228023007400680030072007c033801f00221e7401c800d003a0b9401f87c700925e34a8b4049976628045ca403f85ca000c3908761007e2cbc47386bd070a5e4400c85a300de01245c08b7b16fe067c034404998661a8414d87032a2e5d648a388ed1092076c0cf84c10736309419e870900c500fe14d8003047209641538692803f00443ce8039001a007400f803f015a1a1c14d804915c21f1c42188c912fe26045ca83970726104cbe486a50986066c363928c8093000c5c08b7b033e1a9402484c10c8a2cbc8a3801900b204b201fc01f001a000c008879d00721a1c00e951711d2238444d923b007e18d40209701009e608c9598b2f0d42))) (q (ReplayFast.packedGroup 5 0x151414d86a30f1200cc69188f711f618d419e93551012226c424899725660e5c38484b90332014c4ad85930029006e0008781029a151414d86a30066348c42980010f02000c0a6801b0b260a6c8a5919b054e09ac1b8401b8002001c3c0814d0012003c14d86a30f1200cc69188f70c6a0cf49aa880911360dec959870900a6005605884b909560caa004c54505361a8c38580330a4a348a003c041000e0a6c00086a30f022694019801b1a45001e00a848300020104004896305361a1c3518781000e0534ca789a50066348c36787030432034c010897912ee2eac0cd819d0806055cbb440078002010400480030f0205340118019134a001c38080df17dd0056000804105361a8c3c08015134a00cc69186ff0c6a0cf41bd85ab029a010414d8687000200544d286cf004212e4069819908f615bc38187010012000c35185e10a8a0c341168b9d0166037c0038bee802b0004020800900060a6c35189a508f600cc69186ff0e0615bc31a833d0c3a02244cb8b9c80174c2400c400992c60a6c34386a3261a1c5c47b88f5134a00cc691802101a6202443d86d30e0608649a58403033a27ec03a9359261e370417d400380021a8c001804d0002002400895a300060294351878911f62124479921911ea21ec47b889b1012560c16d86e10db601d415d400380160a5414c80030d160a6c00487630aa20004351896304aa568cca7801d0afe0a7415c80331a461c5c093850f097e130c31a833d0432034c59784bd0336006498788970af6170cbf19571002a1c9ca888c27045d005614e80010f020e2c179981d2631002e00585e90001002e0018009001600442e1801c802300f4000400b80021e040a689630d160a6c35195a30066348c4d28635067a086436986cf1222008406989b7137630ac5e98403033606742f8400980020024186800b00b6025a005c0010012000c345829b0d461e043c4803311ee23d447988fb0c6a202444d887b25ae212495984030016067c0cd819d0022009c4d2839301ea26ec37f86d30d9e0cf4363855d06f6062c9ac924b185500460008009012d002e00080030d465c2a004c009008222340ff40098d460a6c3458b03047a5a144ce893f046e21044638037111a56541cb839325660c4c049819b033a1822001c04102b90006000879d0012000400180570001000e020807105361a1c0088307000624ac1cb8f63108e210c0ed889b0f562cec5228c210ade07d41bb82610b3a1a642a040098002002402080a48013004415b80248003053414380010e16010414d802b0eca0dd415f804b0012005400583b12295002e1ba829b0016172c8a5400b86ea) (q (ReplayFast.packedGroup 3 0x27ec1cb833d033255c44ad8005329e50b40058012800b000400f819d03361a8c01982190f1223dc44d92b3080623d443d8781000a16ac241976900364d6400a82d909e2266a00ad7250029007e184972506290076000829b0d46007419e8d22803b00043c08003002e1a8c01986352fc6509a00dc781087e13a400f97250469005e00b872700021a8c00480110f1223ec424829b00061d941cb85c30ea2174c0c982a721d1005e00086a30f020024008878911f6212414d80030eca51041cb800f0e86170c39b85dd00aa005c1ba872c802f284c00b8181028a43a200ad4490469002600380010f02053400780090036) (ReplayFast.packedGroup 2 0x68007014a00043c08007002e000c00786a3006618d4bfe878911ee226c95984b910124d5414d8d23067a24443848053016212ac0e0921331ba0062001c0010d46002400380110f1223dc44d92b3097223ec4248809006618d42d680170536000c00e83751a46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38226 : (runProg 6 (evenMask 217) (s38226,get4 s38226 0) p38226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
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
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h30 h31 h32 h42 h47 h64 h77 h78 h86 h96 h106 h120 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38226 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,(R Z7235 u47 47),(R u1 Z4 1)⟩,⟨Z968,Z4520,Z968,Z968⟩,⟨(R u4 Z1836 4),Z5476,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2585,Z6354,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z170 68),Z3726,(R Z7414 u31 31),(R u68 Z170 68)⟩,⟨Z1174,Z4702,Z1174,Z1174⟩,⟨Z1976,Z5700,Z1976,Z1976⟩,⟨(R u117 Z2752 117),(R Z6562 u30 30),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4122 u86 86),(R Z7525 u30 30),(R u1 Z405 1)⟩,⟨Z1338,(R Z5170 u86 86),Z1338,Z1338⟩,⟨Z2191,Z5816,Z2191,Z2191⟩,⟨(R u57 Z2951 57),Z6825,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 (R Z700 u77 77) 78),Z4287,(R (R Z7702 u31 31) u47 47),(R u78 (R Z700 u77 77) 78)⟩,⟨Z1592,Z5333,Z1592,Z1592⟩,⟨Z2382,Z6110,Z2382,Z2382⟩,⟨Z3211,Z7023,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3574,Z7270,(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),(R (R Z4563 u42 42) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1879 53),(R (R Z5532 u42 42) u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2639,Z6418,Z2639,Z2639⟩⟩,⟨⟨(R Z225 u77 77),Z3762,Z7439,(R Z225 u77 77)⟩,⟨(R u32 Z1202 32),(R (R Z5069 u86 86) u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2014,(R Z5734 u120 120),Z2014,Z2014⟩,⟨(R u53 Z2807 53),Z6634,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z493,(R Z4162 u86 86),(R (R Z7594 u30 30) u47 47),Z493⟩,⟨Z1377,Z5200,Z1377,Z1377⟩,⟨Z2230,Z5852,Z2230,Z2230⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6904,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u32 Z777 32),(R (R Z4332 u42 42) u106 106),(R (R Z7751 u30 30) u47 47),(R u32 Z777 32)⟩,⟨(R u65 Z1689 65),(R (R Z5375 u42 42) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2448,(R Z6170 u77 77),Z2448,Z2448⟩,⟨(R u128 (R (R Z3314 u96 96) u120 120) 128),(R Z7073 u31 31),(R u128 (R (R Z3314 u96 96) u120 120) 128),(R u128 (R (R Z3314 u96 96) u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3614,(R (R Z7317 u47 47) u77 77),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z4584 u42 42) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1926,Z5558,Z1926,Z1926⟩,⟨Z2689,Z6470,Z2689,Z2689⟩⟩,⟨⟨Z323,Z3803,(R Z7459 u31 31),Z323⟩,⟨(R u121 Z1270 121),(R Z5104 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2038,(R (R Z5759 u42 42) u106 106),Z2038,Z2038⟩,⟨(R Z2857 u120 120),(R Z6721 u30 30),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u4 Z555 4),Z4200,(R Z7644 u30 30),(R u4 Z555 4)⟩,⟨(R u32 Z1399 32),Z5260,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2267 u60 60),Z5978,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z6936 u30 30),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z882,Z4391,(R Z7787 u31 31),Z882⟩,⟨(R Z1760 u106 106),Z5402,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2485,(R Z6224 u47 47),Z2485,Z2485⟩,⟨Z3372,(R Z7141 u31 31),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3675,(R (R Z7368 u31 31) u77 77),(R u4 Z153 4)⟩,⟨(R Z1150 u31 31),Z4666,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z1959,Z5662,Z1959,Z1959⟩,⟨(R u53 Z2729 53),Z6526,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3873,Z7484,(R u4 Z353 4)⟩,⟨Z1315,(R Z5141 u86 86),Z1315,Z1315⟩,⟨Z2071,(R (R (R Z5779 u42 42) u106 106) u120 120),Z2071,Z2071⟩,⟨(R u57 Z2928 57),Z6780,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4250,Z7669,(R u68 Z592 68)⟩,⟨(R Z1472 u30 30),Z5296,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2326,Z6042,Z2326,Z2326⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6989 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z938,(R (R Z4473 u42 42) u106 106),Z7833,Z938⟩,⟨Z1803,Z5447,Z1803,Z1803⟩,⟨Z2502,Z6294,Z2502,Z2502⟩,⟨Z3427,Z7196,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3531,Z7246,(R u1 Z11 1)⟩,⟨(R u4 Z976 4),(R Z4540 u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1851 68),Z5489,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2601,(R Z6366 u31 31),Z2601,Z2601⟩⟩,⟨⟨(R u68 Z174 68),Z3732,Z7423,(R u68 Z174 68)⟩,⟨Z1178,(R Z4714 u120 120),Z1178,Z1178⟩,⟨(R Z1998 u47 47),(R (R Z5710 u42 42) u106 106),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2756 53),(R Z6582 u31 31),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4130 u86 86),(R Z7535 u31 31),(R u65 Z427 65)⟩,⟨Z1343,(R Z5177 u86 86),Z1343,Z1343⟩,⟨(R Z2215 u47 47),Z5821,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z6845 u30 30) u47 47),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4298 u120 120),Z7719,(R u78 Z704 78)⟩,⟨(R Z1601 u96 96),Z5352,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u78 Z2390 78),Z6126,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R Z7031 u47 47),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3582,Z7279,(R u65 Z28 65)⟩,⟨(R u68 Z1013 68),(R (R Z4567 u42 42) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1888 53),Z5540,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2649,Z6430,Z2649,Z2649⟩⟩,⟨⟨(R Z250 u14 14),Z3778,(R Z7446 u30 30),(R Z250 u14 14)⟩,⟨(R (R Z1231 u86 86) u120 120),(R Z5076 u86 86),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨Z2022,Z5741,Z2022,Z2022⟩,⟨(R u53 Z2817 53),Z6646,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z523,(R (R Z4174 u86 86) u120 120),(R (R Z7602 u31 31) u47 47),Z523⟩,⟨Z1384,Z5206,Z1384,Z1384⟩,⟨Z2235,(R Z5858 u120 120),Z2235,Z2235⟩,⟨(R u121 Z3036 121),Z6910,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4356 u120 120),(R Z7759 u30 30),(R (R Z809 u79 79) u96 96)⟩,⟨(R u65 Z1700 65),(R (R Z5381 u42 42) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2452 u79 79),Z6186,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3325,Z7087,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3619,(R Z7339 u77 77),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1070 u86 86),(R (R Z4588 u42 42) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1935,(R Z5568 u120 120),Z1935,Z1935⟩,⟨(R u124 Z2694 124),(R Z6482 u47 47),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R Z332 u79 79),Z3827,Z7464,(R Z332 u79 79)⟩,⟨(R u121 Z1277 121),(R (R Z5111 u86 86) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2046,(R (R Z5763 u42 42) u106 106),Z2046,Z2046⟩,⟨(R Z2883 u64 64),(R Z6739 u31 31),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4213 u42 42) u106 106),(R Z7648 u30 30),(R u4 Z563 4)⟩,⟨(R Z1418 u60 60),(R (R Z5270 u42 42) u106 106),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u124 Z2278 124),(R Z5990 u30 30),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3093 124),Z6942,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z894,(R Z4405 u120 120),(R (R Z7794 u31 31) u47 47),Z894⟩,⟨(R Z1764 u106 106),Z5411,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2489,(R Z6242 u77 77),Z2489,Z2489⟩,⟨Z3378,(R (R Z7179 u31 31) u77 77),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3683,(R Z7386 u77 77),(R u4 Z157 4)⟩,⟨(R Z1155 u31 31),Z4675,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z1964,(R (R Z5666 u42 42) u106 106),Z1964,Z1964⟩,⟨(R u117 Z2737 117),(R Z6538 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3877,Z7501,(R u68 Z367 68)⟩,⟨Z1320,(R (R (R Z5149 u42 42) u86 86) u106 106),Z1320,Z1320⟩,⟨(R Z2080 u120 120),(R (R (R Z5785 u42 42) u106 106) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2933 121),(R Z6784 u31 31),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4266,(R Z7675 u47 47),(R u15 Z615 15)⟩,⟨Z1484,(R Z5308 u120 120),Z1484,Z1484⟩,⟨(R Z2345 u77 77),Z6058,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3175,(R Z6996 u30 30),Z3175,Z3175⟩⟩,⟨⟨Z943,Z4486,(R Z7843 u47 47),Z943⟩,⟨Z1814,Z5457,Z1814,Z1814⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6309 u30 30),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3465,Z7200,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3540,(R Z7253 u30 30),(R u1 Z15 1)⟩,⟨(R u4 Z984 4),(R (R Z4553 u42 42) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1859 68),Z5494,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2608,Z6378,Z2608,Z2608⟩⟩,⟨⟨(R u1 Z181 1),Z3739,Z7428,(R u1 Z181 1)⟩,⟨Z1182,Z4730,Z1182,Z1182⟩,⟨Z2005,(R (R Z5716 u42 42) u106 106),Z2005,Z2005⟩,⟨(R u53 Z2761 53),(R Z6594 u31 31),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4143 u86 86),Z7562,(R Z461 u14 14)⟩,⟨(R Z1367 u31 31),(R Z5182 u86 86),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2220,(R Z5839 u120 120),Z2220,Z2220⟩,⟨(R u121 Z2981 121),Z6857,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4309,Z7728,(R u15 Z716 15)⟩,⟨(R u32 Z1623 32),Z5358,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2429,Z6138,Z2429,Z2429⟩,⟨(R u128 Z3245 128),Z7042,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3587,(R Z7287 u47 47),(R u65 Z32 65)⟩,⟨Z1023,(R (R Z4572 u42 42) u106 106),Z1023,Z1023⟩,⟨(R u117 Z1905 117),(R (R Z5545 u42 42) u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2663,Z6450,Z2663,Z2663⟩⟩,⟨⟨(R u78 Z263 78),Z3787,(R (R Z7450 u30 30) u47 47),(R u78 Z263 78)⟩,⟨Z1235,(R Z5081 u86 86),Z1235,Z1235⟩,⟨Z2026,Z5746,Z2026,Z2026⟩,⟨(R u53 Z2821 53),Z6666,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4182 u86 86),(R Z7624 u47 47),(R Z541 u79 79)⟩,⟨Z1388,(R Z5231 u120 120),Z1388,Z1388⟩,⟨Z2239,Z5868,Z2239,Z2239⟩,⟨(R u121 Z3040 121),(R Z6920 u77 77),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4366,(R Z7772 u31 31),(R u65 Z843 65)⟩,⟨Z1724,Z5388,Z1724,Z1724⟩,⟨Z2467,(R Z6198 u31 31),Z2467,Z2467⟩,⟨Z3339,(R Z7108 u30 30),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3635,(R (R (R Z7353 u30 30) u31 31) u77 77),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1099,Z4615,Z1099,Z1099⟩,⟨Z1941,Z5575,Z1941,Z1941⟩,⟨(R u124 Z2707 124),(R Z6498 u31 31),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u4 Z339 4),Z3831,Z7472,(R u4 Z339 4)⟩,⟨Z1288,(R (R (R Z5128 u42 42) u86 86) u106 106),Z1288,Z1288⟩,⟨Z2055,(R (R Z5768 u42 42) u106 106),Z2055,Z2055⟩,⟨(R u57 Z2916 57),Z6749,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4229,(R Z7654 u31 31),(R u68 Z577 68)⟩,⟨(R u124 Z1430 124),(R (R Z5276 u42 42) u106 106),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2295,Z6006,Z2295,Z2295⟩,⟨(R u128 (R u124 Z3097 124) 128),Z6955,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R Z913 u86 86),Z4413,Z7806,(R Z913 u86 86)⟩,⟨Z1787,Z5420,Z1787,Z1787⟩,⟨Z2493,(R (R Z6254 u30 30) u77 77),Z2493,Z2493⟩,⟨Z3412,(R (R Z7185 u47 47) u77 77),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3689,Z7399,(R u68 Z162 68)⟩,⟨Z1161,(R Z4680 u120 120),Z1161,Z1161⟩,⟨Z1968,(R (R Z5671 u42 42) u106 106),Z1968,Z1968⟩,⟨(R u117 Z2741 117),(R Z6546 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3881,Z7506,(R u68 Z377 68)⟩,⟨Z1328,(R (R (R (R Z5153 u42 42) u86 86) u106 106) u120 120),Z1328,Z1328⟩,⟨(R u57 Z2095 57),Z5800,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2938 121),(R Z6790 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4274 u42 42) u106 106),(R Z7682 u47 47),(R u78 Z692 78)⟩,⟨(R Z1498 u77 77),Z5315,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2350,Z6074,Z2350,Z2350⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7003 u31 31),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z950,(R Z4498 u120 120),Z950,Z950⟩,⟨Z1818,(R (R Z5465 u42 42) u106 106),Z1818,Z1818⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6318,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3491,(R Z7224 u47 47),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,(R Z7261 u31 31),(R u65 Z20 65)⟩,⟨(R u4 Z990 4),(R (R Z4558 u42 42) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1864 68),(R (R Z5522 u42 42) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2613,Z6402,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z207 65),Z3749,Z7432,(R u65 Z207 65)⟩,⟨(R u32 Z1196 32),(R (R (R Z5063 u42 42) u86 86) u106 106),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2010,Z5725,Z2010,Z2010⟩,⟨(R u117 Z2785 117),Z6614,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R (R Z4149 u42 42) u86 86) u106 106),(R Z7575 u47 47),(R (R Z466 u14 14) u42 42)⟩,⟨Z1372,(R (R Z5189 u86 86) u120 120),Z1372,Z1372⟩,⟨Z2224,Z5845,Z2224,Z2224⟩,⟨(R u57 Z3012 57),(R Z6878 u47 47),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z758,Z4316,(R (R Z7737 u30 30) u31 31),Z758⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5371,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2438,Z6150,Z2438,Z2438⟩,⟨Z3263,(R Z7053 u77 77),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3594,(R Z7299 u77 77),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1033 53),(R (R (R Z4576 u42 42) u106 106) u120 120),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u117 Z1913 117),(R (R Z5550 u42 42) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2672,(R Z6458 u31 31),Z2672,Z2672⟩⟩,⟨⟨(R u15 Z301 15),Z3797,(R Z7455 u31 31),(R u15 Z301 15)⟩,⟨(R u57 Z1253 57),(R Z5088 u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2030,(R (R Z5753 u42 42) u106 106),Z2030,Z2030⟩,⟨(R u117 Z2845 117),Z6682,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z546,Z4192,(R Z7634 u31 31),Z546⟩,⟨Z1392,Z5250,Z1392,Z1392⟩,⟨Z2247,Z5962,Z2247,Z2247⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z6928 u77 77),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z859,(R (R Z4382 u42 42) u106 106),(R Z7782 u31 31),Z859⟩,⟨(R Z1737 u42 42),Z5395,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R Z2478 u47 47) u64 64),Z6214,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3353,Z7123,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3644,(R (R Z7364 u31 31) u77 77),(R u4 Z145 4)⟩,⟨Z1129,Z4651,Z1129,Z1129⟩,⟨Z1951,(R (R Z5653 u42 42) u106 106),Z1951,Z1951⟩,⟨(R u53 Z2723 53),Z6510,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3854,Z7477,(R u4 Z346 4)⟩,⟨(R Z1310 u30 30),(R (R Z5134 u86 86) u120 120),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2060,(R (R Z5773 u42 42) u106 106),Z2060,Z2060⟩,⟨(R u57 Z2921 57),(R Z6761 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4238 u120 120),(R Z7658 u31 31),(R u68 Z586 68)⟩,⟨Z1447,Z5285,Z1447,Z1447⟩,⟨(R Z2319 u47 47),Z6022,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6976,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z917,Z4418,Z7819,Z917⟩,⟨Z1794,Z5429,Z1794,Z1794⟩,⟨(R u128 Z2497 128),(R Z6274 u77 77),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3418,Z7191,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3696,Z7405,(R u68 Z166 68)⟩,⟨Z1166,Z4688,Z1166,Z1166⟩,⟨Z1972,(R Z5689 u120 120),Z1972,Z1972⟩,⟨(R u117 Z2747 117),(R Z6554 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z387,Z3885,Z7515,Z387⟩,⟨Z1334,(R (R Z5161 u86 86) u120 120),Z1334,Z1334⟩,⟨(R u121 Z2126 121),Z5805,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2943 121),(R Z6815 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z696 78),Z4279,(R Z7695 u30 30),(R u78 Z696 78)⟩,⟨(R u78 Z1536 78),Z5325,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2370 u14 14) u42 42),(R Z6090 u47 47),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨(R u128 Z3199 128),(R Z7007 u31 31),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z961,Z4508,Z961,Z961⟩,⟨(R u4 Z1828 4),(R (R (R Z5469 u42 42) u106 106) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2580,Z6334,Z2580,Z2580⟩,⟨Z3498,Z7231,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3527,Z7242,(R u1 Z8 1)⟩,⟨Z969,Z4530,Z969,Z969⟩,⟨(R u4 Z1837 4),Z5479,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2598,Z6358,Z2598,Z2598⟩⟩,⟨⟨(R u68 Z171 68),Z3727,Z7417,(R u68 Z171 68)⟩,⟨Z1175,Z4703,Z1175,Z1175⟩,⟨Z1977,(R Z5703 u120 120),Z1977,Z1977⟩,⟨Z2753,(R Z6570 u31 31),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z415 65),(R Z4124 u86 86),(R (R Z7528 u30 30) u47 47),(R u65 Z415 65)⟩,⟨Z1339,(R Z5173 u86 86),Z1339,Z1339⟩,⟨Z2198,Z5817,Z2198,Z2198⟩,⟨(R u57 Z2953 57),(R Z6829 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 (R Z701 u77 77) 78),Z4290,(R Z7703 u31 31),(R u78 (R Z701 u77 77) 78)⟩,⟨Z1594,Z5334,Z1594,Z1594⟩,⟨(R u78 Z2383 78),Z6114,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7024 u47 47),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3575,Z7272,(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),(R (R Z4564 u42 42) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1883 53),Z5535,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2645,Z6422,Z2645,Z2645⟩⟩,⟨⟨Z228,Z3763,(R Z7441 u47 47),Z228⟩,⟨Z1205,(R Z5071 u86 86),Z1205,Z1205⟩,⟨Z2016,Z5736,Z2016,Z2016⟩,⟨(R u53 Z2808 53),Z6638,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u15 Z505 15),(R Z4166 u86 86),(R Z7595 u30 30),(R u15 Z505 15)⟩,⟨Z1378,Z5201,Z1378,Z1378⟩,⟨Z2232,(R Z5853 u120 120),Z2232,Z2232⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6905,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u32 Z778 32),Z4342,(R Z7754 u30 30),(R u32 Z778 32)⟩,⟨(R u65 Z1692 65),(R (R Z5376 u42 42) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2449 u79 79),Z6174,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3317,Z7076,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3615,(R (R Z7329 u47 47) u77 77),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z4585 u42 42) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1928,Z5560,Z1928,Z1928⟩,⟨(R Z2690 u60 60),Z6471,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R Z328 u79 79),Z3806,Z7461,(R Z328 u79 79)⟩,⟨(R u121 Z1271 121),(R (R (R Z5105 u42 42) u86 86) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2040,(R (R Z5760 u42 42) u106 106),Z2040,Z2040⟩,⟨Z2878,Z6725,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z557 4),Z4206,(R Z7645 u30 30),(R u4 Z557 4)⟩,⟨(R u32 Z1400 32),Z5261,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R (R Z2268 u42 42) u60 60),Z5982,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z6937 u31 31),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z885,Z4394,(R (R Z7788 u31 31) u47 47),Z885⟩,⟨Z1761,Z5406,Z1761,Z1761⟩,⟨(R u128 Z2486 128),Z6226,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3373,(R (R Z7142 u31 31) u47 47),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3677,(R Z7383 u77 77),(R u4 Z154 4)⟩,⟨(R Z1151 u31 31),Z4668,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z1961,(R (R Z5663 u42 42) u106 106),Z1961,Z1961⟩,⟨(R u53 Z2732 53),(R (R Z6533 u30 30) u31 31),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3874,(R Z7486 u47 47),(R u68 Z361 68)⟩,⟨Z1316,(R (R Z5144 u86 86) u120 120),Z1316,Z1316⟩,⟨(R Z2077 u120 120),(R (R Z5781 u42 42) u106 106),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2929 57),Z6781,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z612 15),Z4256,(R Z7670 u47 47),(R u15 Z612 15)⟩,⟨Z1474,Z5301,Z1474,Z1474⟩,⟨Z2332,Z6046,Z2332,Z2332⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6990,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z940,(R (R Z4474 u42 42) u106 106),(R Z7834 u47 47),Z940⟩,⟨Z1805,Z5448,Z1805,Z1805⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6298,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3428,Z7197,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3534,(R (R Z7248 u30 30) u31 31),(R u1 Z12 1)⟩,⟨(R u4 Z978 4),Z4546,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1853 68),(R Z5490 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2602,Z6370,Z2602,Z2602⟩⟩,⟨⟨Z175,Z3733,(R Z7424 u30 30),Z175⟩,⟨Z1179,(R Z4716 u120 120),Z1179,Z1179⟩,⟨Z2000,(R (R Z5712 u42 42) u106 106),Z2000,Z2000⟩,⟨(R u53 Z2757 53),(R Z6586 u31 31),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4132 u86 86),(R (R Z7536 u31 31) u47 47),(R u65 Z428 65)⟩,⟨Z1349,(R Z5178 u86 86),Z1349,Z1349⟩,⟨Z2216,(R Z5824 u120 120),Z2216,Z2216⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z6850 u31 31),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4300 u120 120),(R Z7720 u47 47),(R u15 Z706 15)⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z5353 u42 42) u106 106),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u78 Z2394 78),(R Z6129 u30 30),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R (R Z3237 u31 31) u47 47),(R Z7034 u47 47),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3583,(R Z7280 u47 47),(R u65 Z29 65)⟩,⟨(R u68 Z1015 68),(R (R Z4568 u42 42) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1891 53),(R (R Z5542 u42 42) u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2658,Z6434,Z2658,Z2658⟩⟩,⟨⟨Z251,Z3780,(R Z7447 u30 30),Z251⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z5077 u86 86),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2023,Z5742,Z2023,Z2023⟩,⟨(R u53 Z2818 53),Z6654,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z529,(R (R Z4175 u86 86) u120 120),(R Z7609 u47 47),Z529⟩,⟨Z1385,Z5207,Z1385,Z1385⟩,⟨Z2236,(R Z5859 u120 120),Z2236,Z2236⟩,⟨(R u121 Z3037 121),Z6911,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4362,(R (R Z7760 u30 30) u47 47),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),Z5382,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2453 u79 79),Z6190,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3331,Z7091,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3620,(R (R Z7340 u47 47) u77 77),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1088,Z4597,Z1088,Z1088⟩,⟨Z1937,Z5570,Z1937,Z1937⟩,⟨(R u124 Z2700 124),Z6486,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R Z333 u79 79),Z3828,Z7466,(R Z333 u79 79)⟩,⟨(R u121 Z1279 121),(R Z5113 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2050,(R (R (R Z5764 u42 42) u106 106) u120 120),Z2050,Z2050⟩,⟨(R Z2884 u64 64),Z6740,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4214 u42 42) u106 106),(R (R Z7649 u30 30) u47 47),(R u4 Z564 4)⟩,⟨Z1423,(R (R Z5271 u42 42) u106 106),Z1423,Z1423⟩,⟨(R u124 Z2285 124),(R Z5994 u31 31),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3094 124),(R Z6943 u47 47),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z899,(R Z4406 u120 120),Z7801,Z899⟩,⟨Z1765,(R Z5413 u120 120),Z1765,Z1765⟩,⟨(R u128 Z2490 128),(R Z6246 u77 77),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3380,(R Z7180 u77 77),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3684,(R (R Z7392 u47 47) u77 77),(R u4 Z158 4)⟩,⟨Z1157,Z4676,Z1157,Z1157⟩,⟨Z1965,(R (R Z5667 u42 42) u106 106),Z1965,Z1965⟩,⟨(R u117 Z2738 117),(R Z6541 u30 30),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3878,(R Z7502 u30 30),(R u68 Z371 68)⟩,⟨Z1322,(R (R (R Z5150 u42 42) u86 86) u106 106),Z1322,Z1322⟩,⟨(R Z2081 u120 120),(R (R Z5788 u42 42) u106 106),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2934 121),Z6785,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4268,Z7678,(R u78 Z689 78)⟩,⟨Z1495,(R Z5309 u120 120),Z1495,Z1495⟩,⟨(R Z2346 u77 77),(R Z6061 u30 30),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R Z3179 u64 64),(R Z6997 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z944,Z4487,(R Z7849 u47 47),Z944⟩,⟨Z1815,Z5459,Z1815,Z1815⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6310 u30 30),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3467,(R Z7206 u31 31),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3542,(R (R Z7254 u30 30) u47 47),(R u1 Z16 1)⟩,⟨(R u4 Z986 4),(R (R Z4554 u42 42) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1860 68),Z5501,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2609,Z6382,Z2609,Z2609⟩⟩,⟨⟨(R u1 Z182 1),Z3741,Z7429,(R u1 Z182 1)⟩,⟨(R u32 Z1184 32),(R Z5057 u86 86),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2007,Z5720,Z2007,Z2007⟩,⟨(R u53 Z2762 53),Z6602,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4144 u86 86),Z7567,(R (R Z462 u14 14) u42 42)⟩,⟨Z1368,(R Z5185 u86 86),Z1368,Z1368⟩,⟨Z2221,Z5841,Z2221,Z2221⟩,⟨Z2999,(R Z6860 u47 47),Z2999,Z2999⟩⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),Z4310,(R (R Z7733 u30 30) u31 31),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R Z5359 u120 120),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨Z2432,Z6142,Z2432,Z2432⟩,⟨(R u128 Z3246 128),(R Z7044 u31 31),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3589,(R Z7290 u47 47),(R u65 Z33 65)⟩,⟨(R u53 Z1027 53),(R (R (R Z4573 u42 42) u106 106) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1907 117),(R (R Z5546 u42 42) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2665,(R Z6453 u30 30),Z2665,Z2665⟩⟩,⟨⟨(R u78 Z269 78),Z3789,(R Z7451 u30 30),(R u78 Z269 78)⟩,⟨(R u57 Z1239 57),(R (R Z5084 u86 86) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2027,(R Z5748 u120 120),Z2027,Z2027⟩,⟨(R u53 Z2822 53),Z6674,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z543,(R Z4183 u86 86),Z7625,Z543⟩,⟨Z1389,Z5234,Z1389,Z1389⟩,⟨Z2240,(R Z5914 u30 30),Z2240,Z2240⟩,⟨(R u121 Z3041 121),(R (R Z6923 u31 31) u77 77),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4374,(R (R Z7773 u31 31) u47 47),(R u65 Z845 65)⟩,⟨(R Z1734 u42 42),Z5390,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2469,Z6202,Z2469,Z2469⟩,⟨Z3341,(R Z7109 u31 31),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3637,(R (R Z7356 u30 30) u77 77),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1100 u30 30),Z4643,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1942,Z5576,Z1942,Z1942⟩,⟨(R Z2715 u120 120),Z6502,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u4 Z340 4),Z3832,Z7474,(R u4 Z340 4)⟩,⟨Z1302,(R Z5130 u86 86),Z1302,Z1302⟩,⟨Z2056,(R (R Z5769 u42 42) u106 106),Z2056,Z2056⟩,⟨(R u57 Z2917 57),(R Z6754 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4230,(R Z7655 u31 31),(R u68 Z580 68)⟩,⟨(R u124 Z1435 124),Z5278,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2304,Z6010,Z2304,Z2304⟩,⟨(R u124 Z3098 124),Z6965,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z914,Z4414,Z7810,Z914⟩,⟨Z1788,(R (R Z5421 u42 42) u106 106),Z1788,Z1788⟩,⟨(R u128 Z2494 128),(R (R Z6258 u31 31) u77 77),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3413,(R Z7186 u77 77),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3690,Z7400,(R u68 Z163 68)⟩,⟨Z1163,Z4685,Z1163,Z1163⟩,⟨Z1969,Z5675,Z1969,Z1969⟩,⟨(R u117 Z2742 117),(R Z6549 u30 30),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3882,(R Z7509 u47 47),(R u68 Z378 68)⟩,⟨Z1329,(R (R (R Z5155 u42 42) u86 86) u106 106),Z1329,Z1329⟩,⟨(R u121 Z2121 121),Z5801,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2939 121),Z6794,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4275 u42 42) u106 106),(R (R Z7688 u30 30) u31 31),(R u78 Z693 78)⟩,⟨(R Z1499 u77 77),Z5316,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2351,Z6077,Z2351,Z2351⟩,⟨(R Z3183 u30 30),(R Z7004 u31 31),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z954,(R Z4499 u120 120),Z954,Z954⟩,⟨(R u4 Z1822 4),(R (R Z5466 u42 42) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2560,Z6322,Z2560,Z2560⟩,⟨Z3493,Z7227,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R (R Z7262 u31 31) u47 47),(R u65 Z21 65)⟩,⟨(R u68 Z999 68),(R (R Z4560 u42 42) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1865,Z5525,Z1865,Z1865⟩,⟨Z2623,Z6406,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z208 65),Z3756,(R Z7434 u30 30),(R u65 Z208 65)⟩,⟨(R u32 Z1197 32),(R Z5064 u86 86),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2011,Z5730,Z2011,Z2011⟩,⟨(R u117 Z2787 117),(R Z6618 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z472 78),(R (R (R Z4150 u42 42) u86 86) u106 106),Z7576,(R u78 Z472 78)⟩,⟨Z1373,(R Z5192 u86 86),Z1373,Z1373⟩,⟨Z2225,Z5846,Z2225,Z2225⟩,⟨(R u57 Z3013 57),Z6884,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4328,(R (R (R Z7738 u30 30) u31 31) u47 47),(R u32 (R u15 Z764 15) 32)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5372,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2439,Z6154,Z2439,Z2439⟩,⟨(R u128 (R u124 Z3291 124) 128),(R (R Z7065 u47 47) u77 77),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3595,(R Z7301 u77 77),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1036 53),(R (R Z4581 u42 42) u106 106),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1914 117),Z5552,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2673,Z6462,Z2673,Z2673⟩⟩,⟨⟨Z304,Z3799,(R Z7456 u31 31),Z304⟩,⟨(R u57 Z1254 57),(R Z5090 u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2032,(R (R Z5754 u42 42) u106 106),Z2032,Z2032⟩,⟨(R u117 Z2846 117),(R Z6690 u47 47),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4194,(R Z7640 u47 47),(R u4 Z548 4)⟩,⟨Z1393,Z5251,Z1393,Z1393⟩,⟨(R Z2264 u42 42),(R Z5966 u77 77),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u124 Z3086 124),(R (R Z6929 u47 47) u77 77),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z864,(R (R Z4383 u42 42) u106 106),(R Z7783 u31 31),Z864⟩,⟨(R Z1738 u42 42),Z5398,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6218,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3355,(R Z7131 u30 30),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3647,(R (R Z7365 u31 31) u77 77),(R u4 Z147 4)⟩,⟨Z1130,Z4655,Z1130,Z1130⟩,⟨Z1952,Z5656,Z1952,Z1952⟩,⟨(R u53 Z2724 53),Z6514,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3861,(R Z7480 u47 47),(R u4 Z347 4)⟩,⟨(R Z1311 u30 30),(R Z5136 u86 86),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2061,(R (R (R Z5775 u42 42) u106 106) u120 120),Z2061,Z2061⟩,⟨(R u57 Z2922 57),Z6762,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4240 u120 120),Z7661,(R u68 Z587 68)⟩,⟨(R (R Z1469 u30 30) u31 31),(R Z5288 u120 120),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2320,Z6030,Z2320,Z2320⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6978,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z926,Z4419,Z7821,Z926⟩,⟨Z1796,Z5430,Z1796,Z1796⟩,⟨Z2498,(R Z6278 u77 77),Z2498,Z2498⟩,⟨Z3420,(R Z7192 u30 30),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3719,Z7407,(R u68 Z167 68)⟩,⟨Z1167,Z4690,Z1167,Z1167⟩,⟨Z1973,Z5691,Z1973,Z1973⟩,⟨(R u117 Z2748 117),(R (R Z6557 u30 30) u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3886,Z7518,(R u1 Z389 1)⟩,⟨Z1335,(R Z5163 u86 86),Z1335,Z1335⟩,⟨(R u121 Z2128 121),Z5806,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2944 121),(R Z6819 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z697 78),Z4283,(R Z7699 u31 31),(R u78 Z697 78)⟩,⟨(R u78 Z1545 78),Z5329,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2372 u14 14),Z6094,(R Z2372 u14 14),(R Z2372 u14 14)⟩,⟨(R u128 Z3200 128),Z7010,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z964,Z4510,Z964,Z964⟩,⟨(R u4 Z1831 4),(R (R Z5471 u42 42) u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2581,(R Z6338 u47 47),Z2581,Z2581⟩,⟨Z3500,Z7232,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3528,Z7243,(R u1 Z9 1)⟩,⟨Z970,Z4536,Z970,Z970⟩,⟨(R u4 Z1838 4),Z5486,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2599,(R Z6361 u30 30),Z2599,Z2599⟩⟩,⟨⟨(R u68 Z172 68),Z3729,(R Z7420 u47 47),(R u68 Z172 68)⟩,⟨Z1176,Z4708,Z1176,Z1176⟩,⟨Z1981,(R Z5704 u120 120),Z1981,Z1981⟩,⟨(R u53 Z2754 53),(R Z6577 u31 31),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4126 u86 86),(R Z7529 u30 30),(R u65 Z421 65)⟩,⟨Z1340,(R (R Z5174 u86 86) u120 120),Z1340,Z1340⟩,⟨(R Z2212 u47 47),Z5818,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2955 57),Z6833,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 (R Z702 u77 77) 78),Z4291,(R Z7715 u47 47),(R u78 (R Z702 u77 77) 78)⟩,⟨Z1597,(R Z5336 u120 120),Z1597,Z1597⟩,⟨(R u78 Z2384 78),Z6118,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R (R Z3233 u31 31) u64 64),Z7025,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3577,(R Z7275 u47 47),(R u65 Z26 65)⟩,⟨(R u68 Z1010 68),(R (R Z4565 u42 42) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1885 53),Z5536,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2647,Z6425,Z2647,Z2647⟩⟩,⟨⟨Z244,Z3775,Z7442,Z244⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5072 u86 86),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2018,Z5737,Z2018,Z2018⟩,⟨(R u53 Z2809 53),(R Z6642 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4167 u86 86),(R Z7599 u31 31),(R u15 Z512 15)⟩,⟨Z1379,Z5202,Z1379,Z1379⟩,⟨Z2233,Z5855,Z2233,Z2233⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z6908 u31 31),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u78 Z797 78),Z4346,(R Z7755 u30 30),(R u78 Z797 78)⟩,⟨(R u65 Z1694 65),(R (R (R Z5378 u42 42) u106 106) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2450 u79 79),Z6178,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3319,Z7077,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3616,(R (R Z7333 u30 30) u77 77),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z4586 u42 42) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1931,Z5564,Z1931,Z1931⟩,⟨(R Z2691 u60 60),Z6474,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R Z329 u79 79),Z3823,Z7462,(R Z329 u79 79)⟩,⟨(R u121 Z1274 121),(R Z5106 u86 86),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2044,(R (R Z5761 u42 42) u106 106),Z2044,Z2044⟩,⟨(R Z2880 u64 64),Z6733,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4210,(R Z7646 u30 30),(R u4 Z560 4)⟩,⟨(R u32 Z1405 32),(R Z5264 u120 120),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u124 Z2274 124),Z5986,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z6938,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z887,Z4398,(R (R Z7791 u31 31) u47 47),Z887⟩,⟨(R Z1762 u106 106),Z5407,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2487,(R Z6234 u77 77),Z2487,Z2487⟩,⟨Z3375,Z7159,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3680,(R Z7384 u77 77),(R u4 Z155 4)⟩,⟨(R Z1153 u31 31),Z4670,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z1962,(R (R Z5664 u42 42) u106 106),Z1962,Z1962⟩,⟨(R u53 Z2735 53),(R (R Z6534 u30 30) u31 31),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3875,Z7490,(R u68 Z365 68)⟩,⟨Z1317,(R Z5146 u86 86),Z1317,Z1317⟩,⟨Z2078,(R (R Z5782 u42 42) u106 106),Z2078,Z2078⟩,⟨(R u121 Z2930 121),Z6782,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z613 15),Z4258,Z7673,(R u15 Z613 15)⟩,⟨Z1475,Z5302,Z1475,Z1475⟩,⟨Z2342,Z6050,Z2342,Z2342⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6992 u30 30) u31 31),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z941,(R (R Z4475 u42 42) u106 106),Z7835,Z941⟩,⟨Z1808,Z5452,Z1808,Z1808⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6302,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3430,Z7198,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3536,(R Z7251 u30 30),(R u1 Z13 1)⟩,⟨(R u4 Z980 4),Z4548,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1854 68),Z5492,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2604,Z6374,Z2604,Z2604⟩⟩,⟨⟨(R u1 Z176 1),Z3735,(R Z7425 u31 31),(R u1 Z176 1)⟩,⟨Z1180,(R Z4718 u120 120),Z1180,Z1180⟩,⟨(R Z2001 u47 47),(R (R (R Z5713 u42 42) u106 106) u120 120),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2758 53),(R (R Z6590 u31 31) u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z436 u77 77),(R Z4134 u86 86),Z7553,(R Z436 u77 77)⟩,⟨(R Z1363 u31 31),(R (R Z5179 u86 86) u120 120),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2217,Z5826,Z2217,Z2217⟩,⟨(R u121 Z2977 121),(R Z6852 u31 31),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 Z707 15),Z4307,(R Z7724 u47 47),(R u15 Z707 15)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5356,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R Z2395 u106 106),(R Z6130 u30 30),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u128 Z3243 128),(R Z7037 u77 77),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3585,Z7281,(R u65 Z30 65)⟩,⟨(R u68 Z1016 68),(R (R Z4569 u42 42) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1900 117),(R (R Z5543 u42 42) u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2660,(R Z6440 u47 47),Z2660,Z2660⟩⟩,⟨⟨(R Z253 u14 14),Z3784,(R Z7448 u30 30),(R Z253 u14 14)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R Z5078 u42 42) u86 86) u106 106),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2024,(R Z5743 u120 120),Z2024,Z2024⟩,⟨(R u53 Z2819 53),Z6658,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z535,(R (R Z4176 u86 86) u120 120),(R Z7615 u47 47),Z535⟩,⟨Z1386,Z5215,Z1386,Z1386⟩,⟨Z2237,Z5862,Z2237,Z2237⟩,⟨(R u121 Z3038 121),Z6913,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4363,(R (R Z7763 u30 30) u47 47),(R u1 Z823 1)⟩,⟨Z1706,Z5384,Z1706,Z1706⟩,⟨Z2454,(R Z6193 u30 30),Z2454,Z2454⟩,⟨Z3335,(R Z7104 u47 47),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3632,(R (R Z7344 u31 31) u77 77),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1097 u30 30),Z4599,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1938,Z5571,Z1938,Z1938⟩,⟨(R u124 Z2701 124),(R Z6493 u30 30),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z334,Z3829,Z7470,Z334⟩,⟨(R u121 Z1280 121),(R Z5114 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2052,(R (R Z5766 u42 42) u106 106),Z2052,Z2052⟩,⟨(R Z2885 u64 64),Z6742,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4216 u42 42) u106 106),(R Z7650 u30 30),(R u4 Z566 4)⟩,⟨(R u124 Z1424 124),(R (R (R Z5273 u42 42) u106 106) u120 120),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u124 Z2287 124),Z5998,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z6947,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z905,(R Z4407 u120 120),Z7803,Z905⟩,⟨Z1773,(R Z5414 u120 120),Z1773,Z1773⟩,⟨Z2491,(R Z6250 u77 77),Z2491,Z2491⟩,⟨Z3382,(R Z7182 u77 77),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3686,(R Z7393 u77 77),(R u68 Z160 68)⟩,⟨Z1158,(R Z4678 u120 120),Z1158,Z1158⟩,⟨Z1966,(R (R (R Z5668 u42 42) u106 106) u120 120),Z1966,Z1966⟩,⟨(R u117 Z2739 117),(R Z6542 u30 30),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3879,(R Z7503 u31 31),(R u68 Z372 68)⟩,⟨Z1325,(R (R (R Z5151 u42 42) u86 86) u106 106),Z1325,Z1325⟩,⟨(R Z2082 u120 120),Z5797,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2936 121),Z6787,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4272,(R Z7679 u47 47),(R u78 Z690 78)⟩,⟨(R Z1496 u77 77),Z5312,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R Z2347 u77 77),(R Z6062 u30 30),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z6998 u30 30) u47 47),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z945,Z4490,Z945,Z945⟩,⟨Z1816,Z5462,Z1816,Z1816⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6314 u31 31),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3488,(R Z7212 u47 47),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3543,(R Z7259 u31 31),(R u1 Z17 1)⟩,⟨(R u4 Z987 4),(R (R Z4556 u42 42) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1862 68),Z5508,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2610,Z6386,Z2610,Z2610⟩⟩,⟨⟨(R u1 Z186 1),Z3745,Z7430,(R u1 Z186 1)⟩,⟨Z1186,(R Z5061 u86 86),Z1186,Z1186⟩,⟨Z2008,(R Z5721 u120 120),Z2008,Z2008⟩,⟨(R u53 Z2763 53),Z6606,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4146 u86 86),(R Z7568 u30 30),(R Z464 u42 42)⟩,⟨Z1369,(R Z5186 u86 86),Z1369,Z1369⟩,⟨Z2222,Z5842,Z2222,Z2222⟩,⟨(R u57 Z3010 57),Z6861,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),Z4311,(R (R Z7735 u30 30) u31 31),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),Z5366,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨Z2433,Z6145,Z2433,Z2433⟩,⟨(R u128 Z3247 128),Z7048,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,(R Z7295 u77 77),(R u65 Z34 65)⟩,⟨(R u53 Z1030 53),(R (R (R Z4574 u42 42) u106 106) u120 120),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u117 Z1909 117),(R (R (R Z5547 u42 42) u106 106) u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2666,(R Z6454 u30 30),Z2666,Z2666⟩⟩,⟨⟨(R Z277 u86 86),Z3793,(R Z7453 u31 31),(R Z277 u86 86)⟩,⟨(R u57 Z1242 57),(R Z5086 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2028,(R Z5749 u120 120),Z2028,Z2028⟩,⟨(R u117 Z2843 117),(R Z6678 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4184 u86 86),(R Z7627 u47 47),(R Z544 u79 79)⟩,⟨Z1390,Z5247,Z1390,Z1390⟩,⟨Z2241,Z5954,Z2241,Z2241⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z6924 u77 77),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4380,(R Z7778 u31 31),(R u65 Z849 65)⟩,⟨Z1735,Z5391,Z1735,Z1735⟩,⟨Z2472,Z6206,Z2472,Z2472⟩,⟨Z3351,Z7112,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3641,(R (R Z7358 u30 30) u77 77),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1101 u30 30),Z4647,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1945,(R Z5577 u120 120),Z1945,Z1945⟩,⟨(R u53 Z2721 53),Z6506,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3833,Z7475,(R u4 Z341 4)⟩,⟨Z1303,(R Z5131 u86 86),Z1303,Z1303⟩,⟨Z2057,(R (R (R Z5770 u42 42) u106 106) u120 120),Z2057,Z2057⟩,⟨(R u57 Z2918 57),(R Z6755 u31 31),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4231,(R Z7656 u31 31),(R u68 Z581 68)⟩,⟨(R u124 Z1436 124),Z5280,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2316 u47 47),Z6014,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u124 Z3102 124),(R Z6972 u30 30),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z915 u86 86),Z4415,(R Z7812 u47 47),(R Z915 u86 86)⟩,⟨Z1789,Z5424,Z1789,Z1789⟩,⟨Z2495,(R Z6262 u77 77),Z2495,Z2495⟩,⟨Z3415,Z7189,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3691,(R Z7402 u31 31),(R u68 Z164 68)⟩,⟨Z1164,Z4686,Z1164,Z1164⟩,⟨Z1970,Z5687,Z1970,Z1970⟩,⟨(R u117 Z2744 117),(R Z6550 u30 30),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3883,Z7510,(R u68 Z379 68)⟩,⟨Z1330,(R (R (R Z5156 u42 42) u86 86) u106 106),Z1330,Z1330⟩,⟨(R u121 Z2123 121),Z5802,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2940 121),Z6800,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z694 78),(R (R Z4276 u42 42) u106 106),(R Z7691 u30 30),(R u78 Z694 78)⟩,⟨(R u78 Z1532 78),(R (R Z5317 u42 42) u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2356,Z6078,Z2356,Z2356⟩,⟨(R u128 Z3195 128),(R Z7005 u31 31),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z956,(R Z4500 u120 120),Z956,Z956⟩,⟨(R u4 Z1825 4),(R (R Z5467 u42 42) u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2575,Z6326,Z2575,Z2575⟩,⟨Z3495,(R Z7228 u30 30),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3568,(R Z7263 u31 31),(R u65 Z22 65)⟩,⟨(R u68 Z1002 68),(R (R Z4561 u42 42) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1871,(R Z5528 u120 120),Z1871,Z1871⟩,⟨Z2634,(R Z6409 u30 30),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z213 65),Z3758,(R Z7435 u31 31),(R u65 Z213 65)⟩,⟨Z1198,(R Z5065 u86 86),Z1198,Z1198⟩,⟨Z2012,Z5732,Z2012,Z2012⟩,⟨(R (R Z2805 u86 86) u120 120),Z6622,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u78 Z478 78),(R (R (R Z4151 u42 42) u86 86) u106 106),(R Z7585 u47 47),(R u78 Z478 78)⟩,⟨Z1374,Z5196,Z1374,Z1374⟩,⟨Z2226,(R Z5848 u120 120),Z2226,Z2226⟩,⟨(R u57 Z3014 57),(R Z6885 u77 77),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R Z4329 u42 42) u106 106),(R (R Z7739 u30 30) u31 31),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1659,(R (R Z5373 u42 42) u106 106),Z1659,Z1659⟩,⟨Z2441,(R Z6158 u47 47),Z2441,Z2441⟩,⟨(R u128 (R u124 Z3296 124) 128),Z7070,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3596,(R Z7303 u77 77),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z4582 u42 42) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1917 117),(R Z5555 u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2678,Z6466,Z2678,Z2678⟩⟩,⟨⟨Z311,Z3800,(R Z7457 u31 31),Z311⟩,⟨(R u121 Z1265 121),(R (R (R Z5092 u42 42) u86 86) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2033,(R (R Z5755 u42 42) u106 106),Z2033,Z2033⟩,⟨(R u117 Z2847 117),Z6694,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4196,Z7641,(R u4 Z551 4)⟩,⟨Z1394,(R Z5254 u120 120),Z1394,Z1394⟩,⟨(R (R Z2265 u42 42) u60 60),Z5970,(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,⟨(R u124 Z3087 124),(R Z6930 u77 77),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z871,(R (R Z4384 u42 42) u106 106),(R (R Z7784 u31 31) u47 47),Z871⟩,⟨Z1744,(R Z5399 u120 120),Z1744,Z1744⟩,⟨(R u128 Z2483 128),(R Z6221 u47 47),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3357,(R Z7135 u30 30),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3649,(R (R Z7366 u31 31) u77 77),(R u4 Z149 4)⟩,⟨Z1132,(R Z4658 u120 120),Z1132,Z1132⟩,⟨Z1954,Z5657,Z1954,Z1954⟩,⟨(R u53 Z2725 53),Z6518,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3866,Z7481,(R u4 Z351 4)⟩,⟨(R Z1313 u30 30),(R Z5137 u86 86),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2065,(R (R Z5777 u42 42) u106 106),Z2065,Z2065⟩,⟨(R u57 Z2926 57),(R (R Z6776 u47 47) u77 77),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4246,Z7662,(R u68 Z589 68)⟩,⟨(R (R Z1470 u30 30) u31 31),Z5290,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R Z2321 u47 47),Z6034,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6979 u47 47),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z930,Z4470,Z7825,Z930⟩,⟨Z1797,Z5443,Z1797,Z1797⟩,⟨(R u128 Z2499 128),(R (R Z6282 u47 47) u77 77),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3422,(R Z7193 u31 31),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3721,Z7412,(R u68 Z168 68)⟩,⟨Z1169,(R Z4694 u120 120),Z1169,Z1169⟩,⟨Z1974,Z5692,Z1974,Z1974⟩,⟨(R u117 Z2749 117),(R (R Z6558 u30 30) u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z3934 u42 42) u106 106),Z7520,(R u1 Z392 1)⟩,⟨Z1336,(R Z5165 u86 86),Z1336,Z1336⟩,⟨(R Z2131 u106 106),Z5809,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2945 121),Z6821,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z698 78),Z4284,(R Z7700 u31 31),(R u78 Z698 78)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5330 u42 42) u106 106),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2376,Z6102,Z2376,Z2376⟩,⟨Z3203,Z7016,Z3203,Z3203⟩⟩,⟨⟨Z966,(R (R Z4514 u42 42) u106 106),Z966,Z966⟩,⟨(R u4 Z1833 4),(R (R Z5472 u42 42) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2582,Z6342,Z2582,Z2582⟩,⟨Z3503,Z7233,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3530,(R Z7245 u47 47),(R u1 Z10 1)⟩,⟨(R u4 Z973 4),(R Z4538 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1848 68),Z5488,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2600,(R Z6362 u30 30),Z2600,Z2600⟩⟩,⟨⟨(R u68 Z173 68),Z3730,Z7421,(R u68 Z173 68)⟩,⟨Z1177,(R Z4713 u120 120),Z1177,Z1177⟩,⟨Z1984,(R (R Z5709 u42 42) u106 106),Z1984,Z1984⟩,⟨(R u53 Z2755 53),(R Z6578 u31 31),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4128 u86 86),(R Z7533 u31 31),(R u65 Z422 65)⟩,⟨Z1341,(R Z5176 u86 86),Z1341,Z1341⟩,⟨(R Z2214 u47 47),(R Z5819 u120 120),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z6839 u30 30) u31 31),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u78 (R Z703 u77 77) 78),Z4292,Z7718,(R u78 (R Z703 u77 77) 78)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5339,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u78 Z2389 78),Z6122,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),(R Z7028 u47 47),(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3581,Z7278,(R u65 Z27 65)⟩,⟨(R u68 Z1012 68),(R (R Z4566 u42 42) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1887 53),(R Z5538 u120 120),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2648,Z6426,Z2648,Z2648⟩⟩,⟨⟨(R Z249 u14 14),Z3776,(R (R Z7444 u30 30) u31 31),(R Z249 u14 14)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z5074 u86 86),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2021,Z5738,Z2021,Z2021⟩,⟨(R u53 Z2810 53),(R Z6644 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z517,(R (R Z4173 u86 86) u120 120),(R Z7601 u31 31),Z517⟩,⟨Z1381,(R Z5204 u120 120),Z1381,Z1381⟩,⟨Z2234,Z5856,Z2234,Z2234⟩,⟨(R u124 (R u121 Z3029 121) 124),Z6909,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u78 Z799 78),(R Z4354 u120 120),(R (R Z7756 u30 30) u47 47),(R u78 Z799 78)⟩,⟨(R u65 Z1698 65),(R (R Z5380 u42 42) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2451 u79 79),Z6182,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3323,Z7080,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3617,(R (R Z7334 u31 31) u77 77),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z4587 u42 42) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1933,Z5566,Z1933,Z1933⟩,⟨(R Z2692 u60 60),Z6478,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z330,Z3826,Z7463,Z330⟩,⟨(R u121 Z1276 121),(R Z5108 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2045,(R (R Z5762 u42 42) u106 106),Z2045,Z2045⟩,⟨(R Z2881 u64 64),Z6734,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4212,(R Z7647 u30 30),(R u4 Z561 4)⟩,⟨(R u32 Z1406 32),(R (R Z5269 u42 42) u106 106),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u124 Z2276 124),(R Z5989 u30 30),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3092 124),Z6940,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z888,Z4402,(R Z7792 u31 31),Z888⟩,⟨(R Z1763 u106 106),Z5410,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u128 Z2488 128),(R Z6238 u77 77),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3376,(R Z7176 u77 77),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3682,(R (R Z7385 u47 47) u77 77),(R u4 Z156 4)⟩,⟨(R Z1154 u31 31),Z4673,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z1963,(R (R Z5665 u42 42) u106 106),Z1963,Z1963⟩,⟨(R u53 Z2736 53),(R Z6537 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3876,(R Z7498 u47 47),(R u68 Z366 68)⟩,⟨Z1319,(R (R (R Z5148 u42 42) u86 86) u106 106),Z1319,Z1319⟩,⟨(R Z2079 u120 120),(R (R (R Z5784 u42 42) u106 106) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2932 121),(R Z6783 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z614 15),Z4260,Z7674,(R u15 Z614 15)⟩,⟨Z1478,(R Z5303 u120 120),Z1478,Z1478⟩,⟨(R Z2344 u77 77),Z6054,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3158,(R Z6995 u30 30),Z3158,Z3158⟩⟩,⟨⟨Z942,(R (R Z4476 u42 42) u106 106),(R Z7837 u47 47),Z942⟩,⟨Z1813,(R (R Z5454 u42 42) u106 106),Z1813,Z1813⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6306,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3462,(R Z7199 u47 47),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3538,(R Z7252 u30 30),(R u1 Z14 1)⟩,⟨(R u4 Z982 4),Z4552,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1857 68),Z5493,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2607,Z6377,Z2607,Z2607⟩⟩,⟨⟨(R u1 Z180 1),Z3738,Z7426,(R u1 Z180 1)⟩,⟨Z1181,Z4729,Z1181,Z1181⟩,⟨(R Z2003 u47 47),(R (R Z5715 u42 42) u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2760 53),(R (R Z6592 u31 31) u47 47),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z440,(R Z4136 u86 86),(R Z7561 u47 47),Z440⟩,⟨(R Z1364 u31 31),(R Z5181 u86 86),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2219,(R Z5833 u120 120),Z2219,Z2219⟩,⟨(R u121 Z2979 121),(R (R Z6853 u31 31) u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4308,(R Z7727 u47 47),(R u15 Z710 15)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5357,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2428,(R Z6134 u31 31),Z2428,Z2428⟩,⟨(R u128 Z3244 128),Z7038,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3586,Z7285,(R u65 Z31 65)⟩,⟨Z1018,(R (R Z4570 u42 42) u106 106),Z1018,Z1018⟩,⟨(R u117 Z1903 117),(R (R Z5544 u42 42) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2661,Z6442,Z2661,Z2661⟩⟩,⟨⟨(R Z254 u14 14),Z3786,(R Z7449 u30 30),(R Z254 u14 14)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z5079 u86 86),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2025,Z5745,Z2025,Z2025⟩,⟨(R u53 Z2820 53),(R Z6662 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4181 u86 86),(R Z7620 u47 47),(R Z540 u79 79)⟩,⟨Z1387,(R (R Z5225 u42 42) u106 106),Z1387,Z1387⟩,⟨Z2238,(R Z5864 u120 120),Z2238,Z2238⟩,⟨(R u121 Z3039 121),(R Z6914 u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4364,(R (R Z7766 u30 30) u47 47),(R u65 Z840 65)⟩,⟨Z1712,Z5385,Z1712,Z1712⟩,⟨Z2465,(R Z6194 u30 30),Z2465,Z2465⟩,⟨Z3337,Z7107,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3633,(R (R Z7350 u47 47) u77 77),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1098 u30 30),(R Z4608 u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1939,(R Z5573 u120 120),Z1939,Z1939⟩,⟨(R u124 Z2706 124),(R Z6494 u30 30),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u4 Z335 4),Z3830,(R Z7471 u47 47),(R u4 Z335 4)⟩,⟨Z1282,(R Z5127 u86 86),Z1282,Z1282⟩,⟨Z2053,(R (R Z5767 u42 42) u106 106),Z2053,Z2053⟩,⟨(R u57 Z2914 57),(R Z6748 u77 77),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4226,(R Z7652 u31 31),(R u68 Z574 68)⟩,⟨(R u124 Z1429 124),(R (R Z5275 u42 42) u106 106),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2290 u106 106),Z6002,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z6953,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R Z911 u86 86),(R Z4408 u120 120),(R Z7805 u47 47),(R Z911 u86 86)⟩,⟨Z1782,Z5417,Z1782,Z1782⟩,⟨(R u128 Z2492 128),(R (R Z6253 u30 30) u77 77),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3384,(R Z7184 u77 77),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3688,(R (R Z7395 u47 47) u77 77),(R u68 Z161 68)⟩,⟨Z1160,(R Z4679 u120 120),Z1160,Z1160⟩,⟨Z1967,(R (R Z5670 u42 42) u106 106),Z1967,Z1967⟩,⟨(R u117 Z2740 117),(R Z6545 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3880,Z7504,(R u68 Z373 68)⟩,⟨Z1326,(R (R (R Z5152 u42 42) u86 86) u106 106),Z1326,Z1326⟩,⟨Z2083,(R Z5798 u120 120),Z2083,Z2083⟩,⟨(R u121 Z2937 121),Z6789,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4273 u42 42) u106 106),Z7680,(R u78 Z691 78)⟩,⟨(R Z1497 u77 77),Z5313,(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2348,Z6070,Z2348,Z2348⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7002 u31 31),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z948,Z4491,Z948,Z948⟩,⟨Z1817,(R (R Z5464 u42 42) u106 106),Z1817,Z1817⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6316 u31 31),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3489,Z7220,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3550,(R Z7260 u31 31),(R u1 Z18 1)⟩,⟨(R u4 Z989 4),(R (R Z4557 u42 42) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1863 68),Z5521,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2611,Z6394,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z202 65),Z3746,(R Z7431 u47 47),(R u65 Z202 65)⟩,⟨(R u32 Z1191 32),(R Z5062 u86 86),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2009,Z5723,Z2009,Z2009⟩,⟨(R u117 Z2784 117),Z6610,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4148 u86 86),Z7573,(R (R Z465 u14 14) u42 42)⟩,⟨Z1370,(R (R Z5188 u86 86) u120 120),Z1370,Z1370⟩,⟨Z2223,(R Z5843 u120 120),Z2223,Z2223⟩,⟨(R u57 Z3011 57),(R Z6871 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),Z4314,(R (R Z7736 u30 30) u31 31),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R Z5369 u120 120),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨Z2435,Z6146,Z2435,Z2435⟩,⟨Z3256,Z7051,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3593,(R (R Z7298 u31 31) u77 77),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1032 53),(R (R (R Z4575 u42 42) u106 106) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1911 117),(R (R Z5549 u42 42) u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2667,(R Z6456 u30 30),Z2667,Z2667⟩⟩,⟨⟨Z281,Z3794,(R Z7454 u31 31),Z281⟩,⟨(R u57 Z1248 57),(R Z5087 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2029,Z5752,Z2029,Z2029⟩,⟨(R u117 Z2844 117),(R Z6680 u47 47),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4186 u86 86),(R Z7633 u30 30),(R Z545 u79 79)⟩,⟨Z1391,(R (R Z5248 u42 42) u106 106),Z1391,Z1391⟩,⟨Z2242,Z5958,Z2242,Z2242⟩,⟨(R u128 (R u124 Z3084 124) 128),(R Z6926 u77 77),(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4381 u42 42) u106 106),(R (R Z7779 u31 31) u47 47),(R u65 Z851 65)⟩,⟨(R Z1736 u42 42),(R Z5393 u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6210,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3352,(R Z7115 u47 47),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3642,(R (R (R Z7359 u30 30) u47 47) u77 77),(R u4 Z144 4)⟩,⟨(R Z1102 u30 30),Z4650,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1949,(R Z5583 u120 120),Z1949,Z1949⟩,⟨(R u53 Z2722 53),Z6509,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3837,(R Z7476 u47 47),(R u4 Z345 4)⟩,⟨Z1308,(R Z5133 u86 86),Z1308,Z1308⟩,⟨Z2058,(R (R Z5772 u42 42) u106 106),Z2058,Z2058⟩,⟨(R u57 Z2920 57),Z6758,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4234,(R (R Z7657 u31 31) u47 47),(R u68 Z583 68)⟩,⟨(R Z1441 u96 96),(R Z5281 u120 120),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2318 u47 47),(R Z6018 u47 47),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6973 u31 31),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z916 u86 86),Z4416,Z7818,(R Z916 u86 86)⟩,⟨Z1790,(R Z5427 u120 120),Z1790,Z1790⟩,⟨(R u128 Z2496 128),(R Z6270 u77 77),(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3417,Z7190,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3692,Z7403,(R u68 Z165 68)⟩,⟨Z1165,Z4687,Z1165,Z1165⟩,⟨Z1971,Z5688,Z1971,Z1971⟩,⟨(R u117 Z2745 117),(R Z6553 u30 30),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z384,Z3884,(R Z7512 u30 30),Z384⟩,⟨Z1331,(R Z5160 u86 86),Z1331,Z1331⟩,⟨(R u121 Z2125 121),(R Z5803 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2942 121),Z6812,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4277,(R (R Z7694 u30 30) u47 47),(R u78 Z695 78)⟩,⟨Z1533,Z5320,Z1533,Z1533⟩,⟨Z2362,Z6082,Z2362,Z2362⟩,⟨(R u128 Z3196 128),(R (R Z7006 u31 31) u47 47),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z958,Z4506,Z958,Z958⟩,⟨(R u4 Z1827 4),(R (R Z5468 u42 42) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2576,Z6330,Z2576,Z2576⟩,⟨Z3496,(R Z7229 u31 31),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R Z7269 u47 47),(R u65 Z23 65)⟩,⟨(R u68 Z1004 68),(R (R Z4562 u42 42) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1874 53),Z5531,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2635,(R Z6414 u31 31),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z214 65),Z3759,Z7438,(R u65 Z214 65)⟩,⟨(R u32 Z1200 32),(R Z5066 u86 86),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2013,Z5733,Z2013,Z2013⟩,⟨Z2806,Z6630,Z2806,Z2806⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4152 u42 42) u86 86) u106 106),Z7586,(R Z490 u106 106)⟩,⟨Z1375,(R (R Z5198 u42 42) u106 106),Z1375,Z1375⟩,⟨Z2228,(R Z5849 u120 120),Z2228,Z2228⟩,⟨(R u57 Z3015 57),Z6886,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z4330 u42 42) u106 106),(R (R Z7745 u30 30) u47 47),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u1 Z1663 1),(R (R Z5374 u42 42) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2444,Z6162,Z2444,Z2444⟩,⟨(R u128 (R u124 Z3302 124) 128),Z7071,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3613,(R (R Z7304 u47 47) u77 77),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z4583 u42 42) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1924,Z5557,Z1924,Z1924⟩,⟨Z2679,Z6469,Z2679,Z2679⟩⟩,⟨⟨Z317,Z3801,(R (R Z7458 u31 31) u47 47),Z317⟩,⟨(R u121 Z1268 121),(R Z5103 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2036,(R (R (R Z5757 u42 42) u106 106) u120 120),Z2036,Z2036⟩,⟨(R u117 Z2848 117),(R Z6702 u47 47),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4198,(R (R Z7643 u30 30) u31 31),(R u4 Z554 4)⟩,⟨(R u32 Z1395 32),Z5256,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R Z2266 u42 42) u60 60),Z5974,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u124 Z3088 124),Z6934,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z879,Z4387,(R Z7785 u31 31),Z879⟩,⟨Z1750,Z5401,Z1750,Z1750⟩,⟨Z2484,(R Z6222 u47 47),Z2484,Z2484⟩,⟨Z3359,(R Z7139 u31 31),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3651,(R (R (R Z7367 u31 31) u47 47) u77 77),(R u4 Z152 4)⟩,⟨Z1135,(R Z4659 u120 120),Z1135,Z1135⟩,⟨Z1957,Z5661,Z1957,Z1957⟩,⟨(R u53 Z2728 53),(R Z6522 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3868,(R Z7483 u47 47),(R u4 Z352 4)⟩,⟨(R Z1314 u30 30),(R (R (R Z5138 u42 42) u86 86) u106 106),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2067,(R (R Z5778 u42 42) u106 106),Z2067,Z2067⟩,⟨(R u57 Z2927 57),Z6779,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4248,Z7663,(R u68 Z590 68)⟩,⟨(R (R Z1471 u30 30) u31 31),(R Z5294 u120 120),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨Z2322,(R Z6038 u77 77),Z2322,Z2322⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6983 u31 31),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z935,Z4472,(R Z7827 u47 47),Z935⟩,⟨Z1802,(R (R Z5444 u42 42) u106 106),Z1802,Z1802⟩,⟨(R u128 Z2500 128),(R Z6286 u77 77),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3424,Z7194,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3725,(R Z7413 u30 30),(R u68 Z169 68)⟩,⟨Z1172,Z4701,Z1172,Z1172⟩,⟨Z1975,(R Z5694 u120 120),Z1975,Z1975⟩,⟨(R u117 Z2751 117),(R Z6561 u30 30),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3971,(R (R Z7522 u30 30) u31 31),(R u1 Z398 1)⟩,⟨Z1337,(R (R Z5168 u86 86) u120 120),Z1337,Z1337⟩,⟨Z2189,(R Z5813 u120 120),Z2189,Z2189⟩,⟨Z2946,Z6823,Z2946,Z2946⟩⟩,⟨⟨(R u78 (R Z699 u77 77) 78),Z4285,(R Z7701 u31 31),(R u78 (R Z699 u77 77) 78)⟩,⟨Z1590,Z5332,Z1590,Z1590⟩,⟨(R u78 Z2378 78),(R Z6106 u77 77),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3209,Z7022,Z3209,Z3209⟩⟩,⟨⟨Z967,(R (R Z4516 u42 42) u106 106),Z967,Z967⟩,⟨(R u4 Z1834 4),Z5474,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2583,Z6350,Z2583,Z2583⟩,⟨Z3505,Z7234,Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38226 ok38226)
