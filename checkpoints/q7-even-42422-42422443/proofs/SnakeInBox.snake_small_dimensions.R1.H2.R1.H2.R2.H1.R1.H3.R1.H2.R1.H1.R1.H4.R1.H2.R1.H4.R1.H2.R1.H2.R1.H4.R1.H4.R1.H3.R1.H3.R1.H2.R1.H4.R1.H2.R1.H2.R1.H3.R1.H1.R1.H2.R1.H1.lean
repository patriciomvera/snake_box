import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s32845 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440993) (lf 90117) (lf 90117)) (node (lf 7046832169) (lf 963864884968865836) (lf 7046832169) (lf 7046832169)) (node (lf 7047028805) (lf 1022405086275698708) (lf 7047028805) (lf 7047028805)) (node (lf 1080992019110232232) (lf 87970996813846) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1006739467) (lf 981879285827190828) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155303) (lf 8855473078959908634670) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040730767) (lf 1022431475763118118) (lf 16040730767) (lf 16040730767)) (node (lf 13577312605488510992464) (lf 108862389141536) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7748434236364146507923) (lf 1135009369000722437) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025196665124454420) (lf 8486484160886587736122) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804653084887) (lf 2056412) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023639) (lf 7305793455477668479024) (lf 2023639) (lf 2023639))) (node (node (lf 2214780943) (lf 131948912345095) (lf 2214780943) (lf 2214780943)) (node (lf 68723570860077) (lf 1008926170010091610) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843297) (lf 7969741115451901263886) (lf 1843297) (lf 1843297)) (node (lf 3227941) (lf 15571075176) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597575) (lf 3457387) (lf 1597575) (lf 1597575)) (node (lf 11745468587) (lf 94566053871660) (lf 11745468587) (lf 11745468587)) (node (lf 5167996995) (lf 1022408384944848918) (lf 5167996995) (lf 5167996995)) (node (lf 2056429) (lf 122060555862038) (lf 2056429) (lf 2056429))) (node (node (lf 9887797121270329483268) (lf 837765192095219719) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1450033) (lf 8043699249423435006004) (lf 1450033) (lf 1450033)) (node (lf 62128917192721) (lf 124806918275128) (lf 62128917192721) (lf 62128917192721)) (node (lf 1085497268139327664) (lf 101166076067876) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 3825410071) (lf 1135019265209892940) (lf 3825410071) (lf 3825410071)) (node (lf 12819308695) (lf 1080966173204283450) (lf 12819308695) (lf 12819308695)) (node (lf 8120901719) (lf 7010501415318493364236) (lf 8120901719) (lf 8120901719)) (node (lf 1139548161054703836) (lf 118759604551736) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 15100813465) (lf 1135033558861054054) (lf 15100813465) (lf 15100813465)) (node (lf 12819243169) (lf 1080987063388242016) (lf 12819243169) (lf 12819243169)) (node (lf 1013431976714764496) (lf 114358739402766) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3178809))) (node (node (node (lf 1105927) (lf 3408249) (lf 1105927) (lf 1105927)) (node (lf 33538124849165) (lf 7896044228741662457902) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388921869) (lf 124809469181978) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194637) (lf 999903581216161818) (lf 7584194637) (lf 7584194637))) (node (node (lf 5435957263) (lf 837768495663366196) (lf 5435957263) (lf 5435957263)) (node (lf 132503030833297) (lf 9298140896832749518900) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709085556881) (lf 1022424880303865918) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056439) (lf 108862657576996) (lf 2056439) (lf 2056439))) (node (node (lf 14563942553) (lf 119855827943514) (lf 14563942553) (lf 14563942553)) (node (lf 66524279119913) (lf 1008918473428697164) (lf 66524279119913) (lf 66524279119913)) (node (lf 123159866572952) (lf 8560172032700990390284) (lf 123159866572952) (lf 123159866572952)) (node (lf 3383707) (lf 1818684) (lf 3383707) (lf 3383707))) (node (node (lf 55528357437477) (lf 6862972516317008347180) (lf 55528357437477) (lf 55528357437477)) (node (lf 1613893) (lf 9298240003512342544486) (lf 1613893) (lf 1613893)) (node (lf 107598678058756990325784612) (lf 7010501419716539875348) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3162439))) (node (node (node (lf 79791760605869320014184452) (lf 3408255) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1062944631225090188) (lf 8855401021365870575662) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306155323533) (lf 15235022880) (lf 130306155323533) (lf 130306155323533)) (node (lf 925807) (lf 8560081971703559094304) (lf 925807) (lf 925807))) (node (node (lf 7674638256168252850316) (lf 1135006071070359604) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1466515) (lf 8043699252721969889338) (lf 1466515) (lf 1466515)) (node (lf 5973368901) (lf 1022435876628267088) (lf 5973368901) (lf 5973368901)) (node (lf 1024117) (lf 11140562982) (lf 1024117) (lf 1024117))) (node (node (lf 14832378011) (lf 123152013983751) (lf 14832378011) (lf 14832378011)) (node (lf 34638710399003) (lf 8855419057754612645974) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709890977997) (lf 999881590177972238) (lf 123709890977997) (lf 123709890977997)) (node (lf 3227925) (lf 14765555780) (lf 3227925) (lf 3227925))) (node (node (lf 10847144907794660253702) (lf 7896044227642150830124) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 118210990497987) (lf 16845471756) (lf 118210990497987) (lf 118210990497987)) (node (lf 62129454243941) (lf 104463537258516) (lf 62129454243941) (lf 62129454243941)) (lf 3473749)))) (node (node (node (node (lf 286727) (lf 3375461) (lf 286727) (lf 286727)) (node (lf 12416524455) (lf 8265123224305089069100) (lf 12416524455) (lf 12416524455)) (node (lf 13490512069) (lf 1022418280415428628) (lf 13490512069) (lf 13490512069)) (node (lf 909421) (lf 96767089967126) (lf 909421) (lf 909421))) (node (node (lf 10403029131) (lf 1035922481221517356) (lf 10403029131) (lf 10403029131)) (node (lf 131404458762415) (lf 9298239972726016966702) (lf 131404458762415) (lf 131404458762415)) (node (lf 14966907023) (lf 16845684774) (lf 14966907023) (lf 14966907023)) (node (lf 13577312604388730732592) (lf 122060555943968) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12147957909) (lf 963882479503720524) (lf 12147957909) (lf 12147957909)) (node (lf 101716973625493) (lf 1008908577824047162) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 5903597691702104670220) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543863466164280) (lf 108863462883376) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 4228079639) (lf 9060679780) (lf 4228079639) (lf 4228079639)) (node (lf 1423205656064065580) (lf 9298167939321234718810) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 193520556703776) (lf 990893082621181966) (lf 193520556703776) (lf 193520556703776)) (lf 3211559))) (node (node (node (lf 1335443) (lf 3408241) (lf 1335443) (lf 1335443)) (node (lf 11745452195) (lf 9298194935630231552044) (lf 11745452195) (lf 11745452195)) (node (lf 6107521035) (lf 124809334931478) (lf 6107521035) (lf 6107521035)) (node (lf 2056431) (lf 127553416003606) (lf 2056431) (lf 2056431))) (node (node (lf 13758505101) (lf 981880385338818606) (lf 13758505101) (lf 13758505101)) (node (lf 62125695672337) (lf 918833288083767348) (lf 62125695672337) (lf 62125695672337)) (node (lf 101553901350691461164236816) (lf 1022435875017654328) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974947) (lf 120957285400612) (lf 974947) (lf 974947))) (node (node (lf 5972893717) (lf 117656804687958) (lf 5972893717) (lf 5972893717)) (node (lf 12013854871) (lf 8265105227498765598796) (lf 12013854871) (lf 12013854871)) (node (lf 6510288921) (lf 990882087370522636) (lf 6510288921) (lf 6510288921)) (node (lf 1139548161054703836) (lf 882809985133166652) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1335331) (lf 131950321795184) (lf 1335331) (lf 1335331)) (node (lf 12752191648) (lf 1035951067651424352) (lf 12752191648) (lf 12752191648)) (node (lf 1013431976446263456) (lf 1044956069359321102) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3309881))) (node (node (node (lf 581639) (lf 3506553) (lf 581639) (lf 581639)) (node (lf 90673421238057828838834188) (lf 8486340039101441851438) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12249124497688531386436) (lf 1022407286104293408) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315693613) (lf 118757591285786) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288604689) (lf 918833289090400308) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 9298167918430513791028) (lf 1466419) (lf 1466419)) (node (lf 8855446076609772716176) (lf 124809335259198) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2056403) (lf 990910676283883556) (lf 2056403) (lf 2056403))) (node (node (lf 3959644179) (lf 1080983766262743130) (lf 3959644179) (lf 3959644179)) (node (lf 1405189058262794264) (lf 1035940071327170636) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 190221619118106) (lf 122060555780108) (lf 190221619118106) (lf 190221619118106)) (node (lf 3260681) (lf 990906279982137406) (lf 3260681) (lf 3260681))) (node (node (lf 99517413499043) (lf 783720901215895596) (lf 99517413499043) (lf 99517413499043)) (node (lf 112713432342723) (lf 1022398488668962828) (lf 112713432342723) (lf 112713432342723)) (node (lf 65427854647335) (lf 8560027921910960783380) (lf 65427854647335) (lf 65427854647335)) (lf 3342663))) (node (node (node (lf 1646727) (lf 3539327) (lf 1646727) (lf 1646727)) (node (lf 34637904994343) (lf 981880382990008366) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854109071898132676) (lf 1022418281489170468) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909359) (lf 7674674284960909033504) (lf 909359) (lf 909359))) (node (node (lf 5570207763) (lf 981886982274367546) (lf 5570207763) (lf 5570207763)) (node (lf 33538930286643) (lf 8855355991966666555450) (lf 33538930286643) (lf 33538930286643)) (node (lf 1531272257321074708) (lf 15235416144) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 958517) (lf 14765309990) (lf 958517) (lf 958517))) (node (node (lf 10805747853) (lf 1080987064797626464) (lf 10805747853) (lf 10805747853)) (node (lf 11584834534455804051482) (lf 8855446079352376918102) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14832853197) (lf 7010456380421731205134) (lf 14832853197) (lf 14832853197)) (node (lf 3211543) (lf 14765572166) (lf 3211543) (lf 3211543))) (node (node (lf 15503515811) (lf 8486340038001930223660) (lf 15503515811) (lf 15503515811)) (node (lf 14430036163) (lf 1022405085873045518) (lf 14430036163) (lf 14430036163)) (node (lf 66527500755017) (lf 14899380244) (lf 66527500755017) (lf 66527500755017)) (lf 3424599)))) (node (node (node (node (lf 286739) (lf 3506533) (lf 286739) (lf 286739)) (node (lf 15637749925) (lf 981879284820557868) (lf 15637749925) (lf 15637749925)) (node (lf 14027399365) (lf 1022431474555158548) (lf 14027399365) (lf 14027399365)) (node (lf 909387) (lf 10066821142) (lf 909387) (lf 909387))) (node (node (lf 11476787339) (lf 1135001672419213317) (lf 11476787339) (lf 11476787339)) (node (lf 105015105872015) (lf 8043618184630142189620) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071971074081079438) (lf 1022424879364341808) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 132507057856689) (lf 91270471270436) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5838659603) (lf 112156897542151) (lf 5838659603) (lf 5838659603)) (node (lf 828761849185206420) (lf 9298167921729048674362) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9076798002144061571270) (lf 6493920523659648335884) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056411) (lf 14899609648) (lf 2056411) (lf 2056411))) (node (node (lf 1288063580436119566) (lf 138547525812324) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 516155) (lf 1135026961187111002) (lf 516155) (lf 516155)) (node (lf 123710025212065) (lf 999903580410855438) (lf 123710025212065) (lf 123710025212065)) (lf 3522861))) (node (node (node (lf 106501) (lf 3359091) (lf 106501) (lf 106501)) (node (lf 12550758539) (lf 6862999539014284247086) (lf 12550758539) (lf 12550758539)) (node (lf 13758980235) (lf 16845553686) (lf 13758980235) (lf 13758980235)) (node (lf 1859755) (lf 999887088541499418) (lf 1859755) (lf 1859755))) (node (node (lf 3154255887) (lf 1035923580867362862) (lf 3154255887) (lf 3154255887)) (node (lf 11879702701) (lf 8855401024664405458996) (lf 11879702701) (lf 11879702701)) (node (lf 14027432081) (lf 124807723647036) (lf 14027432081) (lf 14027432081)) (node (lf 811059) (lf 999903581887250468) (lf 811059) (lf 811059))) (node (node (lf 10268893333) (lf 117656670634070) (lf 10268893333) (lf 10268893333)) (node (lf 16577257623) (lf 963882478497087564) (lf 16577257623) (lf 16577257623)) (node (lf 103972048137830297584074776) (lf 8560081960708442816524) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 25636487230) (lf 13153894460) (lf 25636487230) (lf 25636487230))) (node (node (lf 11208532131) (lf 1135039056419192944) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 1135030259722158176) (lf 1597507) (lf 1597507)) (node (lf 811075) (lf 82473304375316) (lf 811075) (lf 811075)) (lf 3473723))) (node (node (node (lf 1630343) (lf 3391869) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 7896125293534955274286) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 1022418281220735008) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980517101) (lf 6789140497428692369440) (lf 16980517101) (lf 16980517101))) (node (node (lf 10805715087) (lf 1035926877187244037) (lf 10805715087) (lf 10805715087)) (node (lf 3959840803) (lf 1135006070466183220) (lf 3959840803) (lf 3959840803)) (node (lf 6107619411) (lf 1022431477776384068) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 14765293604) (lf 1728691) (lf 1728691))) (node (node (lf 14698111123) (lf 119854821228551) (lf 14698111123) (lf 14698111123)) (node (lf 12416622745) (lf 8855473095452583051340) (lf 12416622745) (lf 12416622745)) (node (lf 122610379350171) (lf 7969660050658608447502) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195149) (lf 118760007204926) (lf 3195149) (lf 3195149))) (node (node (lf 810740302977712260) (lf 8043591158634331406380) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 112163609419908) (lf 1022413881831981068) (lf 112163609419908) (lf 112163609419908)) (node (lf 131407277777063) (lf 96766955749396) (lf 131407277777063) (lf 131407277777063)) (lf 3490125))) (node (node (node (lf 1646725) (lf 783720902222528556) (lf 1646725) (lf 1646725)) (node (lf 34637770711055) (lf 1008901980754280494) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854107422429315212) (lf 1022431475628900388) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958119) (lf 120957016965152) (lf 1958119) (lf 1958119))) (node (node (lf 10403094675) (lf 1035930177802911802) (lf 10403094675) (lf 10403094675)) (node (lf 33538661834773) (lf 8265105217603160948794) (lf 33538661834773) (lf 33538661834773)) (node (lf 1531287650886516756) (lf 1044959922616074328) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 991351) (lf 7969822198936891752496) (lf 991351) (lf 991351))) (node (node (lf 87971266199692) (lf 1135030259721961477) (lf 87971266199692) (lf 87971266199692)) (node (lf 105015911211163) (lf 1080981565830103126) (lf 105015911211163) (lf 105015911211163)) (node (lf 16980386013) (lf 6493974567954688507918) (lf 16980386013) (lf 16980386013)) (node (lf 3326231) (lf 14765654096) (lf 3326231) (lf 3326231))) (node (node (lf 2751782949) (lf 7896125292435443646508) (lf 2751782949) (lf 2751782949)) (node (lf 8486466154191170060422) (lf 1022425976594284558) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642313) (lf 7010456384819777716246) (lf 66528037642313) (lf 66528037642313)) (lf 3391835)))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 1008900882584829996) (lf 1400875) (lf 1400875)) (node (lf 15638077641) (lf 16845537300) (lf 15638077641) (lf 15638077641)) (node (lf 614443) (lf 990906277297782806) (lf 614443) (lf 614443))) (node (node (lf 7453250302387237781643) (lf 810743599364210734) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781442908838841073806) (lf 8855274923874838855732) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1712209) (lf 124809469362224) (lf 1712209) (lf 1712209)) (node (lf 1085498367919587504) (lf 96768029491236) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 963853893275631750) (lf 1080976069681348684) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1098977826827436180) (lf 1135009369001066554) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798002144061472918) (lf 82472767504396) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1711436585663037500) (lf 990896383974686776) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 6509830169) (lf 126451891093509) (lf 6509830169) (lf 6509830169)) (node (lf 1564847) (lf 1080983765390327898) (lf 1564847) (lf 1564847)) (node (lf 123709890961617) (lf 107761669537806) (lf 123709890961617) (lf 123709890961617)) (lf 3309873))) (node (node (node (lf 1155205) (lf 3506547) (lf 1155205) (lf 1155205)) (node (lf 33538124898341) (lf 8855247898978539700270) (lf 33538124898341) (lf 33538124898341)) (node (lf 14698504387) (lf 124804905009178) (lf 14698504387) (lf 14698504387)) (node (lf 9224444023323630321834) (lf 96767358402586) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1187857) (lf 95665565057031) (lf 1187857) (lf 1187857)) (node (lf 16174686383) (lf 981883681524891700) (lf 16174686383) (lf 16174686383)) (node (lf 16174948497) (lf 127558583386172) (lf 16174948497) (lf 16174948497)) (node (lf 2056437) (lf 990899681167441956) (lf 2056437) (lf 2056437))) (node (node (lf 10805780629) (lf 1135024762902249558) (lf 10805780629) (lf 10805780629)) (node (lf 1107986675349635222) (lf 8486484170782192386124) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1008925627905540248) (lf 7969849200743446724620) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3227907) (lf 120960775290940) (lf 3227907) (lf 3227907))) (node (node (lf 8338730055520019054755) (lf 138547391594616) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 131949449314404) (lf 14161584323) (lf 14161584323)) (node (lf 1859747) (lf 6789122476433113088020) (lf 1859747) (lf 1859747)) (lf 3309885))) (node (node (node (lf 598033) (lf 3506557) (lf 598033) (lf 598033)) (node (lf 792728653582860428) (lf 8855355985369596788782) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130306155323589) (lf 1022435873407041568) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484269) (lf 91270202834976) (lf 16980484269) (lf 16980484269))) (node (node (lf 14026940557) (lf 1080962875676033076) (lf 14026940557) (lf 14026940557)) (node (lf 12148170915) (lf 1080962874669400116) (lf 12148170915) (lf 12148170915)) (node (lf 14430134419) (lf 1022435875957178438) (lf 14430134419) (lf 14430134419)) (node (lf 8121131109) (lf 8560081975002093977638) (lf 8121131109) (lf 8121131109))) (node (node (lf 120409073868939) (lf 1135026961187028999) (lf 120409073868939) (lf 120409073868939)) (node (lf 12416622745) (lf 9298239989218691383372) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029675162) (lf 6789077437138304417806) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162383) (lf 127556100358206) (lf 3162383) (lf 3162383))) (node (node (lf 56628003282983) (lf 8855247897879028072492) (lf 56628003282983) (lf 56628003282983)) (node (lf 12027664485213765386246) (lf 1022435872064864268) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9076870068535266394278) (lf 120956211658772) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342673))) (node (node (node (lf 1384601) (lf 837764097616855084) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122137102) (lf 1035923578652753966) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14966988999) (lf 1022413883576811558) (lf 14966988999) (lf 14966988999)) (node (lf 62129856913489) (lf 104464342564896) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013723795) (lf 1080966172666970119) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 963872582892437562) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104419557713788950) (lf 15235530972) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 974935) (lf 1044931877553012784) (lf 974935) (lf 974935))) (node (node (lf 120957017686156) (lf 126452763508836) (lf 120957017686156) (lf 120957017686156)) (node (lf 1126002723126591642) (lf 9298194958719975735382) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101321435) (lf 999887087736193038) (lf 15101321435) (lf 15101321435)) (node (lf 3244321) (lf 14765719640) (lf 3244321) (lf 3244321))) (node (node (lf 3288670245) (lf 8855355984270085161004) (lf 3288670245) (lf 3288670245)) (node (lf 5973286983) (lf 124809469083662) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404873) (lf 6789122477532624715798) (lf 132506789404873) (lf 132506789404873)) (lf 3539291))))) (node (node (node (node (node (lf 155653) (lf 3473761) (lf 155653) (lf 155653)) (node (lf 7046897705) (lf 8855401020266358947884) (lf 7046897705) (lf 7046897705)) (node (lf 5973352521) (lf 1022407285298987028) (lf 5973352521) (lf 5973352521)) (node (lf 128108541313192) (lf 90170020102166) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1812045835) (lf 94566926286892) (lf 1812045835) (lf 1812045835)) (node (lf 97318524477583) (lf 1035923579860729902) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966939847) (lf 1022435873809694758) (lf 14966939847) (lf 14966939847)) (node (lf 13577312605488510992432) (lf 7969930276531855818784) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1220629) (lf 1135009369605242938) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 8855419042361449857082) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881943) (lf 1859806) (lf 122610110881943) (lf 122610110881943)) (node (lf 66528440295481) (lf 8560172052492199690288) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 4228128791) (lf 131950455947364) (lf 4228128791) (lf 4228128791)) (node (lf 68723570810925) (lf 8486511200076538052698) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332287299617) (lf 91268994875406) (lf 53332287299617) (lf 53332287299617)) (lf 3260709))) (node (node (node (lf 1204363) (lf 3506539) (lf 1204363) (lf 1204363)) (node (lf 11611234467) (lf 1135001672419672108) (lf 11611234467) (lf 11611234467)) (node (lf 6107537483) (lf 1022425977131155478) (lf 6107537483) (lf 6107537483)) (node (lf 1941707) (lf 1044956069896192022) (lf 1941707) (lf 1941707))) (node (node (lf 11610988683) (lf 837765197262700590) (lf 11610988683) (lf 11610988683)) (node (lf 62125695688749) (lf 8265060178308352278580) (lf 62125695688749) (lf 62125695688749)) (node (lf 12396644407632368042000) (lf 1022424879901212728) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 974965) (lf 855774093315112996) (lf 974965) (lf 974965))) (node (node (lf 5972893719) (lf 1135019265344110668) (lf 5972893719) (lf 5972893719)) (node (lf 12416508055) (lf 9298239979323086733370) (lf 12416508055) (lf 12416508055)) (node (lf 66526963769431) (lf 7231862344203410636812) (lf 66526963769431) (lf 66526963769431)) (node (lf 139105000128748) (lf 14765457464) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1319057) (lf 1135033558256893959) (lf 1319057) (lf 1319057)) (node (lf 12416589985) (lf 123153356193888) (lf 12416589985) (lf 12416589985)) (node (lf 8302034753247350751392) (lf 990910674807488526) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3211577))) (node (node (node (lf 122887) (lf 3424633) (lf 122887) (lf 122887)) (node (lf 90673421238059478307651620) (lf 8043618181331607306286) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 42336231399437) (lf 1044959918455324698) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194605) (lf 104463939911706) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214731789) (lf 918833285130780677) (lf 2214731789) (lf 2214731789)) (node (lf 16174686377) (lf 1008905279289163828) (lf 16174686377) (lf 16174686377)) (node (lf 132505178579089) (lf 1022431477373730878) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023651) (lf 7969930278730879074340) (lf 2023651) (lf 2023651))) (node (node (lf 14564139161) (lf 1035947767908483077) (lf 14564139161) (lf 14564139161)) (node (lf 66524279119897) (lf 8855446073854818779212) (lf 66524279119897) (lf 66524279119897)) (node (lf 1794139) (lf 114358605185036) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 15570108476) (lf 3178761) (lf 3178761))) (node (node (lf 55528894341157) (lf 8264925065921484406828) (lf 55528894341157) (lf 55528894341157)) (node (lf 6778560579) (lf 1135033558257041510) (lf 6778560579) (lf 6778560579)) (node (lf 107598678076771388835266596) (lf 7674584206371291693076) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227975))) (node (node (node (lf 1187975) (lf 3441023) (lf 1187975) (lf 1187975)) (node (lf 1062946280693858444) (lf 963865985822670894) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121509793800333) (lf 16845635616) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584210991) (lf 96767761055776) (lf 7584210991) (lf 7584210991))) (node (node (lf 1204243) (lf 1135006070465789959) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 8265060181606887161914) (lf 12550824099) (lf 12550824099)) (node (lf 5570600981) (lf 124809335406672) (lf 5570600981) (lf 5570600981)) (node (lf 8389566517) (lf 104464745218086) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403094669) (lf 123154362826848) (lf 10403094669) (lf 10403094669)) (node (lf 33539064487979) (lf 981902374564741206) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218715) (lf 82472901722126) (lf 139103322218715) (lf 139103322218715)) (node (lf 3277077) (lf 14899773508) (lf 3277077) (lf 3277077))) (node (node (lf 15503532199) (lf 8043618180232095678508) (lf 15503532199) (lf 15503532199)) (node (lf 14430052551) (lf 1022398488803180558) (lf 14430052551) (lf 14430052551)) (node (lf 66527500755045) (lf 118757188632596) (lf 66527500755045) (lf 66527500755045)) (lf 3490133)))) (node (node (node (node (lf 155659) (lf 3391845) (lf 155659) (lf 155659)) (node (lf 15637749927) (lf 981879283478380588) (lf 15637749927) (lf 15637749927)) (node (lf 14027399367) (lf 124804502355988) (lf 14027399367) (lf 14027399367)) (node (lf 893003) (lf 990893083158052886) (lf 893003) (lf 893003))) (node (node (lf 11476770955) (lf 1080958477495304236) (lf 11476770955) (lf 11476770955)) (node (lf 131403519221903) (lf 1135002771931463726) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040845455) (lf 1022418282294476848) (lf 16040845455) (lf 16040845455)) (node (lf 132507192074417) (lf 14765260832) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 810731505810817156) (lf 981896878013235276) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025317) (lf 8486511182484352008250) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976533143) (lf 6493893502061884063756) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872496543863466033208) (lf 114361021104176) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 4228079631) (lf 138546787418117) (lf 4228079631) (lf 4228079631)) (node (lf 1564735) (lf 1035947767908565082) (lf 1564735) (lf 1564735)) (node (lf 1585320401054597152) (lf 101164599672846) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3309863))) (node (node (node (lf 1597587) (lf 3441009) (lf 1597587) (lf 1597587)) (node (lf 12550791339) (lf 1080958476622889004) (lf 12550791339) (lf 12550791339)) (node (lf 1679563) (lf 124809469149206) (lf 1679563) (lf 1679563)) (node (lf 1958091) (lf 6789122479731647971354) (lf 1958091) (lf 1958091))) (node (node (lf 13758734477) (lf 1008901983103090734) (lf 13758734477) (lf 13758734477)) (node (lf 11215841098488869093392) (lf 9298077846437966217268) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027432137) (lf 1044959920468590648) (lf 14027432137) (lf 14027432137)) (node (lf 974931) (lf 11006345252) (lf 974931) (lf 974931))) (node (node (lf 3825475609) (lf 1035945570965700694) (lf 3825475609) (lf 3825475609)) (node (lf 12819161239) (lf 963882477154910284) (lf 12819161239) (lf 12819161239)) (node (lf 8120901705) (lf 999889286625263628) (lf 8120901705) (lf 8120901705)) (node (lf 25636552814) (lf 1044939574134423612) (lf 25636552814) (lf 25636552814))) (node (node (lf 2617548835) (lf 131949449314311) (lf 2617548835) (lf 2617548835)) (node (lf 12752126112) (lf 9298194964217533874272) (lf 12752126112) (lf 12752126112)) (node (lf 1013430876934635680) (lf 14765113358) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3359035))) (node (node (node (lf 1171591) (lf 3187075) (lf 1171591) (lf 1171591)) (node (lf 97318390292645) (lf 8855274920576303972398) (lf 97318390292645) (lf 97318390292645)) (node (lf 12248998395249496195084) (lf 1022408385615937568) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8389501005) (lf 14765211674) (lf 8389501005) (lf 8389501005))) (node (node (lf 5436088337) (lf 981883683739484212) (lf 5436088337) (lf 5436088337)) (node (lf 3959857203) (lf 1035926877187637300) (lf 3959857203) (lf 3959857203)) (node (lf 1728595) (lf 124809469476926) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 999917875538624548) (lf 2056371) (lf 2056371))) (node (node (lf 3959644171) (lf 1080983766396960858) (lf 3959644171) (lf 3959644171)) (node (lf 11511308765289616048152) (lf 1080976068271964236) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1558295504352788506) (lf 14765096972) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293449) (lf 114361960628286) (lf 3293449) (lf 3293449))) (node (node (lf 99517413531813) (lf 9297942734051098345516) (lf 99517413531813) (lf 99517413531813)) (node (lf 918844288368394372) (lf 1022405085738827788) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563847118798918) (lf 90169885884436) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375437))) (node (node (node (lf 1187973) (lf 126452897726469) (lf 1187973) (lf 1187973)) (node (lf 26941189316623) (lf 8855419035764380090414) (lf 26941189316623) (lf 26941189316623)) (node (lf 8117504253868195217548) (lf 124805576097828) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175194343) (lf 8560118000500578123808) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812127763) (lf 1008908580038639674) (lf 1812127763) (lf 1812127763)) (node (lf 31339638579237) (lf 918836586618650682) (lf 31339638579237) (lf 31339638579237)) (node (lf 1531287650886631444) (lf 16846028880) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 16980549813) (lf 14899527718) (lf 16980549813) (lf 16980549813))) (node (node (lf 14832378005) (lf 1080987064931844192) (lf 14832378005) (lf 14832378005)) (node (lf 11584834534455803985946) (lf 1008923972329013334) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 16980353243) (lf 990876589946519566) (lf 16980353243) (lf 16980353243)) (node (lf 3227927) (lf 990910679236673616) (lf 3227927) (lf 3227927))) (node (node (lf 15503581351) (lf 8855274919476792344620) (lf 15503581351) (lf 15503581351)) (node (lf 15503777987) (lf 1022407284896333838) (lf 15503777987) (lf 15503777987)) (node (lf 66528037642341) (lf 127553281785876) (lf 66528037642341) (lf 66528037642341)) (lf 3490135)))) (node (node (node (node (lf 548883) (lf 3408231) (lf 548883) (lf 548883)) (node (lf 12416589993) (lf 9298140892434703007788) (lf 12416589993) (lf 12416589993)) (node (lf 14564270277) (lf 1022435872601735188) (lf 14564270277) (lf 14564270277)) (node (lf 909355) (lf 999903580947726358) (lf 909355) (lf 909355))) (node (node (lf 13624270987) (lf 1135001673023848492) (lf 13624270987) (lf 13624270987)) (node (lf 131404458745999) (lf 8264979113515059462196) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071978771065159822) (lf 1022431476434206768) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 132507057660081) (lf 6789194542823244169252) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10256777027746147745798) (lf 1035940071326973957) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1098979476296319140) (lf 1035930175722520634) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8191327264458147414166) (lf 666609714691473420) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056379) (lf 127555160834096) (lf 2056379) (lf 2056379))) (node (node (lf 1288063580436086798) (lf 1080990361923141637) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 516143) (lf 8855473103149164445786) (lf 516143) (lf 516143)) (node (lf 123710025179345) (lf 104463134605326) (lf 123710025179345) (lf 123710025179345)) (lf 3457327))) (node (node (node (lf 172037) (lf 3391859) (lf 172037) (lf 172037)) (node (lf 6862972516324592599178) (lf 7527082325669036064814) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663171) (lf 1022405086678351898) (lf 1663171) (lf 1663171)) (node (lf 2056395) (lf 87971265249306) (lf 2056395) (lf 2056395))) (node (node (lf 3154239499) (lf 1080959577006932014) (lf 3154239499) (lf 3154239499)) (node (lf 132503030849709) (lf 963869284357554228) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101206729) (lf 124808529051708) (lf 15101206729) (lf 15101206729)) (node (lf 679987) (lf 8560145024297365651492) (lf 679987) (lf 679987))) (node (node (lf 10805780631) (lf 117656804851798) (lf 10805780631) (lf 10805780631)) (node (lf 855785096216887446) (lf 9298122895628379537484) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 123709622509769) (lf 96766418878476) (lf 123709622509769) (lf 123709622509769)) (node (lf 210014640652350) (lf 13288128572) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 11476967587) (lf 1135039055815114759) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 1080990361923141732) (lf 4765294659) (lf 4765294659)) (node (lf 811043) (lf 7969687075554907602964) (lf 811043) (lf 811043)) (lf 3506491))) (node (node (node (lf 335877) (lf 3416479) (lf 335877) (lf 335877)) (node (lf 130304007577765) (lf 8043699246124900122670) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713566560397) (lf 124805307662368) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177933) (lf 738678303845810208) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879456911) (lf 1035926879268028468) (lf 11879456911) (lf 11879456911)) (node (lf 3959840787) (lf 8855473082258443518004) (lf 3959840787) (lf 3959840787)) (node (lf 6107586627) (lf 1044959921273897028) (lf 6107586627) (lf 6107586627)) (node (lf 9224480056518695862450) (lf 14899511332) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12550627467) (lf 119855828107354) (lf 12550627467) (lf 12550627467)) (node (lf 1515689) (lf 1035940072535146572) (lf 1515689) (lf 1515689)) (node (lf 122610245066907) (lf 81373390077966) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 1044956072580546622) (lf 3244301) (lf 3244301))) (node (node (lf 810742502000967812) (lf 8264952087519248678956) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1630279) (lf 1022418279878557708) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 7010591491709087449108) (lf 128108608413863) (lf 128108608413863)) (lf 3211601))) (node (node (node (lf 1253521) (lf 810742494416699397) (lf 1253521) (lf 1253521)) (node (lf 61026049777679) (lf 8855446057362144362542) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898083468) (lf 1022435873675477028) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911023) (lf 10737909792) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 1035930177937129530) (lf 12013707411) (lf 12013707411)) (node (lf 29140480991253) (lf 963872581550260282) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 14496325720) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 8560118009296671146032) (lf 8121147495) (lf 8121147495))) (node (node (lf 120957017735316) (lf 1135030259721961479) (lf 120957017735316) (lf 120957017735316)) (node (lf 1126004372998078634) (lf 117655798054998) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16980353229) (lf 6789122473134578204686) (lf 16980353229) (lf 16980353229)) (node (lf 3490079) (lf 1044957173300133968) (lf 3490079) (lf 3490079))) (node (node (lf 3288670247) (lf 8043699245025388494892) (lf 3288670247) (lf 3288670247)) (node (lf 1646665) (lf 1022431474152505358) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 990876590483390486) (lf 66528037642281) (lf 66528037642281)) (lf 3440987)))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 9298167914032467279916) (lf 3154485291) (lf 3154485291)) (node (lf 15638143177) (lf 1022401787874983958) (lf 15638143177) (lf 15638143177)) (node (lf 13355938164704931299370) (lf 114359276273686) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 1155085) (lf 810743599498428462) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651726) (lf 837768494790950964) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843418185) (lf 1044959919931719728) (lf 62127843418185) (lf 62127843418185)) (node (lf 8892402629997261095088) (lf 828752495416639524) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1253401) (lf 1080976069815566412) (lf 1253401) (lf 1253401)) (node (lf 1098979476296204436) (lf 8855473085556978401338) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9076798001593970114710) (lf 84671790792716) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 208915598835772) (lf 104465953177656) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 6509830161) (lf 126452763656294) (lf 6509830161) (lf 6509830161)) (node (lf 12819325103) (lf 9298239996915272777818) (lf 12819325103) (lf 12819325103)) (node (lf 123709890961569) (lf 8560181040999756775438) (lf 123709890961569) (lf 123709890961569)) (lf 3424565))) (node (node (node (lf 1220741) (lf 3539315) (lf 1220741) (lf 1220741)) (node (lf 33538393350181) (lf 810743598491795502) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698504331) (lf 1022431474957811738) (lf 14698504331) (lf 14698504331)) (node (lf 1941613) (lf 101165404979226) (lf 1941613) (lf 1941613))) (node (node (lf 1140973581) (lf 95666572296238) (lf 1140973581) (lf 1140973581)) (node (lf 11879686313) (lf 8486484157588052852788) (lf 11879686313) (lf 11879686313)) (node (lf 123709085556937) (lf 811068) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007267) (lf 999906880422182948) (lf 2007267) (lf 2007267))) (node (node (lf 12416393365) (lf 1008926172224684122) (lf 12416393365) (lf 12416393365)) (node (lf 1107989974287171734) (lf 8855419052257054507084) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 123159866687640) (lf 104463000387596) (lf 123159866687640) (lf 123159866687640)) (node (lf 3293443) (lf 14496235580) (lf 3293443) (lf 3293443))) (node (node (lf 1351717) (lf 138546787581959) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 1135039055815114852) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 720657308266528788) (lf 57731139018789) (lf 57731139018789)) (lf 3350935))) (node (node (node (lf 335897) (lf 3539325) (lf 335897) (lf 335897)) (node (lf 1062946280693907620) (lf 918829989548884014) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912724033677) (lf 124809335013408) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906480301) (lf 6789194540624220913696) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879587985) (lf 98964972961844) (lf 11879587985) (lf 11879587985)) (node (lf 12148170899) (lf 9298239976024551850036) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 124809469542470) (lf 14698569923) (lf 14698569923)) (node (lf 991349) (lf 96768163708966) (lf 991349) (lf 991349))) (node (node (lf 981886983751221386) (lf 1135026961925505114) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1531963) (lf 1135019264605880396) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 7010438366023221690382) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244303) (lf 990910678431367236) (lf 3244303) (lf 3244303))) (node (node (lf 56628003266595) (lf 810742498980167724) (lf 56628003266595) (lf 56628003266595)) (node (lf 12027736542807803314182) (lf 124809469067276) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8781695141208057757862) (lf 1044916484390223892) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3375445))) (node (node (node (lf 1646745) (lf 837764092583575559) (lf 1646745) (lf 1646745)) (node (lf 91277957943849737030778894) (lf 1080959575597547566) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027382927) (lf 1022418281623388198) (lf 14027382927) (lf 14027382927)) (node (lf 62129856913457) (lf 7674728328156437577760) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161207443) (lf 1080966174210916410) (lf 14161207443) (lf 14161207443)) (node (lf 33538661720085) (lf 9298122885732774887482) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104419007622332438) (lf 127558584336488) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7986798679) (lf 11811651632) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214813719) (lf 126452897726564) (lf 2214813719) (lf 2214813719)) (node (lf 9224227823600260169882) (lf 1080981566367072342) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101321431) (lf 8560009904213916385294) (lf 15101321431) (lf 15101321431)) (node (lf 3277089) (lf 14899937368) (lf 3277089) (lf 3277089))) (node (node (lf 3825541157) (lf 918828890037256236) (lf 3825541157) (lf 3825541157)) (node (lf 7047028807) (lf 1044959917650018318) (lf 7047028807) (lf 7047028807)) (node (lf 132506789404841) (lf 7010483406417541988374) (lf 132506789404841) (lf 132506789404841)) (lf 3318163))))) (node (node (node (node (node (lf 548869) (lf 3490145) (lf 548869) (lf 548869)) (node (lf 11342766245) (lf 963864886311043116) (lf 11342766245) (lf 11342766245)) (node (lf 7047094345) (lf 1022408384810631188) (lf 7047094345) (lf 7047094345)) (node (lf 1080992019110232232) (lf 7969741119849947774998) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5033385995) (lf 94567060504620) (lf 5033385995) (lf 5033385995)) (node (lf 131403519221927) (lf 9298194936729743179822) (lf 131403519221927) (lf 131403519221927)) (node (lf 14966939791) (lf 1044959919260631078) (lf 14966939791) (lf 14966939791)) (node (lf 13577312605488510795824) (lf 114359947362336) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10182836929063844724740) (lf 1135009369000722439) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973740181) (lf 981886981401952314) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441649815) (lf 2056414) (lf 119311441649815) (lf 119311441649815)) (node (lf 66527500640313) (lf 107763951239216) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 4228128783) (lf 8926462052) (lf 4228128783) (lf 4228128783)) (node (lf 1423171021246464044) (lf 8855446081551400173658) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 193520556769360) (lf 96766553096206) (lf 193520556769360) (lf 193520556769360)) (lf 3309861))) (node (node (node (lf 1335435) (lf 3285391) (lf 1335435) (lf 1335435)) (node (lf 12550774955) (lf 8855473077860397006892) (lf 12550774955) (lf 12550774955)) (node (lf 5167996939) (lf 1022431474689376278) (lf 5167996939) (lf 5167996939)) (node (lf 1941675) (lf 14765178902) (lf 1941675) (lf 1941675))) (node (node (lf 13758472331) (lf 918829990421299246) (lf 13758472331) (lf 13758472331)) (node (lf 62125695688745) (lf 8486421107193269551156) (lf 62125695688745) (lf 62125695688745)) (node (lf 12396716465226405969936) (lf 1022425979412856888) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 958547) (lf 882795691481989156) (lf 958547) (lf 958547))) (node (node (lf 2214797333) (lf 981902375571374166) (lf 2214797333) (lf 2214797333)) (node (lf 16577405079) (lf 1135009369001230394) (lf 16577405079) (lf 16577405079)) (node (lf 6510288969) (lf 7674584201973245181964) (lf 6510288969) (lf 6510288969)) (node (lf 139105000128732) (lf 14899675192) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1843361) (lf 1135033558995271782) (lf 1843361) (lf 1843361)) (node (lf 104465954111648) (lf 1135030259721994336) (lf 104465954111648) (lf 104465954111648)) (node (lf 1013431976714764448) (lf 118756785979406) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3227961))) (node (node (node (lf 188423) (lf 3449251) (lf 188423) (lf 188423)) (node (lf 90673421184014633310388236) (lf 8264979110216524578862) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 59928820162629) (lf 15234973722) (lf 59928820162629) (lf 59928820162629)) (node (lf 8389501029) (lf 114359544709146) (lf 8389501029) (lf 8389501029))) (node (node (lf 3288473613) (lf 918833288956182580) (lf 3288473613) (lf 3288473613)) (node (lf 16174686353) (lf 8855446060660679245876) (lf 16174686353) (lf 16174686353)) (node (lf 132506252353737) (lf 972881979761164350) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023635) (lf 990906278237306916) (lf 2023635) (lf 2023635))) (node (node (lf 7969822190145161576596) (lf 1035947769988956250) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1405154423310975000) (lf 1008918474770874444) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 190221619183690) (lf 990910674673270796) (lf 190221619183690) (lf 190221619183690)) (node (lf 3211529) (lf 107764890763326) (lf 3211529) (lf 3211529))) (node (node (lf 88253503491431971867082756) (lf 783720899873718316) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6778626117) (lf 1135039055815180400) (lf 6778626117) (lf 6778626117)) (node (lf 1892455) (lf 990882087907393556) (lf 1892455) (lf 1892455)) (lf 3260743))) (node (node (node (lf 1253511) (lf 3473791) (lf 1253511) (lf 1253511)) (node (lf 1433647) (lf 9298122879135705120814) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 1022408385884373028) (lf 130305886822541) (lf 130305886822541)) (node (lf 909415) (lf 828750296393383968) (lf 909415) (lf 909415))) (node (node (lf 1543675923) (lf 918836587491065914) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 918836585276473402) (lf 12550824083) (lf 12550824083)) (node (lf 5973254165) (lf 124809469624400) (lf 5973254165) (lf 5973254165)) (node (lf 958565) (lf 990906278371524646) (lf 958565) (lf 958565))) (node (node (lf 14832328853) (lf 1035951068523839584) (lf 14832328853) (lf 14832328853)) (node (lf 33539064487963) (lf 9298140915524447191126) (lf 33539064487963) (lf 33539064487963)) (node (lf 15101305051) (lf 5903651735997144842254) (lf 15101305051) (lf 15101305051)) (node (lf 3293461) (lf 990906280519008326) (lf 3293461) (lf 3293461))) (node (node (lf 11745419427) (lf 8264979109117012951084) (lf 11745419427) (lf 11745419427)) (node (lf 15503794375) (lf 1022399588314824718) (lf 15503794375) (lf 15503794375)) (node (lf 57731273498697) (lf 122060555845652) (lf 57731273498697) (lf 57731273498697)) (lf 3539285)))) (node (node (node (node (lf 286731) (lf 3424613) (lf 286731) (lf 286731)) (node (lf 11879653541) (lf 8486484153190006341676) (lf 11879653541) (lf 11879653541)) (node (lf 14564270279) (lf 855765299705135124) (lf 14564270279) (lf 14564270279)) (node (lf 892971) (lf 101165136543766) (lf 892971) (lf 892971))) (node (node (lf 13624254603) (lf 1080958477629521964) (lf 13624254603) (lf 13624254603)) (node (lf 105015105904807) (lf 7527109350565335220276) (lf 105015105904807) (lf 105015105904807)) (node (lf 1071978771065159878) (lf 96763667513392) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 132507191877809) (lf 14899478560) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1237015) (lf 1008918475777507404) (lf 1237015) (lf 1237015)) (node (lf 134702591025301) (lf 8855446063959214129210) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804653068439) (lf 78074720927756) (lf 135804653068439) (lf 135804653068439)) (node (lf 113643491687329514818043960) (lf 118759067680816) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 4228046863) (lf 138547391594596) (lf 4228046863) (lf 4228046863)) (node (lf 4228341807) (lf 1080983764853358682) (lf 4228341807) (lf 4228341807)) (node (lf 123710025212121) (lf 855761998687207438) (lf 123710025212121) (lf 123710025212121)) (lf 3440941))) (node (node (node (lf 1597603) (lf 3457393) (lf 1597603) (lf 1597603)) (node (lf 11745452171) (lf 9298239971626505338924) (lf 11745452171) (lf 11745452171)) (node (lf 13758980291) (lf 1044959918186889238) (lf 13758980291) (lf 13758980291)) (node (lf 1958059) (lf 7010483408616565243930) (lf 1958059) (lf 1958059))) (node (node (lf 7527046280383705464964) (lf 95666437914670) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11216124826914795094032) (lf 8265105214304626065460) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 15101206733) (lf 15235219512) (lf 15101206733) (lf 15101206733)) (node (lf 974899) (lf 7231979450987862016036) (lf 974899) (lf 974899))) (node (node (lf 5972959257) (lf 1035945571099918422) (lf 5972959257) (lf 5972959257)) (node (lf 16577454247) (lf 8486466156383682871372) (lf 16577454247) (lf 16577454247)) (node (lf 8120901657) (lf 90169349013516) (lf 8120901657) (lf 8120901657)) (node (lf 210014640652350) (lf 12751192124) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 3422855203) (lf 131950456012912) (lf 3422855203) (lf 3422855203)) (node (lf 104465954111648) (lf 1080987063925211232) (lf 104465954111648) (lf 104465954111648)) (node (lf 827491) (lf 14899331086) (lf 827491) (lf 827491)) (lf 3391803))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 837765196256067630) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124496039062568972) (lf 1022413883174158368) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389500973) (lf 14899429402) (lf 8389500973) (lf 8389500973))) (node (node (lf 5436219409) (lf 1008905279020367879) (lf 5436219409) (lf 5436219409)) (node (lf 3557187619) (lf 1080962874132430900) (lf 3557187619) (lf 3557187619)) (node (lf 712787) (lf 1044959920871243838) (lf 712787) (lf 712787)) (node (lf 1859795) (lf 118758262374436) (lf 1859795) (lf 1859795))) (node (node (lf 6107389979) (lf 119854821228549) (lf 6107389979) (lf 6107389979)) (node (lf 1515701) (lf 112158239916108) (lf 1515701) (lf 1515701)) (node (lf 1558295504352788506) (lf 14899314700) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326217) (lf 990910678028714046) (lf 3326217) (lf 3326217))) (node (node (lf 6641602578041397330052) (lf 6862999537914772619308) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 109964384813188) (lf 1022407284762116108) (lf 109964384813188) (lf 109964384813188)) (node (lf 108203214782563847118798886) (lf 91269397528596) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440973))) (node (node (node (lf 1253509) (lf 138547525812229) (lf 1253509) (lf 1253509)) (node (lf 34637904994319) (lf 981880384332185646) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707800064226900869260) (lf 1022421580024102948) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1974511) (lf 101165807632416) (lf 1974511) (lf 1974511))) (node (node (lf 3422773267) (lf 1008908580172857402) (lf 3422773267) (lf 3422773267)) (node (lf 31339638579221) (lf 9298077849736501100602) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544308436063285182484) (lf 124809335472216) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 16913440948) (lf 127554489745446) (lf 16913440948) (lf 16913440948))) (node (node (lf 14832377997) (lf 123154228772960) (lf 14832377997) (lf 14832377997)) (node (lf 11584825526706189451290) (lf 9298167937122211463254) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 139103322218701) (lf 999883789201260558) (lf 139103322218701) (lf 139103322218701)) (node (lf 3277079) (lf 118761215164496) (lf 3277079) (lf 3277079))) (node (node (lf 8486285992611741450374) (lf 837764096744439852) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023044291) (lf 1022408384407977998) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500738633) (lf 5903651740395191353366) (lf 66527500738633) (lf 66527500738633)) (lf 3277145)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424615) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637815465) (lf 1008900881242652716) (lf 15637815465) (lf 15637815465)) (node (lf 15638012101) (lf 1044959918052671508) (lf 15638012101) (lf 15638012101)) (node (lf 811083) (lf 104463671476246) (lf 811083) (lf 811083))) (node (node (lf 11476885643) (lf 1135001672419213319) (lf 11476885643) (lf 11476885643)) (node (lf 7010555477762724118670) (lf 837768493448773684) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071978771065127054) (lf 1022435874480783408) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 132506789224625) (lf 7010555471708161441828) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14429659287) (lf 1035940073407561804) (lf 14429659287) (lf 14429659287)) (node (lf 1098979476296319124) (lf 1080966172667314234) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076798002144061571222) (lf 999880490532110348) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 855785088431390776) (lf 2072701) (lf 2072701))) (node (node (lf 1288063580033433614) (lf 1080990363332509798) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 1564859) (lf 1035947769116541018) (lf 1564859) (lf 1564859)) (node (lf 123710025179297) (lf 7305793436785970806798) (lf 123710025179297) (lf 123710025179297)) (lf 3211569))) (node (node (node (lf 303109) (lf 3424627) (lf 303109) (lf 303109)) (node (lf 1417261) (lf 8264952088618760306734) (lf 1417261) (lf 1417261)) (node (lf 1794251) (lf 1022407285701640218) (lf 1794251) (lf 1794251)) (node (lf 2056363) (lf 90170288537626) (lf 2056363) (lf 2056363))) (node (node (lf 9961448974183116652550) (lf 1080959577141149742) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11879702697) (lf 9298122882434240004148) (lf 11879702697) (lf 11879702697)) (node (lf 16174948553) (lf 118753900298300) (lf 16174948553) (lf 16174948553)) (node (lf 13651122103079349665842) (lf 104464611000356) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 12416393367) (lf 1135024762163740677) (lf 12416393367) (lf 12416393367)) (node (lf 1107989974287270054) (lf 8265123241897275113548) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 123709622509721) (lf 101164465455116) (lf 123709622509721) (lf 123709622509721)) (node (lf 3162371) (lf 120960238354492) (lf 3162371) (lf 3162371))) (node (node (lf 12013838499) (lf 1135039056553410672) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 126451891093604) (lf 13356277955) (lf 13356277955)) (node (lf 1892579) (lf 84672327663636) (lf 1892579) (lf 1892579)) (lf 3522875))) (node (node (node (lf 204817) (lf 3441021) (lf 204817) (lf 204817)) (node (lf 130304007577741) (lf 8265060175009817395246) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793849485) (lf 1022425977802244128) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177901) (lf 90170691190816) (lf 16175177901) (lf 16175177901))) (node (node (lf 14026940559) (lf 1080962875541815348) (lf 14026940559) (lf 14026940559)) (node (lf 1482931) (lf 1035926878395613236) (lf 1482931) (lf 1482931)) (node (lf 14698602707) (lf 15235317828) (lf 14698602707) (lf 14698602707)) (node (lf 2007157) (lf 127554355527716) (lf 2007157) (lf 2007157))) (node (node (lf 14698111115) (lf 1135026961187028997) (lf 14698111115) (lf 14698111115)) (node (lf 1515673) (lf 9298194953222417596492) (lf 1515673) (lf 1515673)) (node (lf 122610245001371) (lf 5682272792713718054926) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 14765506622) (lf 3260685) (lf 3260685))) (node (node (lf 810742502202318980) (lf 810742497637990444) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 56630687899719) (lf 124803965485068) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 101165002326036) (lf 131407143297191) (lf 131407143297191)) (lf 3244369))) (node (node (node (lf 1384593) (lf 810742499852582956) (lf 1384593) (lf 1384593)) (node (lf 91277957943850287122169894) (lf 1008901982096457774) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14966989003) (lf 1044959919126413348) (lf 14966989003) (lf 14966989003)) (node (lf 1958063) (lf 990896382364074016) (lf 1958063) (lf 1958063))) (node (node (lf 14161191059) (lf 1080966172666970117) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286629) (lf 8486466146488078221370) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106488855) (lf 15235481688) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147479) (lf 101166881374256) (lf 8121147479) (lf 8121147479))) (node (node (lf 120957017735308) (lf 1135030260460388448) (lf 120957017735308) (lf 120957017735308)) (node (lf 1126004372998078618) (lf 1135024762163855446) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1135030266232520908) (lf 7010483402019495477262) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3178785) (lf 14899871824) (lf 3178785) (lf 3178785))) (node (node (lf 3825541159) (lf 8265060173910305767468) (lf 3825541159) (lf 3825541159)) (node (lf 4899528773) (lf 1022435872199081998) (lf 4899528773) (lf 4899528773)) (node (lf 108807751456828358694338600) (lf 999883789738131478) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3473755)))) (node (node (node (node (lf 1204359) (lf 3359083) (lf 1204359) (lf 1204359)) (node (lf 3959791659) (lf 1035922479141126188) (lf 3959791659) (lf 3959791659)) (node (lf 8560262142083443769540) (lf 1022405086409916438) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958125) (lf 990910675344359446) (lf 1958125) (lf 1958125))) (node (node (lf 9887652990688889487364) (lf 837765192095219717) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781505959783715618958) (lf 9297996781644673400884) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192781) (lf 15235153968) (lf 62128917192781) (lf 62128917192781)) (node (lf 1085498367919390896) (lf 7010591500505180471332) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1677910037) (lf 112159112495180) (lf 1677910037) (lf 1677910037)) (node (lf 12416606359) (lf 1035930176930496570) (lf 12416606359) (lf 12416606359)) (node (lf 1777753) (lf 6493974566855176880140) (lf 1777753) (lf 1777753)) (node (lf 1711436585663037500) (lf 108863999754296) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1297089471455625232) (lf 126452897874022) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12819308721) (lf 1135026961187274842) (lf 12819308721) (lf 12819308721)) (node (lf 123709890896033) (lf 108861181181966) (lf 123709890896033) (lf 123709890896033)) (lf 3473717))) (node (node (node (lf 1351813) (lf 3252619) (lf 1351813) (lf 1351813)) (node (lf 26941055082509) (lf 9297969756748374245422) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 1022435873004388378) (lf 1679437) (lf 1679437)) (node (lf 7584194661) (lf 855768595756974106) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214731791) (lf 1135002772535476270) (lf 2214731791) (lf 2214731791)) (node (lf 11879686289) (lf 8855419039062914973748) (lf 11879686289) (lf 11879686289)) (node (lf 132505178579145) (lf 1859644) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007251) (lf 8560172045895129923620) (lf 2007251) (lf 2007251))) (node (node (lf 14563877013) (lf 1008926172358901850) (lf 14563877013) (lf 14563877013)) (node (lf 1107989973884518550) (lf 981896877006602316) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 119311374549144) (lf 7305793435686459179020) (lf 119311374549144) (lf 119311374549144)) (node (lf 3416479) (lf 14899970108) (lf 3416479) (lf 3416479))) (node (node (lf 55528357404707) (lf 138547525812344) (lf 55528357404707) (lf 55528357404707)) (node (lf 14161600707) (lf 138546787582052) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280644) (lf 87970862596116) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3547567))) (node (node (node (lf 598041) (lf 3359103) (lf 598041) (lf 598041)) (node (lf 8707655931444491223180) (lf 9298077843139431333934) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306960662733) (lf 124809469231136) (lf 130306960662733) (lf 130306960662733)) (node (lf 1957999) (lf 7969786161343779700768) (lf 1957999) (lf 1957999))) (node (node (lf 14027071633) (lf 98965107179572) (lf 14027071633) (lf 14027071633)) (node (lf 1532083) (lf 1135006070466347060) (lf 1532083) (lf 1532083)) (node (lf 14698569875) (lf 1044959921408114758) (lf 14698569875) (lf 14698569875)) (node (lf 8121131061) (lf 8560118003799113007142) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805797013) (lf 123152013983749) (lf 10805797013) (lf 10805797013)) (node (lf 34638710399027) (lf 8265123247394833252438) (lf 34638710399027) (lf 34638710399027)) (node (lf 9224362949183415074970) (lf 7305586271203111387150) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178773) (lf 118760409858116) (lf 3178773) (lf 3178773))) (node (node (lf 10846892702916925472774) (lf 9297969755648862617644) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 98531217821732469624815622) (lf 1044959917515800588) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870067985174806694) (lf 9932603412) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391829))) (node (node (node (lf 1646761) (lf 918828890909671468) (lf 1646761) (lf 1646761)) (node (lf 105015240155307) (lf 95665565499438) (lf 105015240155307) (lf 105015240155307)) (node (lf 16040845521) (lf 1022421580158320678) (lf 16040845521) (lf 16040845521)) (node (lf 62129856716849) (lf 7969876233336327274528) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013756563) (lf 102263507845178) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025198314593337380) (lf 8265123232001670463546) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441748119) (lf 1802339) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 7969849220534656024624) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214813711) (lf 131948912345093) (lf 2214813711) (lf 2214813711)) (node (lf 33539064504365) (lf 9298239994716249522262) (lf 33539064504365) (lf 33539064504365)) (node (lf 14967070935) (lf 87970459942926) (lf 14967070935) (lf 14967070935)) (node (lf 3178789) (lf 1818844) (lf 3178789) (lf 3178789))) (node (node (lf 7046766629) (lf 9298077842039919706156) (lf 7046766629) (lf 7046766629)) (node (lf 5436416069) (lf 15234875406) (lf 5436416069) (lf 5436416069)) (node (lf 131957033582792) (lf 990879889018322966) (lf 131957033582792) (lf 131957033582792)) (lf 3375457))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 90119) (lf 90119)) (node (lf 11879653543) (lf 9298122878036193493036) (lf 11879653543) (lf 11879653543)) (node (lf 7047159881) (lf 1022413882368851988) (lf 7047159881) (lf 7047159881)) (node (lf 131957033337000) (lf 91269531746326) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 9597722763) (lf 1035922479140667397) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155279) (lf 1080959576134516782) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040845511) (lf 15235072038) (lf 16040845511) (lf 16040845511)) (node (lf 13577312605488242360368) (lf 118757993938976) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12147925139) (lf 1135009369739460666) (lf 12147925139) (lf 12147925139)) (node (lf 99517816152213) (lf 9298140900131284402234) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976631447) (lf 15571116136) (lf 122609976631447) (lf 122609976631447)) (node (lf 13872496543863466164312) (lf 8560181059691454447664) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1812127759) (lf 8053882887) (lf 1812127759) (lf 1812127759)) (node (lf 1423205656064114740) (lf 1008926171352268890) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 193520556769312) (lf 7969822180245194080270) (lf 193520556769312) (lf 193520556769312)) (lf 3162407))) (node (node (node (lf 1597579) (lf 3375473) (lf 1597579) (lf 1597579)) (node (lf 11611234443) (lf 1035922480349102124) (lf 11611234443) (lf 11611234443)) (node (lf 6107521091) (lf 1022435872735952918) (lf 6107521091) (lf 6107521091)) (node (lf 1958115) (lf 14899396630) (lf 1958115) (lf 1958115))) (node (node (lf 11611021453) (lf 981880385204600878) (lf 11611021453) (lf 11611021453)) (node (lf 62125695688721) (lf 8855355988668131672116) (lf 62125695688721) (lf 62125695688721)) (node (lf 12396716473473078722576) (lf 1022431476971077688) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 958515) (lf 972867685371576356) (lf 958515) (lf 958515))) (node (node (lf 3825410069) (lf 117656670470230) (lf 3825410069) (lf 3825410069)) (node (lf 12819259543) (lf 8043744298613848326220) (lf 12819259543) (lf 12819259543)) (node (lf 8120967257) (lf 7969732107153134878732) (lf 8120967257) (lf 8120967257)) (node (lf 139105000063196) (lf 127555697705016) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 15100813465) (lf 131949449314309) (lf 15100813465) (lf 15100813465)) (node (lf 12752191664) (lf 8855473106447699329120) (lf 12752191664) (lf 12752191664)) (node (lf 1013431976714698912) (lf 122060555796494) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3277113))) (node (node (node (lf 319495) (lf 3473785) (lf 319495) (lf 319495)) (node (lf 90673421238059478307651596) (lf 837765194913890350) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388872717) (lf 16845586458) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 990910675612794906) (lf 7315693645) (lf 7315693645))) (node (node (lf 5435957261) (lf 918833285130780679) (lf 5435957261) (lf 5435957261)) (node (lf 8855234388183685070992) (lf 1008905280631341108) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 132506252353681) (lf 1022435875420307518) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023603) (lf 999913477492047908) (lf 2023603) (lf 2023603))) (node (node (lf 1269787) (lf 1035947770123173978) (lf 1269787) (lf 1269787)) (node (lf 1405189058262892584) (lf 9298167931624653324364) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 190221619183642) (lf 118756651761676) (lf 190221619183642) (lf 190221619183642)) (node (lf 3227913) (lf 108864402407486) (lf 3227913) (lf 3227913))) (node (node (lf 88255274414891845003001860) (lf 8855220876281263800364) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 1022395190134030348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273252903) (lf 999889287162134548) (lf 57731273252903) (lf 57731273252903)) (lf 3293511))) (node (node (node (lf 1384583) (lf 3506559) (lf 1384583) (lf 1384583)) (node (lf 26941189349391) (lf 8265123225404600696878) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306960629901) (lf 1022413883442593828) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449927727) (lf 7305739403486046912544) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812111379) (lf 918836587625283642) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 8486421110491804434490) (lf 1482805) (lf 1482805)) (node (lf 1531287650886631492) (lf 1044959922079203408) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 7852564533) (lf 118758396592166) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832328845) (lf 1035951068658057312) (lf 14832328845) (lf 14832328845)) (node (lf 11584834534455804051498) (lf 1008923970986836054) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 139103053766861) (lf 6789095451536813932558) (lf 139103053766861) (lf 139103053766861)) (node (lf 3162391) (lf 118760544075846) (lf 3162391) (lf 3162391))) (node (node (lf 127005338427555) (lf 837764095402262572) (lf 127005338427555) (lf 127005338427555)) (node (lf 127008023060679) (lf 1022401787338113038) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642343) (lf 14765162516) (lf 66528037642343) (lf 66528037642343)) (lf 3359063)))) (node (node (node (node (lf 548875) (lf 3457381) (lf 548875) (lf 548875)) (node (lf 12416524453) (lf 8855419034664868462636) (lf 12416524453) (lf 12416524453)) (node (lf 15638012103) (lf 1022421578950361108) (lf 15638012103) (lf 15638012103)) (node (lf 909411) (lf 855766396733718550) (lf 909411) (lf 909411))) (node (node (lf 10403045515) (lf 94566926450732) (lf 10403045515) (lf 10403045515)) (node (lf 105015105904783) (lf 7896044232040197341236) (lf 105015105904783) (lf 105015105904783)) (node (lf 999913480043151502) (lf 124806381404208) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 132507057856721) (lf 127554087092256) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5838675991) (lf 112159112331340) (lf 5838675991) (lf 5838675991)) (node (lf 134702322458773) (lf 1008908579166224442) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 6051198665889813790732) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072827) (lf 14765391920) (lf 2072827) (lf 2072827))) (node (node (lf 1288063580436119574) (lf 138546787418119) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 4228341807) (lf 119854821310554) (lf 4228341807) (lf 4228341807)) (node (lf 123710025212113) (lf 9529950222) (lf 123710025212113) (lf 123710025212113)) (lf 3457325))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 1135001672419835948) (lf 12550758563) (lf 12550758563)) (node (lf 14698520779) (lf 15234940950) (lf 14698520779) (lf 14698520779)) (node (lf 1859787) (lf 990879889286758426) (lf 1859787) (lf 1859787))) (node (node (lf 1171471) (lf 95664222879751) (lf 1171471) (lf 1171471)) (node (lf 11216124826914660876304) (lf 8486466143189543338036) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16174948557) (lf 16845832248) (lf 16174948557) (lf 16174948557)) (node (lf 811091) (lf 7969849213937586257956) (lf 811091) (lf 811091))) (node (node (lf 5973155865) (lf 1080981567373705302) (lf 5973155865) (lf 5973155865)) (node (lf 16577454231) (lf 8855401037858544992332) (lf 16577454231) (lf 16577454231)) (node (lf 66526963769417) (lf 91268860657676) (lf 66526963769417) (lf 66526963769417)) (node (lf 25636552766) (lf 120959432949820) (lf 25636552766) (lf 25636552766))) (node (node (lf 3422871587) (lf 1135039055815114757) (lf 3422871587) (lf 3422871587)) (node (lf 12349472928) (lf 9298240000213807661152) (lf 12349472928) (lf 12349472928)) (node (lf 843875) (lf 127552879132686) (lf 843875) (lf 843875)) (lf 3440955))) (node (node (node (lf 1368199) (lf 3375485) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 9297996778346138517550) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124497688531337228) (lf 1130500274231050272) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7315497005) (lf 127553684439066) (lf 7315497005) (lf 7315497005))) (node (node (lf 9731956877) (lf 98964972798004) (lf 9731956877) (lf 9731956877)) (node (lf 3557187603) (lf 98964100382772) (lf 3557187603) (lf 3557187603)) (node (lf 745555) (lf 12751495230) (lf 745555) (lf 745555)) (node (lf 1859763) (lf 122060555976740) (lf 1859763) (lf 1859763))) (node (node (lf 12550627475) (lf 119855693889626) (lf 12550627475) (lf 12550627475)) (node (lf 12416622761) (lf 1135019264605716556) (lf 12416622761) (lf 12416622761)) (node (lf 122610379350227) (lf 127552744914956) (lf 122610379350227) (lf 122610379350227)) (node (lf 3178765) (lf 999917877283455038) (lf 3178765) (lf 3178765))) (node (node (lf 774711505958748292) (lf 7896017206044386557996) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 112163408068740) (lf 1022408384273760268) (lf 112163408068740) (lf 112163408068740)) (node (lf 108203214782563297027211302) (lf 792714902304587796) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457357))) (node (node (node (lf 1384581) (lf 783720902088310828) (lf 1384581) (lf 1384581)) (node (lf 25841409253391) (lf 9298140893534214635566) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854109071898132620) (lf 1022424878559035428) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194287) (lf 855771894291857440) (lf 16175194287) (lf 16175194287))) (node (node (lf 10134659219) (lf 102263507681338) (lf 10134659219) (lf 10134659219)) (node (lf 33538661834789) (lf 8043744288718243676218) (lf 33538661834789) (lf 33538661834789)) (node (lf 1531287650483863572) (lf 124809469689944) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 2023543) (lf 7010591507102250238000) (lf 2023543) (lf 2023543))) (node (node (lf 14832279693) (lf 123154362990688) (lf 14832279693) (lf 14832279693)) (node (lf 11584834533905444192282) (lf 1035945568885309526) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101305037) (lf 84671925010446) (lf 15101305037) (lf 15101305037)) (node (lf 3293463) (lf 122060556337232) (lf 3293463) (lf 3293463))) (node (node (lf 1384489) (lf 9297996777246626889772) (lf 1384489) (lf 1384489)) (node (lf 15503909063) (lf 1022413881966198798) (lf 15503909063) (lf 15503909063)) (node (lf 66527500738601) (lf 6789095455934860443670) (lf 66527500738601) (lf 66527500738601)) (lf 3359067)))) (node (node (node (node (lf 1138821) (lf 3457383) (lf 1138821) (lf 1138821)) (node (lf 15637881001) (lf 8855446056262632734764) (lf 15637881001) (lf 15637881001)) (node (lf 14564335817) (lf 15234924564) (lf 14564335817) (lf 14564335817)) (node (lf 811051) (lf 107762206408726) (lf 811051) (lf 811051))) (node (node (lf 13624369291) (lf 1135001673158066220) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715651750) (lf 8486340042399976734772) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978770662473870) (lf 124809335144496) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1085498367919587536) (lf 8560081973902582349860) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14429642899) (lf 1035940073541779532) (lf 14429642899) (lf 14429642899)) (node (lf 9002839869819446395028) (lf 102262635266106) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076770979996205891734) (lf 81373255860236) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 208915598835820) (lf 12348522552) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 1318945) (lf 1080990363466727526) (lf 1318945) (lf 1318945)) (node (lf 12819325103) (lf 9298194960918998990938) (lf 12819325103) (lf 12819325103)) (node (lf 123710025113761) (lf 8560172033800502018062) (lf 123710025113761) (lf 123710025113761)) (lf 3260721))) (node (node (node (lf 565253) (lf 3473779) (lf 565253) (lf 565253)) (node (lf 26941055131661) (lf 810743597149618222) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663115) (lf 1022408385213284378) (lf 1663115) (lf 1663115)) (node (lf 1663147) (lf 91269800181786) (lf 1663147) (lf 1663147))) (node (node (lf 783705509597364358) (lf 95666438078510) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11879702673) (lf 8265123228703135580212) (lf 11879702673) (lf 11879702673)) (node (lf 16175079633) (lf 124809065988156) (lf 16175079633) (lf 16175079633)) (node (lf 2023669) (lf 7969876235535350530084) (lf 2023669) (lf 2023669))) (node (node (lf 14563877015) (lf 1135024762768031830) (lf 14563877015) (lf 14563877015)) (node (lf 1107989974287270038) (lf 981896875664425036) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 123159866687688) (lf 9395732492) (lf 123159866687688) (lf 123159866687688)) (node (lf 3195139) (lf 13959299132) (lf 3195139) (lf 3195139))) (node (node (lf 11476983971) (lf 138546787581957) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 1135033558256894052) (lf 13624713411) (lf 13624713411)) (node (lf 1859779) (lf 6051252713483388846100) (lf 1859779) (lf 1859779)) (lf 3244349))) (node (node (node (lf 335889) (lf 3473789) (lf 335889) (lf 335889)) (node (lf 130303739076749) (lf 918829988206706734) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301381) (lf 1022431475360464928) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980484301) (lf 8560036935707285307424) (lf 16980484301) (lf 16980484301))) (node (node (lf 11879456909) (lf 1080962874132037639) (lf 11879456909) (lf 11879456909)) (node (lf 12550840499) (lf 9298194940028278063156) (lf 12550840499) (lf 12550840499)) (node (lf 14430134467) (lf 1022431477910601798) (lf 14430134467) (lf 14430134467)) (node (lf 8389599349) (lf 6789194543922755797030) (lf 8389599349) (lf 8389599349))) (node (node (lf 14698373275) (lf 1135026961791287386) (lf 14698373275) (lf 14698373275)) (node (lf 12416622761) (lf 1080976068808933452) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956933029675210) (lf 5903633721598635327502) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293453) (lf 14899724350) (lf 3293453) (lf 3293453))) (node (node (lf 1368103) (lf 8486313016404165951532) (lf 1368103) (lf 1368103)) (node (lf 56630687883331) (lf 1022431474018287628) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870068535266394310) (lf 855765297222090772) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3260753))) (node (node (node (lf 1646737) (lf 810742494416699399) (lf 1646737) (lf 1646737)) (node (lf 91277957943850287122169870) (lf 9298167915131978907694) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027415695) (lf 15235055652) (lf 14027415695) (lf 14027415695)) (node (lf 1974385) (lf 999903581618815008) (lf 1974385) (lf 1974385))) (node (node (lf 10403111059) (lf 1080966174076698682) (lf 10403111059) (lf 10403111059)) (node (lf 33538930286613) (lf 8855401027962940342330) (lf 33538930286613) (lf 33538930286613)) (node (lf 12618104419557713788998) (lf 16846094424) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 974951) (lf 882802288551755824) (lf 974951) (lf 974951))) (node (node (lf 120956615032972) (lf 126450683117573) (lf 120956615032972) (lf 120956615032972)) (node (lf 1126004372998013082) (lf 1035945570093285462) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123710025195735) (lf 990879888481452046) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211553) (lf 122060556402776) (lf 3211553) (lf 3211553))) (node (node (lf 7046766631) (lf 918828888695078956) (lf 7046766631) (lf 7046766631)) (node (lf 5436416071) (lf 124809334865934) (lf 5436416071) (lf 5436416071)) (node (lf 108807751488355205487591464) (lf 84672461881366) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3490139)))) (node (node (node (node (lf 1335431) (lf 3391851) (lf 1335431) (lf 1335431)) (node (lf 3959808043) (lf 1080958476085919788) (lf 3959808043) (lf 3959808043)) (node (lf 1663051) (lf 1022407285433204758) (lf 1663051) (lf 1663051)) (node (lf 1941731) (lf 118757322850326) (lf 1941731) (lf 1941731))) (node (node (lf 9887797105876965343236) (lf 837765197128482862) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8781505959233624260750) (lf 7896125296833490157620) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192777) (lf 16845766704) (lf 62128917192777) (lf 62128917192777)) (node (lf 1085498367650955440) (lf 8560118002699601379364) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 2214797335) (lf 112159246712908) (lf 2214797335) (lf 2214797335)) (node (lf 12819308711) (lf 9298194943326812946490) (lf 12819308711) (lf 12819308711)) (node (lf 6510288983) (lf 87970325725196) (lf 6510288983) (lf 6510288983)) (node (lf 1711436585663037500) (lf 114361557975096) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1319065) (lf 1135033558256893957) (lf 1319065) (lf 1319065)) (node (lf 12819308705) (lf 1035951066443448416) (lf 12819308705) (lf 12819308705)) (node (lf 123709622460577) (lf 990906276760911886) (lf 123709622460577) (lf 123709622460577)) (lf 3522869))) (node (node (node (lf 1613957) (lf 3375481) (lf 1613957) (lf 1613957)) (node (lf 33538393350157) (lf 7527109347266800336942) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535388921925) (lf 124809334964250) (lf 44535388921925) (lf 44535388921925)) (node (lf 8389533805) (lf 10335256602) (lf 8389533805) (lf 8389533805))) (node (node (lf 3288473615) (lf 1135002772669693998) (lf 3288473615) (lf 3288473615)) (node (lf 16174686381) (lf 981883682867068980) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353741) (lf 2056252) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007219) (lf 107763145932836) (lf 2007219) (lf 2007219))) (node (node (lf 12416458905) (lf 119855693725786) (lf 12416458905) (lf 12416458905)) (node (lf 1515577) (lf 9298140910026889052236) (lf 1515577) (lf 1515577)) (node (lf 1008925627905540248) (lf 999906878811570188) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3514795) (lf 1802300) (lf 3514795) (lf 3514795))) (node (node (lf 29140078370853) (lf 6641611587432091074604) (lf 29140078370853) (lf 29140078370853)) (node (lf 8338874188302428700867) (lf 1080990362460094566) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280612) (lf 738671706776043540) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3195205))) (node (node (node (lf 598057) (lf 3383707) (lf 598057) (lf 598057)) (node (lf 1062946280693907596) (lf 8265105211006091182126) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510062301325) (lf 1044959918857977888) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584211047) (lf 990888685782564896) (lf 7584211047) (lf 7584211047))) (node (node (lf 14027202705) (lf 1135006070465789957) (lf 14027202705) (lf 14027202705)) (node (lf 1466531) (lf 7896125300132025040954) (lf 1466531) (lf 1466531)) (node (lf 981902380672499858) (lf 15235334214) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389566565) (lf 101166210285606) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805797005) (lf 123154228609120) (lf 10805797005) (lf 10805797005)) (node (lf 34638710399019) (lf 981902373222563926) (lf 34638710399019) (lf 34638710399019)) (node (lf 9224371956382669815962) (lf 990874390923231246) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195157) (lf 122060556238916) (lf 3195157) (lf 3195157))) (node (node (lf 10847144904496058220550) (lf 7527109346167288709164) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12027736550504451858438) (lf 15234859020) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1908841) (lf 7969849205141493235732) (lf 1908841) (lf 1908841)) (lf 3424597))) (node (node (node (lf 7379454317793767374980) (lf 981879285692973100) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524510351) (lf 1135002771931299886) (lf 97318524510351) (lf 97318524510351)) (node (lf 14966988943) (lf 1022425978204897318) (lf 14966988943) (lf 14966988943)) (node (lf 62129454063665) (lf 107762877497376) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161240211) (lf 102263642062906) (lf 14161240211) (lf 14161240211)) (node (lf 93091568007182266614972436) (lf 981886980059775034) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122610110881991) (lf 1859804) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023655) (lf 104465416306736) (lf 2023655) (lf 2023655))) (node (node (lf 4228128795) (lf 131950321729636) (lf 4228128795) (lf 4228128795)) (node (lf 68723570860085) (lf 1135024762164019286) (lf 68723570860085) (lf 68723570860085)) (node (lf 123160269373654) (lf 90169483231246) (lf 123160269373654) (lf 123160269373654)) (node (lf 3195173) (lf 15571058792) (lf 3195173) (lf 3195173))) (node (node (lf 3825606697) (lf 8265105209906579554348) (lf 3825606697) (lf 3825606697)) (node (lf 5973286981) (lf 16845488142) (lf 5973286981) (lf 5973286981)) (node (lf 131957033582760) (lf 999887088273063958) (lf 131957033582760) (lf 131957033582760)) (lf 3408225))))))
set_option maxRecDepth 524288 in
private def p32845 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e2a843c3930cd2421a844c4af0921421e4308730a10710ac2344f91882a01fa3a0d083157e0e4c33487130e6221743a0884f210e422456e902b15523e444ed82250cb602ac1bb81750742097a844d087072a1ca2843c3930cd21cc4430873d0fe2420c55f908515ba133c2a284230ae62aa2842c3930cd24212841c3930cd2420c56e90858e6221743a0884f1f1e1914567508391b623742b590458e263e141bc8f8705c60b948224fd18e261c9439386bf1fa11d263a480609f0b1c4c31b822f04623e12840c7790f4b20f43d247a98ff61ea283fc4d109f141f62e98602a0f7194c34b50798cc21caa83bc66f0d3941d6410861aa0e71954838c43520ad41be2b187250d7a155a821c7130da20b8c17290430abd41b639e8850a057108c325902aa0d71d044278718a0d31c4c115839706ed419e1158638a0cb108c7cb50638c7e19843f7c8050fde3f52830c65b0156097a3f7c7ef0e561d04351884f0e2d40ee42f87ee9fab15242a3861120750566389815908763f54389823102b20de282fc3ef0bfd1ca63898728a0bb0e5438982dd06e9201642e88610e821cf442787f120b91cfe39f8804a0bb15242a3860b0d4a1c5a82dc51f09f1416619f853b85420e9229bc53700f614ea28cc157157d144e28c86c50a25415e3368638a0ab10dc219802ea0a71c5c812904ea0a30fbc37e85dd092e123414880d5016d413e37b86650e59173e2d785cea09b16d433883ef0dfa1772825c42b205d1c7e370871ea09316d42dc81ec903f207c39541a7834e0d541d4481d8e82207430d47f78e7e1fda823c8530fe1411621d9043887200ba820c431085a00ba1b9c39706e540fe3958fd79fae1fc281ec81510c540ee355872aa07316dc2dc802e8f9f20bc3e750378ada195c39350358dbe1c62819c85110a620a2818cf93104d40be32d8ff0a05b108c815c8610e7a1fc442e8741109e1c5c3528544a05319843965027872e28ea812d00d10b9405e16e9016902b211440a5023843e09d2810c21b054609d280fc8630e554076316862906e5406e399900904e9406630d87f5105e208280bc62d0c520e541b9501581560982809c4cd09ed40463f7885f0f95403e3f7900d90be213a3c9c82f0f25402e10f838f04f61ccc804c793105e2192803c0ef021540161a4900380c21e9c3a4c8250e91400617086d301f60cda2e8c04f0ba20a140f6431b807a08140d881d086230c4435f831a9fff13542ac40f381ea03cc369405380ae014c041809c9ffb0b5c1b94ffb8e0204627fcc2d5066d17fe37f85fe9fef00ec09d807e8bab16d42ea86389feb06c40e74ff39fe218e4388815a851b081c102825a84670a341b881b704653fc638982250c713fbe338842b0c713fb60ff83448003003400081fb03893fae2aa86389fd3088432d8fe7885e18e27f2c84d0f293f8e028840f00fd1dfe1ce8e62801f21343bf4007801e001c000806107b21d0c3e0c84b0f8112ee25d807e8e3b1eac3d987410e7e213c3fb85470a921a94305871c9fc3106403f4fbb8e2215e47dd4fdf80e614e27eec4cd0a3e13da7edc85f0f553f667e085849faf1cf44304fd58da2157a7c1cf830abd3f4e32c825e9c7b16b437386491c793f4631283729f9f0b5c18c4fcd8b5a191c1e284f105f2170a7e5c51f0b091ca61ba83770d7e18943944fc98e021b4a7e3c711085e15727e2c70f0cae10bc39486bd0ab92ece5d98bbe9f8705341b74fc19f261ff27dfc19f039601fa7dec71109aa15f47ddc4350aad3ee638884d50afa10d42af4fb18dc619341c187189f5b0b741b947ad9f621d044278fad0f5a1cf47dbc8610e5e1cc435186090e313eb61b486a71f593ed64308fb390a61eb27d8c7ab10ba0da47d7c6ad0e5d3e9e2be856b0aad3e26165836697671b6c5d98b1b1f4e2f04387839505ba0dd47c48157172538f60e185c297671bc41c8872f10c21cf43d68fa717821c3c7d78bb3028e0dac1b4821d0596289456986590dd63ecc3944bb38de20e4439788610e7a1eb47d38bc1176638f41b5821f07322a025d9c70f132a05345c9856b1f621ca431186570aba2ecc5a884db079e0f147974faf8de20e4439788610e7a20cc7d38bc10e1e3ebc0a38365029a2e4c2b58fb10e52188c2ae8bb3099616b435a4fb18e1e1af421a855c9f5f1bc41c8872f10c21cf43d6885d0e8220247d38bc11f663ec456982cb06fa0dbc51282190c1a185c10f865915020ac412f825b176602ac0dd8faf16a13ece430873d0fe215cc2b58b511f3e2e4a7d8c6eb0e1e1ca431d86570cb22ecc5a88a250b5a08741b782c9069a0c4c0dd8faf878a170a7d6c36b0c1a1c627d3c6f11f4e213c3a0885d0e561cbc334838b07222a0458d822b1f570b747d4c71306e53e9e36b87170c8a2eca7d2c7ef0fe21d0439e884f10c23e8e38b86090e553e860a6821f0a8e1acc1b74f8985ba0e547c44f9f884615227cec72f10c21cf43f884230c9e3e6c35785449f131c4c7c483729f3719a410d872d103f186c4308853103d3e6636b864b0e313e5e26785449f2b05341b54f9390be21727c8c64d1f1f1b8438b4f8d909e1d0442e872a9f131c4c1ba81471f123e2e26785469f1308ac54087f10e7a2184334872b0de22efa7c3c55d0da20de27c2c55d1f07136c26e802e8bff16d433981eb0bb917f62fe807d0bfd) (ReplayFast.packedGroup 6 0x1dfe1cf877e8b7b16b42de4105806604122e5c5af0b95071e01a81c6838b00d40e243c7806e0f1a04ec0310139027e018809e814300c40504113808a044a05ac0430169077e02381de83bb011c0ee41e1808e07821edc04907b50f7602483dc87b301241ec43df80920f7a2e6c5af0b991f7642987dc8fcf214c405474b90be1d2a3ebc85f0fcd1e0e41287828eab20943aa4797904a1e5a3e2c8250fad1f0e41287c48e7320f439c476b907a1daa3b0c83d0ec11ef641e87c28f3f1ef43cf47918f7a1e423f5c8070fd51f8e40387e28fa3201c3e84773900e1dca416c82f20e9206e417882c901b2114421479b908a1e6a3efc8450fbd1f66422880c8f771eec3ec47c98f761f223fdc7fb10351ee63fd87b88f331fec3cc478b8ff61e2a3c2c7fb0f091cde42687368f7f21343df473590961cd23c3c84b0f0d1ad641d86b4904720e435a474d906e1ad23a5c8310d69186e411861a80c31d3403047458e9601823a1c74500c11cee3a18060802b1cec00a47398e72005239bc737002944961e286470dca113404d82610376170a3dac7b50f7a21a439647f1872205341b486b306d6186435686130e5a218442987f10a9516fe2d685be8b8316b42e045c38b5a170a160c655058143762da90dca21312bc88451058ca64412859c22121651d0638787409ff701347fd45d1840e1742803c03b200d40de38790369fff1c447ff4ffd8e263ff27fac2051fe908ce04a823283db013c0f643f180a20fc20e7c03d039d156e388855a8ab31c442ac437b8e260dea2afc7110abd155e38885568abb1c442ae4fc58ace3f12392c70f0e4906e62dc81b8877f16dc1df45dd8b6a177208cc04d023102de02580b6815b00e4056410b8076042a2edc5b50bb517662da85d88baf16d42eb41cd807a07320eac03d03a9074601e81d083a700f40e943cb807e0f2a1e7c03f079d0f3601f83cc87a300fc1e843758e260dd21bbc71306ed0de638983788e4f1c3c39347238e1e1c8a390c70f0e41441e01e9106a1df195487750278e22409a824c04f20913e561c0814d0e3a3e52891c23f047634b2890c3930e651cd639a8014894f0fdc253511f816e024404986389c6f38dc72c817d1b0544766d7817d1c9d446e3188231045e1b4c88cc4d709b200ba88bce731e6e160c79d51158c6218bc04c9038a22705e40b980890159444633285cca21f012c0278298a18719240e182428e67199c37b873285830b048614b798dee1be45bc510d9b2609ac771510b8cd2199454251098cda10ac249510780ce007c0e84e2f809a013c19e4dfd9c5e37f40c38d76a20b19b4257869ca18719b486151039f262022880c21f21270e3c8804851a1262142880c6691e5543fe0939004a1fb1b7c32287188f1f20bc3c750fb9d56377417c8f169f13087c7c450f983ae43de1508274a14f19b425b869ca01b19ac34c4f2b8e3240348534f299e5616ec794506b8aa2056a3d5d06b0f5543d615f8262a1e70ae4878c39907553f3e01d803d1f9d203e17e879d901e20bc3ce50ef807200f4159822104b91e3640688450f1943b6316869ca1d715ec2d450e983e23212868d0d100c1439e03090d1014143961e28ebea1c719b42578696a1c319b425b8696a1bf19b434c50dd8cd61762808d0110891436e33782b90d314366417880ea1af19942e54747907a1d1c03044a7894e42fe85f8060a183018486081c4a1ab203442288549fcb04d403f4281850207b23b3c84b0ecd20ce42988330d691d7e426875e8ea31d447f282aea1a70dfc4f250d1a1921d12867c7790339131e263807ea19b1b9c41ac845106a1ad23acc84b0eb1432e37b866509220f4c399903d0b9543264268750a18f050406d807ea18b0e041bf8874a18712e434e50c1801e1d1285fc747107a1f523c0c83d0f0142f606a807ea177075c19c50b9828601fa85bc2c5058601fa85ac21d07020daa859c2b3216319bc14d50af824204bc27c50ad9f2e1b8430587168a9b0dac42e854ca11f0cf419a80f7026a04627d3d0270aba18e426e84db044e088c01742e585ca0b8c820485d8f6a1ef43fc48219042146454d47e9908a1fa2410c85d15ba208455f8fa71566423c2bc8ac70ad614dc28f8f78a11f208455f885d15ba195c5548acf0c46188446d83c5211e155c26d83cf1ec5423e42e8add104215ac55f4fa790422afc42e8add0c46188426a8fa69043217456e86571552108c32c89db043a2b3c2d6865115b218ec330861b104220bc432908ea12f037c03f4faf8f7a1ed242ecfaf13b6195456c8661212e3ebc4ed865515b21984856885d0e6142b637b8ad50c4a18741c5838f147607ac1588296a12f1cac42ec85d10be213c84b4817905e205a7d7c63b07023ebc42f884f0e3d3ebe10e83810f5621741c88faf06cd42ae28f8f7aa11f146454d872b0e6242341c78ad5211e28ea854c5ad10121f2c2e18241089d429e42e87ab0e5a42963568366a1471be439550a18ffe161a84fcfdb109d427634182a1052d426e2688546a133108c84a50978c761c5c36f8acea12b05342a4509390a61ffa848c15720d1423e37c905f1565423637b86650e55409e31786cd0ab93f5621a86389f5b20147ea43738e2608ac16e83728a33146451d822b0e263eb428c90268e83194439145198e8214643a0908b828e421c39ec73d0fe2)) (q (ReplayFast.packedGroup 6 0x16222a1c5430aa2417292fc3d309f53f2638982dd1f91497626684eaa4b719c40f485dca27b04143af87688a87150c92d85712279496e5cd82dd06e641741ca91b514d6058450783932446193455e8b990dc647ba92cc6710c71495e334872c9aeb061c6ba525587de17fc53552538dae1c6a928c6e12281493e3239200a49b1d543b1524b88461132924cac51742070c50b52478de21cba922d11b1f51490e37c872ea48307ac19e523981ee0462915c6ab0c221512904c64523fd47be37891fe8a87150c8f752058ff21fdc7d788672455150e2b892390a8615cc26790652412151a2a1c5430afe48e42b99241240948b61be87f0a40b1fdc43387f91f5e48149168b0d1642149c92152058dd24812921c4cf15d241d458a52418e1e1bac90b861f0cb20b54380834d0da60c54189850700763fd419c52398ae248e280dc669203548fe16e83951f5148f633886fd07de175a91dc9a911661bc491752398a8644f62bf82dd072a405c38091b506ea3ea489e8e2f0c6e08bc1188161029e0ea41d58353058e01ac06980df005e48de1f48490a44f070c37385bea40b1b9456651ef8a86481491991ef0afe489c91a8b22a3df133c2a38545029a108c8f752279f5a05348568861244d48d60a68f8aa4670b741ca83752463051c7c5522f87261cba916c14d24570e4439892298e5e184c356836ea44f42345d983ef0bfe292c90fc3932439481690287f710ce1fcc3f4921f0af6133c9138b2316fa2f141c886f90a421cb427b86690cca0f4c54485ff1781489e3fb8859244d487e3fb886710b2150c2bf921f244f1b8438b864523f62ee2912c37f1f1148763348730a40b1fdc42c87f30fd21fd43c992050b1e16442bd921d16fa13445e286f9072a0b7429084f707a6405c7d4913d0756086431b8a89054212441c98669015e09da911c39524430d341d4521d85ba0e548da86e10ade4872902c5430fee219c2bf9205243f2f14378908d0e5e2f041c983ef0bfe2a22902c39505ba46d4902521da3c21c5a90dc3890f72005290cc6f31069485e3758722a42b0e3410f8fc2a0ff05ec83f52138442097a908c2a1241f065c1d2520d844218e2905c14d06d948260a68ae8a40f070c17e52058dc21fdc42c92030e2d478632591e0a40719143268a1ea4030f142e151ff8e2e47f6812872e8fbb1f7443051fb899e46b28fcc6fd0da547de256842b234719c48d151f58c2a15128f9c087005d47c63268716a3df15bc5744a818cd22a028f6c39723ad47ae15883aaa3d3148427c51e78a42139a8f2c64b2285478e16b8378a3c319344fc51df85ae0dd28eec8050e5d476e30c8548a3b3177c2ec51d784563ff28eac6e30e35474e055865b04420ac412f51d180fa01e42a0505b899a416a8e7c6d7225d473631b825ea397183c39551c980e613228e3c2d70629459e2669166a38b1d7c3a1415982b2410c1ba51c380e615028e0c6e1225e403c83251bf885e465a8dec157236546ee32c8720a373133427351b78df2147c3978fc10b0d46d61128fa8a36710bc2b4855ca3631f7c406883509d60bb438551af880a080c85fd0bf094946b637886d7231946ae32286df0e2d46a632b85730e41469e0e4825aa32b133c8ca50f5885e43d28d2c4ad0ac2169a8d1c3ef091946860c1872ea33f1b8437c851f233b46442c3519b87720f2a8ccc3972279465e32d80ab08dd4656370918da15a3e942a288612319464e7da872ea3231ffc3fe906d1f263e8a8c7cf930a8a4636308872aa3170f1432386e5099a139c3f087db21b21f5c2de84f72313177c1e985d6a30f1fdc2a3518582ae0de28c1d0250e3146060da81cca2ff055c822517d8fc621628bdc17b09f144de1e284e708921f3c3f0456d8ada44da8bcc5dd0bae45de1058606a2eb05ec70a517390b21c5a8b8c0f71ff545be2728de8a2db0f4c246516b834a16a28b4c6e1225d459e29084f6a2cb212c24851639d0e3a0427a8e00a2c306942d5515f87220b2c396915d906621828adc33f062541d61e29074a2b3023c05b5157a0da21028aac1430a81454e36c85e30e1145461128378a14342b4850514f8f321d128a6c3910f6a1fc28a5ce8f1d0e1c1473642ad8e8a1e6415651498bc640b6323902ca0eb41d4832514790c2411c8325145a02a3e028a1d00f0e3145063268718a27f15bc2d5513d84563ea289dc20303ea20c2856d04720da42b289cc3c50a3e133437284e68ecf044c3b3873aa26f195c3905135843a153215bc2b7056a01fa899c2cb06dd44c62de84e70fc62042897c64b0e2d439e21a90e6a25b1b5c325911f201e1c5a895c4350ac6155a894c5231ef5449e2b986570e4d447e26891118846151287ac5610aad439e2b28556a1af35f40c18d62a15308340ea508f842a180215dc2bd057601fa83ac4e70fbe1fca837c6db0a4e1c1a157c7450f320aba828c64b20a540b61e285bca043087c1b74fcd81623f32247c62b091d405679287051ef5402e2f187069f9b1cd439d4fa78a421c1a7d0c67120a1129e02484a69f2b00c48734f878e223e9a7c1c6492151217e1c68fa090a71b9c7e6484d843a3e52425c04b223d2116717908e90871c447c1483d8e2241ba41dc63f205920e6334900a906f1c4c7c348318b5e4442417c5af21ad209632a90f48503013c140480b8cc64082403c65b2029) (ReplayFast.packedGroup 6 0x1f0c3a4800507b14e7606f8fe0a73700dc1ff8748a7331bac0e8481389ea30b23f3c7e710250a361468281066d4e5e0479038a72b30f42c18c3aa71f18c49c74ca18b0632a2601cc0318d2328417d8c08a72702f45f953919f261cba9c7c261251e097a9c6c67f18ad3006600812918b14e2e22380c701414e2617b812702094e1e1018344a70b105c2a053818b6a4e041e28b57270717845a953818bd6178c1e28b50a6ff19649bec6bb0e454dee2da937995962b3c2f38acca1d31e8c1a24cd38cb21c8a668ccd119a60ff46734c6598ca43a463a537785f649aa9bac12d024a304a9b9c0cf26e3021c05b536f807a00e4130536d8e921c143d3834aa6d7030c9b4c08301394a3e2dc928ea6ab02fc3a44c0ba6aa2b52601d36918160bd4601536985ee0be46354c6583fa07dc6324cd1880a100466850c1835643029b3c0c301962f5a9b2c7470e861d4c952c75f25494d8e23183cea6c3189c317848ca6bf0c249a8535d99ce160c678535b808e010c5f65359a6b2326c0f98c84a6b308040fb8c78a6af304c2c18c10a58b050c2068540998318f49624c0f981e139466053558bc22b629a9cacd0bc62b4a9a8c5b919b52e9e9a88b9f0bd62e9a9a8c5e30bce2e82651cca71946111c5e94c238092011461142af81920aba9a7c6c30d9a145c23c8514a69b341c67a870519594d2e20d8602a693338c2c18ceca68f08440e851318c8e0f14898534599aa139467a53438b6e0f323fdc7fb0e894d0667a8ce90b06318299fc45708220f2a99dc03b26754cf620883cc99f7104406c845b099125962da807100de18044b2496998d216ec65149658b6a25944af89690bc233ea95cc0d92571453e8a782aa99df0c6c14b4cdb841e0742615ccdb19de13d4615533b81e2022481c507d82aa054401749878cc21bc43964329808a0ca46b1429b8c3a189414d4329808e360c0248d9d06520c8c6c5933b266e369483e840f081236bc4c38d98a0fb011c6c180491b3a4ce46cc907d1b5e261e4c38d7f09ca0c3c6a9533b8092367499d93371b494cee9998d53009236742728d990812012499c8d9ca0fb082c83e49878e0a16ec4c35339876a0f32194c0491b3a0ca499bc1370a0a4006206853c8a1f10d424943318a12143c3694329808e360c0248d9d17fe2ff419885090a1e0ca21dec7770ebe0412198cda5008e360c0248d9d0662174c6d7832b064607ac6c98d8b0e0a0e4c45c4331808e360c0248d9d17fe2ff41de832b06620c8c8008118877b01ec1f883bd06620ca299acffb06514cce0989006a66306c40e6532f85ba1bfc19b42e385c608bc7d4532d8cb6098296dc6d925b50f2632984bd079211b2822c1570ad24112965c5270de24b2c2c3532b81a24562994c6930d1a18e2821c6d120854c9e31b822f0462210a992c2bf0d314c8e21584af23454c862178556a63f083c0ea531d8c8a178c8ad531b8ca2485a8f2c83f0e15463637c84d12319447e8f2911ea633460c39546a1a16e1a7e350861d0d3d4c5e32984bf0d2d4c560998118a6271b442a785531f0a0dea988c71722ae1c1a987c5cb0e0e0f4c28e8510a61b126424650438abe10ec821530b89aa1442984c3ef0dfa1442867c747219d4c1e2f587069fdf16d47f7516f9ec645bc7bd530590c620343834fff8aee3ffa981c57721e91e5606282ab013a43243ca5301a5b21c1a97fc72d0c260d9a97ec709101a20aa97dc70509cd1d36416874ca5f349b439652f7a1b21fd297ac7d110214bce176874aa5e308440ea52ef882a0f42976c2d50da54bae3308641093a1a02974c21d06cd4b9e2ef82a10d054b9637f86d2a58b198437885eb258a1cb2971c4ad2105456e432886321b220342df87090376456a970c6c706254b46968886490531f9c41452dfa4fa218a96ec5eb0b7e4b6438452db8bd616f296cc7e710814b5e16d810706294b56131825f0392089c01752d38bc216f2968c81b0d054b3e0868ff8a59b1b8c1bf8718a5973f0439552c9a0621caa963c5c71efd4b168188680a54703ec07c86d288e719cc14b446b826e4a8a233c4730c4611aa22ac46708aa18e2961c105068a1ea43b247d58faa128a960c78703ba099405b52bf8c4a18dc23747718b321a7224ac7c90ee1123e2478494a57b160c7bd52bb81be132295cc45f099146fe2b491bea56f1874315846ea56b149c28f8a049f0319fc7c052b387f61d1a958c6ff0ce607ac2ec52af8c4618dc12d52ad8cb24aae3758720a55311442308638867707ec01a804502421d22199c33b0d8e0cca953c42b08dd4a0e067928281fb03f436947578b3214e2079c211005203cc18781d080bf017402c805f038a1e143b28757254b0414005809ca547141408c52a1864a0c74369432986521b4a94fc75301394a760ef87870ef94a6e0d581dea533020405a52978d9e1b0c19c52958d521ac4949c72d25233ed41b3528f841a0742946d05524b14a2e10781cea5131b8438d52878356077c2e286029f2300fc7c852858e9201843b687c90226004c1ec5283810e02b2940c42b0ade465a93fc4d50a2949f64068708a4f7182439652798e1649de3a5883ea4eb43542de52738806339a417c6f7209e40f44175271820200ba937c21f04ed49b64068862a4d706ac0e2526984a2073a933c3cd08d14996322864d1401498e39892619f82))) (q (q (ReplayFast.packedGroup 6 0x56a07ec0fd02b552d612c816306213f9e3298fe6a967035c05654b1841a073a80cd0191f3d52be0e48260a95b072c18854ab8ade02ac0bc53278bb2075c4055043a64e410c1bc54a9978a529e5dd85e3178111962f58bc288a7114c2328638a94b1b941e294a51f3d4b7631e92dc905320a434154a5a5ee170aa51c61d294318ac234549f8dca18f42f584cf078a108c2de92f70a9552763318682a93705e406b91129fff15947ff54998dea14843855497827a042aa4ac05107da00ba104c20903d9524e33a8296a2cb18b4318863722c9524609b811888e707ac23952418dfe4902a47c46708de00fc82044df804e137aa46c4cf1065522e15f86550d3943e6335869b21f24372a44ceb5048234ea970c6b725c1469e11191a6a90f436440d85bf04761a0aa42c2d5039251f2a41c135023152060f586ff25620cd42ef833f0e114b9e339829725ce1762a3fc66f0566195434c825b0bbe06eca3d547d845207940dc547b8c8a1b7c2df54798aca156621c907d0ab2156c26e843b005d10e626d84390aad51de21780ab2737196c23844c185ae454225dc4c109750a9ea3b86d10aad0a96a378987054a0a9c432939b0f26011c021827aa8ef156c2ab86bd09b60c4c0e4907ca737261c43290d925b6218c406946f0bd61bc4a3a8707025e4e6c3d38feca8eb17aca39d2df130d51c635b8722a8df198431e89870bd64b4284ec673256207ac2ef909ca8db19bc11082b30caa0a5c18d825aa8af518c427861328ad51ae1128faaa8d3088432a86388a9b0534398872f0c261844355854ca50312b494054678aca45faa32cfb1204a487a981c4d5260520f6393862310794bf697e8682a8bf0df4a2f485b8706086c1518fb121861e463c8885aa8c7460c39644c7898a131aa30d2cd213e4892974c2cb06fa4ba2a2fc2cb043a0d9c3d887af0f1e1e6c37381c321860bf4150945d867e0e9a943c1f1250d4a362da928ca48b1c4c92250cb8b5e432a7d0c5b51f41508e319942280070fe400153ab83ee4eaa182c13b06094b0e09392c2a2371c4c88d4005825e0012a1bc407286d46e637091b8a5cb412497253f78de24fda94ac60f252941d63729074a87b0854a1e5429882250a2a0ac34d28290a76109829ca76f049c9db53bb88024eea9bbc1f126ed46962bc91a4a2a71bcc8a9545b882614f29e2c20f27894efe09893c8a767164c9df538f84224eca935c1f124d50f2621683c8a5b718f496d53398c3e4e3a92dc6ff24b54a6605d9298a4d30834934513b8dee44ea8f0c63f23c1480e31f9202a25715e489548318dee20c2140c20705010a2e067828a8653010c194440988124ce2a2cc41326853fd601e8ff4a84703f404b815a85b70b6ca1142e5a0820b940a78378a4270acc90954579fb60d9aa2ac5730e4d0db642e836ca8a73f5c39654518c121834949544f8dfe1772a26c41b0a8142e610990b8a8970f2c01380aca89308340e6544788321a5410a8606a88b100c066873aa887105c29e52858cea4562002c7050691000e02484f5250a0014001876d0225510602281230e8d50fe03e80770ce619ac163543d8d2250ee12982c6a87319d42485437840650d60978746a867195434d543181a64562a17c62d0c6e125aa16d0c927e150ae30e862d04b550a601f80d908b601fc01083ca81ff036407f539d842a4e7204ac097012a18e2a13c0df042a1a54163542581ba1322a11c2d9005d5086336842b0ca618e2a0fc57325553fc68a88ff1283b054c0a79038a837194c2159109283309fca0bc0d3109540ce8198684a82b0b54189429d841e096214ac29d0c5a0a52a09c66304ed504639287270dd62082a07cffd0dd61894390540d84420ac414d825ea81721a4398540985ba0e548da54038266500c08c84dd0aad501e42b90d90b854b4e31e92d2a80b41e47e0858aa80704cca00d3a1247215729ffc77310cd42c615c90b0a7fb0d347fc53fb8d7e0cda9fcc63f25994fde36b9318a7eb3fec9d086d28fdb142c08c45318e921fb429853f3a1924f4207fc45b015903f607f80fca7e3020405d809ea7df093c31c53ed835607729f5c40d00fd4fa602490cea7cf1f2403043df8e761f041ef53e5887a027a9f1c08327a54f86206814109fe165429c53df8ea6027c9eec43d0795434604180c721a24f4a347c68f0c0d098e2cd81410a81096612c862504c51256089849507b94f6e37f8602a5cb00a40f682e125c90ef62c183bd03390f661d983d8a7b3050c20d853ca7af0ed420483caa7ab104c29c53d3818e111c04f53d18106027a9e7c3f707b14f3610b807ea5474a8c08c53cb8eee06729e4c0ef02314ace02492b2a78f006400e807e8617005c00d807e86070c2c18186d2a54b432495243b7876e0f2a9e2c30303a14f0e10b8602860b042c182830d0da5023633885d88117022c0468638a783140c9dc53bf882e04dc2818538a77b10541e65331840a4cc29ddc3b30b8e0f6a9dcc13724714dc623b84810c710a2e33a937084ff09fc145863888a30364228808d01594ede07382f902094ed60fa8344a767105430353b1826e140c08c53af8e8a4eb63d48344a757011c1fd85c70e8a4ea63c581dea74f01e403e93a5879a00ac08553a3805a07429d0c50701f604627efc0771fbd4e7e21a855c8f8707b401280b6838f07c40d581c6800b) (ReplayFast.packedGroup 6 0x44bc1cc932115e2297c5949569043e19a42b489ff01562d9c15292a716d14c8629d951b0de21efc43086db09aa41b42be951d0ad24c82abed57d10711efe1c5872e878f080c37a8521099a1b6c8f484f7215e04441fd834525861e843d184ed0f821efc1d983db0bc60f1aabed0bb032954d63ef84eaa4f749ec38b552d899a55fc967551b8a7655cca9685370de214ec36d951b155a1334290957d07220e4c5498a452a6a44bc7d88ae323a62792abec6f10db63d3466291ff0e5e15a4325886323622a8aa8dd52d0de255f41c8839315e2291426685212a6a546aabec6f123fa14ec36d957d2b0255faabec53b0db655f4ac0c5692a3954d642a884f0fd23e4ca9a4aad95e2515c556557f869a0b5435b86c5062a10d42ae815d075155f6a96853b27fa10d4a01922086871b6c29683430e1555ee0eb8830aa5b14ecab9952c8877055421d855eaa5b14ec37886db2af654b42b48ae30c9644bc4278f932afa0e4c522905f211a2c2aabed0530e5a2c2c33483ef0bfe2912418c5e3106155ee29d86f10db60e44a2b957b1f7a15a4551864b23fd55ee29d834d2a5a3ee40b083a8aa5b3ef429d4fab8caa097a29dd52d072a54b429d8faaa36b178c9134faba3f62d7629b8b5d0a420dcc533857f07263d3a29dc53b2a59173e33285ce8a771c0436d91fb05ba46d450486f10c9a3eac1b983750432299c334839328c61cb41c18865156e1e4c1a6833503ae539413a815d0a75424e1c0821d0c9a424aabbc2b1074954b6abb952ca8af0e441bf82cb28a2515c96655778db647ecabb55798de20e441bf82cb0e5e5144430906d259955de5c086f107224822abac37305c607b2ab9c15720b955c637a8521099a1fa440684f723123e9aab7d33302e132d636d84cd0a421bd465a8834aadb179ca7990590d0555ae2b49476aad30e04928556794ee559611082b108e5403e8078f8aaac718f4416556181ce4b0aaafc17302f202240ad438d871a5182aaec0db040e0b1a901d2030e2d556e35d8ff5062545460ab9150a9c30b7ca70547f844251faaacc0d522b1555e97783d108221a6aaaac56b2559554e2908f7a92cb1c4471786d30b6e16e4813896520f955460ab8fb8aa971c4426a87012a95553e01e803b063155362b58fbcaa971bac9765549828e3ee25c1d49916ba454c5c15547a28e1cbaa66c859225d44963e790d90b5a191ca669124a07f40fc83255458ca2196450b8a152a87261c88194deaa8305349028546aa7f4bbc1e884110d2d54f63fb9064aa77379c7bc84e51ec154e62b38720a3eb20d482391f4aa6f19b4257869aaa6b423427b8b0b07a617faa99c66924dd54c637f90dc981b08140f649c38afe3dea394c9c314e2070c32485c285df1c3c39482e31e32053c0e983051b8230346eb82ef10694bfe054840922c94a5618d82588d6b4a5435a88351f5e218c97f52958c2e4a52833c66f20cd54be79d8f3109ca3772a96cafd23f62c42a34c66f28d154ae0558174a837506c88255298ca600fc01c8ff0aa4f02540ad552582ae477aa91cda50302387aa2acb890cae5152a90c80d1f4d5156a2a8b88a177043485d52cf901a1fa429092cea9db10bc2b491b3204e136c26e94ed0c714b3e9679498a54f194c25792a6a59f0cfc96784f890bb21747c555198db64bec8a94ff1895e201e215846c85cb0434a8c42d785ae08947f8880703920b92a8fc41107a1547638b91ab0c962d02a8dcb1123562c22a8cc33f1ff1289650f85e31449545ea618470a6ff0b540848351062949de37a92771f4d483632c937f2419545640d8802aa27132ca744b83a47a2e0aa88cfa7155941d62679074a99f1334a67550f899a47a2a86c42f08dd478e0ab822b23c5136608b84d902014bee81683c525f548662d79218a2371c0488d54ef8aca53baa85c6710bad4f2608493c8aa131334a6a5507886a156a2d1c4990b451d3e39a874ea5cf06ec90041e783ce4b9a663c4050e8d303e6078cc684f3011c0218278a9d70f14a7555058e0e138496d55038bbe4ac2a80c04f00a21772a7fc5e71f4d53f60be85450c3209daa7dc1b103d9173632f85e70de61732a7cd0d929bd53de0738104a9eb00cc01b84eea9e7179c3798708a9e3290491e8a48a9ab16bca6a547d85be51f2a77c4350af2156aa76c22d045200ba414c6e50c8220a481654eb89de492c081809b02e119e61e286e50b5a108c32090d90f9e20b48168679089153a608184eaa9cf19242de52bf81564afc83052f5a5ea492a0a2c109022a0512a72cff50621538e26a86d2a9c30b840174fa78db63e9aa4cc6db2931534636d94d09fab19d47ea54df878a4b6aa6ec1eb0669536e37f81eb0671507e32b941e9f4f1bd47d3549f8c7a133c36d8423078a527c96d814710221f443f1844d09de026c081817686db0db47cf54d98c2a20d2a6bc52116f9535637d8834a3b31e4c40d82750d06075c8ec54d383ae0cfc19a54c58ade02ac0d094c4a9a316bc379948c8f0b1e1400a54cf8a4213aaa66c2191059532e078810aa9931fcc3fc88351f5e185c1b741a183420424a5554c7829a40662119018a98b196c31692b7265a4dbc0e584baa987188c31b8260a9830f0423344df89be056aa5fc03d00720962a5ec15b01e205e2a5dc0a9014a02daa5cc41f105911062208684a3d31bd48f454b78056)) (q (ReplayFast.packedGroup 6 0xae433790db074e1a741d582cf042e03747f04149829214ec14e414b92e22e8426782d5283e1bac1a685f116860c5440883c502061f8c27741498de21b6c276838b0eb6261c432886321b220342d981490bd651d4a378cc114ee4b6c38381ff019a0b2c01b83ff025e0d14466900282931d6c276838b130e02d42b585b3073221847d98863101a219433086f10db625844ae8ac314e20b2c50b834325d2087c5a0836f0c8255140a3814b02921c8413d86bd0d5e185a2d9c0b50ad6218c40686f10db64ab416a941f0dd64aac1a6937f0b66187c96b83132a963fd408c83390dfe25942f5915a92cb2d9ca7f8b9e8eb713b41c580b50ad61bc436d839912e229cc334821f0ad625c45d085ad0e5a2194431886121b23ecc2f88ac505961d6c41a836f1686132c0a386470c2f52e42ae45f192e22e8416a941f0dd64aac1a68b430c764b9c18944ed816a15ac27685f112ca285c1c882cb016a1bc436d898710c6218453b8fb316824ba4aa287210d7a185c41a84cd1f7a2d9a30bc61706de051c9cf4a17859619843788fc5028e1cac4308a771f660e441b792e9043e28548e98a7092cb15ac36d8ac30bd6259455194df21b23ef4423951092cb15ac56186f10cae10bc7e2839128ea51bc660833f054212641d2815f08dd13b605a856b12e217c456282cb174216b437886db0eb62d0c1e2864712ca13b45b44965aa9a02d23adc2cb0ad625c47e2814707221cbc4308fb325d20dbc50b821f23a629ca2f8c56b12e21d6c4b244ed899a14843a588090fb620fc90084ed05f252622d9c6430c8227d22d8c8350fe6151213dc98710ca1e4c43186610de220d490c85b10b661cd439b878914be17cc2f881df0e8602c413d4a5f930e218c40688651036198437894730d061a04383834128890a7614e8b8514be2adc1658b8112e629de2f585ad0de21b6c432886321b22034a82883494bf0a745c280b50de21b6ca0f82d50dd62cd43208b810bd6456c4b9c391130d0a7605a865112e2485c2b98ab717022cd414e838b0732299c33486470de21b6c396886510c6218486c880d1f6648048168f8905ea177c5c1429d9702194490b8ab712e21d041c8945f14120afc0ca83a702da0a744128fd304464e624b8c6510e4d259616a834d0dd6555418a831327921f067fa83328ed33f6c404475b89aa1c042b582d50dd6259235ac2d5069a0cd230ac14d242a53243d794d90a950f1e4308fb325d10eb633787110ca653b2167c355033e0eb20cac2bf075502d636d83c70de202d4564819507160e541cc8b1114ee0b2c334821f0e5e1f044308fb306de051c7dc853716da13342908cf322bd0b3615c8294832b06541e3839107262c441b98a76832b0f1c37880b515921cbc431880d0686219c3b98861208e1ad458882dd12e625c436d957317120dcc1ba84cf14ee051c2a58615084e10a441a82cd059e1ce439b87790ed2065427985210a6e15fc7a7419582261d6c05881948d6b297c1e380b515920b2c37886db0a6e2db426685210d6a33141be88351436218c396904f0cd2559c5d54a5f878e02d456482cb0de21b6c3e0872f10c23ecc9748a1b14be29dc10f954906dd297e11082b10cea3ef47dc829702ce4a523e0cb89099e0534902872f0a96536443147758bc63e9a29dc4cf2a8102d61e386f1016a2c441ca957323da3ff48ef8a770432051c91786690726219443387930ee614ea05ac2e7078e1bc44b989710db602d41c5839914ee19a439688630fbe1fa4406877516da133429094991f4e47a427b90af04060fec088834525861e843d384ed0f821d2405893bb10711dd605a838b078e0e6453b87750de219a439688611f66218c40687df10ca436410f8ba51f72051c0aa836f0d6625d421a8fbd0afa15a47d08b472a322eaa3bac3c70de219a439688670ee621847d9904710c620341a682d505ce25cc4b88b89099e053490a854b05a60b442138429002a1cd439b87a90eea1da452f8aad16da52649c38fa6955b13cc380875b016255f252fc6db0a5a1c2c0958121031d1d6e089819d031d02d617383c70de21b6c1c880b50eb629dc334821f0e5a219443187930fbe1fa44068a5f16da133429094991f4e47a41018111258613aa52fc34d05aa1c0419a81d704ea0a841d289e59f7a05847dc475b878e0d3416a86f10db60ea4397886510c6205c406948117561d6c5b684cd259e54b435b816b06291d6e16a8701066a55ec5d240b5878e0e4417386f112e625c45c484cf029a1cbc902886510c2219c2a5878f0f263ecc3b986190c16184421384290fe23f0c16982d10e721d6c3db8389016a29dc29dc53b0e0214dc5b6857f0a423d3a29dc34d05aa4ff419a810d03ae063c9088274816b0d3413283a9032e063c0c8810d016a4a649fe80bf25c206ec12243c7aa360e54a8d853b078e1bc41c586db0732297c5228a930cd21cb443188610fbe2034836912f1f622b8c4f2856928ee0f044ff853715e21334290949909da0bb417b8cb494bf1bc436d9457146a19a4396886310c21f7c3f4880d20da44bcab48aa313a615a4a3b83c113fe2ab4266852129323e9c8f484ed0406044496149ff8ad23ef23dfc62d04bd0f1ea8d86f105ce0e2c36d87bf0e5e218c43087df0fd2203483694991f4e44bc1e347bf8a76546c37882e707161b6c3df886120da) (q (ReplayFast.packedGroup 6 0xf14589551b961645a442c873f109e3e4c47888f3086a15f47dc921f14920e6433a951b0b0a126424e848d16360fa415c907d2a3b07941148296aa37149c58e5519857e4182a88c2bf1f5545ce428858881fb025407e4fad900a3eb48ee87310fee1a8c3049172aa1715ec9df53cd88324f32a82cdad0302389aa2ac1a528a953fe2b58726a9db464436b8b1ca9b31cc4a67d0ad10c1533683a8b12a99319443298aeca973135489550c183e24302782cf0d1ba2139478254ad9cfe3a1c2728dbca95710ac2578468a0f712bc336907aa9431fdca66549f8bbe5256a3d90d523551e663cc82aaa8af194ca2b5477884620b22a6c3910a9946d632491b4a7cf1b3caad50678e26419a900c6e524013f9e3888fe6800b080c0024a358e2228d29e2c3992ac9493e372924e8b9f1bdc2e74ff18ca63fc2906c70f241940b6372902ca44f192491341b5836a4f1241bc56b02ae0de435f93e7106d4c7636f931ca2b71b648ad51b18dba46c2a2fc0750c0d203e32492270386203a98bc1a50ade02ac32d94ab02ea03c4a934a67857e299a216c4bf08de119c95b842d277a4c5aa2bc4bf0d39515625685a6a8a308341d754458bce178c5664a67a0c218b453352d98bc624ec96c906e9f4315dc26a84351f7a4c242cc91a28e6b1cd47d051c380ee470aa09c3d1077d4f9e3118720a79f1ffc2c253c98bbe428a9cfc80d20dd0db60a6836c9fe715c4967443b8caa19b421a84d50afa3ee421d814702a20dbc81c82191fe54e6610f8366a2931bf48a453878ae21c9a924cfb3208e4922990c66d09214c1e24e86410d094c063308680a4f719044fe4fe98e2216d43398fe8a43746442c24fd5908220fc8368f9324f5225624c858491231c447ea4785912222523a7c2a31016504c3c2824500621d3c9f84785806a1e140e34895912a486a973c1a5213d4b86334821f10594b3e3758724967348f459c52958ae225c2949d1d3147149de36c9306a493152c30c8fc2a423194c25f841b0826528498b5147a28e1cb28fbc4b70b520ebc853869f0c4647da8fcc21d139547de8d191f5842e4d2a84fc4b7213d16862bd85a0907b196490b429988ee0a622b1c563107915363f88fb50a9947a67d788690f661fdc268872d0c22152a7f0c4bf1fc1427e2b2909ea3bf1944853514987de146a851c65121b5427e2bc85a6a0ef3f5c0a185a4a03f121431c5003834a0ea27fec1a507553f86329814a9faf1694a2185a69fa7092c12986389f7f0574a56807e9f431a0c34094450e0d3e7e0d283ae9e9f03c4a4b4cc5857e19548534cb58bf21bf433583e70bad2eae9408b36974b0cfc15083ae9743177c2f3923d172d2e7e2bd91f68b4715ec38386810a3a168a5c4c0a5086211ba5c2c15729dd2e0e32f956c970315947de4b6d8cae159c3934b69a8a2518a5aec21b0546091251ac5b514692c362668834955b00745564a678ca60afc5338b0d0d312d0e3d5836694cf195415f86992916106405584c314ce20947df83ae92bb1b6c1e2895c968319643934b358bd6521a586c2bf015641844128223268d2c262b4952a95fb19acab84af1a92a1772562c56b22fd2b0e36d94ce956f18fc38b4aad80ca042a539c2131fed29c603982c694cf0d641ab90b700fe130c34e4a5f87d20efa52ac5410a2d0f1e1e38986946b13548fc4a17a7ce4f3a504ca77130d27d62b5897083cf08a40f34965828e46ca4b0c21d070255a484f836692bb17ac98092da92771b6c8a448eb8de241e2466c66121451d6e15f91048e531cac43191f510c117c636d84cd24ed16ce2da85fd1a0d13b63c690c286871bfca8542f18cae54e2177c39125d10bae335829d8dfe55c20a5c2b920ed05261c78669043e4a4a05ac0b50de205240a5866105d6133c14e814b05de02d4378866105e20e54a0482dd2332503c39585eb0c7a198443282e91036274c51a82a30d050bc617782eb0292052c178949f15c50bc617780b50de205240a58661283e2a4c39582e98bd618f437886db05d10bbe17584cf016a1bc40a4814b0cc20bbc14ec573207e0a72177c0b502922c241ca8fd085d702d40a4814b06860bbc57e856b05d50bbeab9940905ba46645048a6707260a8ca3742eb8bd62bf41758ae329be43647de88471f4e2bc2175c5eb0c7a198437886db283e2a4c39582e990ca218c53b90d9101a16fc1758708853b2b8c82e82dd2332051c52a922f04f73f5c2a3414b816a052427686f10b66052c14e85730b5a1b6c17483c50c8e09ec91f905d28120b748cc8219028e3e7c80c87f50cd24364394427b91da23ac586865104f6185c52242e985ce2b8c91f839528120b748cc822f13ea29540e981c307263ad214ec5730b5a17c435f86eb15262a8c91f905d2332191c10c8147146a19a480c414b816a1bc40a484ed0b6616b426786db12e2052c5868ac5247e0e54a0482dd23321894318822f249229cc39081d30cd20e4c35b86bd0e5a3a8c431829d05d20bc417745b38b6615cc5848b4105ba466453886178cd240fa2f8c741161a2b1482e82dd069a059418a45b392e22e82276c149016a13b4ab9856b12e22c32276c0b502921c5457e893d12762e1491f9017072a41740a9814f05c619444b8863716ba058488c802f28aa0ea41d5953f06aa42dc1f083be86872e04ab98b08853b20d480f427b8732) (ReplayFast.packedGroup 6 0x19bc7f345e983261bc42f4875b8c7e2ef47c745e992821bc40c9875b016a465429386d5115e45a48f885e914d2295c4e291bf14f7126490d45e983261d6c05a88af1f1e182431d86d50bd2250453d866b0de2149c36a872b232216144318499101a41bc2ef9354915f1b54378875b016a149c42a880d0e1641bc3ef897d10b21cfc4a082e7175622bc10185270b0a1014a294bab8de21d6c05a8855101a41bc2ef92b10bd129ee378919514f62e345d58855101a540c8374baba2d2480c7f48b4a92831bc40c9875b016a465429385e90daa1adc33483931faa1cb4837886510c2219c2ef879320da1cfc8b48f8f23e2183431d863f0b0a126487c8b4b143e46fc5c6475b8de21d6c4278f93245e1d6c4278f932a361bc40c9924707160e445239525232a29a23adc6bd21ce1d6c37881931282465457f9569141525060c991690de246545d5475b832645a437886bf0eb645448ca893f12822cdc16bc65b05ad1d6e36a819322d21bc48ca91f10eb6282aa8dc5e921c70d341cc90e2a9db103c1088606a99b18fc7c750e38d7e1adca6e500f899e1c5c427903b0a8d2c4e92093370bfd29e6348863885af531416b475b8d7e1af43ad498b8d6e0d341ca905d0d6a55d430a820702ba0e924bec033006e13c23add151237a27da2f4c5e9072a1d6a44ad00f1f1d1d6e2f486b70d6a0d34aba8207074d17a644a86b712fa17a458986f10cd20e3c10f872d10ca1ad41a6879303ae09d415083a68bd322540c986d50bd229e405a852713160e4c82890530c9a1d6a53cc5e914f225f444a839303261b547aa90530ac2192c57245e9912a1bcc4be81930daa0e3c827886310c2219c406906d0e7e45a4ab492df016a149c8378f8f13161c2c31d833f074e17a45a582bf13ed29e64be819314f247ec44a86b7171619a41c7904f0d6a0d3443281d7074e1e4c150902294f347ec57f497d94f202d429381930716225436a86f10cd21cb47ea886110ce41bc385906d0e7e177c8e78f8f23e218ec31f85e9169627dc33693248bd3177c17390e304062ecc4c0897d0bd11d6e57289e70eb62c5253cca79290b1af48734a798716064c36a86bb0d7229e429d8b8b1282413c430906d22d255a459b8a0b262f531498b4a79952e414c31f864b0c9a2c545728a7913cd17a62f494538b0e161409580cb275d455e35f86bd02ae0de431b855ea1eb455c8b44a798ade02ac32d842c912b29e41cc889495e715847e3489594f2225405a94cd21ea514c378819323ae2c4c57f904f10c62184836916915ca4c0c57982e5899a148417250f5a8a6491c0c9886120da55a48b490f5166e474c50550f583262184836956922d21afc35b8e2f21ea4c0c2bb890f13ee5214a3c50f58aca43d2a66ca79112a02d435e945307225334873c57921cd53368f68afea8a71bc48ca819294f31af40c98895016a29e43789195211a29a4430906d22d22c7452b4895a8a629e43798193232a29a429381930daa4234430886720da1cfc8b491f114ae271444a91bea8a7064c1cc919d032e48829aac2b90d354bfe1c8872ea41f18fc38b8bbd909e3e4c83c498f8a0614da4c5c6f30c7e179c9884615a81253920c9c6eb177a185405a86f1032629fc9178863101a1b54293870b0cd20b9c96586f1245e218c406906f0406219c39f85271316263c0cc819b068a1e9c3a484050b090a6e0cc93ae83271bac5de86f10c2a02d429386d50d6e0dcc58c83910e5e218c433880d0e7e1dcc837870b0bbe0cfc9588bb70bce2eec33782b907324ff4086920f0b16064c24c80af05361a6a172c6d50d6e1fa440684f905ca1c2a3c2c0d1016d1d3ea29909a8c2b4b7c1cc86eb25be18541ca8b188c2b1bac5de86f126aa2e4453f922f10c2411c43287930f1e185c5a7856f0cd2133c96f838b131e0b9c36a86bb0d7205348a6821f0c2a152c16882d30c1610a421384ad25021e143a78bbb0ca610b4a1092ff25c54d563758bbd131a2644a338b190aca4b7c1c586f11316263c17386bf0d6e1cbc43288630f261fa44068399069a29fc334821f1f7a2dd426685212a1e13dca4c8fa7021a04841fd820306720d140eb87a704ea4d5441c52f78d7a3eea96fc1a5244145b62048490a1eb069435b86b5069a4ff457393bf02f20c4412894e4963b15e487a4b1b8de24b7c4754b0b869a2b9e0d283a48ff7179c2f08bbc8bef1fec2fb4a9791e22c7c54b865115ce4e1c5854a9795ce2c2c4788b1f163615c49678b1d152e2c4c7e0c2e911d52c067e0872e95cf2b9c4789127163d2b9e4788b1f15ce2c742938a49163627d4a668b00949323ac24e8fd893d3419497b924e91e323c457a9527161523c6a768af5161645b457388f10b062184a8d85691ef23df44f48f55243e0e6452449e982fe060c72593c11c4923ce0c28daa91e345b457386e111e223cc836871723e218fc4f48a671635549e58e919d8dc2149c378919ca9db2bd45858b1d0a4e1bc4a76858495eb45b4573952715ea1be48ca8b01034a4692a93d16d15ce4c0ca8dcb0123f62c728b6d169109e40ec8b69065160145b6a8d8b8115ea546c8b4884f1f2615e48b686f920f22c6c25b8f74a2db2bd48b68521163945b624c951b0af210d457a84cd22d2213c7c988550fd21be439584f70cba45b2a8dd16910aa1f7c3708b0b2a362bd4266851f09ce))))) (q (q (q (ReplayFast.packedGroup 6 0x20745ad83c50e6e2c940de8a8b137226f436a86f9245e218c3ef861528ce2ec240ec6eb0e6e2ef459247378dd606f4545881d16fe1be4917873711e22e7443187df0ad20704257842f0ca61bac36a86bd1f7611a45d883c10c2923c637581bd151620745bf86f9245e217643090472469207637581bd151620745ce8245829a091491786ad10ba485240ec9ff0e6f1bac5ad86eb0d7a064c2d682b3037a2a2c3348647298e2e748738bb10daa0f1490f886510c643643ef924f037618545bf8fbd1f7205941a683108c2b13347c144ef899e0f14277455f8caa50ac34e44259e523a8a210c0e5023a44f20dec6eb0c2a2c940de853b173906f637586b90d7606f40e084af08565084329866f137226f41d68569254e11a40b1815f081212441478fbe837b1bac0c982b316b623c432383c50c2a2c940e0866f137626dc4dc89bd0cee1b5435e86bb0d7211245ce843528d228bc8718bc30dee1994396881d10ca218c4308f93084a108486c87df1f66170c81681bb03fa06f4a3e8bb516fe1334a6a82d30e6e1e8c77781470abe15e45d88f838a3e139a777c2e706d608ec1a382b907320d347774bb5886a3ee42be814720fa0dac1f4930d1f05207632385ad103a20b44048865205a1cb42ef86f725622f0a478c6eb0c2a0e4459246158dd60acc0e081930daa185447891e3173923c65ad89bb136e19dc224c423099e191c1e285ad13d2419483a87f50fe643643e7882d0fbe40b422684490cca13bc0fe8405018e04a42fb46158456070435d86b928410ace37582b3145e087410d8b2506e62a2a159c1c10dd623c454582b30caa18545ce860d0432064c12d825f0376026c5a9906116b52d4e1e292f5249d23c6375821f164a13040a381c10caa18545ce84cf0c32184c10c81930d761ae42a587f5224a50845ad46158dd6185459286bf0432461230ac6eb0382086410f8a8b043a28bc35d865511210e263c187a685af0d341cc900283831bac47881c105ae55cc59242d785ae1bac4788bb10c2a19840c98b5316b612741c8873110ca219c86c873f205a16141c48b9f8a3e2dfa5a9c8f10382185437589b9137a19840c9863d0daa1adc2b4830f1e7e28bc1c887311eaa21941cc8793290e2a2c2ef85e10546408c5e181d7011923c60c991ab0c2a19844278f930e6207041c895730f13423454b921f21c629320e0c6150cc2064c31e81c10dd62e743c48f8e85af185433081c10dd652145ce82d7167a45a43c4c84f1f261e2439842d78dd60704a428b9d0c2a19840c9863d0daa2d4c5b186f90e564c64432886120da07043758b9d03261e4c4a789530cc218f436a86b705ae23c45089569290e2c142ef85e123da2e54338932714d92d4e0e09485129e254c3758b9d0c2a19840c9863d0daa2d4c398886510c241b487e82d71422521c2f08b9f17290b5e35d86b905ae4c5a5a9c1c1290a23c61c58393072229b48eb8b048f13070490f839114da0dcc582473d878a3d7a30ac6150e7a213c7c9908d177e07045cc8fa116f61be47f3872a8e7b07045cc89ad13521bac5e2916916ae519c5909569061e28aa30acbad0dd62f140c986451f1e213c7c9908d176621543f481c1173218545bd86f9233e468482d46158ce210d435e86b70afa0fbc8d19309082e45e20e0c615038243e48ca8b7b0dee42b45d9886120be487c54341c18c2a064c87c9195215a46ac37b886110ae213c0e0903b1f2e186433c8b3116a6417c90f8a5a8383070430a90f9232a42b437b88610e7a2dac5d4905f243e29d239ec73d0c2a198485688610e620e2c24c8193235621543ef84cf0d6e0d3435a83a724421b543c4810302d605a4a6084ee8f13081c35c831129ca094c0d891d304963fbc0f6473d8c2a198485688610e621ffc0c986450fde05fc2c447398c7a0f142119065093a404230ac6eb0a762c94214c6b724460d341ca905d02ba2ed21c4c5df0bc248f45e141c18dd63f9c4788615164a07045e186f7029a0e4439682458e7a21820e0c8f10dd618545928193178a18f426789bb136e3f9c2d682e70daa1714871908715162dfc1c786f90e5a219443192e1106a109c21482d105a61cdc39c87890ea61edc1c7872d10ca1e4c3c79147043e18f48a683890546202c93781df27e207041224615869a1adc1ca898b27fa1ad4843861491e314ec7f49087131623c437b91949fd33fa487cc6f92329421e33886bd0d6e15ec98483ef0a6645e27f4c34d0d6e2be41ca93fd0d6a18569df86149fcf19943308669177e438c5434fd58cc21cc27dfc6bb0d721adc1a686b5074a0c447e994e4977b1af48de4bb58c2a1ad252bc14720b90c3e05586bd0d761ae435b956b236646fc187841106060d6452b4baba05a435438c49658ade3cfa4a0c4cf29d517a61a693b929ca0ce20c9c5e912ca2e3c0c9884f1f2655cc58b8391209e2ed48718a7d12822ef20c9c5e92ae62c5c1a689851312064c35e8baa977b17a44b28b8f2ae62c5c1a689851312064c35e86690e5a21848368baba2d255a45a68a21061e46ca4a0c5e912ca2e3cab98b170722064c35e86ad0dee2ed48718a7d043e421c7d9906d06de45a44a049658bd2064c4b28a7d215a421a4b2c5e9099e47b4aa08b16928325945a6430f8ad202ac8df956b082225040bc830f0212295e15d82589283067c0d18fbe915f) (ReplayFast.packedGroup 6 0x10a45214191901a20540de81930d7e1adc41894d322a505160a281bd0de2064c1c8819123fa43f20c8c191037a070405a81930dd61adc0d282a50bbe17ac2f1834d05ae2a2454283031f761764a728193037a178c2f585df038202d40c886eb0d6e00ec186810905ae22fc5448a851f763e7c2eb83e5216d0a960de83910de2064c152902d27222022152c391032205140de81c1016a1bc40c986d5054a21847d987f1055651bca3a82a1067e3e7a155c2d70dd622fc45e8a5d151229bc2b7830f08590a960de81c1016a23ac1558bb505490d8e095819d21020d120c8c1bd038202d40d2838f028a087c37886690e5a21847d9836b10ca1e4c49a82a124de05f4739414586c606f424985210a3a070405a81910bd21bac15c82c3034a172c45f88bd14ca0d340a284f68b9706f40e080b5034a064424985210a3a1bac2f486f1245e21848238fb3096e16ac2d4856510be15ec5b244f7898e43aa249c191037a070405a8bb5037a070405a81a503220d8c15c85e90de2124c917909f0b95124e43187e910ca1e4c0de81c1016a06940c8836305720afc15086eb032617a41c886f10cda12dc84f84f7092602bca9985cb83261bac152907514dd13de86c85ad0c46107c87085df205a29744fe864925c1124e24984910af60f4c8098b3320ea2d921b1c1bd038224d405a42a58dd60b5c52e4191832606f40c8852d0bde06f40c8852d0dd6070405a85e907220aac2e58863210e1fa45be810f2a1d06463758193037a070405a85e907221bc417386d50d7e1adc0c88363054a0d34155886510c643643f485cb21c6421c5448b7d2a1e133427b810d07a60ce40eb8839015e19c48bc85d70966177c248902d08562d622e5c2ab10c620340de86f10dd61b54a53870686c706443758193037a070405a85e907221bc436a86bf0d6e51bc4d7834d0556219443190d90f26205c3f4880d06c617f45e094a7106224ec33285cb0e1a075c5ac81f50d6a0ce41cc810d1512543c9378b7d0162129c2bd84ad1ee50d8e2f486eb032606f40e080b5072251bc15588630fd20d3437886bf0d6e438c8438a8916fa087c80d90bb2a1d06463758193037a070405a85e907221bc435e86b70a3a14840c8946f16fa0aac4329087102e2f04a5386650b960f4c2bd8510855706f437886eb0e5a48bc3328a8921c62f020c8c5e9037a148437586d505ce064c0e080b507220a945be86f10e5e21944318817101a421c5e091532276219c3b9886521b214845be89b3135e14ac3828fed205a1e9c5ac87492606032405f8b9b029a0642152c6f111d618f43308a0928ea3304432836303fe3fb40668b35054a1e9c3cb82aa8bd30e442f44af383824bdc05a4015a75a00522f4c1bd0de21b549048192885b069435f86bd0d6e194c5799303085a0acc0b185e89f7f087c80d42e585ca06f24d1c2bf126b0d347cf41c1885207022f7c6f111d649b493b45eda47a2a5a0e0c1c110ce1cfc430906d10c620340de86f103261bac35b8527235641bc93b85df0bc624d47df85ed2ae248f49588a648bdb1bac0de86f1101a064c293906f0bc617bc2f686d50e160b9c4d14fbf9f762a143378bb29f7719ac3398a88926b064c0de81c110c62034378906f0bc6149c93b89350ce219b45d94935837a064c0e08863101a1bc483785ef0bc617b436a85270e16218483691ab10ce1cfc37582e7126a268e4d1899f28a524d635b86eb037a0704431819310c241b48d586f1101a149c93b906f0bbe178c7dd85ef0bda1b5438588670e7e0b9cab885d903ae20e4021923d126a514a7ddca97164619acab8923d15f507060de86f1211a1cac397921f0c1219741c88a97037a1adc3c481c1117721547c747898dd6438c52741c1952e2034ab8906f0bbe4ac4a7841bd91760dcc0e08fbb032606f43c490fc9f7706f40c981c11f2f43f4427843b9fb63e4c21d48bb838206f40c990fd109e3e4c7ed921f1f76293421dc3910e6d07067df81bd032619147c7884f1fb63e4c81d8fbb03821b547f383811fde3fa41c8873123fe184433486ad1f2e22ec45b89c9087629b27f7c6f925fd3fa690f8a629fcf06f40c986451f1e1e264278f930f113efe0de81930c8a3e3c4278f931f761e240de8381037a064c3228f8f109e3e4c7df908d21c6289a7dfc1c1057219bc0de81930c8a3e3c42b90d90d761ae432a9469255e06eca3d85df0d3611dc1cc90b29f7706f40c986451f1e213c7c9903b23da487cab9905d246229b27c1d0250e613ca628f925c9ddf059c2344bb59fc212fc32986bb0d72508488282c5176a45925dec42b0cda12fc329848d176b15bc20492e28abf29d41acc38f24390c0e35e86bb0d721adc32a82bf297e0ebc181835706b2157ca1584c7098a1a64a8086029377026c41249b7a2920fbc8d1925b022e415240ecb63247a2e5239bc7310e5e184c85242b3897e44fa0dec1c10dd61b540c98677136e26ec159881d173a11245ad8737164a06f454589b9137a1aec35c866d2842412c118822f145e2ed45de84af085619b432981930daa1aec35c83c108121244a0b869b0bbe487c88194e6977b12bc215866d0ca61afc35e8ff108d205bc0b394bb0ade12442bf850b07d249c25dac4af085619b4884848d297610247f8481d8dd61cdc592881d16fe15f48ab48f18c061a7a40ec6eb0326)) (q (ReplayFast.packedGroup 6 0x186258fc213058d2c3e2b285791ef91ace04294150d662ee257ac08503925052563c7f710b21ec253ac17d1b2128664c583911641262e1b98393150d25b6a0f8ad9059625bc4308fb325d228ac8e98a87043e4e644b6902092df1cc4397904f0cd21be45df8a8720be2dea4b6c96f12da21848e9921d150d25b61b2814712de3ecc4c5896d1789262e7e28fc3173125be1c791d3150d25b683687b1a3562ee2356c4d123d249241b788610c261cb2261c40b07e10f26353871885330a645c3898b161e2ed41e48bb10ad62d0450c8ba30c92130c5a286ad25d2070c3d890d924011ab614c8b8707922ec42b5941089870f248938bb0889f0df4a084299889e2ec414c87f713162c3c84c84c28abf16b4ab144c3a24e2d12227c98b161e113c563837f05960a643fb814d0986213c7ed91db2415130e4c58b0f089e2b1c1bf91d4889f113c5a282990fee262c84c8b0e889f02148d483c91761112e227860b089510b62da860287930f243228ba28793157c5d686ad13162c3c1c08a1906fe2b1c32a82bf234e02144b7896d069a50549bf92d7174606ec0e586e114122d14a8c80ab208218b496a83c900fe130ca19846d0bbe0f042164a09a2d243549274823857e14b41cc816907491ab65da8ba30dbe28222afc55f0d5a286230ccf2b0c321a9c94846ad93162c3c1c086ad10c241b492846ad93162c3c1c0821d0cc218fc5da86198e5a1a8c795455f8c7e262c587855f158e4fe41bf86e3109e44047c98af514e9157e5d186df0c7e2c7c4278f9310ae436404294150abe06ec9278b448abf02144c58b0f282a474c0dd8a750b7e0e3c92b85df0bc21be45d4923d16d50a6614c8bb110b22c7a14cc299175a219c2af8ac7283e2d145da90290d461aa430c455f8f66262c587855f05de28622afc299175a219c4c58b0f0dd2157c2d786a9175240a41c793c514e9157e433898b161e18645a291d30abd18665de8299175a1984356898b161e190430d8423170e15ac7de861916d61be44114bbd9022262c5878219043e087453a8a19056219648e9825b168a06ec9278ba28d5b1ab45dac98b07222c3a579c63f0e311ab63568299175a219c814429997462bcc15c866f10222ed4311863702962ef45d8931b1b1a286412d831b05312ef65798811177a51fc50c4bbd95e60ae442c898b161e0e04660910516892ed657988591022262c5878bbd168a2ed450c8d8d17620e046604d8da1464c6c2ef9227158d33063239034976b2bcc3378811241a2ed25decaf3057244125dad47f17612bce53a88670f66262c5878669071e2ed45c38bbd15e640825dac98b161e0e3c3348867176a2ef6356872c976b262c587838f0cd21ecc810814710ce3ee45b58b358df21cb258fd1ab17452bd69e28ba90722413a579c98b029a2c3a4c5d05d1316055c5c34ae785ba02141a6831294ef363473781811c1d299670881811b1d28268c18a089317051c4c58f8b0fee219c504c7310e5e423433486f9175229d482f8b6a8a9340ec7c985490a8e1844355872c93170dcc1c98a7491771c44a71481592e2021495592ad069a18743f883128d6706ec9274619899e2e1c35984cb0c32107c2ae8815028e0e441b748158d563ebc434872a8f6b1acc355838f0f6a408218bc085007a00ec18b47f19fea1774a7685d88c2b0f1430a47979b1638340c08e6c8f1306ac94e926a8e6b011c860470d829a482c35985468dd71264a61846c8bd3196ca8b45cb88f20efa2b0c56f28a914b632a921289ef40b4404903b20c9124e81690d9108e149c83786ab226110b63229275235510a6379930e8493092481643e58caa4c921e1c6f522cd0dae420830fa0da3e3a186d57111750c0e29082d7878a45a48be91b8849343548b441c18cda12320dec38f28dd06b612480c50485064e81d918e83230e3c7df41458a4e02d2076d0d920590216214808505ae06440a281bd038202d437586d5061a133c43188610fbe411c832854515da532420f84bf0ade2ef4234857b0782479c57d408585ae133c0c88145037a1bc40c986eb0daa0c0c4828901164623ac31e86610bd617bc53b8b1b10ca218c430852d21b2206c406904725b616fc7c58545078607ec0d6808501da1cd2181c191037a1bc4375830f05ae0b96430904724650b5e0c88145037a070405a81930dd61b54172830306d647b416b436b8daa1bac0c981bd038202d40a2819105ca0c0c378830f91d61cbc1c991ed15110c0e5918b0711d617ac2f78a771636219443185210d6643643ef8afb25f64c0c57642e5832205140de86f10dd610a4583830303261bac0c8814505ca2bb40de81c1016a1adc432886321b224ec58f8afd1f422bea172c1bd038202d42b082e485af1bac0c981bd038202d40c8830f0cd2219440d81450daa0b5c31e85eb16361a0c19f82a1072a2b9a187c863101a219486c8a8914de17aca6f8fa714ba4c0c532430d8322051437581bd0de20c0e846922f0f122c7a172caf303790b5e59189b1136a519c5cd42aba11a218483691aa854b0fa42464191837a1bc40c986450daa47fc15281bd028a070405a838b055642340c888628557262c57a42a5a1c60a94ab981bd032619140a281c1016a1bc436a91ab23fe2154427838b05ca3e4c39586691f422902152c1bd0de246540a281932356213c7c9872b0cd2) (ReplayFast.packedGroup 6 0x27c3a98ca1256633642c18cd69943440c1018ca0a30b08040fc81ff18ea4d7c655503d842e3e4261ec09f27e2020c5fa903d18792f365e6935f17a5440e10181fd194e4d7c638497b8b6a17ac2f3897aa11f01348814ba799aa16dc9de8cd5211e2e9a8c1c12d023e309a63fc049008e31fa5d3cbfd2692065c313861f0b560a6434b8ba71a0d45f6096916d825632a2824c1ef209231928abc0cb27254546621817b1859302e36186cf0b6a16e40f68291066d204e678881319b92b4e2da937b181641842f58ad2993b4f941e74bfda2a2318466a945919aa44f466a915717fa32746814c0b8b6a302c9bd4c9d8b6e122467f816102d605b464e9167887a0f3a64ed02719be33a467a8d0717be311460b80490062031c9e881290ea61d1ca1b8201195a0e8c64e5157a11e33528a9c6270c3e16d42fe8fef0d391e560f9823f04d61e528a8ccd5211e335405786270c5e45b28a6c5b7079e338c21e846327e22f5a34ac5b50d2944fe1fc9434a11f10449a146958d2a423a89ec5b727792ed66838bb519d144ee099923887e310341f85135967e053457651318d861b3402680510a2d44965d38298a23b012c8f95109882e14fa5d3c5b5174d440e0779038a1c703bc9d8503d809640f2261c5b50b6e130a86dd0c926d143061038283209142f604180c5013921064208706a177049c0fd82f9068942ce040809ca14b0a1c8ac508181ce4202844c0e5023a044a006c00d0139421e36786bb062a4a3a668c3f31fde3342840c12502093e86120926a977f02f40648bee970f189c30f8fa1170e2efc34c4b878c3e436c0a5820b170d41862f185e10359412e825817b02fa2f92825cc1d030e2fa281ec03b0b7216dc04780f1005d2d0e10e8b4297631b3c2dc86bb062e0c4c18a9269176140d6a4f869a99cf339c66b5013a0263152813d027080e10146705027a4e633c2811c5b7267d339e67385c71901404e62585c718bd40468088d068dbf191436f9407235514c627a8530a023321c2e38cdea01f341c66a85bb18ed2eae3728baa980f301c64a43798c621b3c1bc4769a44e1da4974500b88363fba249c6e50925400e10b8b869fdf08542164fe98b7252c2637cc71179a111c6374cb197aa32c42238cb2975316dc9a183cf0ade2ea25d5c64517553f9e9a28c169837306c5f3818118653efe10581ec9f77081c8244fa18b6a16e416182b903d93e7e34a83ae9ee731ec2e38ca487e316d42db850507e13cae382900486f350741bc4e6f8d861b3c2da85b9066e0a0494b4e0f85f24b0a6ecc6cf0d760c526c6c03503f6433a5dcc5b90b6e2ee2660c2f918e532460648362980f301c2728c90978b31dc64e823d17bd2efe1059048977b01dc03a8600977341f48134bb58cfe32725d8c0ef22292eb662f938d18992ea6317861f0b6e104423783ce974703dc9cb4b9985ee0be47544b87883210b25bdc6250c5a1a625abc41721792c8693e88548b9f423481e85ce95b302d414c4ac79d163de42c18f70950f1bc436d81450326479250cc1450e1523b626891ac8f63286447687b100a2012c24785991ef928ae6d58e2503023a2a50cc581131526a64d493ce9357423454b49a9a08e41b488886a5225d269e3368051009610ac84447b18f62262e03280690a8125be379900a92db0194034853c902b447474747b180ca01a43cdc57b0a791c36336862308ea1a5a359c40d082e123230ac6f325b1170e02680510a3509fe13f884a89830e449178fb52041109e213854a860301449f542fd8856116c1da8490835b0bf459081ad173226b44d483010a8645fa180c2fd164206b45cc89ad1352055c82142fd86020bf40d6954d17310c065e287b1109e3e4c26042fd835a2e64359858116f61be418085370a3e133417e8bc50dc233cc2608f7910c621842a8883520da39241b2928885fb06b45cc856b16f6133437c8bb90b5a1b9417e8ad9059620d443184c085fb1acc5dc86e516f60bf4a0f886316ae1f7c30a44c1872225ba180c6b316f6160429b90ab0d650b9609a9238835b13040d6857316ae41943fb886712de14ec56341ad89822ee40d68a2b05ca2184823906516ae502450c896d16410b965dc81ad145625bc846898b177e2c841c793c5150d06b626086b305ca2c840d682fd15b2070c1be82350b023aa40e981d5005a00a403e8079079a042c2a08f2f1bb2139479c42fda11a2efc37f82d5102906b61728b21098226ac4d38861208e06b456c941f21322d5a0d6c8630f3621943c790d90c920874165837d0dce070c913824305fa06b418085c30802080487f42e593160b944b744c1978a130456c870d17462c82563c98b1641151e52b854689832f14260870d16411c760a388948e1b262c5c344c1978a13045158381043a053438e8ac70e192e1ea67896e89832e1c0a384c1029a2c825c3cbc5170e2ee436f900e8d6726b44d48299161e2e645d68bb116420e445da8bc51752213456c8549145602141a68809282a4b5c9bf86b30392072c5ab84bb0ade41048cb4bb597622c841c88bad05322c3c5cc84cf206e15c45a08b57282228ac211837d22692ec6a048a2b175a0a645878b9906e648fc54386250cd24e1c5e2864d0fdd2eb614c8b0f1732051c0a6905d16412ea614c8b0f17322e8e1bf854c970f19145dc4b6b870208741c78b458cd2))) (q (q (ReplayFast.packedGroup 6 0xfc2c685991d76111c7634bcd80da00ec01c803d007e01c46878d231a5613946938bcd1a512fae7d88719070223024d0c98d0bd626c23b3c0450ecd22264d0888911a6070ca4a4be5a0d20b7482f81eb0dfe21122c9ceb91d9e111c2c98ec497c716b4866471f8c7e1c7a5eec1871bfd2f6e72882fb1cc92f667168d751bf52f5e32d825c979b16342a04bc9848221d25e3c6f30bce41ba5dfd2b112f12ec60d28178968719345a14ba98ae21c92276d22706fa13b25bbd0f51f4d1eae16586e90c961eaa45dc701010a0b5445d4b6f878a38f23d5c37f0f560da25b4c2b1297d2d9e1c882cb06fe2da23bec08505aa553a300c2210cb24dba2cfc04f009618dc315829e8a73082c20785d30c010ab633f8405055914b610383a10665146e0ff8c908a2b0be46ed40558966015428a8c1d02da30a228ac055096614540b4816f18b5145602a84b30a2a057c0b38c5a8a2b015425986cd0d9e040424a85150d9a1b3c080805502da146c0c38c3e8a3705b424a8bf68a2b412c6194495807216e42db911c80ab12cc00383c117be031428a8055189a325c0b58c0680ab39bc5ef80bb0966015486083a317d10156737851b0d2a14549a784c30966015402c8057000e14b41d18c591896404c62a83b309ea0f7424a87c700224ea2296ce6f09660e8c60e451b8a5a2f7a28acbdf018e33a429c8bdf018a02ec5f7847b0b3e050420b85150a3514e62cf83a31cdd146e36186cd08fe146c29c459f97be02ec2598be908fe12cc62e451597be12cc28a852d0b3e164c62e452d818e33a228ac6c30d9a14b42bd85148a5b2f7c259852d0efa2dbc5bb8b67183a16746144b7798b216746764b6f800e0f04317861f08e216746304b67818a02ec25980070b6a2d9c5f48c4d18aa1a5486084f520262cb41e28b6e96cf167467f477d8a5a2f7c06384b30c4e18bc62b8ce30b221232296cbdf0176031c2618bf309123392259c4b3018602f45e3936708fe2f6a259c52d019602e425991570096021c8608cb319021df45b38c3b174e05fc6614b678b7249a46388007078218bc30f933b18224ddc11a8eef01591df606584b30b7214b49348c7122ae430464081ab010e015c05c92c10ef912ce05e8b77175214b42dc926917d600e4313862f092e12cc9d980bd16ee2fd400384e517c605bc5fb44b3817a2fc4003852d0d2a2fec2dd86c30d9a2f945d8841709662fd428b84f503362d9a5d8c0bd17ca001c296869517f616ec05c85b517622fd49a784f516de24a42e38bed040e1394737807f02762f8a5d8c0bd000e14b402b80b917622fb49dd85c70f8e1e2c94d4bb1809e42e47374ba9817a2ddc23c8bf896ef2ddc0b3847f19f12dde043847f16ed2e9e14380b696ef14b405c8b7718811a5620c869496ef05fc05b8287199514b60648bbf0196324c23f8c98851b0fdc3a4405b87f61d22003ccd528b2335489e85b50b720a3400381ef00b633c45d8820103ee073c64a8c8324d2430418f940d03d9016e66a8ba70b6e4d8c0038b7703ee2f241468cd5174e408c5fe852d1902160c02d452d97fa001c5bb81fd051a07bc66a8ba72046065c19193410b6a16e40f6831f17fa33542968c6d0306307a296c5b9039e14b45d4912480b7016c9ac8c2102f630dc0c0818317da2f4c63e405b80b6015c0f785b9064630145e78c6526a2073c173823517ad2dde5e4800700b6015c0f7828d19aa2e9c8118bfd0b724d7460a8bcd26a2073c173823516ee2f745ebd2a527952f4e06990a4979b2ff4632831f064633340c18c2c9793001c1468ba717fa4d7c6328165064645449af8c65064607f460f817b18692ec667881fd18e5001e0038cf497470d34999400799aa2e9c8118bfd032e4d0400344a3a7e61d0a003ccd50b6e459c5d38cd52046409c146910317622ff4096833f19aa408c01f85b726860f3c034846326ce2f243a1806121921eec2518cd717ae4f4461d809f27e2001c5f984f5174630925e4c033006a00c45e68bc8976331fc1918c2296ef33545d385b726c50a3666a8ba70b6e0a345bb8bb126c62f725d8ccd5174e0a345bb8bfd204616dc1e7846317b22f5c5e987050b0615bc14c428d8d8618c4367861f0b6a16e40f78c0b0402080c0fe81f7191631a463d81d1039e421c02790c117620a32605c1ef0b7232ac0ff81f503f6326c6428c75009e43040e890871cde2ec60b28bb096ef2ddc5fe917d19aa2e9c811902718162ff4061803119aa10249f48cdc981733545d3902318162ddc5fe80c3006245f4813840927d23292605cb7717fa030c018917d19aa2e9c2db8c0b193a304c1e78409087a3364959875318793276382829919aa16dc2b783ce98172ddc5fe809b22fa33545d39023204e1024605870517520a62605cc0b19b12dde5fe917d19aa2e9c811902726ba32849ab8b771952302c2048cd89817080c5fe80c30062335402492b30ea600c43a1875f0b7216dc9a183cf00fa10f404f8f95001608d408281cf19812dde5fe8cd5174e408c9ae80c300621b0c8be803f0d9a16d42c18ca70e0a080c64e910319ae4acc3a9851f229a4d0c5f9806900fa2e8c605851719ce2dda881c40919a932765fe8cd5174e408c0619395193a102466b4c9d810600c42db92b30ea63272650cbfd018600c48be8cd5174e408c2db83cf081210f40b293950106) (ReplayFast.packedGroup 6 0x21be7c9922e82930b2c0a444e3855601b43be88e10c32070c27147f987263a52271c03d1d5501b63be861900da00ec01e803f00e21d0465d8eab1bba3cc436a82f303860f1427288c51e7640dc2a042f3919e261417c82f30de2139427192788c3300e401e8825111e1bc415588830b5a180430c931b10ea1944a7f922f10c621fc26791b1252a051230cc039007a209444946018efa0aac00b88bd0c0222cc4b88017116e22b4036803f00e2449c2b888a50a8205141e28f5c8c03005c44c8017115a18f433086770dce00ec01c803d00de01c430c886f04b20a8445b86070c021bc42f592fd0a2b0bd428a4619802e22b40e18601802e22b431e86770dce16b401d803d007e01bc03888b70c0e1bc42f592dd0b7e372475e880909c64bca155c0170556198431f87f90c3221f444f886f0c0222641c193f7116d227e15586e10dd7159c90f46198dc20aac31f86190dd61df444f88d310f1227e15587f90dc2198432d863f007200f401f825929860a84236849920662ada375c0170dd61df444c46eb802e0aac44f93f910ae206c3fc861910de196c31f8661007200f401f94bf05421bac3424619855618fc3308017122a227c1c0821d0722186248ac6e10556424c3be88c110b623ba43ec039007a089499647f98ff20e4c48a82ab123a261c43e8860922b0aac8b4890f909e23a67c98fd490fb3ecc836887c8ff30aac00b88a522d2213c7c988e9002e22948b4884f1f2622dc37887f891d3261c45b479b871e1e6a472c4790bad234e8629100914f1bc43854889844a4dba3cdc21f168919261c08618855719243be8017114e222437888b711b654a448e9169109e3f6c3cd88fd2812223c1558984914f00e401f88611f6641b48b48ff110fb1df400b88a5118a1e6c7d888e5281221f2444c72f0ff3005c9178391232a227cab988a68c9319244278f93002e48ea3cdc38f244919268b48919035a1bc4370879b111619248ca89488f37005c459803d21263ec447b8ae711a9192601f956a8c0302147e745938dc2192c8a190648acf409455b42ab878a0aaa18bd12721ca2392181c6610d050aae7d890d51c7902d6372844880330e5c1d540178b2602d400b80190de200e401f85670556465442b884f21b23e4c47583170bbe4ac44ca89451fe224541e28303000e38f449588bb11a50c5e00b80190de2159c4278f930e5e0e2c42a880d10ae43642c986d7055616b405a82350e2a539c3848707067e138441a82c929020c5c44445938ace213c7c9908d0032159c5df85df10aa20344bc8fa720be249a2b3c017016a193400c86d706e61df45f540b5816a2da400b80190de241a40ab919510fd02d600b80b516d221e43be90c4816b005c00c86d7007200f405a8879044243bc15888f704ba2bcc32d885711ca53e447740b5802e006436b86f10ace02d4330863f263102d601c803d016a088487782b117ae246205ac01700321bc48ca86d7007200fc43e887f111610bc3298fe108da02d40a28a7a8acf005c00c86d70de2192c1c891fe803300645b4888e8033005c32686e10732006438c8857109e43647c9908d13364ac40f586ff0bbe1ad446d9227130900661c1877d11b5005e3cd86490b26180443e83730ace00ec01c8019002e15cc0ad81768f3719242c98039007a248444982210cb60ac412e46498c9226e42c989210f360dcc481479b8efa23843cd88611f660bba3cdc039007e23ac7f889b08acf195c01c803f085e159c23846498b2619243be88cf121e0dcc477837d206e261403680710a82051479d46498f3619243fc90370efa23123fcc06d007a01c42a081450efa1fe4766464983861e6c324806d007a01c41cc83731f8223a448c88f7206e0df42a081451d4d23a636c86f10ca2428c15c89710296177c1d583a70b7e167419f90d9028a211c38547f9838601b401c80710a8205142f788d50572351c11e8f0c8f372474a0f88db0386507c46d879b06fa23f48d486bf23311e6e036803b007a00fc0388ea51b7e13947538ea90ae215022c9c5930f361df449b860106e623a483287f91f5e24ec4678883245a23ba49dd0650fe61f7c3fa90d9099e1b6c37885ad078a191c4f4893b0b7a13bc41a85df05e6253a474c03d007e232c49f887f11d22ec61e281c306fa3a924a7d2b111a524de4c288db129e27a40e18601111d1e6e036803b007e01c42b5879b0a8254ea3cdc56b007600e45d8459393722f343cd8521126e15ec2c989570aca00ec01f8de509ca3d7a2c9c9b90b2641943fb886711d626c45f68bef8efa23825f6d0ef1126070c4c6479b8f36255c83a898c8f372f343cd806d00e2164c4dc8bef112609042b28bed0a7a15ec79e4befa1de26c42f7898c979b1e6c03680710b2626e421e8ad90a82051452489b121de224c11e8bed179a15d25f6c03b007e54ea5e6c399057255cc5e68efc8f3701b403889b900721e6c2a0814507320dcc69c8bcd8722240a3cdc9b9007600e401f879b0a4224dc2bd8d1509ca34fa3cdcbcd00da00e40388d490f3635125e6c0391a8e00e42c68d4c8b2726e4036803d007e01c45e685930a82051475b83c51319164e01e803f17da164c01d803d17de37142728ec897df00f401f8eb897db00f401f8ebf17da00ec01e844717de163c76184e51b852fbe01d803d1d9613946e34bed807a)) (q (ReplayFast.packedGroup 6 0x1cfc37b85af07ae2424491883725561334473915f11910bc6028804b091e076c2bf8435092219c449688cd10ce1cfc445802100d20f5c93389168223076c028804b091e15fc21a84910ce2222c36a86a3022241e4430906d299a1c844d2411180a2012c445811105e21b844ba42f18daa1c82088c6a303b641e4433873f02220bc41eb890885e31a8c83c886120da1b540ed82f1299a24e2088c0510096123c0ed857f086a1244316943911160f54351907910c241b4a66811087af127444141118d4641e44308fb30daa044445f8837255646ec451889b05de21c2088c6d50e42248c436849d02210f5635180510096123c83c886510361b540ed857f086a124432e943905e246fc1ea88bf112e190c15186830bc226421eac6a30eb50bc6028804b091e076c178857e83b70f540ed83d71f7a242c010806907960194025804d00d215044a986f1028a1b6c5248f6b1eb6368c70e894b088a06348ff897112b50f5e0ed8fbd003a006c278815b07ae019402680690846150441d88ff0de20514aa38e4703123872278c04b00a20f5403480650a8200840ed83cb009e019c27884910c6e48fa278c66d0ce218147bf8f711ed236ac7748f791ec207dc060803709e1227e71281871b55224e0be8d5e90770534902909487af14ec47343d583b63ef40258051127a24341ea896b0cda12441eb8967107622ac1c9873312e240ac4ba483b8c6e0ae488743d59f7a24f402580511116019402680690cc20f5433a94390b3e0e2c1eb89670dee1cb441d889312e90f5e37e950087ab3ef449e804f11560f54826896687ab1bdc30b41db80a2012c215888b03b311a4010806907990446028804f0082012c0268e191dca3d946cf810f0222076c0ec83d507ae02cc7e6488f80ca01440268069111d224e390888f8d6e1af452a488b8c3a188c24848898d6e1af428b48838096013470c8d9f030216223d6c37f0f5921fe096812b0e1521f60c281831ac121e6a669025119921d683d9105042a12bc336842b091a506c207842c8d4b1c4c21584af0ca619b42da932307de419c352849090df0c9c36947f98916407a3bec08526651cee09a93a125411a9624594168c3317ec8064607847e42f2300c0172799128e01884a28bf334d46a787051a8d17661fe8037019604ac3a145bf806202ec39d45158186032c6a144f187ee0ecc274c0490a52147c50b44e38de21bdc5ca443181864f42212c65504be096431681bb20690c4e0428312877b04a406583bc862f051456c851f15f10bce0b080f722764cac04783731f7a056a155c4f10d4a13a20dec33705020ce2038c017009a3f92037c02708622e2499e847080db17e434b406b8c3a18b4130403f9af609ac72b403d8dc62ada01cc6e7240d005e155806d0c0219a401c80170cb252fc9b781ad130a0a84112863d11fa0e3c01e899b0bc24b44827403d8556005c01c877d11b619649b7822511fa0b2c300838f130a1b9c2d6806d035a18f43168219297e0a84334803d2052219443191d9106a1bf42668930807b0aac00b80390cb24dbc036862d00e21bbc37c917907de24c200bc039111e1804036801700720a8c0d640178efa00e400b88da80773a6418b8d32802f00e4447806d00722614035801700de0b1c01e81c31d3100e615581bd007219644444039884a06f4037806d0c02005c035803d058e0e543fc81bd0c0219a43be86f100de01b40388607084a01ac00b82c709c6145446786dd110600ec01f80391b9e32341798ef6807300ec01c824105f6344228ac039007a1b6431e85eb1d2e4bf46988ef905ea2f22271c06b00da005c03782c70efa180401e897f11aa222c1ca81c30ff110960de806f00da01c4303877d0c0200e401e803f054252fc271897f11aa222c1ca81c30726109411f8d2089c70a84a5f81bd00de01b403886070efa1804151888310ea0e541c985eb0db21bc401e803f28ea109417a8eb2837b01bc03680710c0e1bc43be8601007600f427181bd05420a8ca5f888310f221d436c85eb071e0524a3982f505ee3722271c6f1055601b4300803b007225fc47b88d50b5a1b641c782cb24ae21847d99021028e52340bb856b129106f6037806d00e20aac303877d0c0219a40de865926de086431684e311de0e3c4c3886510c61e4c406938704ea257c0eb8bc712f21bfc2ec44e380de01b403886070de21804334803b0db218f42f5946f0d064bf41c7882b11821f6428a85be837b01b4300801700d601bc16384e3110606f443c44e380de01b403886070c02138c47788cf071e0f1a271c03d0bd651bc74b838f0386230218bc2411df50aae155806d1362180400b806b00de0c5c15082c713722634155946f071e50244814317855601b44d8860109c60a8c18b44e3855618044dc86f109c621bc41344e389c60aac03689b10c0219a44d0868289c70aac03689b10c860c5ea5f889280db186401e803f00da138c43e837d10fe227c47782fb062d21fe30c887f00d9227e01d8039007a372c1208d1691330bd417b8dca90fb01b4271931b0c3221f4460887f8c0200e401e83950726522243ec4e32636236c3788601071e495c43089f5208e3ecc42f88ca89c70aac5f782ab00da180430c8039007e0df44818393243e21848238ff11242138cab9895689c744443558f9c80db0aac03684e31319) (q (ReplayFast.packedGroup 6 0x2014533435f86ba288c510835f128a279a1afc6d70de20e447d291ff0c16192c84a89f70ad2282a1aec88506ba27dca0f91a90ae6275435b86bd0d7e1b5451086f106be28540a28577141625fc8d989e7028e0b2c1c884c10e5e27144fa8863143e2034540906e8aef1bc4267819311a61f6c19f84eb066a3fd45cc435f86ba40dc4fb435d94421bc436d8a910ae215dc5058423099e3d544b89387143e3f4467e8f3f0c7619844f3835d06be1d322bbca910ae2288436d86f1110a25fc4f38ac5259e158c66789d50aee0b2c3978a01161a218a562c88512fe0e444f34a91944222140a28a91141625fc2b58fbd13ce14dc1c88f4c95231b6c378903f099e199433485b1032628744e282c9107e5202543c2d9039d2a0e0ff90ce9503177c2f392b1143929ee0b08e62928b299c430906d0de20dcc4e28393128a282c52b91dc928b473c4fb88851289299e90f908d138a0e6c50e4a55872a41741a68a55281d297e0e7835728a129560b288b294331b6c50c4a278c4a48fa4b1c57912c5285e03d91c893a3347c73f84471d0926de4e883811521159e2b388cc933b54044ce49a185962f8a4cfc6e50dd22b3a4ccc6650cc22a021dcc41507720f324cac0e71c1d25de072938892e70d0c14044418c82206c220882c92271bc439541db86fe076a308c4d50afa1f32307c0cb0e161c1c43f91ae8b63184430785b082b3055c0ac48d1809e06c42ac48b9a30e112244ad53d08911ece224872f0e621fdc91546a585aa0c4a156c201055915261c792568893219c39886690e5e1be444a88590d4a491c82787b311724c6c224897315aa4ba4468444990ce491c42c86a50e5e1be43988669099e1a8c30885450fe61f7ca7a85491faa112245cc993178522564338657a48e3f540d644498892053432b46a5a9b218247c746138c26292a2a4c91310ce491c4bb85490fb6133c9238fd50e5e1cc435186f90c1219a4a7a88950892195e526905f15f1184e82f8af6889319743348613132a0dcc2248657035a12bc53186a50d39112645c8a5b089229f24cac66913272dfc82f8a8a92ef244c433921d12e7413c4a1ca9706e62a0a489c8670f6648a4433873091a319443918a27150602141cc946c9193100c443c12f275d21ae081833f062920262b984688fcb19b43288696840b0814a7d408b811602b22fdc1e30bf654c2347c419099107a637f86712a0241341f7923d03d2082c3e686c9124e10dc8d1849708320354347884a8f9b48f4826820b03d20fbc37f86712a0226542889149022e04dc48189a1092d1e7e151949c8e0702aca6191968dcf190c4db46df9daa3b042e38e908b83035c163444d806e00cc0a282aa85ff1b7c4cf82ff128615ac4b88993006e25dc4cc92db10123e4c435897f12e62a5a17fc8c911a225dc37385ad089a2a5c1658035006e00cc26794f50fc21f6c3f290d90e961e7c2e082ff0e062662226d409006e221c22688d1099e1ba4a7a87e121b238f44bb444d910e1b7c4cf941f1226193c36f899f006200dca0f8913084611343e687df13721b6c4cc48c98dbe267ca0f8913006200d446489769373133ca7a49b7806200d45ae46df806a00dc36f897693634ddc17d87830ec611124d6c2f72585005e00b908e9343005c5ab4379802e0de24cdc01717710c0600b830082b3005c0ac4995802e26da350c0170d41264600b8a66931b005c5784985802e410a4bfc017158925e600b94e092d7005c88d43ad802e0eb24b1c01728f1257e00b949a8977005c25d4559802e15624abc01728cd131e00b84c6854f005c15342db802e0b6a4a7c0172171252600b917e928b005c822493f802e41f249dc017273924de00b93129263005c946492b802e4912493c01722310ade00b82b69243005c889491d802e445215dc0170575246600b8f84922b005c7c3490b802e42da481c01720a923fe00b904091fb005c81c4843802e210a47bc0171fc500be00b802e80ff005c03f48ef8cd21d3a473c23f04763492470cd37047a3aaa46dc017082e425a46ad0d7031a061470048d38b022a1a467c57b23ed0a36024828c9197012489f46ad8df21ab239ac0350e691d3e37c874e901f18d440744ed843a13b23dac6690f691e260f8878889df1b9427748c98c8e2d4a462c6472949111608e84449183039c9c443d987ea0f6245ec0d3174d0e6e1cd8be489a707c49f6442789a6109a45bc4d714bd136617084d8916b02149bf48b3810a471a456c085282922ae04293a6914b021496b4319810a0c6218ac08506291bb604286ec913702149a346b98d721aec35e86b70609220e0bf94fc90e3021498e486d810a456a41bc6f922f5203e31291648eeb1b9c407475b8de251ca001c12300051cce31794228c0b4e0400344f1802e106c10a90c6888b03940824431a7424cd21ebc08506350a36065828c87ab111c21842f19d1a3d5c0c28dac83b741b47d982cb259a18341b341d9867a0cd407d94828223012c028848f03b615fc21a8491287219b43388111116a24bc5d983930e66218c40689ad0eea260a088c1db00a2012c247857f086a12443389439111604440ec88ab12ce448443290d912c6178496983c108d240b448641d980a2012c24781db0afe10d444581d900960144445848f03b615fc21a84910c5a197408882f1211a218483694cd10ce) (ReplayFast.packedGroup 6 0x60c77f4cc7817a030c68644df8aa6137a661cc9702f12fee5fd8e84998304740938e0c995332a47894c1ba096306a5f9c0c917e532ee08f812b1c1932a676d85c71e112fbe7f98b4117de042a653cda11c8a061c70d489f913e392a652cca51c6638040c48e78994b329472181831bed32960bf917484ff121413f4ca182fa364a616cf711e1e19fc7bf4bfd985a2ff262ac417099130b66168d6f030237da616c17d02f6358a510cc2d1c71224e62a8a21112637f264ec435085615d264dc033219d326604480ac992f15442ba4a87950e05bc3194a878c3e18bc2344311862a2a1c1884c658d9e1b3463242db85b60c5264aca8d093a2a4a4eac04513a9324603e8c90992701dc039853c992301e429e4c55944237ca0fccc5503f23a4c0fe8ef2991f10ac9cd42618c3e18c41304c8d8c3e18c412f48418c4647323dfc61d0f7d20ce36e883310812d262f585e71691322e32d846e990706cc0e9430ba78e0c2c0ad49039206124212bc25727dd31f6517837f13d931ce63a8c15188626546554c6daa2a1a125edcbdb1b6e36e417a8dba8ff718fc321927a88cb1fec2328bb698d3009463449d58092275262ac1f918a92eb633b85b50bfa2eb2633c033006a00c46874bd1804e52da5aec00704b22f446478c9b13ce319a5abcb5d16ad31a6014815a98cb040447e4bd9819610148674b5797b22d5c6b2818d1bd931760bd81831c8107e610081f903fe0c6c74f45bf8086020401887470b7e1d4c151809c98b7316c78183f51e0d316e20083fb1e01315662a831b86362ee262ac1fb04063a5a3acce5b0cfe39aa2dfc7590b7d310696087a0987f013c103807e97b72f6c17b82f91ca530f62448f089877361471c81871c1130d67318d8503023822616ce6302f6382246ac8d51b2639e40c08e14985308a411081ce9847049c0948f209843031c05d8da097d7080c5f54c1f818e032c68f4bf981962fe2609cd4321663682608d38b013a02046cc4c0b861602b23acc75925312d765ab8b5d030a060c6aa4c0783960d5c1884c05841a084c18846898d1235c405d8d1c97fb38cc6be81871c012fee6d081811c352fe605e8da081ff104407f4689818602f4685453f883614fa343c6890c121a1a07fc0d901fd2fde31f8643112d2fd67228e8502f6386a5e6c3af02822f324eac0431ab908f611e89d497e702fc0628d0897df008c0564bed9c5206046d740ff861603fa02dc04900b52fae203936c97cb036426445d98ebe17625eec653295524b627a892c97af05049ea4bcd834601fa5e4c3fd21a12f1e388857e8c67187c317846c8c5318a4319848c90df4ccc042886e860f021418386d2977f0944a594bb997722efc10081f31db92efe5dc8ed703ee3bca5dcc1f5040607fc76c4ba79dbe07cc77a4b9985ee0bec74e40fd8c72155407e4b6b825636325b4c13706011ee61018cc6870b53dc1b087650f720e124b5c2dd12d5234e26788d28eeb1bf428b44ed85960df427690590ee92d766f88e2d030235a25abcb57031605fc0c48d5696af2f640be817b1ab521be27e886e94e32d4c538817b1ac12d4e7188a711af12d167b88d4b088e3d82470c1fb03fe3a6201dc03b22462382394cd531b6a061c6d845b18b621ca2586c41109912bc606b8b1e87930e0410e864d07920d9a41dc42310752b9e04285b50dfe4bb2300c13f01ba1802324c21d0c912b163268b6a839b06cc0e64a91804602da540c03326c90ede0d885d1009e10547fa8fd311fe0eda538c17d17b9299e03c8a708f1b070c861878d249d288e28f8fd9119928860868dfd02f606046b54a1f8b06391250ece6d1e42160c78f4a15885619c42484a0b8ffa161a500c4fd067122e626788b893ef3f647ea479da57a3dd201cc0390f3a38f24f3c24113ab16ec1ae49c580ee01f41634945806e00d40188d229233184454b48859bea06046b642ab878a20443f182aa90bb218c8274805851e11dc31c474d872627021bdc39314610d961b2883486bb0d741bd839513cd15de336850e89971274930437b86ba0e2c2bb8a1f1faa2184836837b299a288a1bdc35d073227141bd8577143e132c4ea8a21142a507c4fb81451491132e1ae838b06f628542bb8a1f1faa21847d988630fd20b2c90a90211416051c2b58fc5144227dc378849d086a3ee42ae8a01256a132c41b94048aef0d741c58a21248e21841cc85771f662714511931b13aa0b2c90a89f5141515de1bd8a1506ba0e2c442906d1f1e42b48b48609141627dc398856913361d321bdc35d071615dc4ea837b1446076c430921f073227121bdd29506f515de510837b2636288c37881a5232a427c505437b86ba0e2c50f837b10c621844068577140228844028a2303b6275416a834d116a229435281191fea3e9c19c85e70dfe2872402cff313aa0b2c36e8ba9270e1adc30e84cd2ae2486450e4577943e0dec430906d144215dc51186d7156d15de2bb94b9141515de50f885d06f70d741c58fd486bf3a8c78a82f91bad0d76442835d14460d7c2bb89e705ba0dec50591fb14410dee2b2815712320dea2bbc35d144628841af957925be27521afc57713ce28541af835d14460e44664860b14161d349238a208e9b218c43087df03b6275416a834d062a22ec0818a010dc23ca2305c391029a3eb22bbc35d144655cc82e8a0b028e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fdc0bc8cfb01564aa40dc822915e105567be815502f20a9c06f800301c212ac11982ff05b30b640848313041a01fa17fc4ab005a05e40a883cd021655ac53390a928f908ce00182a701c206e422c842f08fa1c4423c82a10932511c89383a9071609f44b9944f04662664205886510361a1c342863f08c908ce6c68bb2836f1adc9fd4155854e0554001894901c21c4467d8163037200b416d8f7d0156126423e8479255208a40db94270bb602ac1508147224e0ea41c589990816219440d82331a1e1a12119c23308150a9e00184b109560a9a119c8611f6608cc56d8def16450a9e3a683ae800710d4001855b08fe05cc9df8bfc8007038450b815100063df423f811911a906e621a8559127e154c2e5400381c206e41cc8002853704bc5f5426b81b23262001c151054e285c08c843505aa0d34352831502c609ac23f800284d7155c468803f8d8a0ce2001c2d5010a0b9c1c581470e22154c23c8ae70da60cb41e48bbd093200fc2088002807f0f245de849907a2000e2348003006e00c417f8d3d0b8e3502001c40b10ce1cfc00184df0b09000e20588670ee61cfc5dc89d50d1209ac14d83ad1cbe063c001803e875b04b41d6429b8b160a6c3d6426b98b609ac67647ad9b0e09ac77844698816219c39f88650f2611a42c58d8103023812234c46909bf149c28f8a6288d34ad4405852703590a9e50b8ddb02162f940bc41b9854e06e2205c9990e610a9e21a834d0d4a0a9c0e4855308f224fc14994128373038450b8151021605e45f28f7d02aa10d4388855308fa0a4c12b893f12f2088c0dc8639063e09541d743c9938a4aea1d6cbb90d122664398926310ce1cfc2c283ad1b52060471143ad880e1d243d380051a61000e203812300061d2473387a7000903864a480e0872f08ac1cb90b0861f1bc4293921a8527104420583be81c30c3c07086532a1a02a414983ad085e1c4426f429381c20c3c329950d015210bc234871109be0ae41e48d75127e1054149874d0749137ea10865308d21024407430f895e0386070817502e60c3c94193bf11250c3e33684350caa2452076c30f10c1038656380e102a203b425a84b9124204ec7fb8357021508ce433873f10c241b47c78fcb24c903b607080ed0972248425a8109046503b60768f9f09be0ea22aac2b9075d137e1c581471efa126423c83430f5903b607084b5086a3e7c38884df1efa11e41a180ec89bf22d4119c90b075d03b61d489711bda0ebc99482331b1903860a887110caa0afc0768aaf1b92137c2aa8dc30cda088c34d893f154a1224207874d014e0382557c0ed096a12e43a6c35506a601fa076c2bf02a21c441d2838b0e9a37246eb84df0aaa370c11180ed127d2a9615f86550cda1a6c97783be81db0afc32a866d0d36177c4b89557077e0f4c24483eb081e180c10894b501da432c54b837f154a2b545bb8aae81db37c4417886516aa03b45db47ad9c161eb43708a97062e1bdc90d4e0b8dc2382c923908d15a9382e430886720da1cfc8978fcb153d1d360a884351b8e12d41118559127e137c23c941286f737cc1c8837b07061d326fecf4d1e92160c73a4df3872237ca6fdc3f7275d37de36b91ee9be70e4c5274df18e5e491c37c8b7e9bdf0b2c81091f906dd37b654b8a2915ae36e45e14de58db21c225decbbd0d1d376e03b807b115f042c49043c9845222ba17ecfb320da0f22149c66d086a1c44257865308d2543414982fc9baf3ce473885831e6937266e48e889b9f06cca584dc99ede160c7bb4dc78e2241ca045c0d9011537166bc818d1bfd370e32a90569b7f188c315869c9ad30e446b448f19b4e23c26ddc6270c3e454c34b4db987224ba47da92468b63133c2d84d9b88fe2ff2676cced08020fd46cd4d679bde359c0c08e2a9b6f106c20b869a9b4f106c20b869e99ab104c66a4cdd800e10041fa8cdc9b2f3ebca054d95809601442474d8d9ed24b1c7744d898dee45748464d7ba05642326bac6532a6d35c60c987fc9ad7161c39f84489ad30e4c5254d6587222c0a6b0c3911645357e591838f151135768a88c5e851305fc7ab427d84fa0a2431c426da21a09a41368d829aaf355c6adcd5b0312062c6b14d5b9ade06346fb4d579b2638540c38e429aab05fc7a54b53829a22e2538cfb90ae92216538888516a5353e623817b18613526a828e8c9a8b1b5ca314d3f9eaa38940c68daa96cf008ca4b406f814a01ba0ecc6d103b129c60a38a708f3f190c3cf452d86a614b245bc433116d2506323894090e3198c8ec46f38de621c2251c0c309450ab606682ac931b1b8c5b346fd8dfa263269ccdab1d1605f4725431b9cb2381c0c08d8285f337a417c8f2483f30c6c0fc4d319c1606046c44ced9b2e0fec6ca42f985f23b4a5a4cf751f023c422fac4050be9114e5a48cec85270f040038293051e114a695d0291a5340c41814d278c3a189414b4d2593e60a8c5294d23a662460419a47598eb239a2690cda71d1206047104d1d87060df45764d17841a342a68ac03321fd344696486849a1f18f4321835c9a170c440ea4d099d1a33c6726817b1c4d33b69c18b4c99cf058c5fe4ce5818203346c24ce3834a14da402c80510952fce0fd81f51d211a265f9868899af04940958dd499ab105c2334ccd858e0eaa532ca651ce5332e2b7853697db2fb47474cc99c12) (ReplayFast.packedGroup 6 0x187c12f8ce107fe06743bb90c9196607e49f38bb91896011c5e78c790c0e30da0fccbf10c3e189c34d863104be33841ff85b50b724ccc0e981f91aba2604625846515a608f41bf887a96bb315c9af8b5d230a187c313869b19c216041d58bb5064226061ff8c1d1aba312c302898098d7001c1e08fe698af189c30f85b50d3a17f25b5c007078212cc2548c6f16d6328a47ec6970b6517662b7816f02ce17623ddcdf1062917662c085b50b721eec93488fd2506315c1d4828126b6176262bc581250616e49348c1b18020ffc191935b1857001c01b8c61190e30aa47ec5b924d2035c1ff86270b6a028ca4582b111fa17f48248fbb18022a449ad8c611873001c01b8c2b8966433a3ddcc2b07561eec941832118351eee051832118c91dee2298b4a89531eec624819d0ef61f142548c708f77001c01b8061219e1eec2548c569857189c30f85b50d3a17f45da934d03592d0e1c08b4297ab30ac66c45bb800e31ac2dd8cb88947128c10181f718f5128e65581f5190910060038cb917aa30e420084a29967001c6598bd507aa30e2656d35f02de31fe13089e7800e32f46838bdf13ce31da14fc6270c624a0c14f8af091cf32f460b82fb18ed08f6367831316ba4ccc11e88e70cfe35722dbc5b90b6e15d449f8170988b37c412e4c27a6be0972604c007006e12cc09290ce978b04940958c088bb3001c6308ce918ee305c6228cad03f617649db425d8c62187c12e800707822f12021c043218231fa612d39502f64ccc6128583184d37d61308df5000d08f60038bd518d608f465c4df18b724a2a670c4b318ae03346264cd9800e24241e28928996f33640034c4b800e00dc3a190cf2192315c61993e31795312662481f11895321e63b81f1190d3166629812d196d30768c18c1c97e337c48b68c58808701240218bf087ff001c1fe83ff19c130069ba8c009beb31246298bcb13ce317a6f8c12f025a314260ecc5902463072638cc8103e231c26f7c06900c613226f6c537000530367fc86a506661bfc6064ddb880e51025e2d00f178a0d726e9c6270c3e374c34c409980d2019c21640178132005a6e9d0030d39370e242866d08fe506434e4d739e96160c7a84a798d1629e26acc121025638025e3cbc71ab12e9e3888fea96ef2ddc5d346c18d8206140bf8d6e9acf36c40c08d529ab341c42bf4be59ace2f946b981871bf12f960be817b1ab10cde5f2833688b312c422c4dc186664cbc0f64da99ea63d343828f18943f287c72446918d161a4404a4cd987ea0ffc66c4da3805a0f2a6cfc60300ee103c4074d918b6a1c4421a92589b1b1c0419c4d898de24be43854d8795d20e3c52c405b83ee016a2d9c5b318062b4a6c0ccc71612347a6bbca11054629b213bc66904ed09b61368eff1db609c46c24a25944a351a6bac62521d907f610181fd1d35174e2e98fbe8da31b4428b4d6d85ea1cd26b0c0e50ecd350e6a18e8307fe39ea6a1c40307fa39f26a0ce5d0e0a398269ec41704c507a62da81e897332e646e082f51ba534c6066914e98db088c4934a0b98da16223b4c193141513b627687689a270e3c6cb9398903f086c40f4d0b8de21b5c9074cf987ee42fa677d1b110c533b6378903e89db0e2c27642478c860a8c10d824698bb16bc6c4495d8a42257262dc6f9228d119623294a897d71b5c3834be98bfe2fa4920461980fe242c30c4833859620ca5f4c10d24bd2f96104833c977b17ac91346ad85961ab238cd0fd0e3219341ae470d9f6a0bfa350c66d1b2a18ac35986a08c57188c31586968d131c3499043c987921a2473b479581021e525cfc033238a23025bbc1f503fe3b6a584ccc7017635f2564c1b3113518ce00383c10c652abe2938b9e954b00cc0188d129527147c2938b3094eb30cc0c58be89167149c28f8ab285b722cc5e882da943f287c7194a259a3e160c6a14a1b844233ba3cec79d1d1927561088d0a92e703140ff897285130a2474649d38822466a468c8d11c99266e23b86930d1a5062468cf111a9a37a47a088d11e4925ce11f87510c0d2346460924d0c0d224e043937303ca00ba1e4c689079121b62469285091d1f0616a831484d309a40f9914e8ee71dcc0bf8a748ee739040c28d6c8d131a243b947ad857250c23b9cc5d1be91b2e312862d0d35041609481048d8338cc6be818b1cf1022e346808a8d1305fc0bd8e128d0f3d5c0c18e2680071a1c001857f19f11a1e4cd80028bb70ae400c45cb9b22384c0c08e768ab717ac436455987220f1a2a9c3931bed137e1a687c10d49137626f84dd0706434a26fcac915260e044e944dd94360df4588407d87a20f3c03e93a28007000c56c418fa7fe063a26dcfd31a2d11a61288d16870b09041c2446184064aca22cc4ab0e990b6616c8da2879338c40c48dfe875b1b04365833681171a4c15f808a861f12d425c8ff685b3367c2c18d768007000c16c42ff871e408216cc57f1ef90a9e370830e84fb1044238423380ee517a114ca2520c251141be8b148007000c56341b9872227ba0aacd61072204ee4f58383153103860f58332814b0214976400381c2000c0aa8fc702e605d426e80a9014a04ec0858357095601fa052cfc709ba05d405284db005e11840548173085e2c2438883af075209f44e28a6705b2042a0aac00301c21c4415380df02aa084c7be847d0956)) (q (ReplayFast.packedGroup 6 0x2c8c3fb886711d62c9243dd1c1099e55042a3d1ad15d512562b7857110f612545ac84cf16b623ac43090470a8d125643d857120ca1fdc433921f211a12544758373151121ee2b791c1099e42b48d68861243e0dcc52d486f8cc25362425c3830b2517b62ef85e70bd9204e10f92150d6251da402d1591a911fe615f83ae8fcf55646a44007800e2e9a3ddc00714f11a4600386908ef7001c5e34773800e266a183c007060d022e003808a8ee3001c6e340a5800e029226dc00709b51cee003880484ff001c13f4257800e095a391c00710dd03f600380fc876f001c1db4431800e10c238fc0070e751c2600387f88da7001c7e946cf800e22ea366c00728311b0e0039066812b001c04a46c1800e505a35dc00711211a6600394688d2f001ca104695800e4dc2182c00706091a2600393f48c93001c9944331800e0cc231cc00726691156003845481e7001c0794633800e3f22318c007109518be003902e8c4f001c31c461f800e1b4a302c21f226517661c890288b87150c55b884f1f2611ee475921f211a11ec53645bb907e183a2dcc671053916de3308665178116ce003866d0c4a18dc2d945b58c4a18b434b45b39b8612422cec51322e24c2a274c00722e24a8a1c4c3892175130e1c88393149912ce3f391b48953150c6b28df6894719847c1871e892b2f0c1cd8a8a88f70e6c5ca44599a52423220ed2b1152d1006100914e87ff535c0d643f18de21c221eac6f116410de61bc87731c62062c6bc43798ee639da18cc34d0f810a7e1c586c0850319a468942618d12123a12fc04b1125096e2938a48847b026c58441d98d8a07620fed02b20f21a8c21186ab294215120fcc6e5128104062b88bee81330fdc274405580662f22021ca5f03a500de3268648802f07ec4ca400799fe001c00b806500d21504003913101320144027804d0b6a33d46179011125a337a00bc00700a2013436186cd0ade005c2e1896d17a9005e2b780070132014402680690b1a163c6dd9131002e3364409897b0c0a262200bd1310132014402685b5125e260c4cb90611025001e68181f9000e005c0b5816d0746421c130869513cd005e0fc8007002e00dc0b781650d2a31fc94788a504bd00de00b81f9210e3764003869507aa1a542dc85b507520a0425190871806376423c8cdd0086189c0b3845f0202100423f8ad307ca52cc01193b117e24d3456a80372025005e0fc80070d2a32b40fc839d000e096c109801700aa11642db40558c4e1a542dc926902ce117c18c83e500a9001e0fc86270d9e187c003816b0746421c18a8c03074207f434b8ad31a0d07f636786c30b6a17f45c38334800f187c35d872303f2005c00383c1053e0ffc1f8816f02ca2a1c0fe928f1fd2042445282bb0aea247400383c10afa122429b841c83fb001c1e0801703f20de414f83f1150e05940b783ff03fa29c429b41fd84c237d4367831308f632e40fe823c88f7309426e43f187fe421c6ec83f0885b008ca5941018d9a1b3c08084951835100665c8c5f195631d460a8c4309662f140fd8b9e87ff402c9a08ad8853f0de40fc8017053e32b4313861f0d2e0c641a6928e8633341c00383c10d9e16d4807831911ce4de214fc0070782334436186270b6a402c2fe8fef268219dc207804329160e745c38fe9053e05bc1ff86b509b90ffe62984b30b750fc6313861f11f90f5699c89e68427037c20b894e83f3084c0b581f9075d097e23f891c83f3084c0b781f9184d096e30f937c842731ac313861f0426096c6db826284bb049c5cf425b8c62187c0b6825f0b6a17f412e86cf0b721eec0e94213875e084c635801704b637c464680a302ce263c632425b8c3e18c412d89e70c3e189c34c83d5176a105c95c43d5835a1b3c18c85b51766239ca228d068427005c635841b23a210b201bc4b31836001c01b83c10b6a0cac63993af12d23dcc5654055a506001c1e08055181d07e62da85fd1ba6189c30f8f9f0d39015653a817f030a2f9a00bc05503f2084c34a85990b3a160431786310b6a16e40b7816507aa2fc41d48281094631841f884c308f6005c9a743f1996e010c61c43d58d2a0f5214fcc011855084e02a859d03f2084c6e983ae842716742da85fd02de309c1d741f980aa1664635405583f218cc3138055000e187c2da821320161a5c6838ce917be1814223877a842707e431380550b3618c430f85b50ee217f412f8c45075d07e60b780550c3e189c36785b903f249a480583190d2e16cc02a86270c3e07e42dc92690d9e0c648058697197a035c00383c119a2166c2c08213073a050c18080430ade059c1f891eb2506306c191829e87e331dc313861f0d2e412460b82fb18122b4c62f41f980aa16342cd83ab075e15bc0b381f925060c8444241f9814631941f8936080ab06942ec8c6b02ca07e402a840107ab4d7c63f405587fe160431385b50bfa3fbc2d4867729162e1c2078fe900860f545f8950b16d601546248c4a87ab3fbc20780430b6a189c2fe948b1fd22e1c33b83ff0b022e8c02a8c1d1896312425980070782312c254819d18de1ddc0f890c9179e30dc1ea8c808b770ffc00383c11962316425444018b52542c737423d9bea001c1e08cb118b216ec488840083f331ac1bc81650bb215bc2b8858118ae2d740fc8bcb18a630cc5d68c4d12e631420fccbf10c62) (ReplayFast.packedGroup 6 0x2f40c28eff06562ddc9d782f71df5268e1fc84791e11266e9df84a7023204d44cb8f0d132a160c20189a3004e26dc1948d85030a3bfc1958b77133526de78684030b0604d477a93bf00e601e403d8995016e122478485ff0092266c10186031e25268e253811900e601344d18eff02fe061471c8d85011e4a148ac951d005d268e4cb8f0d0806160c2538119026a4efc4ca832b1db62ddc023899b8196326c6e844a7932e3c344ca819701de03dc6e88e39006605f40bf8d851dfe268423f84891e163c242c1832106562b645bb85ab021e19dc2534997932a265c4cd8f111dfe3bd49e093b11c7203bc195817d1ba23b6c5bb8d85008e268423f84891e163c241fb8b9f1df52686065847f1e15266e4cb83211dfd265e0bf8e3927823c424cacc9f025a04ac08f81251e1a3bd47048dd10d7303bc9df8325063a1ae427e861e9307085c47b49819842304c6108c1092f7065c5fd85832a4525a60fa81f71e4d255e10d82a310e1250683287f30fbe27a417d84ee8b4312dc2d0492d814a0b54500491d86fe0e044df448389061b4a488c79d15b1239e2f385e1162d20ce27b8a3e8f231e444db838306fe278a3c8cb0714260df456042438c9a45043c882428f5f02144b5923e8f370ea41d7838b21ed1a6691e857e8bb34efc18c45b98e2210d434c436781c20d9c2b88ad90a3e15ac29b89c286cf25c42dc8367259e2a9a1b3c9710b722d2c2d6891b01c2176429084cd0df20d9c56c8ded032e46c4400858686cf25c45a585ad270e2ea45a086250d7e27e491f8ae910662684165821d06fa178c3d783671e762d441c58b131b0d16e607085d911d6218c4068fa70b72114a2edc6712ae117660708971035a2d3496785d915d655cc1b9905d167a422c52d45d9899a1be455489a110c61762174d24715fa218a070c0e106e60ba2070c5db1666038456f8b311fe615c454f8b4113e20e442ed8b3301c20f1c94a8b2e85d329443cd8b2f11ce2a7c59886f116560ba491748e78bb62ccc7f980e08f37176c599929501c1176e2ed8b2f0cc218fc48888e715be0e4401b879b13e229449e28b2d16621bdc6a2491192222b7c473cb310de2239a488c5db165e18fc1c8837f153e0b545958b3111fb1bc42ad89868bb703842ed8adf11fa0dfc1c08a9f134627c247ec5db15be23f42a68b2691fb4b9c07045db8bb603840d29409244627c41c18a9e8bb703840d283950bb63cb41c98a5091cf03844848957232a2c9a070c0e11652239c59789f50afe14dc5498f7a91cf2cc459488eb10c620343788b2b152649da070c0e1153e2ccc3798adf281227c41b9946514a11bce1c881db86fe10ec0ed884f1f6d038659980e114a2487c430906d23562caa070d1ed15be0e4416a834d06320e649df80e1165a2cc482786f31655233e267876890470d344118318917742345d948938de2491c448d26d20dd21ee263890b0d391fae3fb873f0fd6426c83f8586909b0d34606484b87462352046c6ff011920de3f488368ff3339406393731a651c5e53f8a890bde2a2a315c4b7008618ac87586b38a6614d4485462b919e010a2ccc6d726210f2620d862b0d65010e021810f192632441e4839528120dcc66643c98086043c2c685650ade0f249dc8c930aa62f449dc86e1073247ac1d483ab23c21c5c42a884f101a3e4c3fc81ad1a92023c1418979108a1bbc83c43c98086043c42585990b1a15bc64983c910f62134442487ba6e602dc5b3817087930e648f5837907924a0c9df8170909b324c99b94911522123a144c2891c99212e2c6834d114a0c64a4881651a11010e25b80428e9f0ae40a5839903d6349a021c74f008616a23a7c5991096324c2c6874f2772154a3a7c5990b1a15bc3a78d09026e524429e8023109a369a3a7c13d0e9d213615f94b302e1212e2aa82b927b21a7a402c3a917a60eba3fcc51d067e229a3a7c53d08361a82322c69f27b20eba2a9c8051a11006615b8018892b1afc19a40438af6043c24a834d126a1fe42aa82c50f821a940b293bf0086009405b8bfc892b15bc087858f092a19b4a458553072a19122a9d0f3099e46b42618553109619a40a6884d0e9e2812425ca9b15d6212c4f6455394b628ec42589c8892b15bc2b2810f0b1e19b4a45849510f60e541cc855290f715bc2b2858f0cda522c24a86450aa60ae41d546458e2648fc31285b31aea069c87082c3058a23da2a9c6450aa60e446fb45538aa6290a322cb05157e0e3453645c3896e15ec8b544a98c96191459b44958c9a192c4f9410f8ae2159424a84a9173615bc59f8641173a170c5838391130e2194431881b0fd22034087857b0b5212645d09300821f25644aa858116ca543caa985211f4e043c2c78e871eda17cc5ec45c38ae2159436d856f167e19042e1886510c6206c406923f28120e541b9901720ba086450983ab07522e0c537943105462e5c1c988d5064a21c22e1c6f1245e0dcc53744a9892a15942e186e10ade2cec325887b16060e440d6916920a61bc42549553109e2e4c5b08f93245e495243dc4950aca170c2b78b3b035a45a4378884f1f2648bc1b98a6a8b8712542b285c30dc22adc4278f9311d63f541c88b048b8712542b286e1156e215c40d863f0cc2170c2d484990d0a0a841ca83aa892b15c42b7849510f6133c448954115d92246267954120ca))) (q (q (ReplayFast.packedGroup 6 0x117e3749508881319a459a43bd877a2b744108409270e0a62204c3bd15ba102443187df08be146454d8391077a2b74567889522722afcaa68ab28813146454d8391077a2b744108acf209e3f5456a81ad0cd61024554953f078a225455f856b1ec11026387857317ba1a5c2578875081216ca22fd127155110862678423226d0ef68428a3b084206b41de8abf0a322a6c4108661072200dc4ed82210d7510861de8abf0a322a6c2108a3b0b72276c21dc3810876213c92844218a322a6c46e8ac5243e276c430899120da45a455443bd8a3214ec54d439782961b0c23b839687730e44474433b865e1c8c9df426382560324541423d83fe080c341422d9ae639e20f4ce791942390a0f3c11112050756097823b1ad9073e82f81e881ff1c0484e81eb0bfe19cc0f3822d07da1bf44bc8117248103ae17d908081430ee4183401f9b1e03fc6be801f02be03ac6c5804d073e355a00fc0ff1afa007c0b58daa803f34340278d83009a358c6a9823d1afe0754883804d1ac6013c6c18d53047a35fc07f8d7d01d6362c00f802100ce01a417384450ec61d540e783cb046a10f405080c50746001211ec241136107566cc80ff1afa01a42728dab04c6369207fc23d01fe441c6bf411f82ca36aa07fc23d009a358c08f80511b3a013c6c1806500ce00d40f883bd1b320cec5568d531362075411a876301fe0a346d0433b809e360c11e804d1ac6343412089b106750ef60278d8303e200d40268d63023e01446ce832907ea0ef46868cc704821d0c4d890c91aa636ac9b581651add0ef61de8d53047a2ab21dec04f1b0607c401a804d1ac6047c0288d9d00ca018c03380691362075411a876318160a342108da0847b013c6c1804d1ac60194031806700d208f46a983bd198e03245fc800508be35fc4d882350842302a22fc01b177e108622f8daa877b0b9c0268d63047a354c22287630eaa1d7c019811f00a236740278d8300420ca402d8daf084235fc1de8743277a013c6c181f3000a007c03381cf24d208d4686944713010ef60288d9d00420fd41de442185ce01346b1823d1aa611143b187830066047c0288d9d009e360c0328067065207c47d0828d0e9234346d083f52852366211ec2e7009a358c08f80eb1b1601446ce804f1b06008403483091afe08f42108d0d04823e8439a878107ea1d4c6cc93dd01411086026819719cd08f60cb8cc702c6083e0268bfc81d701346b184210c7203ac1078d5281d701346b180eb02d2058c6be817b1add03ae686803100a2367401080eb047a14341fd83f5077a36ba286c639009e01346c181f51ac6048419493ae81d718e4210804d1ac604840ae8d6f01d6044c3b787a91fda143231cc6391aa60bdc6c7463985ce2ab2286c189000a0e846c94421809a358c0288d9d09ea3694279896c877b4ef46cc433b955a354a107c421211107de0fa876683ab0bec22241b3880604bc3a2402d8efa05c2002c02d1cc607540168e63000a04d461d8e091c72062477f839f1dea03ac6e881b31a664dcc77d829105ee2ddc96141b39ba200b47318005026a382471c81891dfe0e7c77a80eb1df60bdc9618dd1005a398c00281351c1238e40c48eff073e3bd477d89770ec61d54470820300a63c4c11a89d4826b3c3c0168a7a80af04f49df80ef26663fec27e80a4800b083c0ea80571e16001477a81b3082e04d20d9c0571e160374026874c826b104478240059c72015c78581b30eca1ea409a841708323c340028f12826b04cc02680571e16037403f8e3903661d943d481d51ba204d47868017000a3a641088f12826b04cc09a8540836707546e888c11df5015e02b81d51ba2065c3bf8ef51df6083c71c88c10eca1ea40fb405783aa083c0998dd11df60c6482e83a706460d4c71c8eff03460cec26c804d0e9a0fcc76d80470066327c788818b27621c7c6c28f0d025206cc74c82fb03e253dc3ae87630f0e015c3a441b399b600940d980b71a4e1c2219dce391dfe0d8424c813502320764788818b0afe36148d98a911a4e052c35d94ff044207340aa8e9905f63252107c1611e1d07de093833f05ee0e9c4cd834483c309643df8a1a83ab05ac78740579db6327c02b87f919ca0994693848909a607843848e99159232a209ac1a51cc600b67878197026a288401681671a6500b609a8e09032e288461a8f1102ca37446648efb0aa20cec31c847f1e1614344d08045132a00b4789869f03ee433c3a48763088a0b9c17d8e99041e07546348cda83ab0b9c2a1849d1f2a08d40ea402d826a38240cb8a21186a3c440b28dd101ca3bec19d847f1e16265c7868f05077a0b9c17d8e99277a00b49a3499782861634a2641f783ee0c7c76d433b9dea065c09a8a21186a18e47048f1108fe3c2c286808f1342012c02289951e1e05942a88dd105b63bec4bb876306761d2474c8b77040606c49a38f128c7300cc0188dd102c634ca286c3f7187904d678889971e1a065c09a85831e1611fc6c281851dfe129e19083ae826b265c78681350a0e14342858f0913463744019863907f201244ca84a7219d18e606580bd1e1611fc6c244a7826a141c2538c9f136e3bd45bb88e107ae045431c49b7832e0c841d549a3993e0294999499b86562dda09ac99b1e1611fc4cb8f0d13363c2c4d193bf094e046409a8ef51ba200cc4ca83291b0a) (ReplayFast.packedGroup 6 0x6c28640ff803603fa315c01b0f5d189e00d862a8033006c00c461b80361aca30cc01b10f5010e00d80428427006c109460180361802301c01b1205167e00d8dec8a27006c30c42db80360b6a278c01b14e50c3e00d830e8007006c00144c980361d32263c01b291d12ee00d8bcc82b3006c0ac44a58036258a24dc01b207911f600d88da88bb006c2784421803625fa1edc01b13090ece00d896a86e3006c25d430b80365312166c01b098d0aee00d894e856f006c4a44273803624fa138c01b127509be00d8936841f006c7c841f7803624c209ac01b1255030600d892680ff006c15b406580360aea027c01b1229013600d890a8097006c47f40418036210a017c01b005d008600d807e803f387c70085831c35007632189568037008400f804100ca007400d84b71369006e032801b003e0694027804b009a04d4166829516ae23ec15881470722223485a8faf10d2030209ac3990035030692180c080cb006c025804f0042126406086f9026a18fc02882a100c904d606086f9004212640fb8051054204d20fbc01b008219045fb91d3124504d600d804f009601961cc829480a31984688401d86e6006e060813521f204d40fb863f0042126433080c10df241e4432881b0d0a007c00d8b8511520a8ca0488808037007c0d2801d0036012c026805102b62ff2028c01f034a014403285650af23f5a0fbc01f004212dc0d2804b009a07dc4a54135808222fc33480c10df20e4c3968861026a241c7d98865003e008425b89b5095a248c32081a500960134409895b03ef15942bc8d20826b411c00f8021095a01045c286d08183007c0d2804b009a352402880411272007c01084b7095a15e4070892f03fa2492020c01f034a0102034d08d10ce1cfc7e54067919a22ea00fcad900a219cc00f80670df2008424c806912a646544de8a23035a25c42b9836720ea2622034c6db0042126415384cd0df216140f88a2310021ff4334880d032622a4383895b2792252a033c051004212644998925099e1bc4031cd710b09007e0288ad90ce6008424c801f12660a9c49c89f5125e17bc494401f80a21be456c867300ca008488484990096013400f8e1f03020634580858a80a30134031804b00a206946a4405180a20134031898b0a25018e0108499009e083c0cb81a500c6019c034851d0afa18e44d380c10b121ff47c9908d128e26a448b40698afa013c10781a500a2013444486c300d2019c0318197004212644d380c10b121ff47c9908d243e22c438083991c5d030649e890d1af6259a033c20f034a07dc4ba819700421264930806680d328d431c4067a11a1a0c4d24063826a083c0d281f70096019c03280690042018c26489ff061601346ab804f073e03043618d8c8183012c026889f1ab6008424c851d0f6203044fb8ad8826b4174107804b003e05840af804f009a352c79f8ee91a7e1e541d08134841f01a42bd80650a8209c4010806308fa11d4137820f003627fc00e815b0c5e1c4c025804d00ce1b0c8cc82c707560dc4313845d145509c601084af04df15ec10781f7192e012c0268a2a841f012c10741f78042449c44787411bdd07c67ec872a8223191c210405b824207da010c02100b604440d28041136a36542bd892f0af243e44a541118042016c6ca81110a861b1c47d80c1224e15ac48d883b12950306025804d136a1bcc5fe88d900c305ac18c405b8096013402d8111018201846a440c180b60444025801f00a2013c026816102d605b46ad8d57194e0e7c1d080c116ee1ca40028cc10cfe07c424d83f7093e24344178a1512cd07c6025801f009a16fc68c81871a35018646a8bfd072a1b1a02dc04d009606946a48579009601340d288d500ce01940348bfd00c60e54185404180ca018c00e85711fe6449c5a088ae8043180c010805100964c8431b923f00960144990859f07220e4c45140218c0619dc028802100960134034801f1c2a3d2c7a383f7008237840f8843d04e20f2c7a2404180c20b9c3018f4b00a23d1c1fb804b003e03040278ee3009a38541378677008200cc08e84451eae1d8c3e2805b0e92061c2528f5903e6390c21e864b000a3d546fb868b0aa21bf2030c6031e9609bc33b806083e3030425287d32192061c9f88e4302c634ea030c02100d2441c75a8061079a3d12030c04f1dc607c401a80511e8e012c00f804d1c2a01041d98061155a3782138c4471eaa05bc69d406187ee030408e806119f21b843e4905107b509be301826f009e01343a086b70d7e0cf2137c04b003e0144027804d2642167c45f826f04e20634703426f8096014499084350b3e22fc20f89a7124619b400f804f199e3b8c139826f2916225c327861b0fee1b42301c677071636544d3804b00a209842ef9321086a180c34b46fd92a6247c815908d0e5e1bbc4ce46978d2e26f44a991c1123d1a5e92386f10db6218c430880d208e1c1c3688863101a05147d386968da3248c832895a8c07012c02882610cda222c027806700d2180ca3885dc859b013c02582cc8d8f007400d906a8d87014402686c70da11aee47586f111211a5e2bc857b125e24944d3902b12111a0e028804f0ce2513a339c1450a3e24ca31cd04d0afd16e60ba8f4f02f116ce3789305130d02b606c80ac8a3302ac647450d8cb6189c1138c6c88ef2c8c56d837d1459)) (q (ReplayFast.packedGroup 6 0x74c0a9838b09dd054e1e881d30e821afc35e89710ae619441cb858105c60dd47d4901d029e054c0b081650c6e54fc01783a9077e0f04962916e89df149c923889310ce177c39f84e78b0a12643f240b587a2074c05a89710ae619441cb931b08020ef459e8a11171e29b40e183c5072619b4a9f923f072a320c75640b58e821b5435f89710ae619441cb82ed089a2254832838b0fe60dd47d484e70fbe05841d587ad043226e419480b489cf0e4c53e444d94b60e4c21fca5711710bb626786f10a4e064c031883f093241bc2ef87e483a70f442c081ad0de21b6c29381d3099e16c446988cf0326018c164833f02561f6c41f80cb2332113427384eb20de0ff408182ed04060c5446b8a390c2e42fa0e9c3d1035a149c36d85810802283c1ca837309d20b8c5358abd03a619a41c98b8d1b12224c0e19061067e3ac47578bb3265e140c2bf43d1944e14421e0c3d10afd0dde118815306ed09d63789409202e48fc52a83c10c4a343c13a85eb060620ac4069277270e05121e0d409202e295413a85eb072a1bc415083c1108e51746f243c1a812405c52a82750bd61b64687923f0c6e189410c866121b2206c2af85bd260210fc1e084991012349213acd0f0de229a41ae8393245e0a8c4328d2b21b2179c13a86ff12ad09d65068abb177a2e2a112c66114da48fc1c98219044a35dc50882750f3e2e3c0eb85df0bc202345ca436b85de0e446cb430d8bc6179c58a429d85b613845208a4d0086291429186f5114222741868a4b2636293c36b84ef0e56182414e919d054e0dac30744ef861a292c16d931b09de293a16dca4d14621b742708a4105b6290c8c68a4f09c229045268043148a148c8938537147e291c4a08f3a85b70c34525856d05b62a5a2b6c30d149627d452784ef21190c360218a4509c2290452685230bde291a16dc4e11482293416d82eb10c50b6e4fa8a4f0cd61bfc2708a41149a1bd4395860906190b5e56181030631010e0218a4b05ae293c31f8a4d09c2290429086f50b3217ac52340438086069416b8a4f09c20a7451f856f056612fc329856d1926324490886451712008415d80b702120b6c69c429d949a13845208521053915b60218565034a13841598c9319224844294c8b500410b5e0218085149a138452086f5263615b45258a4712ba28fa14ec2d7148d010e51880430af213845208a4d14860a7443188eb149623b494a8a4e853b14a454b867109c2290414e8a4c8a531f642708a41149a23b45278401138246d452340438a52293c2708a41149a3df4021859b2aa514a6270857108024a540d285a520ee16e464885c1075d13862708a4f149a14a430385a1028a138452785290c0e16845228fbd1486194433b86728b771b6437885ba8ce7293437888a1113a1c8452386d50b77133c4679075032616ec03145a18ca2477c87082150b42073c9a5460789c2293c27986070cca2a5ca7886110bbe291c52185731065196619f88d28c0f13845278a4d0de215cc2b58a3f207e290a294c529149629342708a4f2972290c33086f1207e40dc51f4529949a292c52285290bce1aea294ca45149a292c27994f10bbe1aea270ca4d0de213848ca8a4289c31384277c86120da46ac52344e18c2226aa1acc70d06b1100641e84008447088ca5743d1916e0fa41e8951f00ee203a20fc6790fc213ba200d409009d09cea5e817483370e447ea404f8ce609cc32c819b160a1444267804f09c22bac8e984c3089222e43fb81470a8a107c20044e18e722c5a0cdc273077a19cc34b853b0335100602786610ae602ac8cb81750932065c931419b95b20b2c0278659046a0e447ea886510c23ecc0cd8b3d0ae602ac8d491d3171e29b42d6863d20424b840a3841f02ea05dc8cb8471033e068c20888ab0041066e1c88fd510c23ecc432881b0f9e1ba44a8894d0596198424e92eb260e288c4fb92630bbe08045b185290a4a066c20087471f1240843a98607247a112c5ca84e118b91a5e32c93868ce715ac5a04273809e1964288825b0de219cc32c93870a220514139856b009e46fc4ff84990b3e065ca0246839f7a0d9a339c673009e1964288825b0d76177c2f3912716720d9a339c6730a76013c32c9387028a17bc54a4673899e1b6c378804f0cc219649c381450c33244c2d888630d6246c2027c659009e14469c38ad8837b1afc35b94db03790f8635e86b707c21442053c57f0a164c82027c04f057e334c4b880a70c5a088c5bd864711360b0426486191049029e15f9511014e05b41d784c90cda191e1f28419291518660b683ae8c2b0d3c0e586a4814b1c3c05295130f81124e38080a487d7160418b404fa24e186432c804f29fe2e32027c619009e2cec139d54d06cd013e0d68581028a186402786f1092618542ef8bb30ce248f437f918b16c1013e0d686590ad6124c30a85df1766364433884350686088c02783eb04e518660d694090c32507c8e98d690a7616040a284cf15322c54378872f0b5a33ba30cc581035a0514a0484cf0c321bc446988950ed20cfc1c58d69032e55da30cd54115d1035606a873a8a27010c2d544c5869a1ad41998701277d00de1c8803680db01b4335851300ea1862036c66b098a01b2317c37309d30214389923f20ba0e5431588b5045e13a442641cf8af6073a286c13708f905261be81488037) (q (ReplayFast.packedGroup 6 0x125204cc6630cbe2a12041c0ab04b21c0c2f4841100c901f624080d4805700ac02a8e7309de3d0202ac02b00fa384402a8d8f0176061c1268d3680ab3d04134802b1a6e031c23d402b8056363c03e8e1114ca061c1ba8e3e80573d0402a8f3b0862032402a84891e6611fc79b91171e7e058406880551e7601f470884f501f2377408e80331c7e05b469b8189010610547a18d61090a00aa041c1890192015479d80f91bba01f4708813f0066020c15683b1013104fe0f7802b027e0082156c03328824f7a0c4c05501f254ba064c0551e76144479983f901f23774064807d1c22047401981891ce605ec71f8a6503063cb45e98005055a35820c4cf3f06ae144479980551e7603e46ee8f3f2a5e01f47088f410b2205141cb818900560e7c796451180aa3cec07c80c91e7e54bc9eb843d08ae3cdc20187d500fa384407c8ddd0ed64222242c2010909032602a8f3b0a420a6402a8f3b00fa384427a8f3301f254bc4b293d680ab01542a58e730192160403e8e1101f2377408e8033008a29940bd81831c7e3cb45e98005055a433c2a5807d0a623cdc7a08a6507ee14422a5c1a500a90ab60f981ff1dc20c7c78b40cfa6e605c202ac55b1e6e01f470880f900aa39cc532817b030638fc7a08f2d17a600141568fdf019e05e42af854b1e81157e10081ff0abe3d0a2a5c4ff1e660fdc2798e73019601f470880f91bba04740198d60855b01f47088e7303063cb4532817b1c7e2f4c0028f41019603e46ee811d0066456424482911e663b841fb81f3051a1d8c22282e70a960994002807d1c2203e46ee811d00660114156914f1e8608d4978803a8abf265c78b40559e7e156c79b807d1c2203e46ee811d006601140b0816d1c7e34dc0c480c71e823cb49f083a1073e3ccc0028f1707ee07fc3a480550eda13cc844455b882e15040a0853180fa156c53244e3834a2b6207cc0f902d63cfa218c40308f509360af8e3e81f33cfc739807d1c2205940bd8e3e8193032c79b80c9018602f477d8d371b1e12b4126407d9e8203e403e8595131d015602a8bd71e6101f603e843109c634da23dc47f1e6d01f603e8d37086303e4134c16d1e7d01f61348f3b00fa3ccc285855f277e00c478b8f3b025e54bc298848900564f5c6c78743013f10f4a16407d88f638fc041803104d23c5c79d812f01f204cc9d08cbf00920fe421888cb0e921d4c3b1809f087a146c6ee952f276e53dc75582e700f9146e2b693be886309a478b8431005654ba134c0f9073e3cb41348d8f08f6062c71f448587463bea23dc0f906eb058479f426981f20dd413485911e7d09a607c83231dc24c540688a910cea4efc6ee832105e6121465f871f010a04cc9d083a30afe0d4c00282970aba07cc11081cd02da14dc1348f3a86eb03e417980d1197e1c7c35f81330a06142c79d8f3307460e7c02480051e5a0dd479f816b02da3774552812908fe3cdca97849b1e861a7c156867f04ca35a207cc0f91e7e16042cc847b0aa215fa23dce7301f2146c88b8e3f02fa11ea28dc0f90b02263a07cc5991ce6178407c8f33091203e4799851b1e76157c739859909de0ca49df85bc8a3703e479993c11c7e39cc0be84891b1d03e67398cbf0092180409b93c11c7e438c6ee80330b363c5c0be817f27624e846c78f2d0052008c07c832f0c3e22f400282630a360fec87d889b1e85166e30093c11c7e166c73946018b324efc79d83f91ce601242cc84ef0b7a17861728e3f0b3705fc2cd45bd9bba00cc7398f3b025a54bc867802b9e2e07ec01545998a0616642de85a0805700ac75545bda22e3cfc2de84572a5d16f6a8f952e8b4315ec56c459b86423cb22ccc507197e15b62499332886304c40778cbf03ea07ec7708eab07ae10c22afc40308f23cda12ac10f0b4909369418cbf049a095434a455b88fe3d022a5c1671e7d00ae78b8cbf03ea07fc1018ee11df600ac7a1453180920ca4288c4891e65138e06380bb09c513be06580bd09c73cdc23dc47f1b1d0d5e0b08e3e84d33aac09481031a6e0d5c79b847b04d2101c7a1860121f63c5c1a287a10f461e1c00784d324d6099411a9427007511ee7558103017603146c78efb074643ec78b93b50f421e8c3c3875f09a64edc132932b1c7d09a60238129020600cc13443579a6e011c09481030066100c063826986ae011c1d1839f000a00ec1348f2c86af43ec4438f1686270d5ca28831288b7432440c444d8cee285a1dbc45b08220364a25402ba77a00ac1db43ef810e22f2050c4150d4a028410893da87a319dc08743c1882e1d5a1cbc11d006601141fc853084f7377c6d9818b1aa109d63da827a844b346468681811a3d07e631e855a83a712fc34f40e981d2039c2a540b583862dbc4628811028e1f443f181f880c70ccc8b88334803b0f4405a8a55003a018c1b982750169018e2c081450db61bc433084cf122616c403188cf0d7617bc432886310c21ac4164867f0f26411c8d891991f16220c51b401d816a198400e872b10c2411c9198373016a198400e872b10ca206c3c98224803b02d437781d309c60dcc23d9409202e29b44328a11072600720e9c3730df21aa433086772812417491f8d0f028e086445c9019089a0e5c0e9839314c50e5e37b835b0726250a0e9d04d247a0fbc8bb82330956203a0a9cb5f247a2e2a05ac3d1016a) (ReplayFast.packedGroup 6 0x2842030c06105e50c461ae837d05f70c641de42f385f2449c01c829901d210044b881ad0056113c4fd8a1102231ce41ae403980721004074857105e50416854931f075d00e6074857128220b2c17c840100720d745c7821d089e0db201cc5712822069494a82f90802449c1e28039142241d44a0851d1e5e547c0fb4039878a03a42b894110596069410e844f0f1a2e9401c40e985f2015c2009127160a27b45758b1701d20a642b881a5016a5042074c057162e1b948938aeb080227b432783c505f22c14211871513d2070c01583bd070e08e4120931b0f6e492c0d687610f96127420f903b022203a408242f980ae15aca7f87250c461af42ab82f90afa44ac29b83171ef10be62b587250d7a0be48958ad885e7449c17989fa85f315aca7f86230e4a1af42ab912705f215f41b342f98ad653fc31187250d7a155c4fa81ad0802127417c857d1446281217cc56b05e7113c01542db86fa00aa15ac64f1f350aae18982cc854b04f4001429f869e0d4401041e9853e07a214bc1811afd0a162678193107e1f6c36d814511a641bc2d884eb04060b2c16992c2850721544318fa284ff0a54145829684f70594001408f811e5564152802e84d338947458a2b03062f4c7aa42618ca611b2126c13d009a106c161847d058a0c0413041f7821e16aa0f6d43102e9079e36b886310c2203483691cf0c1d06de9df923902e101062a78040831f4bbca8f869e8313102443188390fd2061c27c413f8cda18c2072c0e5135904761c5805e822f0aac927404b8156012a050c0a10f810436380892c81f715cc1b340f9873a212a068c48b01a103d636c896e80371b2400d40e78db6267a02fc05f074d036e6cd8d0881ab02fc2df40d181a609fa063ccc302e101fe3bd888480bf0ea4029c0c700be014c29683a107460ccc068816100fe0a0c69f407f87420e8c029852d00aa017c06380d102c201fa068c05506660eb406d8d5705061f0c05b8671086e136c11482f8818f017c0cf83a10746014c2968333075a06dc0ae810b01ea0474972405f8742014c1d1833306323fe4456815d0dfe047410240578842007202ac2e306e63702029c13301b60e8c1d0805300aa229445687c1262a0834262802100ae0b1c65a820480af04cc06d83a300aa22b4106802107e60e843e084c502d605a417382830652017c6a58f231a023dfc6d580310406015c05d88871ef1017e1d0805507461f042628285050622b40d8813301b608340d288a502d609c447b81e680ab014c271805f01b606940998055018e03441d183a1054203541bd8391056a0ae40aa80e7005203bc07d94490312045c07c857f0bbe23dc8d985ff0ff6116454b40f981f6045c958857f152e46cc37b87fb00a2127464a8d1d13bd039e09982a11ff6348c08581890fda17fc54b908d10ca206c07385e7077a2c941c189ec81cf343c18140d5a666390c78d8de105f2039c17b92c3266207d4771405382660ac41d183a100a6229445682d50f822bd47fd824b04a60cd40b582051a0207da029c2b100be015406883a3074208d41148f1b1eaa390c0b5816d1bc234ec46082f72ac21d8c3aa805280bf03441d0815d02c20c6402f82b100ff08a47aa404b8cb6012c13e919680bf04cc0ae831902be0bcc8b8913b028e015406380d1021a0e8c1d0813f066a0b7ca24807f06f603546f080c91dc63ad469d94890356017a03fc055034a13741d183a1032e0ae403f818f03da03e40648c7d233a06e20f6d43f07ce17720c7d48902aa0e440c78a9d233a0ef20c7c383164a3f0458c413f80aa031c06880db034a04cc0ae831902c2057c17980f7028e04341d183a1032e0a840eb8c3f26620fcc06a82b928fa07ac142818f291205541c88643027d063e07c80c902aa06e41c8863f027f2a5c37b85cf00a20f4c24c81e681f3275c4e6908d0722063a06acc6706520dec6f08f1b01923ad4a448d93024e07ec4df80b1275d034609980db07460e84171905d06e651ac16e913b22e20cd41038c3f2aba32d40f640c7874604fc07c870f026606941d0840115b2031c0b0856b003a035415c8651009a034485480db08ba1a2c31882f90986051413d8f211d9a005c724422987220e4c16d40d581b604cc20080d5042a23dc2fe85ff058d03560d283a1074604fc56c80c70ad6058407c84012152035434c818881ab0e841d1813f01f2069420090a915b2031c0b082f90ad600740b6912700aa065c15080d5045255741418189131e09340d68d0f04d109361268e3b0316362a126c24d06c22a5c1868deb002e3b5206ac1a507420e8c09f8ad9018e15ac07c840121524cdc156914501a90ab6285857e845303e420090a905f2449c1508229131e0622114c229035a343c15642f99bc23c6c75a80171c850ab611481ad04d319841c88a0b093a2baa114c5f9045237547508e3b18460bec1c242298452093672787051c9108a61b08a97061a1b7c00b8dea831339346f48f25002e3b4a06ac2f90779031e893840101f23f44392872712e218ec02a80c7040e55740f582a1031203540d6866107222bac58b8a9711ce20a20c4c5fd031208a412d845284531bc4181939f105506265d982291efd04fe09980ef02d64b3c08540f9980a03e208ec2831aad03e641e831081ab345c18880c90779034625a87e481932e641af40c78d6e))))) (q (q (q (ReplayFast.packedGroup 6 0x237a240c01d11c511ee00e895888e300744aa446d803a26ba22ec01d14dd116600e8a3c88a700745174451803a2d6a227c01d16fd110600e8b24886f00745d74431803a2bea210c01d1539107e00e8904883b00744804419803a2e7220ac01d160d104600e8b648817007456d4401803a2c421f3c01d17850f9600e8a8a879700745a343bb803a2df21d8c01d17750eb600e8a88874f007459143a3803a2e6a1d0c01d17810e5e00e89b2870f007455a4385803a2b021bac01d13b90dc600e8ad686db00742ba4369803a2d621b3c01d14b90d7e00e8b3e86af00745554351803a2bb21a7c01d16a90d2e00e89fc866b00744e54317803a284a189c01d140d0c1600e89ee85b7007451442a5803a28b2135c01d1721098600e8a7e849f00745a74227803a2b420e4c01d16e906f600e8b18829300745db4139803a1bb203fd00702e1010618c80410cde1954316877b00fe0afc9df87bf26e6058c442407f82d2014c7d5404183960c640208139291605241f2404190460afc1a6831900fe3eac4208635049e1b2c0508261008206f429f80028083007411386350392072c0b2857500822b9c6cf424f839612e425a852880ff208c18c85d90caa093c0b1937300fd08ce19093bf0f8106f609c82a482e7020405d8751013904062d2847d0b4d039e0b5815d0ab902b699892f121b901e637882848093012402284fa80eb0eec017407384361e3c220824680c30b2c1c88368809f16bc332947680733e4c8e5874a803b013c2b88ff300e6007403a8039034a1bc42d585b900c2035c1d5838b2a8d01d62b8807322c215c47f980e700e614740d285a7206e0d9c280853309fe00e49c392950b721874030807501ae08cc1d584bb0bae0e2c19f8d8907322662030d0370ae210041898920803b10040398061007206947f985710b56147400e929500f20d7457f8ab90ab22e3203cc5ef16062af416d8a0e80e715c45a08061003a0c5c2cb92cf0e1e4a5481b8ba90d6e1af40568c6904d609cc0bc80232666532c182807900e606f2056cba90d7a1adc81b92950ae22d0418b8597259e1c3c0b98175266602b406c8025004604041828079037b0ebc0de82c6862f15c49678401206e06942d285b904d603640b98313827a0402021c5df0bce010a188c5df0bce4ac44eb430d811a2a5a021c41d00850c2e9eb83cb13a601dc43642f98df2133417c408f86e648fc82e901705c618dc118814f011e00bc1f4849685f31ba48af42f38722053435641a18aca1c44217830b034224d4369808285db0e648f54299916e00ba074c34d01d1096e2c6810e84ab0d3416a86ff073253720c9c1a504a905de32d80ab02ea05dc0cf80530346020c95f884108e2104401081cb2749054e3438e8c8293106406e8020822f0b2c36e8834820b18540d0865b01560dc411184c681f704f403240a58f460d2a033c251041a11442e08dcf0c91015e27e84928017002c94f404f80ae02940338105009e2a6401c88eb10c6203403386f1028a49dc54a404f820a029456c804f007203ec47c88f5162a05142dd40fb809e00e433080fa820b00e43788ad9050a013a052cad9009e0bb401c404f80ce00e456c86f1028a029402781170722224c92385df10c61f7c4068a190292054c5d992b1032615ac0828acd04b62db4553425ba2723ef4558410580720e4492388630fbe219486c8db9138e0d74082885313f1064e55e8db9141d054e01c8ad9022e0e44449924710ce1cfc2ef814509cd05262ef80390de2178c0a989f5214629a41ae81491571054e01c85e30cca17149a9836b06b9045e01c8ad900ce02940a281170452224c0a98a970bc60c344fa8afe82a72b6401c8067028a029408b8229248e218c44985df0dfe054c4fa8afd247a2bba0a9cad90072019c0a280a5022e08a4923886521b2013c54c89eb16062c545b78b6d15d1045e0a98117152d054e01c86f1211a218c406906f01ea177c8518b14822f099401c86f1256217fc2ef83d320de20fc42487d70e7e0f0c2c2861309321d3a052c0a50072051456c86bb0bde045c01c85e70bbe054c2b58b6d0d05045e279912706cd029656c825b0071019e56c8039069a064c03381170e020a640a286db04b6507c570819b0fba029214cc1450221045e01c941f04b60d9a033c193069a1f04081941f263600e456c86f100ce0a1445681bb069a1f04081931b00722cec0a281171719064e2b592ce80cf0514033811115ee1b3c58140678de22b0c3ed87e31f261f5c424872b00ce3f74837865d0dfe4622088c6db0de216c426788d30592064c19f83150fb653a207dc14501f5041633480390de20e3c10f872d10c23f147d98147226503ee36e86f1099e1862074c39900bd01862bc85628073449c20082f901d2018407d83bd020a00e40d686510cda54fc088802b06fa27ec4a0835c82232cf45088bb1171d00e620080fb077a03a417c803905b6284201cc0fb077a03a416d912700720a64200811113f503ee07d931b035a00e414c82f9224e2cf45c786e5078a0bcc432886321b21f7c81692d32272177c40e42f3a63606b40cd80e881f703a490b861d263601841798401029a3e2c3fb8867062203ec3809221069a1a941cc87f10716102a188c06124420e2c44a4061a24e100417c80e905e605ac015831100c20ef41be89fb1282) (ReplayFast.packedGroup 6 0x3bc6e588c11c6903be0e2926b00224e246e640179b7a38cc00b8e5481370e7404d8d3500a639b41f78d8b02fa38ec1ce809b1a6a059c791409b873a014c73680310136030c080825f1e4a03bc029839d1cda097c096832b051a3b7a077d3c101de05c2146c0470b0239b450e8f211e463c9423f84791b163c740be83f91c7615442bf84f3022a09c479389690b8e0f7a077c327195e04c40778f250efa1a22080c39d00a6040412fce0d1cda1e5c0bd8bd31c7504061ce802b00a639b4061812d033a1ddc864825f04823a8411a809b195e0e54146826d15b20e7465780ef02620c9c01580531cda030c12f82411d42083404d810102ea01fc016810f05561a248b54101a77e32bc09881650202141c28d426d8f821374a24826d02e10a3609b833b0f821374a24807f04db05e42b28c68825b32bc0968cd719760cec790425fa6d2027471d808117a6362a12ccd671b79082619c8d7c83b312dc0ec41e5851250c41d541b591aa4f040f4418d9cda3a1c14d8e8e82ab19b425a83c90f3905061ac836681bb0c4c4f0837f139d01de218831306fa0e1a01ecf571b5a0634713403b834a050401d80dd082e4744010403b8a6e00ec0d184c880770d34380835302aa014c146839f0a3a065c03b840d13ca203c91f803b09fa140c18e8d050272187a01dc69f005648f456c870103ca0cf416f82e1036a08249b98259007600f2104c60304da50ac270891d09f1079610487c318d2355a0aac28d00a61a7c1cf851d032e0d341a983730056068c264841315b2079412f828f266200ec4f2803d89f6161c6b587ff072205540dc906d007a2732147c41300a61a7c693828f13ca201c1b68c2d0a15097e029816902be05b426c825f052a349c841928284bf0c8c6ab88b704bd0796209805303c208840b4815f014609fc26c81e505310a3e6149492851b085c0d1850085171bfc2eb422f89ce2b620ecc57b0b4d01b691f905d072a18dc118822f029e017c0d3802f0936260c03683bf2aea135c0ec427b88be2172139c15d04f5095e0cf81a3004107ce2b78176830b19c41b84125a99a2a9a075c90f299901be32d80ab00de09ca04fc15706d9021e4028ac70f3a15440438d471d0e3db42c083291b4a25ec0c28f510642287404f82ad1ecd027e7438125019616041fb809f06563b9a04fc103006607d43a1809f018d021e56381671d0e049408180331eda1e7450f817f02fa3d446d2808726e603ac45e848905221d8c0028f671dce07cc14640eb99ee3a1c50f8ac70b02378c0b880eb26e60a2c766828f08aa13fc12b9282867336942c18da0848f21fc5ec414b859a052a122c8ad069a22942b781051fea0b545c085d906721b1458e424384660ce2020c041115907b6561886b293106fe9b981ec80e701cc212408d87060df42204073872601cc0dd840910c241b40468ac528ca0ef4317844a811b086c1518677072601cc0dd86430df234ac80d81d70bbe023423240738cc601cc0df844106d60ef43678245083106fe1c9821b0cc60a8c321923f20ba18b431b8231045e053c017921f10ca1e4c40d82770d0a02bc24c923680e70e4c56281bf077a0e0c03941bf8d9e18ac4378b0480e7086c33182a30c863ec4371885b10ae518c121878f0f26206c35486f7037e091c13b879f0d0a01cc227442587ca109414e84e9077a0e0c015408f8af6023a212c42507c9113e9f8845b0be9112e3218f8f0881109633080368377113c2128af903763e5c5b941bb884a2be4227837f070206ec1de44258c5e0ef4227940906e62814a328a62837706ec22781ad0dc20d3402f838b078b243c55b41bb940a0f1450282bf0caa113c5b98425089602ac2ef80e10d3628240dd942a8897109412480ab01c10f165b98499089e11cc42b87cf078a12bc07043c5878a282422581bb137511ce8d5844e876704e41d943519d1623cc7aa42e98fce34220cac6250c46188495887bb08e501a6290806901c22464332819506a22bac3788f8d24a501a60ca835115d61b5c37884f305d2177c2538a970cca4c6431d864d13be144457482bf0cda438434d849900d1129e17485df0a222ba42948aea85d3144457482e915d506562888ae915d6065407084a705d314b454b8ae50b5a1bfc37884cd1f4e17c4174883f05920e2c1c987d717d20a72296d08d2a42218a253c19501c214445748aeb0bbe129c54b85298dfe4ac414e839305d1129e57585e315c901a6070806915c50656290857d06a22bac0ca8197034a467457141958a222ba41a885210d9e2a341c189df057e0654253833f075d129e575835107320a74334838b0a421c0436b8d890a3a129c93f41958a222ba40ca89de8a432b84267854706a114461a8851110f20382288c3510dc22adc4278f9310ae206c330863f1faa487c1c5908d0a220a720c9c57b0325144607f8a968a1709645a2803b13f113c627882bf12410fb61f6877488fb04f423e45018836050c01040998dc21c6200ec01d0131031e00e80c689ff007464e4477803a11da27dc01d0f2113e600e871689df00742db43ff803a0ffa232c01d08c9139e00e8aae82ab00740aa44e3803a37ca0dcc01d03710dee00e837a89bb007426e44db803a357a263c01d1a39130e00e8c968977007463e4497803a264a24ac01d2269124e00e8b78891700748854485803a)) (q (ReplayFast.packedGroup 6 0x1e943bb819d000e06c470381f50011001e015809b00a60004001825318620af4158855301a22ff41288d19046a38040618d63010202743a98761002e003c003802f08661b4a00bc0e301e24e246d8400780a6026c6ac8e010002000c1288d19018608d41298c31057a0ac42a980d11ac6020404e90c90eee06743a987a5065200c4003802a801f014c04d8d591c02000400182511a32030c11a825318620af4158855301a2358c040809d21921ddc0ce87530f4a2ff419480310056009404a8007800e00263a383f300ca0d141a482f70a5e36c409e8e1e800f080c0fa8e290ba2381a001c0010732005c04d8007001e381c0fa804700a638040018d19018600c46ac8d6300121d0c86790c900364fc2013c7050bed006e21e858117fa35242618e248013001c1cc8001073a014c00d8e1b284e38a400484071c3d002600d8e1b041a11f400487c10399006e618840507fa38a470b80a125e1002606f8d491862083416380091c3611d4324401781a602dc01294b0801f3fd4000400780023fd404d800703ea014c18d809b000e07d41cc82031dda0004106805301a60b1ca1e8016800f014c04d8d59000242a417383450f5252c4012839d1a2e003c0228399000608340c0801b058e02dc12680071b0208946d28693006206cc5fd401b80a6034c08f8bfc802f322409f831a800f003c02283990006014c04d8d590056039400b8d81000e0d8c0c0822504b200c412693af1b4a0824203942717d9001e1628399000208341ce805305ce51240e6933123020e546c6855317fa09643bd8c69049a05942d5868d000d005e1628bd302f6311c09f400f8732000c029809b1ab20004007801701a6014c8548ff529620b9c72c8025035231041a2401783ea3fd472c400f80a6347c0188c630002026c1ce8d81001e005c10181f51d1e39640d89331065a174c2e887c101e6180a00bc0531a3e00c46c0800f1d0a0114000809b005603946de80171d1e006c1fb83fd1d0239fc1da93bc803700c49d782e725e1005e0298e851a3e35f40408d810062000404d839d0bbe10143dc9005275e1d4c8a582e727e24f4c1269449087a39fc4e28da2801f0114000820d013600ac1ce805301be509c1638e8f040603946de824d1d0e452c203900480130fcc20184050042387c5f6813d13a9000e1f7800302ce014c134400380a62ff2000c09b00a6000c007800900b201740008d1f002e059c745400f80a6000c04d800900b201740008d1f001e058c1f7933317f9003e1ce86a4800339540fd802b05ea00048744009873a1a9404d8053000639540fd802b05ea00d400d839d07320e5400482411a3e0fbc1948d7d001e4ebc0588459123a0a72007c1271ab24ccc6de4009872a00ac1cc8e5503f60bd41c58375137e273410f80271cb2002493587890bbe003c37b904f0f46218c1a28347101a04bc5f540278cd2075c3cd879310ca487a004ce8f1caa07ec01582f51cb202449358789001e171c3d18e81068a0d1c6ac914b0a0a4efa001c09b00d607ec01582f50256006c0298399068a1e8c3af80030172016406580c3017a00242a9802717fa08946b18163088a0962013cbd308fe2fd2004c12b03f60bd41a287a10f0e0e2c150832b001208e401381ab09a6077c13b90092119000e04d812b03f600ac17a83450f46003c3d087870f4e0e6401a838b00a60d8c00080bb065600b4194874907e6042c0018e370356071c0ef85e5102a0854943400381ae0e5407b808902ce32640ad842f00064f049dc84fd0aad000e2c080531f7a000a085cd0d1a9a34bc0be81ab038e346c0ef93c10bca20bc1fc8d46805b0c9c0698bd307de2a4401681711a9a2f840988688817702ec5e983ef1a3205ec68d40bb80a62ff4112816704d1000600790c905ea0904000809c80d702ec01588ad00a601ac04d832b17e63a44023810b1afe043e5e983ef2add042e0be8ed31c6a4f0476681012666372a080c12b01df00cc17b93af0a4a0d8a046c08d0779033e25d83bc80d702f403583ef1afd02ee701818102f635fc5e98e3480d739540618d2c801304ac01a82f5068a1e8c00781c524d600249d780bd0186009e6c183ef1a5d006e11a809b0056014c0138bd3019e006c7008e55024200d417a81fb068a1e8c3af800f24d63964035897704b101ae5e980531afa0ca403580bb02c6347a035c2bf01360e7402993af07e6019409e8e87031a0fe429c8e808037033c0138bd3057e08d404d802b00a604ac07780f1115a058c0859497298601ac663816500f6006c0ce87770ef243243d2810105ea07ec1a241019afe42cc696401b8b023df45638003257611e4380801b0a2d03be067802717a608d404d802b00a604ac07782f503f60d143d1800f038a0044961825881df0a5c70140cf804e2f4c1948235013600ac1ce8053115a0cac9998bf3012204ac0678d7f1b9602f401982f7275e0d8c1f9852500ca04dc76640cf85ea0d143d1875f001e03ba048ce551cb236f45ed838924d5009e45682bf057a0ac411a809b0056014c0808bfd26e602dc013802301224cb41e78945019e042ca4b817500f6046c08792bb025a380472a8e871d0a350c02281fb028a307c802412d8a2a04b417a81fb068a0d8c3d18a2521b6287a096ce0302f638d2080d3330656005c095889917e60d143d1875f001e) (ReplayFast.packedGroup 6 0xdcc1d3400f84aa13bc1dd83a10df618bc1d383910e5a218c3ef82d70359002e0058053001e2b640088013095e2b1a009c001001e002c15c82c3058a12bc02f84ff20f60d5447b849b26424dcc7f840118016004c83d400f8036002c162800100a6017c00784bf0ade16ac90882ba801f002c0298ad90a6e167c2b4857f0f3a12f4008400d804a00aa005c00d00162b6400b800f0002008c005836d0afa0562011c00f0016014cab9802c801f00340058ad9057e0ae4162800100a6003c64c94310046130c063859f049a37f46eb837b0e02021426f86cf0e66029a011c2b9001e50c4006800b15b20afc029802312be09346e440238aee0db2007c00100a60a24006800b15b2003c1b68016801f00340058ad9057e0ae40008053001e08b42be8536801b003425a804c801f48841bd802a801b000402983a900162b64162807b09e20db438880270061002e1618001034e0b34019800d0cd24b7c15f82b9058a014c15080290c4e006c011800f006a138c396886510c21e4c8238fb3008a10c40058068808b49bc42f80af09f629da01ad23f0c4a01b42da40338aca00a2006c0350af60b0c00081a7059a4b7c02f82bf0572014c0228033053a0034289404588b20d9c22e8335016a098201ac2c30002069c16680530b52004c3504033923a00aa018c05f02aa1322016c36d0b3d005e02982bf12be2b1c1269283002d00a615f82b900a6257c2d581bf0499009e1618053061e022c063402595b24ad4117838107d5008e37886f90375006e30d85c2802f1eb40ba401385860b14000850100bd004615c800100a6079416182c500be01c407c400f823210b40db400d85860b1428082130b6a48fa005cc5b0829002617f836f043a0cd2003c08d019d000e15b81570a860f6a000c007000622f41f78bd300020cac106809b0056014c004800b18c632246238d0519ee07d4009847f183233ac9df85830b41002e029839d00020834001800717a60fbc45e8287064e0024197809301a6002c0428233062a0c1c19881152742003403e8773287500360e081f71221002e0298003021e001a004c02301a6143409b8b6927625244314805700fd001e00080030656083404d802b073a014c194800700120034286832706760c5400580f7278211ac247400b80060004106850d001e512400580292762123a007c00100a609440b8400d8136014c0078003065600ac194800700123a34001809b00a60cac72c81f500560044719800d00270bdcab0401180060cbc19383950136014c000832b1cb207d47438329073a0044745855102ce004c6c081651d1e452c6de84071a29004602980111d1500360068dbc802316041ca800100560e74029816704b6059415f826c801f014c015809b000600041958329000e00241ce812b017a05f4007803302060bdc00880ef053607d471b8eeb1dda03dc1ca8327065e005c0ad955f00261a4412d40178aa211a40bc401398d215fc44d85070c3d004605e8e490136000c1958ee703ea3dec01582f702560e7402992c306c60d1400880870f4211e424c87871ece077c0ee86670b9207c2007c00702fa003c6da8de9072a0004106839d0f82379c2a88c6903a1003e003817d0136014c015800306560ca4004800f1c9a05947be400f8006003609893a10a3500266318c89025602f40be81f5188e34149e08cf701de30640b28d00800f0e6402980011afa2ffc003800d0136000c1958d8303ea04ac194820d0056002419d850d0016354c6d08d9d00660bdc6fd400980a635f45ff800d03ea04ac194820d1b4a04046a98131001e3434018801301be509c1638021001236bc33b83f31b3a171c01340139b4a35f41948da10412100c867400f80a62ffc033816f05b216ac56c400d9b02019c5fc400b8a0a11ac2ec80292891001e04d80531afa04ac1948003000208340158235057a09446c08d0d0656360c0fa80071b3a2da46d280091aa60bdc54092a50a560292004cbff277e142428d400781360004001832b1b0607d41288d0d00a6360415f82351afa04ac01580071aa60bdc1948a8107f60fd46d7938f1b31001e00082511a1a00c40298d81046a026c6be812b17fe0ca4001833b02620cac6d28d8307f207d400690cf1b5e09c410440038002083404d802b00a63564001823505620af412882530496001c02285530012060400780d1001636045fe822517da00c4101801303620814072825901e2005c6ce83fb200a4ebc38282e7292e369200bc5d5012e01d2009c203006201146ac831b01ca09640068d9d002636942038f2a802704f4180400d806211849d587530019003e5ff8bd31a9d002e00380090302014c00182bd0562154c000824b04a6094411a809b1ab200ac0688d8117fa0894009831b03ea039412c800f002e36946ce81f5006201141fc84f500b61d1c005401383620cb41eb85d1072a03f2004c05300060af41588553000e00041298251046a026c6ac820d0056318c68f80d1006236046be8081013a1d4c3de87610ed625dc6de80091d1e003c743801b0226004c00b8e8107f2232c1ee81f50b8a081472c401b98c6458c00bc4870905003e20d80fa8013011410187b91bb63a1423e8e86800f014c70080010006094468c80c3006230c412982bd056208d404d8d590056154c06883291ac6020404e87532192))) (q (q (ReplayFast.packedGroup 6 0x38940c18f5480e701cc22940998442026201cc00b00ce0212001c0390005030e0ec80028017002c00140bd8cee2c7a020c041000502ee0ca80028173052c00140b78cee0492056c0ad000502d686f8002816719dc0fb40b1998a000a057c18f0005029e3238002805b00b400140a585d6000a050c555000502763a78002813736fc00140998ee2000a04bc8f1000502566d38002812719dca1240918cee3152047c6771619023633b8a66811719dc34740878bf6000a042d45700050206a36800280ff0acc001407d859a000a03dd48b000501e633b8cfa80eb0b040014071a14e000a036d105000501ae337800280cf19b400140658cd6000a030c65500050176329800280b712fc00140598972000a02bc4b50005013625b8002808f1a7400140458d3e000a01cc00b1ff900d629381108067135c1f6402d8016074a013c2170a01004621186690e62218482385450d5e1aac15a400f834a00a2001c003001e182c37983910022213c7c986568023003c7c791ab0c121cc443187df159a003c00886e1069a1f040818f2916e21b3c5c64003804e502400786e1005a0e4c0018bb3211a218483691f106e6271a001c02d0726003ca04839b138e1934001905d0e3a29aa016c02d109e3e4c90f872f211a1ecc37c8bb3073629843088a6a805b003ca0486e11f1e47c430494d920ba055c507402791f223d400780110b021b840d681450de20a9c8ce8283033220345f58a19080a0cfc101805f071600046fb80050c9a0aba011c1a50035004601380230022003c87c800f157a00b43798b02805b003ca04923f141e08aca328a6a804f0b5401186f90022003c31781ad232a2c0c1c8872f10c61f7c40681ec8047008c008800f004e2d82008c003004600cc57b86f9099a00b414e8ad9001e1b841cc801110aa213c3f48f9300690046007916915d2474c12289eb0022494201ac039211a0b245f48a96806700cc37c8ad9034a15941c8802d001e076c397886120da0bf48b4804529de054401a8105252500d6553803514b101164ec824513f100ce016802315b22984019800f06fe0e045588a03034a00d61cc834d2aed00ce1c8800f0dc21c6c4278f931fb61cda018c33f003500b6019802d06b600c40078393081221848368ad9048a4a04008809880672b640168031001e0e4c20488611f661594912906d086a15e425290e72a0e10e41858147216a00cc8b489f880672bd4553873d159900c60168023001e00c45628a02806300b4334839300462b6400781db0e622ac4430906d22d20684070402d804600b40018af6805b2b642bc8ad929de0e4c204886120da099456c8565170a00b457491a5095a057c99592b70a1d00b68b4800e80472b640d2802300530d3400d4023801e008c013c4cf235a06b2011cad9002e009c0148391004500a656c8b811605009e56c8b811579008e56c8b8115b2008c59d80272502283a013c2cb12c2003a011c2cb001e0694370864b0f562d0ca3081471ffe283c1768a6a80370ebc000805e802b34241908f24802304ec1bf838113b1003e0d68015074e003c21b801100f20e8a00cc1b505e1005600883a3002a10fa00bc395011d00561c983730759003e00780150c5600540d6801107460e9c378814d01d20eb413a922e802b06b43788017074e0e4400a4017801e005c0d285350a6606b4378801107460e54a358ffd0032017c57883ad0b72185c2b78368802f064c0074015801e15ec00883a3039e13bc8a3856106d1004e1cc82b100260782008c00f0afa003c26a8fb91f7a1f340a383a100220eb400a83a70722413c4308fb30d9e102c030847707320ac40b381e0802b55440074011801e13543e683a10dee3ee40a3922f10c23ecc0088157074d00461c9800f0c0a1b3c205400f801e0eb433483bb0df20e4c39688611f66218c008801b072a0cb41d38015028e181420588ad040a176c0d64015801e0eb41dd86f90022075c00d8395074e20e405980af03220cac18f8017086e069433483930e5a21847d9904710c61fa4236839717ca22140ff85790746134490a82f3029a109c85782d105a6005200dc017086e06941dd800f075a0e4c37c801103ae008c82e83a71072006c057814d06f215e41d14023801e0eb41dd86f90726005c21b801103ae051c00d83a72ae623bc1d1401b8cd21cb44308fb3032218141508b0b0815005e1dd86f90022075c00783ad002e0e8cab983a709b6152410f883910c621843f48fb30036102c89983bb0df2061c82d401b801e0eb41dd86f9002e0e8cab983a70a9221847d988630fbe00440eb84db0632040c266851f03120bfc3538f28802f0eec28f83bb001e0eb433486f9035a244c3f5886680230eec37c800f075a00442748319074e040c2a484cd07fe06b443186db2a69004620580110b8a003c1d683bb0762005c1d38395281248fc15284650bfa320c1c981c31d65005e37c85490596117c431401187421bfc00882d5069a090c35a40118816003c1d683bb07421bfc00883a70df20b2c9178863099a2f8c1d84011872a0b74422905c801f0eec1cc800f08161be400883a70722005c00d83a1278a0a948c982ee80370e44205904f10c23ecc17782a504420ac413f81e0802f00441d383bb001e102c0f583a109de16bc17c401382be0eaa008d0910776003c20583a305e6) (ReplayFast.packedGroup 6 0x22e56c800f093a1904041809f032e068c0298005012613cc7b88cfd1a96162423c847f0116023c06288031ed236ac7bf8f61040219ec22183d9105a1f1c13382370f31024e04f8053000a068c56c800f093a020c00a857f086a500c7b88d4b1ef2389423f80930116048c6d583f31efe080406a409f95b2003c24e8f71010611fc1a880b71455020e7be809f01062b641b680a5014602cc22b916f02d60a2468480b78642006a059c79d033e068c029816b1692234424d916e814b341404180b7016634f405240b7a38613fc0b0801b02864b149c2886c816734240b886b9003502960cf8053289a2d22051c1610f3a006c25584b10991027e56c8569001e12747ba844d013e3ee40b2938522de4f5c2ce409f95b200547bd822f1a1642ac0dd408381063a347be801b02ce0a241908cf0810705b47be40819f6644ca025c0ab0cb6088c0408109020e020c0258309039600840d1801a8103196c0558c0702f2067c0d1805300424afc420827c80ef45cc8e74069801601b201dc07701ba0e0c1c08a8e802b338c00d801502864f64a2180e2802b050c04083c10a6e332ca2d858d001e00540b38068802b020429b803b0b1a0cfc00a828881030d34040408d961e2c12040c08d028640049ec9443010214f420994a30516124c330801719aa02ac19f851d0e5600ac4318007101a1b6c453408d828614f400b808119aa02ac19f851d0dc200ac00388a724da23aa040c1430a7a104ca21853727b202040008c2c8103003c5a2803b0b4e02cc94191eb26e501a67b18d4d088e3dd2031d281001d0156021840080931b6c6c44033a0c605fc3d94013809a0112007c0170026003c024401380920154034801300660dfc165828114b62c3c378919514a500ce024803300d201545198013071e19a4a6c405d8732069400580bd059e0d4c03e85a9013a025a02ac0690a7601a402480130de62c3c0748aa0809301a41c88049002601a40ed83bd248e218483686f11546230c46380b700b9012602480e100d2004c367860b00aa2cf202ec2a7233a149c0f340558de237dc8ca84a880931be403480130e5e076c43188670fbe1fa439f86e1099a012456c851f10f23f2c8db8f2912fa079c08182fa80672c3c550401380c60d5c00b80690026114401983991b7202041a5403380aa21847d9801700d20d9c1c7806306ae181402e81470065017602a886300c60d5c0098451002e01a416580e100ba0d9c1c7827b014a0d3a02ec4510de2018c1ab86dd00ba0f2c291805510c6203438385df002e01a416592b108be0d3a02ac4510de2005c97f80688027018c1ab805d08a21b7437883cb002e01a4165808d01c241e4431880d0026015402f833f163653cc2ef923d069d004e02e84510796018c1ab86dd011a038400b80690056131c009408d8de2148c466886310ce203439f87070e160cfc02f801b0002065c002867f0b15018e02e83cb0c5e0c6403484510de200d429386db06be1b3c0708537099a09cc031802b11d633cc724836510c5018e02e83cb08a200d41af86cf01c2149c31780690722491c431880d014a0d3c07a824e80bb018c228805d01c223ac43187e9101a0f0c7d383d30bbe179c1a1834e80bb005c02e8367001e0d5c5878069059612541ac405d802e01a41cc80630af6003c1ab8b0f00ba1c0424a836b07220d2c3988e4105624f140f0886510c631a4228834f0146205c40680c10bce1b742144063961e1144378800b002e24d4034849506ae0b2c2608ffd07320d9a02ec665039e0d3a009c34b1f720d5c16581470026050202ac069073212540a0403d93ca006a019cfb9092900be02e846e8033006c04a9154802f41743898017247e405c312863700321b3407c802e80330e547fe923f0c4a005c1ca87130032054c1d580d111a9006600b839500be0d5416e9199029e0ddcab98785003215fc01e402f872a0ccc1038054802f03dc00b8133227600660ae8395034a0ddc0d1923f02c20b8c01780c10c6e0e5417182dd233218bca04800300320a4c26480210a82018c0f193311f7e03246d483bc80330fa44074017872a50241b9923f07660232001d23f046241741c582e305ba005c001837301be027c0699573029e15fc01780190065027e079838b05c648fc118905d01ee00bc1da809e81e70e2c1b980172812417404682e301ee48fc1188298811b023417280bc813f48fc06f809f285d02f600583a4813f0e2c171923f0462417407b802f01be18dc80b9409002e000c38980bd2ae615fc1f48491116e0edc28d817908ae027a06fd23f0c4a405c1c5801706e61c4c36083aa817b09bc283857e802f000c1b9838b002e0474171905d247e18dc11895730346053c2bf84c9005e0f8c0608293101d005e1b9838b023a00ec171837703461e1401e82dd20ba0c94264814f227604d41f0802e8007069400180bd06e60e2c14480df0b5255640699409002e023206fc0df071602f4069837303c9037e1c580bd05124ee427e81390c65000e1c5800280671c040198336811b0b9491c808d074902f61c58003281206941b9838b20ba3ff4a18801b0166037c05e40f1896620c2059c1b5016503be616804481cb28ac91c8d3881c7002c02240d7800a36946a38f21047e07fc0b940d38b9621f46e240cf873e0e6417440cb8dae1b7421040c79d16)) (q (ReplayFast.packedGroup 6 0x55cc18281b90596009443188611f66010c19a80090cd2051c7dc8313002a4ad467982f8808755cc18286f107323d5c667857d022e13341894037a81200dc271802510ce1cfc0008ad900ce01d403d80a70992126400d81970b1100de000809880672c145088ac514d900c636b83d51f310096846872f243e491c1f386f9092d000e1c98002803b013c1b84001803a00040198017004a474c00781fd006202340248051000100c66858000804b009402986f1009200cc33080010c7e23ac432886310362034021803707222634018887310ee0c44340830307e22fac06688c880870124000801d0066014c4758863101a219440d863f002e09940d2804307320c0c82c83f080a7012401980170cc2000431f8053006e00940038af310ae213c40d8f93119a3f540dd838b01fe26aa012c0010c7e03b47ea838b0049014e0248017000227b4028c3910789012637080008067000437080010dd600041e2800380060e4414e40318cc208f42f9875a804b0c6401888ac8003007400b800108820e447ea802510c20f948238fb310be00ca012c02523a6003c00b80010882007441d8033961e1062012c017000211040398025083215340038319115a0e64018cff509890096587801c8003007458780250bd60004019835c804b00941c8898710c23ecc431880d10ca206c00086f10062198400e81a50092014458786db0eb616cc0978fa700a60e14208847108f60d042958055028e07cc00786410b45015689986050c1a0c0c698930080a70074012839100a2261c43090472132018a028c049004a000400e81a506ea1b741658051161e0c5a028c391130e21847d98863101a219440d8661242a3f0c19a82190c1a0e6484e8b8305b501260128391130e0004378804905aa07e41ae4049803a2c3c019c0250722005c018801d034a01bc007883b2a8609aa012c001002e00c4330801d034a0c14587806f004a003a000c017003a1604321800107160e441c9805511d62194431881b06064c04150880d16160aa400e858100020e4c00b839100aa032c378870708420fc41a0841f083a138c1c581b30f1623ac432881b102e218421080cb0b0201541f883410c8619847d38431161e03fc0198a9729a217340d781dc8003190c3788017006200744c3886510c6218440d880d1f661b6c00080491a564c041f885b30f3e07fc154840300a64ba40284053890212144434051834a160420e841f053a098c1cc8e748093000400b801d0bce177c0248043078e116495883708093179c2ef898710ca1e4c321821b0546202c0eb830d078e0dc40c286ff10e1000636d898710c62034432881b0f261e3c32186f10cc200740d2858100921b9c151879f10161a1413c85df0be6075c24c8247069a0c6426280010eb2313c6a0810d0029012600e86db0c860b5447e82610c860b5447e898710c62034432881b034a0e6412a8b83029100ce1c2836b082900c600b801d034a0f4428e856f001e15943308025072220ec20c86610db600c46c44025888233b420a402188320e146dc8316803b020c00b8053003a18fc7c786e1109e3e4c33087ef1a16066c2b38b050afa06ea00ec0530042024400b802b15b200940cb801b003a0cfc3068641001e15a4019819b072214ec430808107090096012800f0996022a012c66100960e4429d8024803b0084048801700562b6400d833f003a127400780330cc212740078569072214ec01284190b06012200ec017003a0a8433080510d0a1bc441383b90881007600d801721e20eac1c5831f0116014c0108091002e020c56c886510c2219c40d8fb30e7e161404f857f0c72007434080790bda110203cc53b08ba18141c240538042005c0418ad9028e01e40298089001e19040498f8f0116023c433409f8afa08ba049c053028e2b6442c808f8e7e16240cb808e81230c641a6816b0035022e0cd88eb088102260a38ad9011e065c0b5858906320224045408f80360eac19080db17e9022e47487fc811300ac1c5836100be0cfc0194053828e000402981e908fe35547424079828e005c010808315b2126424e800f00f200140008053194a48844c79333045a05c40bf8463295901e656c849d001e15a4015867f0cfa01e419f834d00660d840a680eb0d761062019c569006610546858b0480672b6401988d3088100ce56c94cd109e3e4c0448033214102260a2800723a608a4075407995b2006c02f8197071600940a680eb00974b2c22040258ad203ac96584188043005c0418079004a15f4025802b0042006c0448503028651349c28c2d0002031a044cad9158e3de40a284ab09620a7c003402180f22b640cf81a300a600140108f7101de127c250944d1ef20224107846702d254ea044c2110416085c7688ee903aa3c8a010c053000a068c0cf8d01004a01e404184ab08f211fc9c280211ed20ca46d58f7903de02fc1fc80891c96227c0c585070a363d546f3839f04ba3c8a044c053000a057c0ae8d4b1bce04a406a404b885602ac64581770a3212ac5e883cc804b01e404180150afe0adc7bc8ad9045e0fac3798391094622cc025802480f3020c04580790afe10d456c800f093a3dc4226847f280203940af889e80f3022c56c800f093a020c2be8f7101b201e423f80911ec23de40478a2b1a7203dc044801702b5023e0b484e51bcd) (q (ReplayFast.packedGroup 5 0x2c3c1c2400b834a000a004c001001500160008003000a002c0094007800202a4017400580060004004800300020014587804d00ce177c005807b034a01c431d8017000e0034135831709da1052006c003000200142ef804d161e019c03d800b00e218ec003801705e613dc0de4007802e0b9c0068007225a13ea006c6e3002e2eac006911f15fd00360018001034a00345c78031071a0cfc0508a68801b1b8c88f40098072003a002c0010016005c0008003000a013403380850136000c0078b0f0bbe0b9c004803b001a164c5d58b5e801b072427b84108013000c000804d00ce15ec0e7848d081e4f0c01140058006000405840038002002c0048ad900ce01b4007864b0032065c00b8003000a003424c80450bbe09241ae400d80ee16244f687ff0ffa0e448368f93225e1a8c39740058002065c03d84990b1221447c74003801210ec0008005046a006400b81970012002c036800f0c962b6414e8003243e00446fb886700661cfc4f2800d0b0d0016004843b046a001401580010932006400b8197001601b4007800915b203a403b8006800b00040058005002e01142ef802b070608eca4a80e9152900660008009001601b4007864b15b2019c1d5801b0716006400f8057014e445c1a680171bee001a00fc0010036007c02c84c8803f000400c801b001601b4007806715b22b1c023879d00f618842618139015e287c38f801f17fa05ec94189d08033000400580188013005c56c800900420e2c1c8805f0cb21102010c009004a112401b87e30db600ac3788ad9099e149c14288d309d60bdc210400980020094004800b15b2105420c83910042224c03085df01690096000800b00122b643178029004a025418c80e902ba05a427180350832117436d85270cd200140158d891c9225cc6a340358c5e2b6407484e3006a00de5a98440804b0004004800b15b2067c0d182570a820a7c02f838b004a106444983190a4e00ac2ef901502d2035c23f8044804b000402f838b032e18bc56c84490fee03a4043848b002a003c84c804a802b000403440098002002c56c80090c2227942be803d07560c84067804523ea1e72004c43500122b6429b822f2ae600941de8387084244a42668f790aa20e447248015248d009600088ad06320d3402082d50bb2006c0738ff5007d00568db883710c50026000800b001255cc00a802510ca218486c8fb325d2110401b8a97236a06f201bc00125d208d417380650dfe02b40de81c3244e3b4c2ef88e500890056000957300160b9c1c58391045211040358015008e02746938a97037a075c07840158002015c02c84c900bd002601b8ad908a6) (ReplayFast.packedGroup 3 0xb00360004001800900260014008800d000e003c19f85df0dc20ef487a83f0800f002c0018009000200b42b7805b00fe026c00380268023002449a8002801b002400189350016000c0008005002a003c0068017084200442b28385099e0174176858f06ea444404e864f043a00743fa40118016000c0048001001a02841cc835506a602e403e80bb012e16aa006c00508b200340028003002a003c2b28385077a1bc430b400d800a11640048003001600040028669001a02c403880c306ea18ec1c382270df216b440f400d800a000c00a800f0846)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32845 : (runProg 6 (evenMask 217) (s32845,get4 s32845 0) p32845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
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
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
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
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h46 h47 h63 h64 h78 h91 h94 h96 h103 h106 h114 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s32845 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z989 4),(R Z5159 u114 114),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1834 4),Z6110,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2715 u114 114),(R (R Z7201 u64 64) u128 128),(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u1 Z176 1),Z4160,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1160,Z5303,Z1160,Z1160⟩,⟨(R u103 Z2013 103),Z6426,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2880 u64 64),(R (R Z7473 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z436,Z4413,Z436,Z436⟩,⟨Z1313,Z5561,Z1313,Z1313⟩,⟨Z2221,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2221,Z2221⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7660,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4679 u114 114),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1509,(R Z5817 u114 114),Z1509,Z1509⟩,⟨Z2454,Z6966,Z2454,Z2454⟩,⟨Z3491,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3806,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1053 117),(R (R Z5180 u114 114) u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1877 53),Z6182,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2739 117),(R (R Z7287 u46 46) u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z254 u14 14),Z4199,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1182,Z5355,Z1182,Z1182⟩,⟨Z2050,(R Z6494 u94 94),Z2050,Z2050⟩,⟨(R Z2911 u128 128),(R (R Z7521 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z554 4),Z4506,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1373 91),(R Z5581 u124 124),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u42 Z2245 42),Z6797,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R Z3205 u128 128),(R (R Z7726 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u78 Z797 78),Z4702,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u96 Z1640 96),(R Z5839 u114 114),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2501 u128 128),(R (R Z7026 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3581⟩⟩,⟨⟨⟨Z88,Z3859,Z88,Z88⟩,⟨Z1093,Z5226,Z1093,Z1093⟩,⟨Z1928,(R Z6282 u47 47),Z1928,Z1928⟩,⟨(R u53 Z2756 53),(R Z7367 u47 47),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4258,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1224,Z5395,Z1224,Z1224⟩,⟨Z2071,Z6570,Z2071,Z2071⟩,⟨(R u121 Z2935 121),(R (R Z7551 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4628 u114 114),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1409,(R Z5687 u114 114),Z1409,Z1409⟩,⟨(R (R Z2294 u106 106) u124 124),Z6861,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3341,(R (R (R (R Z7767 u47 47) u64 64) u94 94) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z877,Z5059,Z877,Z877⟩,⟨Z1712,Z5864,Z1712,Z1712⟩,⟨Z2584,Z7086,Z2584,Z2584⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3882,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1127 u94 94),Z5281,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1966,(R (R Z6346 u64 64) u128 128),Z1966,Z1966⟩,⟨(R u63 (R u53 Z2808 53) 63),Z7432,(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨Z384,Z4306,Z384,Z384⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5524,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u42 Z2138 42),Z6654,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u57 (R u42 Z2952 42) 57),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4651 u114 114),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1450,Z5792,Z1450,Z1450⟩,⟨Z2376,(R Z6914 u47 47),Z2376,Z2376⟩,⟨Z3415,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R Z942 u27 27),Z5106,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1793,(R (R Z6028 u64 64) u128 128),Z1793,Z1793⟩,⟨Z2667,(R (R Z7144 u64 64) u128 128),Z2667,Z2667⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3775,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1004 68),Z5165,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1848 68),Z6126,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2721 53),(R (R Z7237 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4170,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1164,Z5308,Z1164,Z1164⟩,⟨(R u103 Z2021 103),(R (R Z6448 u64 64) u128 128),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2885 u64 64),(R (R Z7483 u46 46) u47 47),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z478 78),Z4480,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1328,(R Z5566 u114 114),Z1328,Z1328⟩,⟨Z2230,Z6716,Z2230,Z2230⟩,⟨(R Z3074 u64 64),(R (R Z7672 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4684 u114 114) u124 124),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5821,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6988 u46 46),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3827,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1062 117),Z5185,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1891 53),(R Z6218 u46 46),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2743 117),(R (R Z7292 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z269 78),Z4224,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1198,(R Z5360 u124 124),Z1198,Z1198⟩,⟨Z2056,Z6514,Z2056,Z2056⟩,⟨(R u57 Z2920 57),(R (R Z7527 u46 46) u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4600 u114 114),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1381 91),Z5673,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u42 Z2255 42),(R Z6802 u46 46),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R Z3209 u94 94),(R Z7733 u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z811,(R Z4710 u124 124),Z811,Z811⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z5844 u124 124),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R Z2505 u128 128),(R Z7032 u46 46),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3586⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3863,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1101,Z5230,Z1101,Z1101⟩,⟨(R Z1945 u46 46),Z6294,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2760 53),(R (R Z7391 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4268,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1235,Z5401,Z1235,Z1235⟩,⟨Z2082,(R Z6586 u46 46),Z2082,Z2082⟩,⟨(R u121 Z2940 121),(R Z7557 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z611 15),Z4634,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5693 u114 114),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R Z6878 u46 46) u47 47),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3355,(R Z7783 u46 46),Z3355,Z3355⟩⟩,⟨⟨Z895,(R Z5070 u124 124),Z895,Z895⟩,⟨Z1739,Z5958,Z1739,Z1739⟩,⟨Z2633,Z7093,Z2633,Z2633⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3886,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1134,(R Z5286 u114 114),Z1134,Z1134⟩,⟨Z1971,Z6358,Z1971,Z1971⟩,⟨(R u63 (R u53 Z2821 53) 63),Z7438,(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨(R u1 Z396 1),Z4390,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1289,Z5528,Z1289,Z1289⟩,⟨(R (R u42 Z2158 42) u46 46),(R (R Z6670 u64 64) u128 128),(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨(R u57 (R u42 Z2956 42) 57),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4658,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1470 u61 61),Z5798,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u78 Z2383 78),Z6923,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3424,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u91 Z958 91),Z5110,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u103 Z1802 103),Z6042,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2674,(R (R (R Z7171 u47 47) u64 64) u128 128),Z2674,Z2674⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3782,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1012 68),(R Z5169 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1857 68),Z6146,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2728 53),(R (R (R Z7256 u64 64) u94 94) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4181,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1172,Z5332,Z1172,Z1172⟩,⟨(R u103 Z2026 103),Z6462,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2898,(R (R Z7500 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u15 Z506 15),(R Z4491 u114 114),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R Z1335 u94 94),Z5570,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2236,Z6736,Z2236,Z2236⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z4688 u114 114),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5826 u114 114),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2484,(R Z7006 u47 47),Z2484,Z2484⟩,Z3534⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3833,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1069 117),Z5194,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1907 117),(R (R Z6232 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2748 117),(R Z7304 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u15 Z289 15),Z4236,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u96 Z1210 96),Z5386,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u103 Z2060 103),(R Z6538 u94 94),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u57 Z2927 57),(R Z7536 u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4610 u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1387 91),(R Z5677 u124 124),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2267,Z6827,Z2267,Z2267⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R (R Z7747 u64 64) u94 94) u128 128),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4714,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1659,(R Z5850 u124 124),Z1659,Z1659⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7052 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3874,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1114,Z5249,Z1114,Z1114⟩,⟨Z1954,Z6306,Z1954,Z1954⟩,⟨(R u117 Z2781 117),Z7400,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4293,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1253 57),(R Z5406 u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2095 57),Z6606,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2944 121),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4639 u124 124),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u91 Z1423 91),Z5698,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2325,Z6896,Z2325,Z2325⟩,⟨Z3373,(R (R Z7790 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R Z914 u114 114),Z5080,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R Z1764 u106 106) u114 114),Z5982,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2646,(R (R Z7117 u64 64) u128 128),Z2646,Z2646⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4124,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1146,(R Z5292 u114 114),Z1146,Z1146⟩,⟨Z1975,Z6378,Z1975,Z1975⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z7449 u46 46) u94 94),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4402,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1294,Z5552,Z1294,Z1294⟩,⟨(R (R u42 Z2162 42) u46 46),Z6682,(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨(R u63 (R u57 Z3000 57) 63),Z7638,(R u63 (R u57 Z3000 57) 63),(R u63 (R u57 Z3000 57) 63)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4665,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1487,(R Z5803 u114 114),Z1487,Z1487⟩,⟨(R u78 Z2390 78),Z6934,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3430,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨(R u4 Z973 4),Z5129,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1815,Z6074,Z1815,Z1815⟩,⟨Z2683,Z7179,Z2683,Z2683⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R Z5175 u124 124),Z1023,Z1023⟩,⟨(R u68 Z1863 68),(R (R Z6168 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2735 53),(R Z7279 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z225,Z4190,Z225,Z225⟩,⟨Z1178,Z5336,Z1178,Z1178⟩,⟨Z2030,(R Z6482 u47 47),Z2030,Z2030⟩,⟨(R Z2907 u128 128),(R (R Z7511 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z541 u79 79),Z4498,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1339 u94 94),(R Z5575 u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2240,(R (R Z6763 u64 64) u128 128),Z2240,Z2240⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7701 u46 46),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4697 u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z5832 u124 124),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2491,(R (R Z7015 u64 64) u128 128),Z2491,Z2491⟩,Z3550⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3840,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1081,Z5204,Z1081,Z1081⟩,⟨(R u117 Z1914 117),(R Z6254 u94 94),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2752 117),(R (R Z7342 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z334,(R Z4243 u124 124),Z334,Z334⟩,⟨(R u96 Z1217 96),(R Z5391 u114 114),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u103 Z2066 103),(R Z6562 u94 94),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u121 Z2931 121),(R Z7542 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4616,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1391 91),Z5682,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2290 u106 106),Z6851,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3321,(R (R Z7759 u46 46) u94 94),Z3321,Z3321⟩⟩,⟨⟨Z859,(R Z4722 u124 124),Z859,Z859⟩,⟨(R u65 Z1694 65),(R (R Z5857 u114 114) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7071,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3603⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3878,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1123 u94 94),Z5254,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1962,Z6330,Z1962,Z1962⟩,⟨(R u117 Z2788 117),(R (R Z7422 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4300,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1270 121),(R Z5412 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2125 121),Z6634,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2948 57),Z7576,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z645,Z4643,Z645,Z645⟩,⟨(R u96 Z1432 96),Z5703,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2344,Z6906,Z2344,Z2344⟩,⟨Z3382,(R (R Z7796 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z924,Z5084,Z924,Z924⟩,⟨(R Z1787 u39 39),Z6010,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2661,(R (R Z7133 u46 46) u94 94),Z2661,Z2661⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4134,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1154,(R Z5298 u114 114),Z1154,Z1154⟩,⟨(R u103 Z2008 103),Z6402,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2865,(R (R Z7460 u64 64) u128 128),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z427 65),Z4407,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1302,(R Z5556 u124 124),Z1302,Z1302⟩,⟨(R Z2212 u47 47),(R (R Z6690 u46 46) u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u63 (R u57 Z3011 57) 63),(R Z7650 u94 94),(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4674 u114 114),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R Z1498 u94 94),Z5809,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u103 Z2429 103),(R Z6943 u47 47),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3471,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R u4 Z982 4),Z5134,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1827 4),(R Z6090 u47 47),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2698,Z7191,Z2698,Z2698⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3761,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z990 4),Z5161,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1836 4),Z6114,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R Z2716 u114 114) u124 124),(R (R Z7214 u64 64) u128 128),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4166 u114 114),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1161,(R Z5304 u124 124),Z1161,Z1161⟩,⟨(R u103 Z2014 103),Z6430,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R Z2881 u64 64),Z7474,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z440,Z4414,Z440,Z440⟩,⟨Z1316,Z5562,Z1316,Z1316⟩,⟨Z2222,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2222,Z2222⟩,⟨Z3061,Z7665,Z3061,Z3061⟩⟩,⟨⟨(R u15 Z711 15),(R Z4680 u114 114),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1518,Z5818,Z1518,Z1518⟩,⟨Z2472,(R (R Z6970 u64 64) u128 128),Z2472,Z2472⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3808,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1056 117),(R Z5181 u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1879 53),Z6206,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2740 117),(R Z7288 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z262 78),Z4200,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1186,Z5356,Z1186,Z1186⟩,⟨(R Z2052 u39 39),Z6502,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z2914 57),(R Z7522 u94 94),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4508,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1375 91),Z5582,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2248,Z6798,Z2248,Z2248⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R (R Z7729 u46 46) u64 64) u128 128),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4703,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u96 Z1649 96),(R (R Z5840 u114 114) u124 124),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2502,(R Z7027 u46 46),Z2502,Z2502⟩,Z3582⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3860,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1098,Z5227,Z1098,Z1098⟩,⟨Z1931,Z6286,Z1931,Z1931⟩,⟨(R u53 Z2757 53),(R (R Z7369 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4265,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1226 96),(R Z5397 u114 114),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2072,Z6578,Z2072,Z2072⟩,⟨(R u121 Z2936 121),Z7552,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4629,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1410,Z5689,Z1410,Z1410⟩,⟨Z2295,(R (R Z6873 u64 64) u128 128),Z2295,Z2295⟩,⟨Z3351,(R (R (R Z7768 u64 64) u94 94) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z882,Z5066,Z882,Z882⟩,⟨(R u42 Z1720 42),(R Z5866 u124 124),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2585,Z7089,Z2585,Z2585⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3883,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1128 u94 94),(R Z5282 u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1968,(R (R Z6348 u64 64) u128 128),Z1968,Z1968⟩,⟨(R u53 Z2810 53),(R (R Z7433 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z387,Z4307,Z387,Z387⟩,⟨(R u121 Z1279 121),Z5525,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u42 Z2145 42),(R Z6658 u46 46),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u57 Z2953 57),(R (R Z7604 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4652 u114 114),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1452,(R Z5793 u124 124),Z1452,Z1452⟩,⟨Z2377,(R (R Z6916 u64 64) u128 128),Z2377,Z2377⟩,⟨Z3417,(R (R (R Z7816 u47 47) u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u91 Z952 91),Z5107,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u103 Z1796 103),Z6030,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2668,(R (R Z7166 u64 64) u128 128),Z2668,Z2668⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3776,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1006 68),(R Z5166 u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1851 68),(R Z6130 u94 94),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2724 53),(R Z7244 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4174,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1165,(R Z5310 u124 124),Z1165,Z1165⟩,⟨(R u103 Z2023 103),Z6450,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2892,(R (R (R Z7485 u46 46) u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R Z490 u106 106),Z4484,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1329,Z5567,Z1329,Z1329⟩,⟨Z2233,Z6719,Z2233,Z2233⟩,⟨(R Z3075 u64 64),(R (R Z7677 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4685 u114 114),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1553,(R Z5823 u114 114),Z1553,Z1553⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z6991 u64 64) u128 128),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3828,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1064 117),(R Z5187 u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6222 u47 47),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2744 117),Z7296,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z274 78),Z4228,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R Z1203 u32 32),Z5361,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u103 Z2057 103),Z6526,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u57 Z2921 57),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4602,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1384 91),(R Z5674 u114 114),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u42 Z2256 42),(R Z6803 u47 47),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z7739 u94 94),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4711 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5845,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R Z2506 u128 128),(R (R (R Z7033 u46 46) u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3866,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1103,Z5231,Z1103,Z1103⟩,⟨(R Z1946 u46 46),Z6298,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2761 53),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4282,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1242 57),(R Z5403 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2083,(R Z6590 u47 47),Z2083,Z2083⟩,⟨(R u121 Z2941 121),(R Z7558 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z613 15),Z4636,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R Z1420 u32 32),(R Z5694 u114 114),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R (R Z6880 u46 46) u64 64) u128 128),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3357,(R (R Z7786 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z901,Z5071,Z901,Z901⟩,⟨(R Z1760 u106 106),Z5970,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2634,(R (R Z7094 u64 64) u128 128),Z2634,Z2634⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3954,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1135,Z5288,Z1135,Z1135⟩,⟨Z1972,(R Z6362 u94 94),Z1972,Z1972⟩,⟨(R u117 Z2833 117),Z7442,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4394,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1290,(R Z5529 u124 124),Z1290,Z1290⟩,⟨(R (R u42 Z2159 42) u46 46),(R (R Z6672 u64 64) u128 128),(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u121 Z2979 121),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z691 78),Z4660,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1471 u61 61),(R Z5799 u124 124),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u78 Z2384 78),(R Z6928 u46 46),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3425,(R Z7833 u46 46),Z3425,Z3425⟩⟩,⟨⟨(R u91 Z961 91),Z5111,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u103 Z1803 103),Z6046,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2677,(R (R Z7172 u64 64) u128 128),Z2677,Z2677⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3786,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1013 68),Z5170,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1859 68),Z6150,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2729 53),(R Z7262 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4182,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1175,Z5333,Z1175,Z1175⟩,⟨(R u103 Z2027 103),Z6470,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2901,Z7501,Z2901,Z2901⟩⟩,⟨⟨(R Z517 u27 27),Z4493,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1336 u94 94),(R Z5572 u114 114),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2237,(R Z6738 u94 94),Z2237,Z2237⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7687 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z4693,(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5828,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2485,(R (R Z7008 u64 64) u128 128),Z2485,Z2485⟩,Z3540⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3835,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1070,Z5196,Z1070,Z1070⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6234,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2749 117),(R (R Z7306 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u15 Z295 15),Z4238,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1212,(R Z5387 u124 124),Z1212,Z1212⟩,⟨(R u103 Z2061 103),(R Z6546 u94 94),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u57 Z2928 57),Z7537,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4612 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1388 91),Z5678,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2273,(R (R Z6828 u64 64) u128 128),Z2273,Z2273⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R (R (R Z7753 u64 64) u94 94) u128 128),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨(R u65 Z843 65),Z4715,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),(R Z5853 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7063,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3595⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3875,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1115,Z5250,Z1115,Z1115⟩,⟨Z1957,(R Z6310 u94 94),Z1957,Z1957⟩,⟨(R u117 Z2782 117),(R Z7401 u94 94),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4294,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1254 57),Z5408,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2100 57),Z6622,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2945 121),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4640 u124 124),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5699 u124 124),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2334,(R (R Z6900 u64 64) u128 128),Z2334,Z2334⟩,⟨Z3375,(R Z7792 u46 46),Z3375,Z3375⟩⟩,⟨⟨(R Z915 u114 114),Z5081,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1765,Z5986,Z1765,Z1765⟩,⟨Z2649,Z7119,Z2649,Z2649⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4125,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1148,Z5294,Z1148,Z1148⟩,⟨Z1976,Z6382,Z1976,Z1976⟩,⟨(R u117 Z2845 117),(R (R (R Z7452 u64 64) u94 94) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4404,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1296,(R Z5553 u114 114),Z1296,Z1296⟩,⟨Z2189,(R (R Z6685 u64 64) u128 128),Z2189,Z2189⟩,⟨(R u57 Z3001 57),Z7641,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4667,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R Z1495 u94 94),(R (R Z5804 u114 114) u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u78 Z2394 78),Z6935,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3465,(R Z7840 u47 47),Z3465,Z3465⟩⟩,⟨⟨(R u4 Z976 4),Z5130,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1818,Z6078,Z1818,Z1818⟩,⟨Z2684,(R Z7184 u46 46),Z2684,Z2684⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1027 53),Z5176,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1864 68),Z6170,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z7282 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨Z228,Z4192,Z228,Z228⟩,⟨Z1179,(R Z5337 u124 124),Z1179,Z1179⟩,⟨Z2042,Z6486,Z2042,Z2042⟩,⟨Z2908,(R Z7512 u94 94),Z2908,Z2908⟩⟩,⟨⟨Z546,Z4500,Z546,Z546⟩,⟨(R Z1340 u94 94),Z5577,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2241,(R (R Z6778 u64 64) u128 128),Z2241,Z2241⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R Z7704 u64 64) u128 128),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4698 u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u91 Z1590 91),Z5833,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2493,Z7020,Z2493,Z2493⟩,Z3566⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3841,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1087,(R Z5205 u124 124),Z1087,Z1087⟩,⟨(R u117 Z1917 117),Z6270,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2753,(R (R Z7352 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z335 4),(R Z4244 u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1219 96),Z5392,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2067,(R (R (R Z6565 u64 64) u94 94) u128 128),Z2067,Z2067⟩,⟨(R u121 Z2932 121),(R Z7543 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4622,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1392 91),Z5683,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z6855 u64 64) u128 128),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3325,(R (R (R Z7762 u64 64) u94 94) u128 128),Z3325,Z3325⟩⟩,⟨⟨Z864,(R Z4723 u124 124),Z864,Z864⟩,⟨(R u65 Z1698 65),(R Z5858 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,(R Z7072 u94 94),Z2576,Z2576⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3879,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1124 u94 94),(R Z5255 u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1963,(R Z6334 u46 46),Z1963,Z1963⟩,⟨(R u117 Z2789 117),Z7423,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4302 u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1271 121),Z5413,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),(R Z6642 u47 47),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u42 Z2949 42) 57),(R (R Z7577 u64 64) u128 128),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4644,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1447,(R Z5705 u124 124),Z1447,Z1447⟩,⟨Z2345,Z6908,Z2345,Z2345⟩,⟨Z3385,(R Z7808 u46 46),Z3385,Z3385⟩⟩,⟨⟨Z930,(R Z5085 u124 124),Z930,Z930⟩,⟨(R Z1788 u39 39),(R Z6018 u47 47),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2662,(R Z7135 u94 94),Z2662,Z2662⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4135,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1155,(R Z5299 u114 114),Z1155,Z1155⟩,⟨(R u103 Z2010 103),Z6406,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2866,Z7462,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z428 65),Z4408,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1305,Z5557,Z1305,Z1305⟩,⟨(R Z2215 u47 47),(R Z6694 u46 46),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3013 57),(R (R (R Z7651 u64 64) u94 94) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4676 u114 114),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1499,(R Z5811 u124 124),Z1499,Z1499⟩,⟨(R u103 Z2432 103),Z6944,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3472,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3472,Z3472⟩⟩,⟨⟨(R u4 Z984 4),(R Z5135 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1828 4),Z6094,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2699,Z7193,Z2699,Z2699⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3762,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z999 68),(R Z5162 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1837 4),Z6118,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2717 u124 124),Z7222,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4168 u114 114),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1162,Z5305,Z1162,Z1162⟩,⟨(R u103 Z2018 103),Z6442,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R Z2883 u64 64),(R (R Z7478 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z461 u14 14),Z4415,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1317,(R Z5563 u124 124),Z1317,Z1317⟩,⟨Z2224,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2224,Z2224⟩,⟨Z3072,(R (R Z7666 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4682 u114 114) u124 124),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5819,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z6981 u64 64) u128 128),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1058 117),Z5183,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1881 53),Z6210,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2741 117),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4206,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1189,Z5358,Z1189,Z1189⟩,⟨(R Z2053 u39 39),Z6506,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u57 Z2917 57),(R Z7523 u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4592,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1377 91),(R Z5584 u124 124),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u42 Z2253 42),Z6800,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R (R Z7731 u47 47) u64 64) u128 128),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4704,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5841 u114 114),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R Z2503 u128 128),(R (R Z7030 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3583⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3861,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1099,Z5228,Z1099,Z1099⟩,⟨Z1936,(R (R Z6290 u64 64) u128 128),Z1936,Z1936⟩,⟨(R u53 Z2758 53),(R (R Z7387 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4266,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1228 96),Z5399,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2073,Z6581,Z2073,Z2073⟩,⟨(R u121 Z2937 121),(R Z7553 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z595,Z4630,Z595,Z595⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5690 u124 124),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z6874 u46 46),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3352,(R (R Z7775 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z885,(R Z5067 u114 114),Z885,Z885⟩,⟨(R u42 Z1729 42),(R Z5869 u124 124),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2613,(R Z7091 u46 46),Z2613,Z2613⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3884,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1129,Z5283,Z1129,Z1129⟩,⟨Z1969,Z6350,Z1969,Z1969⟩,⟨(R u63 (R u53 Z2817 53) 63),(R Z7434 u94 94),(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨(R u1 Z389 1),Z4374,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R Z5526 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u42 Z2151 42),(R Z6662 u47 47),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z7619 u46 46),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u78 Z685 78),Z4654,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1453,Z5794,Z1453,Z1453⟩,⟨(R u78 Z2378 78),Z6917,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3418,(R Z7819 u46 46),Z3418,Z3418⟩⟩,⟨⟨(R u91 Z954 91),Z5108,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u103 Z1797 103),Z6034,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2669,(R (R Z7167 u46 46) u47 47),Z2669,Z2669⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3778,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1008 68),Z5167,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1853 68),Z6133,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2725 53),(R (R Z7247 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4176,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1166,Z5328,Z1166,Z1166⟩,⟨(R u103 Z2024 103),(R Z6453 u94 94),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2895,(R (R (R Z7487 u47 47) u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨Z493,Z4488,Z493,Z493⟩,⟨Z1330,Z5568,Z1330,Z1330⟩,⟨Z2234,(R (R Z6730 u64 64) u128 128),Z2234,Z2234⟩,⟨Z3076,(R (R Z7681 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u15 Z722 15),(R Z4686 u114 114),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u15 Z1567 15),(R Z5824 u114 114),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2481,(R Z6992 u94 94),Z2481,Z2481⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3829,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1065 117),Z5188,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1903 117),Z6226,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2745 117),Z7298,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z277,(R Z4230 u114 114),Z277,Z277⟩,⟨(R Z1207 u32 32),Z5383,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u103 Z2058 103),(R (R Z6530 u64 64) u128 128),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u57 Z2922 57),Z7531,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4604,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1385 91),Z5675,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u42 Z2258 42),(R (R Z6805 u64 64) u128 128),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z7740 u64 64) u94 94) u128 128),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4712 u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5847 u124 124),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3868,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1105,(R Z5232 u124 124),Z1105,Z1105⟩,⟨(R Z1949 u46 46),Z6302,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2762 53),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4287,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1244 57),(R Z5404 u114 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6594,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u121 Z2942 121),(R (R Z7560 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4637 u124 124),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R Z5695 u114 114) u124 124),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R (R Z2321 u47 47) u61 61),(R (R (R Z6882 u47 47) u64 64) u128 128),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3359,(R Z7787 u46 46),Z3359,Z3359⟩⟩,⟨⟨Z911,Z5074,Z911,Z911⟩,⟨(R (R Z1762 u106 106) u114 114),Z5974,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2635,(R (R Z7106 u64 64) u128 128),Z2635,Z2635⟩,Z3674⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3966,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1137,(R Z5289 u124 124),Z1137,Z1137⟩,⟨Z1973,Z6366,Z1973,Z1973⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z7443 u64 64) u128 128),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u1 Z404 1),Z4396,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1291,Z5530,Z1291,Z1291⟩,⟨(R u42 Z2160 42),(R Z6674 u46 46),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R (R (R Z2998 u106 106) u114 114) u124 124),(R (R Z7632 u64 64) u128 128),(R (R (R Z2998 u106 106) u114 114) u124 124),(R (R (R Z2998 u106 106) u114 114) u124 124)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4662 u124 124),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1472 u61 61),Z5800,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2388,(R Z6929 u47 47),Z2388,Z2388⟩,⟨Z3427,(R (R Z7836 u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨Z966,(R Z5112 u124 124),Z966,Z966⟩,⟨Z1805,Z6050,Z1805,Z1805⟩,⟨Z2680,Z7173,Z2680,Z2680⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3787,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1015 68),(R Z5172 u114 114),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1860 68),Z6162,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2731 53),(R (R Z7264 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4183,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1176,(R Z5334 u114 114),Z1176,Z1176⟩,⟨(R u103 Z2028 103),Z6474,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2904,Z7503,Z2904,Z2904⟩⟩,⟨⟨(R u91 Z529 91),Z4494,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1337 u94 94),(R Z5573 u114 114),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2238,(R Z6745 u47 47),Z2238,Z2238⟩,⟨Z3158,(R Z7688 u94 94),Z3158,Z3158⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z4694,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z5829 u124 124),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2487,Z7009,Z2487,Z2487⟩,Z3546⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3837,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1076,Z5201,Z1076,Z1076⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6238,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2750 117),(R (R Z7319 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z304 u39 39),Z4240,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u96 Z1213 96),Z5388,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u103 Z2062 103),(R Z6549 u94 94),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R Z7538 u64 64) u128 128),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z580 68),Z4613,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1389 91),Z5680,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2275,(R (R Z6838 u64 64) u128 128),Z2275,Z2275⟩,⟨Z3317,(R (R Z7755 u46 46) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z845 65),Z4716,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),(R (R Z5854 u114 114) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7067 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3596⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3876,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1118,Z5251,Z1118,Z1118⟩,⟨Z1959,Z6322,Z1959,Z1959⟩,⟨(R u117 Z2783 117),(R (R Z7410 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4298,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5409 u124 124),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 Z2121 121),(R (R Z6626 u64 64) u128 128),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2946,(R (R Z7566 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z634 78),Z4641,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5700,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2336,Z6901,Z2336,Z2336⟩,⟨Z3376,(R (R (R Z7793 u46 46) u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R Z916 u114 114),(R Z5082 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1773,(R Z5990 u94 94),Z1773,Z1773⟩,⟨Z2658,(R (R Z7127 u64 64) u128 128),Z2658,Z2658⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4126,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1151,(R Z5295 u124 124),Z1151,Z1151⟩,⟨(R u103 Z2005 103),Z6394,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7457 u46 46),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4405,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1299,Z5554,Z1299,Z1299⟩,⟨Z2198,(R (R Z6686 u64 64) u128 128),Z2198,Z2198⟩,⟨(R u57 Z3002 57),(R (R Z7642 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4668,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R Z1496 u94 94),(R Z5805 u114 114),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2395 u106 106),Z6937,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3469,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3469,Z3469⟩⟩,⟨⟨(R u4 Z978 4),Z5131,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1822 4),Z6082,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2690,(R Z7185 u47 47),Z2690,Z2690⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3801,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1032 53),(R Z5178 u114 114),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1865,Z6174,Z1865,Z1865⟩,⟨(R u117 Z2737 117),(R Z7283 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z249 u14 14),Z4197,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1180,Z5338,Z1180,Z1180⟩,⟨Z2044,(R (R Z6490 u64 64) u128 128),Z2044,Z2044⟩,⟨(R Z2909 u128 128),Z7513,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4502 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1370 91),(R Z5578 u124 124),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2242,Z6781,Z2242,Z2242⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R Z7717 u64 64) u128 128),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4700 u124 124),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 Z1637 96),(R Z5835 u124 124),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2495,(R (R Z7021 u64 64) u128 128),Z2495,Z2495⟩,Z3568⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3854,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1088,Z5206,Z1088,Z1088⟩,⟨Z1924,Z6274,Z1924,Z1924⟩,⟨(R u53 Z2754 53),(R Z7353 u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4246,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1222 96),Z5393,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2068,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2068,Z2068⟩,⟨(R u121 Z2933 121),Z7544,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4624,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1393 91),(R Z5684 u124 124),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6856,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3331,(R (R (R Z7763 u46 46) u47 47) u94 94),Z3331,Z3331⟩⟩,⟨⟨Z871,(R Z4724 u124 124),Z871,Z871⟩,⟨(R u65 Z1700 65),(R (R Z5860 u114 114) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2581,(R (R Z7081 u64 64) u128 128),Z2581,Z2581⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3880,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1125,Z5256,Z1125,Z1125⟩,⟨Z1964,(R Z6338 u47 47),Z1964,Z1964⟩,⟨Z2806,Z7429,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z378 68),(R Z4304 u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5415 u124 124),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2128 121),Z6646,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2950 57),Z7586,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4649 u114 114),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1448,Z5789,Z1448,Z1448⟩,⟨Z2346,Z6910,Z2346,Z2346⟩,⟨Z3412,(R (R Z7811 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R Z938 u27 27),Z5086,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1789,Z6022,Z1789,Z1789⟩,⟨Z2665,(R (R (R Z7136 u64 64) u94 94) u128 128),Z2665,Z2665⟩,Z3708⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4142,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1157,(R (R Z5300 u114 114) u124 124),Z1157,Z1157⟩,⟨(R u103 Z2011 103),Z6414,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2869,Z7463,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z430 65),(R Z4410 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1310,Z5559,Z1310,Z1310⟩,⟨Z2219,(R (R (R Z6697 u46 46) u64 64) u128 128),Z2219,Z2219⟩,⟨(R u121 Z3039 121),Z7655,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4677 u114 114),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1505,Z5812,Z1505,Z1505⟩,⟨(R u103 Z2438 103),(R (R Z6945 u64 64) u128 128),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3488,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨(R u4 Z986 4),Z5136,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1831 4),(R (R Z6098 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z2713 u114 114) u124 124),(R Z7198 u46 46),(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3763,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1002 68),Z5163,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1838 4),Z6122,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R Z2718 u114 114) u124 124),(R (R Z7226 u64 64) u128 128),(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩⟩,⟨⟨(R u65 Z202 65),Z4169,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1163,(R Z5307 u124 124),Z1163,Z1163⟩,⟨(R u103 Z2020 103),(R (R Z6446 u64 64) u128 128),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R Z2884 u64 64),(R (R Z7482 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u78 Z472 78),Z4416,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1322,Z5564,Z1322,Z1322⟩,⟨Z2228,(R (R Z6710 u64 64) u128 128),Z2228,Z2228⟩,⟨(R Z3073 u64 64),Z7671,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4683 u114 114) u124 124),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R (R Z1523 u14 14) u32 32),(R Z5820 u124 124),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6987,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3826,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1059 117),(R Z5184 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1888 53),Z6214,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2742 117),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z268 78),Z4222,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1192,Z5359,Z1192,Z1192⟩,⟨(R Z2055 u39 39),Z6510,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u57 Z2918 57),(R Z7526 u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4598 u114 114),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1379 91),Z5672,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u42 Z2254 42),Z6801,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R (R Z3208 u94 94) u128 128),(R (R Z7732 u64 64) u128 128),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4709 u124 124),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5843,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R Z2504 u128 128),(R (R Z7031 u46 46) u47 47),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3585⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3862,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1100,(R Z5229 u114 114),Z1100,Z1100⟩,⟨Z1937,(R (R Z6292 u64 64) u128 128),Z1937,Z1937⟩,⟨(R u53 Z2759 53),(R Z7388 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4267,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1231,(R Z5400 u124 124),Z1231,Z1231⟩,⟨Z2076,Z6582,Z2076,Z2076⟩,⟨(R u121 Z2938 121),(R Z7554 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z599,Z4632,Z599,Z599⟩,⟨(R (R Z1416 u27 27) u32 32),Z5691,(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R Z6877 u64 64) u128 128),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3353,(R (R Z7781 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z888,Z5069,Z888,Z888⟩,⟨Z1735,Z5954,Z1735,Z1735⟩,⟨Z2623,(R Z7092 u47 47),Z2623,Z2623⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3885,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1132,Z5285,Z1132,Z1132⟩,⟨Z1970,Z6354,Z1970,Z1970⟩,⟨(R u53 Z2819 53),Z7437,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4376,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,Z5527,Z1288,Z1288⟩,⟨(R (R u42 Z2157 42) u46 46),Z6666,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R u57 Z2955 57),(R (R Z7626 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4656,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1469 u61 61),(R Z5796 u114 114),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2382,Z6921,Z2382,Z2382⟩,⟨Z3422,(R (R Z7826 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨Z956,(R Z5109 u114 114),Z956,Z956⟩,⟨Z1799,Z6038,Z1799,Z1799⟩,⟨Z2671,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2671,Z2671⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3780,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1010 68),Z5168,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1854 68),Z6134,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2726 53),(R Z7248 u94 94),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4178 u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1169,Z5331,Z1169,Z1169⟩,⟨(R u103 Z2025 103),(R Z6454 u94 94),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2897,(R (R Z7488 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u15 Z500 15),(R Z4490 u114 114),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1334,(R Z5569 u124 124),Z1334,Z1334⟩,⟨Z2235,Z6734,Z2235,Z2235⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z4687 u114 114),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u63 Z1568 63),(R (R Z5825 u114 114) u124 124),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2482,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2482,Z2482⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),(R Z5190 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1905 117),(R (R Z6230 u64 64) u128 128),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2747 117),(R Z7303 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z281,(R Z4231 u114 114),Z281,Z281⟩,⟨(R Z1208 u32 32),Z5385,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u103 Z2059 103),(R (R Z6532 u64 64) u128 128),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u57 Z2926 57),Z7534,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4608,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1386 91),Z5676,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2259,(R (R Z6817 u64 64) u128 128),Z2259,Z2259⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R Z7744 u46 46) u94 94),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z825 1),Z4713,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5848,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7036 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3873,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1108,Z5233,Z1108,Z1108⟩,⟨(R Z1950 u46 46),Z6304,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2763 53),(R (R Z7397 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4290 u114 114),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1245 57),(R (R Z5405 u114 114) u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R (R Z6597 u64 64) u128 128),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u121 Z2943 121),(R (R Z7561 u46 46) u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4638 u124 124),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u91 Z1422 91),(R Z5696 u114 114),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2322,(R (R Z6883 u64 64) u128 128),Z2322,Z2322⟩,⟨Z3372,(R Z7788 u47 47),Z3372,Z3372⟩⟩,⟨⟨(R Z913 u114 114),Z5079,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5978,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2639,(R Z7108 u94 94),Z2639,Z2639⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4122,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1141,Z5290,Z1141,Z1141⟩,⟨Z1974,Z6370,Z1974,Z1974⟩,⟨(R u117 Z2836 117),(R Z7444 u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4398 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1293,Z5551,Z1293,Z1293⟩,⟨(R (R u42 Z2161 42) u46 46),(R Z6678 u47 47),(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨Z2999,Z7634,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z696 78),(R Z4664 u124 124),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1473 u61 61),(R Z5802 u114 114),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u78 Z2389 78),(R (R Z6931 u64 64) u128 128),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3428,(R (R Z7837 u46 46) u47 47),Z3428,Z3428⟩⟩,⟨⟨Z970,Z5113,Z970,Z970⟩,⟨(R u103 Z1808 103),Z6054,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2681,Z7177,Z2681,Z2681⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3789,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1016 68),Z5174,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1862 68),(R (R Z6166 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2732 53),(R (R Z7271 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4184,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1177,Z5335,Z1177,Z1177⟩,⟨(R u103 Z2029 103),(R Z6478 u46 46),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2906 u128 128),Z7510,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u91 Z535 91),Z4496,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1338,(R (R Z5574 u114 114) u124 124),Z1338,Z1338⟩,⟨Z2239,(R (R Z6747 u64 64) u128 128),Z2239,Z2239⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z7696 u64 64) u94 94) u128 128),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z758,Z4696,Z758,Z758⟩,⟨(R u96 Z1581 96),Z5830,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2489,Z7014,Z2489,Z2489⟩,Z3548⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3839,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1079,(R Z5202 u114 114),Z1079,Z1079⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6242,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2751 117),(R (R Z7331 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4242 u124 124),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1216 96),Z5390,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u103 Z2064 103),(R Z6550 u94 94),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u121 Z2930 121),Z7541,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4614,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1390 91),(R Z5681 u114 114),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R (R Z6847 u64 64) u94 94) u128 128),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3319,(R (R (R Z7758 u64 64) u94 94) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z849 65),(R Z4721 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),(R Z5855 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7068,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3601⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3877,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1121,(R Z5252 u114 114),Z1121,Z1121⟩,⟨Z1961,Z6326,Z1961,Z1961⟩,⟨(R u117 Z2787 117),Z7421,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4299,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1268 121),Z5410,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2123 121),Z6630,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2947 57),Z7567,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4642,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1431 96),(R Z5702 u124 124),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2342,Z6902,Z2342,Z2342⟩,⟨Z3378,(R (R (R Z7795 u47 47) u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨Z917,Z5083,Z917,Z917⟩,⟨Z1779,Z6006,Z1779,Z1779⟩,⟨Z2660,(R Z7128 u94 94),Z2660,Z2660⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4127,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1153,Z5296,Z1153,Z1153⟩,⟨(R u103 Z2007 103),(R (R Z6398 u64 64) u128 128),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2859,(R Z7458 u47 47),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z424 65),Z4406,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1300,Z5555,Z1300,Z1300⟩,⟨(R Z2210 u47 47),(R (R Z6688 u64 64) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u63 (R u57 Z3010 57) 63),(R Z7644 u94 94),(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4673 u114 114),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R Z1497 u94 94),(R Z5808 u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2428,(R Z6942 u46 46),Z2428,Z2428⟩,⟨Z3470,(R (R Z7843 u46 46) u47 47),Z3470,Z3470⟩⟩,⟨⟨(R u4 Z980 4),(R Z5132 u114 114),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1825 4),(R Z6086 u46 46),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2691,(R (R Z7187 u64 64) u128 128),Z2691,Z2691⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3803,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1038 53),(R Z5179 u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1871,Z6178,Z1871,Z1871⟩,⟨(R u117 Z2738 117),(R (R Z7286 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4198,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1181,Z5354,Z1181,Z1181⟩,⟨Z2047,(R (R Z6492 u64 64) u128 128),Z2047,Z2047⟩,⟨(R Z2910 u128 128),Z7520,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4504 u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1372 91),Z5579,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u42 Z2243 42),(R (R Z6792 u64 64) u128 128),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R (R Z3184 u46 46) u64 64),(R (R Z7722 u64 64) u128 128),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4701,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 Z1638 96),(R Z5838 u114 114),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2498,(R Z7023 u46 46),Z2498,Z2498⟩,Z3570⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3858,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1090,Z5223,Z1090,Z1090⟩,⟨Z1925,(R Z6278 u46 46),Z1925,Z1925⟩,⟨(R u53 Z2755 53),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4248,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1223 96),(R Z5394 u124 124),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2070,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2070,Z2070⟩,⟨(R u121 Z2934 121),(R (R Z7545 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4626 u114 114),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1394,Z5685,Z1394,Z1394⟩,⟨(R Z2293 u124 124),(R Z6860 u47 47),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3337,(R (R (R (R Z7765 u46 46) u64 64) u94 94) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z875,Z5057,Z875,Z875⟩,⟨Z1706,(R Z5863 u124 124),Z1706,Z1706⟩,⟨Z2582,(R Z7085 u94 94),Z2582,Z2582⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3881,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1126 u94 94),Z5278,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1965,Z6342,Z1965,Z1965⟩,⟨(R u53 Z2807 53),(R Z7430 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4305,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5523,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2131 u106 106),(R (R Z6650 u64 64) u128 128),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2951 57),(R (R Z7587 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4650 u114 114),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1449,(R Z5790 u114 114),Z1449,Z1449⟩,⟨Z2347,(R Z6913 u46 46),Z2347,Z2347⟩,⟨Z3413,(R (R Z7812 u46 46) u47 47),Z3413,Z3413⟩⟩,⟨⟨(R Z941 u27 27),Z5103,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1790 u39 39),(R (R Z6026 u64 64) u128 128),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2666,Z7140,Z2666,Z2666⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4158,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1158,(R Z5301 u114 114),Z1158,Z1158⟩,⟨(R u103 Z2012 103),Z6422,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2878,(R (R Z7467 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z431 65),(R Z4412 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1312,(R Z5560 u114 114),Z1312,Z1312⟩,⟨Z2220,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2220,Z2220⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7659 u64 64) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4678 u114 114),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1507,(R Z5814 u124 124),Z1507,Z1507⟩,⟨(R (R Z2450 u79 79) u127 127),(R (R Z6958 u64 64) u128 128),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3489,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u4 Z987 4),Z5158,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1833 4),(R (R Z6100 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z7199 u47 47),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,Z3759⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32845 ok32845)
