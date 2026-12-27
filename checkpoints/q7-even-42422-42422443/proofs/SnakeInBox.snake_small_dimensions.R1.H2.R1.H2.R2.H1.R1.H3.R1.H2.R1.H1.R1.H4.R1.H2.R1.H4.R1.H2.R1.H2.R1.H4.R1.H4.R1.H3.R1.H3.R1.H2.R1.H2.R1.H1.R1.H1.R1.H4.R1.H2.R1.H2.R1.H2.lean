import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s36893 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178785) (lf 7010609512704666730528) (lf 90117)) (node (lf 12013838499) (lf 113258758045774) (lf 12013838499) (lf 12013838499)) (node (lf 4094074925) (lf 927841584434233398) (lf 4094074925) (lf 4094074925)) (node (lf 57731139018789) (lf 124805710594086) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1384581) (lf 3178833) (lf 7969876242132420296752) (lf 1384581)) (node (lf 352267) (lf 94568603811884) (lf 352267) (lf 352267)) (node (lf 97926681115943860034904068) (lf 113255335444556) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 811051) (lf 140752723673156) (lf 811051) (lf 811051))) (node (node (lf 14027071633) (lf 3473789) (lf 140750776680518) (lf 14027071633)) (node (lf 3288702993) (lf 125354929586266) (lf 3288702993) (lf 3288702993)) (node (lf 44535523139599) (lf 1035953265466703962) (lf 44535523139599) (lf 44535523139599)) (node (lf 141303419347121) (lf 1153006176531857422) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 7969822190145161576596) (lf 1026919680013271092) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 93696104730989123407855638) (lf 6863008549512073887796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232641470487) (lf 1044959918052671508) (lf 52232641470487) (lf 52232641470487)) (node (lf 3113020) (lf 6493974572352735019030) (lf 3113020) (lf 3113020)))) (node (node (node (lf 1597573) (lf 3326247) (lf 6789194542823244169252) (lf 1597573)) (node (lf 125906229436579) (lf 117656804573268) (lf 125906229436579) (lf 125906229436579)) (node (lf 4228341815) (lf 8855401025763917086774) (lf 4228341815) (lf 4228341815)) (node (lf 57731273252903) (lf 1044959919931719728) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9597722763) (lf 3391835) (lf 7674692312553558081592) (lf 9597722763)) (node (lf 90673421238059478307651620) (lf 1035926880945750068) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 127008023060679) (lf 126450683035724) (lf 127008023060679) (lf 127008023060679)) (node (lf 9224444023323630321834) (lf 140753059471464) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14161207443) (lf 10603823109) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 8486313016404165951532) (lf 3959873587) (lf 3959873587)) (node (lf 1071971074416656582) (lf 1022408384273760268) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 679987) (lf 7674638246268285353998) (lf 679987) (lf 679987))) (node (node (lf 10805797005) (lf 1026920777309929477) (lf 10805797005) (lf 10805797005)) (node (lf 135801968320663) (lf 8486340042399976734772) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108004270018969750) (lf 828747000475746330) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 9445881521099734106302) (lf 7969822184643240591382) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 565253) (lf 3522871) (lf 1153022670817132582) (lf 565253)) (node (lf 819747502366670982) (lf 1026938371710943318) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 4228325425) (lf 1026922976333365306) (lf 4228325425) (lf 4228325425)) (node (lf 7047274597) (lf 140749837197368) (lf 7047274597) (lf 7047274597))) (node (node (lf 11610988683) (lf 3408231) (lf 1153049060304551992) (lf 11610988683)) (node (lf 130304812884109) (lf 963872585442574394) (lf 130304812884109) (lf 130304812884109)) (node (lf 5973286981) (lf 8855401038958056620110) (lf 5973286981) (lf 5973286981)) (node (lf 7584211047) (lf 7674584201973245181964) (lf 7584211047) (lf 7584211047))) (node (node (lf 100615985504407) (lf 131951999451143) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339638579221) (lf 7896044227642150830124) (lf 31339638579221) (lf 31339638579221)) (node (lf 16174948559) (lf 1022399588314824718) (lf 16174948559) (lf 16174948559)) (node (lf 1728691) (lf 8560181040999756775438) (lf 1728691) (lf 1728691))) (node (node (lf 1220749) (lf 963872583899070522) (lf 1220749) (lf 1220749)) (node (lf 466969) (lf 1144013269855010868) (lf 466969) (lf 466969)) (node (lf 1558297154224209946) (lf 1022420480244023328) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3383707) (lf 6936768489915630878746) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598023) (lf 3227973) (lf 7674674293757002055728) (lf 598023)) (node (lf 11342766245) (lf 1035953267547095140) (lf 11342766245) (lf 11342766245)) (node (lf 13356277955) (lf 1144016568389894202) (lf 13356277955) (lf 13356277955)) (node (lf 132506789388489) (lf 140752723607612) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3288473615) (lf 3359091) (lf 1153040264614051902) (lf 3288473615)) (node (lf 4228177935) (lf 113260301598798) (lf 4228177935) (lf 4228177935)) (node (lf 5302231115) (lf 131948912263252) (lf 5302231115) (lf 5302231115)) (node (lf 1974385) (lf 1153022669072302092) (lf 1974385) (lf 1974385))) (node (node (lf 2214797333) (lf 1144008871808172037) (lf 2214797333) (lf 2214797333)) (node (lf 134702859493557) (lf 94564040474668) (lf 134702859493557) (lf 134702859493557)) (node (lf 117661905731730) (lf 140752723230734) (lf 117661905731730) (lf 117661905731730)) (node (lf 17114783959) (lf 6936768486617095995412) (lf 17114783959) (lf 17114783959))) (node (node (lf 855771900802154638) (lf 8926167116) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 11584825526706189451290) (lf 7600896327959819272246) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14564335777) (lf 1022425978070679588) (lf 14564335777) (lf 14564335777)) (node (lf 3326223) (lf 1153049058291286042) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 155655) (lf 3326241) (lf 7674701306558673305632) (lf 155655)) (node (lf 1351717) (lf 113258758094926) (lf 1351717) (lf 1351717)) (node (lf 103916399665325) (lf 8486430115492035936310) (lf 103916399665325) (lf 103916399665325)) (node (lf 130307766132933) (lf 846773493613166640) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1646737) (lf 3342673) (lf 7969885249331675054128) (lf 1646737)) (node (lf 12550758563) (lf 94568603926572) (lf 12550758563) (lf 12550758563)) (node (lf 125357748953220) (lf 1144027563506122828) (lf 125357748953220) (lf 125357748953220)) (node (lf 1941731) (lf 1044959921408114758) (lf 1941731) (lf 1941731))) (node (node (lf 1543675923) (lf 3383707) (lf 140751447769168) (lf 1543675923)) (node (lf 7583703057) (lf 1035953269224816740) (lf 7583703057) (lf 7583703057)) (node (lf 52232238784527) (lf 1144040757645852762) (lf 52232238784527) (lf 52232238784527)) (node (lf 141303419117745) (lf 1153009475066789902) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1270046982567772170) (lf 1080962875676033076) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 105015777091763) (lf 7896026217641687826484) (lf 105015777091763) (lf 105015777091763)) (node (lf 103367511432038939215151174) (lf 1022408384944848918) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089087) (lf 7305658333195195957270) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597575) (lf 3359023) (lf 1153018272636338212) (lf 1597575)) (node (lf 6641602578041397330052) (lf 125351037140999) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 105015911309471) (lf 1080963973643976758) (lf 105015911309471) (lf 105015911309471)) (node (lf 131407277777095) (lf 846777891659677752) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10403045515) (lf 3162463) (lf 7674701319752812838968) (lf 10403045515)) (node (lf 103915728511147) (lf 100066161950774) (lf 103915728511147) (lf 103915728511147)) (node (lf 127008023109831) (lf 1080989262411497548) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584194637) (lf 639588119208902668) (lf 7584194637) (lf 7584194637))) (node (node (lf 10182836929063844724740) (lf 113260301967438) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3959840787) (lf 819749695282135084) (lf 3959840787) (lf 3959840787)) (node (lf 1071971074416623758) (lf 1022418279878557708) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2007267) (lf 6936804512115580141582) (lf 2007267) (lf 2007267))) (node (node (lf 12684845205) (lf 1080963975187660854) (lf 12684845205) (lf 12684845205)) (node (lf 9076626847213796245654) (lf 98961684267060) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401673) (lf 1022421579353014298) (lf 5973401673) (lf 5973401673)) (node (lf 17249067249) (lf 1153024868766679062) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1613957) (lf 3473723) (lf 7674737338654227218470) (lf 1613957)) (node (lf 1035927981061849222) (lf 1144031962022789206) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4094107681) (lf 927843783457488954) (lf 4094107681) (lf 4094107681)) (node (lf 7047274537) (lf 882808887701962812) (lf 7047274537) (lf 7047274537))) (node (node (lf 9961593089371192508422) (lf 3260777) (lf 1153029269363392572) (lf 9961593089371192508422)) (node (lf 8707709976289488486540) (lf 1080966175754420282) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7047159881) (lf 8486529207877977800782) (lf 7047159881) (lf 7047159881)) (node (lf 8523735143) (lf 6936768482219049484300) (lf 8523735143) (lf 8523735143))) (node (node (lf 118208171532435) (lf 139648580960263) (lf 118208171532435) (lf 118208171532435)) (node (lf 33538930286613) (lf 8855274919476792344620) (lf 33538930286613) (lf 33538930286613)) (node (lf 16174948497) (lf 828740403405979662) (lf 16174948497) (lf 16174948497)) (node (lf 2023543) (lf 1153040261392826382) (lf 2023543) (lf 2023543))) (node (node (lf 88521357615255) (lf 1035930177802911802) (lf 88521357615255) (lf 88521357615255)) (node (lf 101717040857256) (lf 9371909858729212428340) (lf 101717040857256) (lf 101717040857256)) (node (lf 69825364451415) (lf 1022431475360464928) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260681) (lf 7674638252865355120666) (lf 3260681) (lf 3260681)))) (node (node (node (lf 598033) (lf 3162439) (lf 7010609521500759752752) (lf 598033)) (node (lf 11879653541) (lf 1144039658134208519) (lf 11879653541) (lf 11879653541)) (node (lf 14161600707) (lf 8855401027962940342330) (lf 14161600707) (lf 14161600707)) (node (lf 8855486620552901755048) (lf 1022431477373730878) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5435957261) (lf 3539315) (lf 891820484667686980) (lf 5435957261)) (node (lf 11142328850567661961254) (lf 1144027565653999694) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 13893198019) (lf 1144039658134208596) (lf 13893198019) (lf 13893198019)) (node (lf 13577312605488510992432) (lf 1153025967607234572) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5972959257) (lf 819754097153851444) (lf 5972959257) (lf 5972959257)) (node (lf 6936804533563976614036) (lf 8412679162496524402732) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1531272257522516036) (lf 1022408384810631188) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16577650871) (lf 792714904586289172) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805829785) (lf 6040420357) (lf 10805829785) (lf 10805829785)) (node (lf 9224227824150620029098) (lf 8412553067204515938358) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859683) (lf 1044959919126413348) (lf 1859683) (lf 1859683)) (node (lf 3277077) (lf 6936768493214165762080) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286731) (lf 3195173) (lf 891800693458386976) (lf 286731)) (node (lf 55528357437477) (lf 1080977169192976462) (lf 55528357437477) (lf 55528357437477)) (node (lf 103916332548268) (lf 100061598613558) (lf 103916332548268) (lf 103916332548268)) (node (lf 9003074085041039229124) (lf 1022424879364341808) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7379454317793767374980) (lf 3473749) (lf 936845485825196080) (lf 7379454317793767374980)) (node (lf 26941055131661) (lf 1144008873956327468) (lf 26941055131661) (lf 26941055131661)) (node (lf 56630687948871) (lf 126450682986572) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958115) (lf 1044959922079203408) (lf 1958115) (lf 1958115))) (node (node (lf 1812127763) (lf 3506559) (lf 1812127763) (lf 1812127763)) (node (lf 131953275011240) (lf 1144040759793533030) (lf 131953275011240) (lf 131953275011240)) (node (lf 100949364644899552838074382) (lf 9372026979807314968678) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9445818464107209818288) (lf 7305658328797149446158) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10671579283) (lf 1144013270459334708) (lf 10671579283) (lf 10671579283)) (node (lf 135802505339063) (lf 8855256909476329340980) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804250415303) (lf 1022425977131155478) (lf 135804250415303) (lf 135804250415303)) (node (lf 1720444884563640382) (lf 7231916392896497319958) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1335443) (lf 3195187) (lf 6789194543922755797030) (lf 1335443)) (node (lf 8412526040113757855876) (lf 126452897726548) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 105015844192414) (lf 9371972910223507357750) (lf 105015844192414) (lf 105015844192414)) (node (lf 131407143297191) (lf 1022424879901212728) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13624369291) (lf 3514795) (lf 7969885253729721565240) (lf 13624369291)) (node (lf 103915728511141) (lf 100066162065462) (lf 103915728511141) (lf 103915728511141)) (node (lf 8486466157489772093574) (lf 1144046255204073548) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7315693613) (lf 7674512144379207122956) (lf 7315693613) (lf 7315693613))) (node (node (lf 12147925139) (lf 117658348478550) (lf 12147925139) (lf 12147925139)) (node (lf 12148170915) (lf 819749696221659180) (lf 12148170915) (lf 12148170915)) (node (lf 44535523155985) (lf 1022424876948422668) (lf 44535523155985) (lf 44535523155985)) (node (lf 2023651) (lf 7674701296663068655630) (lf 2023651) (lf 2023651))) (node (node (lf 1548443) (lf 1144014369970962486) (lf 1548443) (lf 1548443)) (node (lf 3825655861) (lf 1080962874132234292) (lf 3825655861) (lf 3825655861)) (node (lf 12691760790363645214744) (lf 124804905287706) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3195139) (lf 891795195900248086) (lf 3195139) (lf 3195139)))) (node (node (node (lf 319495) (lf 3375425) (lf 1153035864956862502) (lf 319495)) (node (lf 3825541159) (lf 126452897726554) (lf 3825541159) (lf 3825541159)) (node (lf 1441185969646010416) (lf 8486430117691059191866) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 7047258185) (lf 936852083230507068) (lf 7047258185) (lf 7047258185))) (node (node (lf 711647915559436422) (lf 3391851) (lf 1153035866433257532) (lf 711647915559436422)) (node (lf 4228259883) (lf 117658348077132) (lf 4228259883) (lf 4228259883)) (node (lf 15638012103) (lf 9372026966613175435342) (lf 15638012103) (lf 15638012103)) (node (lf 1040495) (lf 7674638245168773726220) (lf 1040495) (lf 1040495))) (node (node (lf 7895918115861830975622) (lf 927836090298646572) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11363464596172608782356) (lf 963864884029259820) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 6107603027) (lf 1022421578547707918) (lf 6107603027) (lf 6107603027)) (node (lf 974903) (lf 5903633724897170210836) (lf 974903) (lf 974903))) (node (node (lf 105014166282383) (lf 1080966172666970119) (lf 105014166282383) (lf 105014166282383)) (node (lf 101716906541208) (lf 1144013269855060020) (lf 101716906541208) (lf 101716906541208)) (node (lf 1576329145188270158) (lf 140752723378208) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3244301) (lf 6936804518712649908250) (lf 3244301) (lf 3244301)))) (node (node (node (lf 79791760605869320014184452) (lf 3293511) (lf 846773493277622320) (lf 79791760605869320014184452)) (node (lf 15637815465) (lf 1144040757645852677) (lf 15637815465) (lf 15637815465)) (node (lf 46734412128323) (lf 1080966172667232314) (lf 46734412128323) (lf 46734412128323)) (node (lf 909421) (lf 140750239850558) (lf 909421) (lf 909421))) (node (node (lf 9731956877) (lf 3424633) (lf 1153040265016705092) (lf 9731956877)) (node (lf 1450033) (lf 126454441230420) (lf 1450033) (lf 1450033)) (node (lf 42336231399437) (lf 1080981565830021206) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419363561) (lf 1153035863212032012) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12416393367) (lf 98964972601396) (lf 12416393367) (lf 12416393367)) (node (lf 9002857884217955877012) (lf 1080958476085837868) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 1022420479438716948) (lf 1761367) (lf 1761367)) (node (lf 206716105719896) (lf 1153022669609173012) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 1319057) (lf 131950321729612) (lf 1319057) (lf 1319057)) (node (lf 9224227823600260169882) (lf 927841584031563830) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 811043) (lf 846767996055027750) (lf 811043) (lf 811043)) (node (lf 3211543) (lf 7674638256163890004000) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 1153040262600785952) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 1144027564110495822) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341883) (lf 1144014369366638646) (lf 8523341883) (lf 8523341883)) (node (lf 9003074083391570215076) (lf 1022431476434206768) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 2885787659) (lf 3227993) (lf 140749300285488) (lf 2885787659)) (node (lf 26941055082509) (lf 927840489888661556) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217821735768226848774) (lf 1035945568885194828) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859787) (lf 1044959922616074328) (lf 1859787) (lf 1859787))) (node (node (lf 12013707411) (lf 98966650789940) (lf 12013707411) (lf 12013707411)) (node (lf 1080961228892078224) (lf 810742496027377708) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 114912858267791) (lf 1022399588180606988) (lf 114912858267791) (lf 114912858267791)) (node (lf 974931) (lf 6936768483318561112078) (lf 974931) (lf 974931))) (node (node (lf 12550627467) (lf 927841587856785462) (lf 12550627467) (lf 12550627467)) (node (lf 105015642841239) (lf 837768492375031860) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804116066455) (lf 1044959918186889238) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304358953151) (lf 792716004097916950) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1089541) (lf 3424565) (lf 8560081975002093977638) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 139646433132551) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 139650796011678) (lf 927843783054819386) (lf 139650796011678) (lf 139650796011678)) (node (lf 9076843046387410583718) (lf 1022431476971077688) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 9887652990688889487364) (lf 3457381) (lf 1153035866164822072) (lf 9887652990688889487364)) (node (lf 130304812916909) (lf 1144014371514466358) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436416071) (lf 1035941170838667342) (lf 5436416071) (lf 5436416071)) (node (lf 16175177957) (lf 6493974566855176880140) (lf 16175177957) (lf 16175177957))) (node (node (lf 10256632912558071889926) (lf 126454441230343) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12282388627) (lf 9371765739143089799212) (lf 12282388627) (lf 12282388627)) (node (lf 12396716465226540187664) (lf 124803965763596) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2056403) (lf 882783598598979598) (lf 2056403) (lf 2056403))) (node (node (lf 12684894349) (lf 927843783054671879) (lf 12684894349) (lf 12684894349)) (node (lf 3825655849) (lf 963869282075836468) (lf 3825655849) (lf 3825655849)) (node (lf 52232909905947) (lf 1022413883174158368) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326211) (lf 140747555454998) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1368199) (lf 3359043) (lf 6936804530807277813808) (lf 1368199)) (node (lf 7046766629) (lf 139646433181701) (lf 7046766629) (lf 7046766629)) (node (lf 1441184869865881632) (lf 102260621869114) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 108807456308923179341512744) (lf 103360737558588) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 927828394254614662) (lf 3408241) (lf 1153049060572987452) (lf 927828394254614662)) (node (lf 7449485351) (lf 131951999451212) (lf 7449485351) (lf 7449485351)) (node (lf 14564335817) (lf 1080981565829988436) (lf 14564335817) (lf 14564335817)) (node (lf 16175194319) (lf 6936804511016068513804) (lf 16175194319) (lf 16175194319))) (node (node (lf 1677910037) (lf 94564040146951) (lf 1677910037) (lf 1677910037)) (node (lf 103915996995749) (lf 1080958476085723180) (lf 103915996995749) (lf 103915996995749)) (node (lf 6107586627) (lf 1022431474152505358) (lf 6107586627) (lf 6107586627)) (node (lf 7986798679) (lf 6789122476433113088020) (lf 7986798679) (lf 7986798679))) (node (node (lf 105014031999119) (lf 1144016568389681159) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638576115739) (lf 8855473082258443518004) (lf 34638576115739) (lf 34638576115739)) (node (lf 2105553) (lf 846766896543399972) (lf 2105553) (lf 2105553)) (node (lf 3162383) (lf 1153025968546758682) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1384583) (lf 3490125) (lf 7969849220534656024624) (lf 1384583)) (node (lf 3020251171) (lf 1144046255673950320) (lf 3020251171) (lf 3020251171)) (node (lf 55531042086981) (lf 9371972912422530613306) (lf 55531042086981) (lf 55531042086981)) (node (lf 909411) (lf 1022431477776384068) (lf 909411) (lf 909411))) (node (node (lf 10805715085) (lf 3375485) (lf 8560226107782356140102) (lf 10805715085)) (node (lf 401425) (lf 1026938373388664918) (lf 401425) (lf 401425)) (node (lf 12249124497688531386380) (lf 9371972927815693402198) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132507191877809) (lf 1153002877996924942) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14563877013) (lf 98964972666932) (lf 14563877013) (lf 14563877013)) (node (lf 31339772796951) (lf 9371972904725949218860) (lf 31339772796951) (lf 31339772796951)) (node (lf 52232775721031) (lf 936830092997951508) (lf 52232775721031) (lf 52232775721031)) (node (lf 2089211) (lf 1153035863748902932) (lf 2089211) (lf 2089211))) (node (node (lf 3422855203) (lf 139647037456460) (lf 3422855203) (lf 3422855203)) (node (lf 499771) (lf 1026920777310109750) (lf 499771) (lf 499771)) (node (lf 1859747) (lf 1022425978204897318) (lf 1859747) (lf 1859747)) (node (lf 3162395) (lf 6936804522011184791584) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 155653) (lf 3211553) (lf 7969840204539308245024) (lf 155653)) (node (lf 11476983971) (lf 963883579015348302) (lf 11476983971) (lf 11476983971)) (node (lf 499765) (lf 7896134305132256542774) (lf 499765) (lf 499765)) (node (lf 13134568226422340206660) (lf 1044959919260631078) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 1646725) (lf 3211601) (lf 882802290296651824) (lf 1646725)) (node (lf 3959775243) (lf 927836091842150444) (lf 3959775243) (lf 3959775243)) (node (lf 109964384813188) (lf 1026933971449659468) (lf 109964384813188) (lf 109964384813188)) (node (lf 614443) (lf 1022431477910601798) (lf 614443) (lf 614443))) (node (node (lf 14027202705) (lf 3506557) (lf 1153049061244076102) (lf 14027202705)) (node (lf 7583703085) (lf 126454441230426) (lf 7583703085) (lf 7583703085)) (node (lf 52232238784583) (lf 1080989262411497562) (lf 52232238784583) (lf 52232238784583)) (node (lf 141303419314385) (lf 6493974567954688507918) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1269787) (lf 1035926879268028468) (lf 1269787) (lf 1269787)) (node (lf 93696104703966975552176150) (lf 819754093328646196) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65427317907527) (lf 140752723279892) (lf 65427317907527) (lf 65427317907527)) (node (lf 25502253116) (lf 6789122477532624715798) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 1138823) (lf 3440941) (lf 7231916400593078714404) (lf 1138823)) (node (lf 99517413531813) (lf 6040485893) (lf 99517413531813) (lf 99517413531813)) (node (lf 69823216705591) (lf 9371909859828724056118) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214782563847118798918) (lf 140749300326448) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10403029131) (lf 3440987) (lf 7969840217733447778360) (lf 10403029131)) (node (lf 90673421184014633310388236) (lf 1080962877219536948) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 118211393151171) (lf 131948912263244) (lf 118211393151171) (lf 118211393151171)) (node (lf 1941613) (lf 5903597691702104670220) (lf 1941613) (lf 1941613))) (node (node (lf 14161240211) (lf 10603823111) (lf 14161240211) (lf 14161240211)) (node (lf 3691405347) (lf 8855247897879028072492) (lf 3691405347) (lf 3691405347)) (node (lf 936862535504150670) (lf 1022413881831981068) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1666396739890462770) (lf 7969786151448175050766) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12684894363) (lf 1026920777309929479) (lf 12684894363) (lf 12684894363)) (node (lf 7010591510958326464662) (lf 8855274923874838855732) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108003719927611542) (lf 1022418280818081818) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153061709118619838) (lf 828744801116946454) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 1155205) (lf 3359035) (lf 8560136018197622521894) (lf 1155205)) (node (lf 1035920284480454790) (lf 1026938369496236039) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4228325409) (lf 1035930175722324026) (lf 4228325409) (lf 4228325409)) (node (lf 7584161895) (lf 140752723574840) (lf 7584161895) (lf 7584161895))) (node (node (lf 11611021453) (lf 3424615) (lf 7674701321951836094524) (lf 11611021453)) (node (lf 6936768500368374268044) (lf 102265185321018) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7047028805) (lf 1035941170838716494) (lf 7047028805) (lf 7047028805)) (node (lf 8523751535) (lf 1153011673955860492) (lf 8523751535) (lf 8523751535))) (node (node (lf 118208171548823) (lf 131951999639664) (lf 118208171548823) (lf 118208171548823)) (node (lf 33538661834773) (lf 837764094731173932) (lf 33538661834773) (lf 33538661834773)) (node (lf 14027448465) (lf 1022405085873045518) (lf 14027448465) (lf 14027448465)) (node (lf 9224480056518695862450) (lf 1153030365788028942) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1548437) (lf 102263507599418) (lf 1548437) (lf 1548437)) (node (lf 101717107974313) (lf 963869282344288308) (lf 101717107974313) (lf 101717107974313)) (node (lf 1558295504352788506) (lf 1022421579755667488) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178761) (lf 7010555466210603302938) (lf 3178761) (lf 3178761)))) (node (node (node (lf 204805) (lf 3260741) (lf 7969822198936891752496) (lf 204805)) (node (lf 11879653543) (lf 1035953267681312868) (lf 11879653543) (lf 11879653543)) (node (lf 13624713411) (lf 963872580879171642) (lf 13624713411) (lf 13624713411)) (node (lf 132506789388457) (lf 140754334220348) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5435957263) (lf 3391859) (lf 140750239809598) (lf 5435957263)) (node (lf 7449600039) (lf 1026933975342153806) (lf 7449600039) (lf 7449600039)) (node (lf 6107537483) (lf 139646433181780) (lf 6107537483) (lf 6107537483)) (node (lf 62129856913489) (lf 7010609501709550452748) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3825410069) (lf 1144008872278605868) (lf 3825410069) (lf 3825410069)) (node (lf 101716973625493) (lf 1026915279752036396) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972369477) (lf 140754333843470) (lf 48933972369477) (lf 48933972369477)) (node (lf 17114783927) (lf 7305703368091958116372) (lf 17114783927) (lf 17114783927))) (node (node (lf 855771350710796430) (lf 5637767175) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 105016045559963) (lf 837769591886659638) (lf 105016045559963) (lf 105016045559963)) (node (lf 17248755873) (lf 936838889090973732) (lf 17248755873) (lf 17248755873)) (node (lf 3178773) (lf 1153011675298037792) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 286727) (lf 3359011) (lf 1153025968949411872) (lf 286727)) (node (lf 55528357404707) (lf 1026933973798649934) (lf 55528357404707) (lf 55528357404707)) (node (lf 12685107381) (lf 8855364996966898057270) (lf 12685107381) (lf 12685107381)) (node (lf 134705812644037) (lf 1022420481317765168) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1384601) (lf 3375445) (lf 891809489551409200) (lf 1384601)) (node (lf 12550758539) (lf 1026915283644481580) (lf 12550758539) (lf 12550758539)) (node (lf 1630279) (lf 117653516222540) (lf 1630279) (lf 1630279)) (node (lf 2056429) (lf 140752723689542) (lf 2056429) (lf 2056429))) (node (node (lf 1812111379) (lf 3408255) (lf 1153049061915164752) (lf 1812111379)) (node (lf 132503030833321) (lf 1080989265498603620) (lf 132503030833321) (lf 132503030833321)) (node (lf 52232104501263) (lf 1144046255204073562) (lf 52232104501263) (lf 52232104501263)) (node (lf 9445818464107210014928) (lf 7674584203072756809742) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1270064574753816586) (lf 1144013269854748677) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 101717107957911) (lf 819754094268170292) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511405016791359471638) (lf 846759199962005526) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 69826975096895) (lf 747680007824130070) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 1204363) (lf 3408175) (lf 1153022670682914852) (lf 1204363)) (node (lf 8412490009117514285188) (lf 126450682986501) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200551866551) (lf 1144014369366687798) (lf 140200551866551) (lf 140200551866551)) (node (lf 131407277777063) (lf 1022420481854636088) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11476787339) (lf 3277151) (lf 7969849224932702535736) (lf 11476787339)) (node (lf 97318390292621) (lf 927841589400289334) (lf 97318390292621) (lf 97318390292621)) (node (lf 7896134315035445444742) (lf 1144039658134208588) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584194605) (lf 1152999579327774732) (lf 7584194605) (lf 7584194605))) (node (node (lf 10182981044251920580612) (lf 10603888645) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 92484965266054652776169490) (lf 7600878308063751618604) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1071970524325265550) (lf 846753702403866636) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2007251) (lf 7674674275065304383502) (lf 2007251) (lf 2007251))) (node (node (lf 1269909) (lf 1144014369366392837) (lf 1269909) (lf 1269909)) (node (lf 9076653869361651826838) (lf 963869282075770932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401625) (lf 1022424877887946778) (lf 5973401625) (lf 5973401625)) (node (lf 17249059056) (lf 1153025968278323222) (lf 17249059056) (lf 17249059056)))) (node (node (node (lf 1105927) (lf 3506491) (lf 891803991993270310) (lf 1105927)) (node (lf 1384489) (lf 1144031961552699399) (lf 1384489) (lf 1384489)) (node (lf 4094042145) (lf 7896134307331279798330) (lf 4094042145) (lf 4094042145)) (node (lf 7584161893) (lf 1022424880169648188) (lf 7584161893) (lf 7584161893))) (node (node (lf 87420906365067) (lf 3309929) (lf 1153030368875036732) (lf 87420906365067)) (node (lf 8707709974640019669132) (lf 1144016570537721914) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13490512069) (lf 9371972923417646891086) (lf 13490512069) (lf 13490512069)) (node (lf 7449927759) (lf 7010555458514021908492) (lf 7449927759) (lf 7449927759))) (node (node (lf 118209782145171) (lf 139648581034110) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339638464533) (lf 9371783753541599313964) (lf 31339638464533) (lf 31339638464533)) (node (lf 1080978823360086160) (lf 1022418280012775438) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1040503) (lf 1044913185855619086) (lf 1040503) (lf 1040503))) (node (node (lf 105014166282395) (lf 1035930177937129530) (lf 105014166282395) (lf 105014166282395)) (node (lf 101717040857240) (lf 1026919677798596660) (lf 101717040857240) (lf 101717040857240)) (node (lf 69825364451407) (lf 1022435873407041568) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293449) (lf 7969786158045244817434) (lf 3293449) (lf 3293449)))) (node (node (node (lf 335897) (lf 3211591) (lf 7305757426680649449520) (lf 335897)) (node (lf 12416524453) (lf 1144039658738401380) (lf 12416524453) (lf 12416524453)) (node (lf 14161633475) (lf 9371909862027747311674) (lf 14161633475) (lf 14161633475)) (node (lf 1049465172316979368) (lf 1022435875420307518) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3288604689) (lf 3252619) (lf 8560181070686570725444) (lf 3288604689)) (node (lf 11142328850567661961230) (lf 117658348077140) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 13893197963) (lf 1080990361923141716) (lf 13893197963) (lf 13893197963)) (node (lf 13577312605488510795824) (lf 7674728317161321299980) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5973155865) (lf 819754097288069172) (lf 5973155865) (lf 5973155865)) (node (lf 9002857885867424759972) (lf 8855401020266358947884) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1531272257522515988) (lf 1022413882368851988) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 7986815065) (lf 1153018271562596372) (lf 7986815065) (lf 7986815065))) (node (node (lf 10805829777) (lf 6040420359) (lf 10805829777) (lf 10805829777)) (node (lf 9224227824150620029082) (lf 8486340043499488362550) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 827491) (lf 140752723410980) (lf 827491) (lf 827491)) (node (lf 3293461) (lf 7010555469509138186272) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 548875) (lf 3227941) (lf 7969930276531855818784) (lf 548875)) (node (lf 55528894308389) (lf 1080977169327194190) (lf 55528894308389) (lf 55528894308389)) (node (lf 1564735) (lf 1026920777310175286) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229092) (lf 1130511270421233712) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1138699) (lf 3490133) (lf 1153035865627951152) (lf 1138699)) (node (lf 24741897609229) (lf 819754098831573044) (lf 24741897609229) (lf 24741897609229)) (node (lf 98530627489893313900199942) (lf 131948912214092) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056431) (lf 140751447810128) (lf 2056431) (lf 2056431))) (node (node (lf 3422773267) (lf 94566925828103) (lf 3422773267) (lf 3422773267)) (node (lf 1080961228892078224) (lf 1144046257351671920) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 114912858300615) (lf 138001326563388) (lf 114912858300615) (lf 114912858300615)) (node (lf 9445818464106941382832) (lf 7674593210272011567118) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10671579275) (lf 837769595174993974) (lf 10671579275) (lf 10671579275)) (node (lf 101717107859607) (lf 9371765743541136310324) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 1022431474689376278) (lf 119311441649815) (lf 119311441649815)) (node (lf 1720444884563509310) (lf 7305703369191469744150) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1597587) (lf 3227955) (lf 6936768496512700645414) (lf 1597587)) (node (lf 1368103) (lf 131950321729620) (lf 1368103) (lf 1368103)) (node (lf 139650796044470) (lf 8855473083357955145782) (lf 139650796044470) (lf 139650796044470)) (node (lf 135805189808295) (lf 891813887933464632) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7453250302387237781643) (lf 3375461) (lf 891813887597920312) (lf 7453250302387237781643)) (node (lf 97318390243469) (lf 1026920781202620470) (lf 97318390243469) (lf 97318390243469)) (node (lf 8486466157489704943750) (lf 963883575726997582) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 893005) (lf 6493929530858903093260) (lf 893005) (lf 893005))) (node (node (lf 12147957909) (lf 10603937797) (lf 12147957909) (lf 12147957909)) (node (lf 12148170899) (lf 8412535047308448284716) (lf 12148170899) (lf 12148170899)) (node (lf 62127843418129) (lf 1022425976460066828) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023635) (lf 1153025967741452302) (lf 2023635) (lf 2023635))) (node (node (lf 10805747853) (lf 102263507484730) (lf 10805747853) (lf 10805747853)) (node (lf 31339772813353) (lf 1144013269854945332) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564384969) (lf 1044959918455324698) (lf 14564384969) (lf 14564384969)) (node (lf 3227907) (lf 1153035863883120662) (lf 3227907) (lf 3227907)))) (node (node (node (lf 581639) (lf 3408193) (lf 1153040263003439142) (lf 581639)) (node (lf 7046766631) (lf 131948912263173) (lf 7046766631) (lf 7046766631)) (node (lf 1441185969646010400) (lf 8855364999165921312826) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 7047258153) (lf 1022431477239513148) (lf 7047258153) (lf 7047258153))) (node (node (lf 7600770206283894702214) (lf 3457387) (lf 972880879913992252) (lf 7600770206283894702214)) (node (lf 3288686607) (lf 10603937868) (lf 3288686607) (lf 3288686607)) (node (lf 14027399365) (lf 117653784674388) (lf 14027399365) (lf 14027399365)) (node (lf 909391) (lf 7969786150348663422988) (lf 909391) (lf 909391))) (node (node (lf 7896026202252887867526) (lf 94566926155820) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11363464594523139899412) (lf 94564040409132) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 5704933443) (lf 1022424877082640398) (lf 5704933443) (lf 5704933443)) (node (lf 8523800679) (lf 6789077440436839301140) (lf 8523800679) (lf 8523800679))) (node (node (lf 87421577519247) (lf 1080966174210916410) (lf 87421577519247) (lf 87421577519247)) (node (lf 1531963) (lf 8486529193584326639668) (lf 1531963) (lf 1531963)) (node (lf 1777873) (lf 1022408385884373028) (lf 1777873) (lf 1777873)) (node (lf 3260685) (lf 7010591495007622332442) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1106053) (lf 3342663) (lf 1153024870511509552) (lf 1106053)) (node (lf 15637881001) (lf 1144040758115811430) (lf 15637881001) (lf 15637881001)) (node (lf 55530505150531) (lf 1144016568389943354) (lf 55530505150531) (lf 55530505150531)) (node (lf 893027) (lf 140752723623998) (lf 893027) (lf 893027))) (node (node (lf 10805715087) (lf 3449251) (lf 140750642462788) (lf 10805715087)) (node (lf 401453) (lf 131951999451220) (lf 401453) (lf 401453)) (node (lf 44535388872717) (lf 1144031961552732246) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192074449) (lf 1153040261258608652) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14563877015) (lf 927840488210939956) (lf 14563877015) (lf 14563877015)) (node (lf 9002857885867424645268) (lf 1144008871808548908) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232775721043) (lf 1022421578950361108) (lf 52232775721043) (lf 52232775721043)) (node (lf 206716105719864) (lf 7010609506107596963860) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 1335331) (lf 139646433067013) (lf 1335331) (lf 1335331)) (node (lf 1548349) (lf 100061195894838) (lf 1548349) (lf 1548349)) (node (lf 1876195) (lf 1022420480646676518) (lf 1876195) (lf 1876195)) (node (lf 3227927) (lf 7969786161343779700768) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 140748226543648) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 117653516222469) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 516151) (lf 963870381855916086) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 1130517867491098672) (lf 1892455) (lf 1892455))) (node (node (lf 1812062219) (lf 3277145) (lf 1153049059767681072) (lf 1812062219)) (node (lf 33538393350157) (lf 98966650388532) (lf 33538393350157) (lf 33538393350157)) (node (lf 98531217821735768159698950) (lf 1080981565829988428) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859755) (lf 140751984681048) (lf 1859755) (lf 1859755))) (node (node (lf 14161191059) (lf 100066162434102) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 7600869300864496861228) (lf 1466419) (lf 1466419)) (node (lf 131405666967695) (lf 1022401787203895308) (lf 131405666967695) (lf 131405666967695)) (node (lf 974899) (lf 7010555459613533536270) (lf 974899) (lf 974899))) (node (node (lf 102815008776339) (lf 100064484294710) (lf 102815008776339) (lf 102815008776339)) (node (lf 100617327796375) (lf 7896044232040197341236) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108004270019068102) (lf 1022405086678351898) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 141304358887615) (lf 1153018271696814102) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 106501) (lf 3408183) (lf 1153018272770555942) (lf 106501)) (node (lf 100616656707747) (lf 139647037456468) (lf 100616656707747) (lf 100616656707747)) (node (lf 4228358201) (lf 102260219150394) (lf 4228358201) (lf 4228358201)) (node (lf 9076870067985174806694) (lf 1022435875017654328) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9887797105876965343236) (lf 3506533) (lf 972878680890736696) (lf 9887797105876965343236)) (node (lf 130304007577741) (lf 102265185206330) (lf 130304007577741) (lf 130304007577741)) (node (lf 5973286983) (lf 1080977167783460942) (lf 5973286983) (lf 5973286983)) (node (lf 16175177901) (lf 7674566187574735667212) (lf 16175177901) (lf 16175177901))) (node (node (lf 10256777027746147745798) (lf 126454441500774) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12550824099) (lf 837764093791649836) (lf 12550824099) (lf 12550824099)) (node (lf 12396716465226405969936) (lf 1044959917515800588) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2056371) (lf 1153029266276384782) (lf 2056371) (lf 2056371))) (node (node (lf 1319053) (lf 927843786880041018) (lf 1319053) (lf 1319053)) (node (lf 3825655833) (lf 98962086985780) (lf 3825655833) (lf 3825655833)) (node (lf 52232909840411) (lf 828750299010629664) (lf 52232909840411) (lf 52232909840411)) (node (lf 3416479) (lf 6493974574551758274586) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1630343) (lf 3457347) (lf 7010591507102250238000) (lf 1630343)) (node (lf 3825606697) (lf 139646903238746) (lf 3825606697) (lf 3825606697)) (node (lf 1597507) (lf 1026922976333430842) (lf 1597507) (lf 1597507)) (node (lf 132506789404901) (lf 1044938474623098940) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1187857) (lf 3441009) (lf 1153029269497610302) (lf 1187857)) (node (lf 4228259855) (lf 139648580960332) (lf 4228259855) (lf 4228259855)) (node (lf 15638077641) (lf 1144031961552699476) (lf 15638077641) (lf 15638077641)) (node (lf 17114718439) (lf 7010591487311040937996) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214797335) (lf 1026915281966759980) (lf 2214797335) (lf 2214797335)) (node (lf 99517816152213) (lf 1144008871808434220) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107586579) (lf 1022435872199081998) (lf 6107586579) (lf 6107586579)) (node (lf 7986798647) (lf 7969714097152671875092) (lf 7986798647) (lf 7986798647))) (node (node (lf 720663361889681550) (lf 1144016568994218042) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 11584834534455804051498) (lf 9371981916323250487348) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1712289) (lf 1022420480512458788) (lf 1712289) (lf 1712289)) (node (lf 3211535) (lf 1153035864151556122) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1646727) (lf 3408207) (lf 855780692532379696) (lf 1646727)) (node (lf 3959791659) (lf 810742501530304556) (lf 3959791659) (lf 3959791659)) (node (lf 97926090784102505085681668) (lf 8855473085556978401338) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 909387) (lf 1022435875822960708) (lf 909387) (lf 909387))) (node (node (lf 11879456909) (lf 3391869) (lf 1153035867104346182) (lf 11879456909)) (node (lf 925745) (lf 1035945572643422294) (lf 925745) (lf 925745)) (node (lf 12249124496039062568972) (lf 8855473100950141190230) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 141303419347177) (lf 7305586271203111387150) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12416458905) (lf 98961684070407) (lf 12416458905) (lf 12416458905)) (node (lf 31339772698647) (lf 8855473077860397006892) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232775720983) (lf 1022431474555158548) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056379) (lf 1153040261795479572) (lf 2056379) (lf 2056379))) (node (node (lf 87650737709102135901454371) (lf 113255335444485) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 33539064504365) (lf 1035927976699068470) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876069) (lf 936839988602601510) (lf 1876069) (lf 1876069)) (node (lf 3195163) (lf 7010591498306157215776) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 548869) (lf 3244321) (lf 846764697184600096) (lf 548869)) (node (lf 12013854883) (lf 113255738097669) (lf 12013854883) (lf 12013854883)) (node (lf 499757) (lf 927841584836886582) (lf 499757) (lf 499757)) (node (lf 13134568226422340206628) (lf 140752723427366) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 1253521) (lf 3244369) (lf 1153029268558086192) (lf 1253521)) (node (lf 11611234467) (lf 94568603877420) (lf 11611234467) (lf 11611234467)) (node (lf 1026930679425286276) (lf 1035941170838618188) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13355938164704931299370) (lf 1022435875957178438) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 7674638256168252850316) (lf 3539325) (lf 1153040265822011472) (lf 7674638256168252850316)) (node (lf 62125695672337) (lf 131951999451226) (lf 62125695672337) (lf 62125695672337)) (node (lf 44535523106831) (lf 1144039658134208602) (lf 44535523106831) (lf 44535523106831)) (node (lf 141303419314353) (lf 7305631307199385174030) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 50031738707987) (lf 1035926879402246196) (lf 50031738707987) (lf 50031738707987)) (node (lf 93696104730989123407757334) (lf 7600878312461798129716) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 52232641372183) (lf 1022401787874983958) (lf 52232641372183) (lf 52232641372183)) (node (lf 25502253116) (lf 7969714098252183502870) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 1204359) (lf 3457325) (lf 7674638258362913259556) (lf 1204359)) (node (lf 125905692598437) (lf 6040485895) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341883) (lf 1026920777310224438) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563847118798886) (lf 140752723509296) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11476770955) (lf 3473755) (lf 846777891324133432) (lf 11476770955)) (node (lf 90673421238059478307651596) (lf 1144013272002838580) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127007486173379) (lf 139646433181772) (lf 127007486173379) (lf 127007486173379)) (node (lf 7584194661) (lf 7305550241306580729868) (lf 7584194661) (lf 7584194661))) (node (node (lf 7748434236364146507923) (lf 10604306508) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691405331) (lf 9371756731943835041836) (lf 3691405331) (lf 3691405331)) (node (lf 8781587041621250719886) (lf 1130500272888872972) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023669) (lf 792711606051405838) (lf 2023669) (lf 2023669))) (node (node (lf 1319067) (lf 1080963975053443126) (lf 1319067) (lf 1319067)) (node (lf 9076653869361651925158) (lf 9371783757939645825076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 846761398985261082) (lf 1777753) (lf 1777753)) (node (lf 1153061709118554302) (lf 8560117995003019984918) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1220741) (lf 3391803) (lf 1153024869840420902) (lf 1220741)) (node (lf 8486322021408760414342) (lf 1026938371845161046) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4228259873) (lf 1080966172667117626) (lf 4228259873) (lf 4228259873)) (node (lf 62129454243881) (lf 855787289937690684) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 774698310208405636) (lf 3457383) (lf 7969849227131725791292) (lf 774698310208405636)) (node (lf 8707709976289488486564) (lf 1026922980225876026) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5973352521) (lf 1080977167783510094) (lf 5973352521) (lf 5973352521)) (node (lf 7584211023) (lf 7674593209172499939340) (lf 7584211023) (lf 7584211023))) (node (node (lf 118209782161559) (lf 139648580960261) (lf 118209782161559) (lf 118209782161559)) (node (lf 29140480991253) (lf 8412553061706957799468) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178595473) (lf 1022407284896333838) (lf 132505178595473) (lf 132505178595473)) (node (lf 16443547829) (lf 8560226076996030562318) (lf 16443547829) (lf 16443547829))) (node (node (lf 1548429) (lf 102263641817146) (lf 1548429) (lf 1548429)) (node (lf 101717107974297) (lf 8486466143189543338036) (lf 101717107974297) (lf 101717107974297)) (node (lf 12765570287405265141786) (lf 1022424878290599968) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211529) (lf 7231916395095520575514) (lf 3211529) (lf 3211529)))) (node (node (node (lf 204817) (lf 3293509) (lf 8560118009296671146032) (lf 204817)) (node (lf 12416524455) (lf 1144039658134208517) (lf 12416524455) (lf 12416524455)) (node (lf 14161584323) (lf 8412679170193105797178) (lf 14161584323) (lf 14161584323)) (node (lf 1080992019110461640) (lf 1022424880303865918) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 2214731789) (lf 3424627) (lf 1153049060707205182) (lf 2214731789)) (node (lf 7449403407) (lf 1035941174596911182) (lf 7449403407) (lf 7449403407)) (node (lf 5167996939) (lf 1035953265466703956) (lf 5167996939) (lf 5167996939)) (node (lf 62129454063665) (lf 1153024868095590412) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5972893717) (lf 1144008871808172039) (lf 5972893717) (lf 5972893717)) (node (lf 134702591025317) (lf 1080958476085788716) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972369429) (lf 1022405086275698708) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577781975) (lf 7674638249566820237332) (lf 16577781975) (lf 16577781975))) (node (node (lf 1318945) (lf 117653516156935) (lf 1318945) (lf 1318945)) (node (lf 103916399648939) (lf 7896044233139708969014) (lf 103916399648939) (lf 103916399648939)) (node (lf 17248690337) (lf 1022431475628900388) (lf 17248690337) (lf 17248690337)) (node (lf 3195157) (lf 1153012774809681952) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548871) (lf 3457315) (lf 1153029267484344352) (lf 548871)) (node (lf 55528894275619) (lf 1035941170838618119) (lf 55528894275619) (lf 55528894275619)) (node (lf 12685107373) (lf 9371873831031705026614) (lf 12685107373) (lf 12685107373)) (node (lf 134705812644005) (lf 1130506872374657072) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1646745) (lf 3391829) (lf 1153030368069730352) (lf 1646745)) (node (lf 837764100167843978) (lf 1035922482899238956) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 56630151028807) (lf 6040485964) (lf 56630151028807) (lf 56630151028807)) (node (lf 1941707) (lf 1022435876628267088) (lf 1941707) (lf 1941707))) (node (node (lf 3422724115) (lf 3441023) (lf 140751984640088) (lf 3422724115)) (node (lf 132503030833297) (lf 1144039660281905252) (lf 132503030833297) (lf 132503030833297)) (node (lf 100949364644900102929465414) (lf 9371981942711529554020) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9445818464107210014896) (lf 1153011674090078222) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1270064576834265106) (lf 1144013270325116980) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 105015777091751) (lf 8412535051706494795828) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748167) (lf 1022420479572934678) (lf 119311441748167) (lf 119311441748167)) (node (lf 69826438225983) (lf 6789194535126662774806) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1335435) (lf 3457327) (lf 1153024869706203172) (lf 1335435)) (node (lf 8412526037914533249156) (lf 126452763508820) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 140200551866527) (lf 8486529194683838267446) (lf 140200551866527) (lf 140200551866527)) (node (lf 135805324288167) (lf 855785090914435128) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 13624270987) (lf 3318163) (lf 1153025970560024632) (lf 13624270987)) (node (lf 95119232770189) (lf 100066162016310) (lf 95119232770189) (lf 95119232770189)) (node (lf 8486430125394151096454) (lf 1080990361923141708) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893029) (lf 6051198665889813790732) (lf 893029) (lf 893029))) (node (node (lf 83418980840614172431630340) (lf 10603888647) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12282405043) (lf 819749695819005996) (lf 12282405043) (lf 12282405043)) (node (lf 1712209) (lf 1022420478901846028) (lf 1712209) (lf 1712209)) (node (lf 2007219) (lf 1153022669206519822) (lf 2007219) (lf 2007219))) (node (node (lf 12684845197) (lf 1144014369836744758) (lf 12684845197) (lf 12684845197)) (node (lf 9076653868811560468630) (lf 98962086920244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385289) (lf 1022425977399590938) (lf 5973385289) (lf 5973385289)) (node (lf 3162371) (lf 1153029266813255702) (lf 3162371) (lf 3162371)))) (node (node (node (lf 122887) (lf 3522875) (lf 1153030367398641702) (lf 122887)) (node (lf 2751782949) (lf 1144031962157006934) (lf 2751782949) (lf 2751782949)) (node (lf 3825606689) (lf 927843783860142138) (lf 3825606689) (lf 3825606689)) (node (lf 62129454227529) (lf 891816086956720188) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 113810124972175) (lf 3342697) (lf 7969930291925018607676) (lf 113810124972175)) (node (lf 8707709976289488437388) (lf 113260301500492) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027399367) (lf 8855473096552094679118) (lf 14027399367) (lf 14027399367)) (node (lf 909415) (lf 7231916387398939181068) (lf 909415) (lf 909415))) (node (node (lf 118209782210711) (lf 810742499852582956) (lf 118209782210711) (lf 118209782210711)) (node (lf 33538661720085) (lf 927836086473424940) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728595) (lf 846754801915494414) (lf 1728595) (lf 1728595)) (node (lf 974951) (lf 140747018584078) (lf 974951) (lf 974951))) (node (node (lf 88521357582479) (lf 1080966172666970117) (lf 88521357582479) (lf 88521357582479)) (node (lf 833265998702641304) (lf 1035926877187555380) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 69825364418639) (lf 124805307940896) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326217) (lf 792718203121172506) (lf 3326217) (lf 3326217)))) (node (node (node (lf 598041) (lf 3227975) (lf 7674692308155511570480) (lf 598041)) (node (lf 15637749925) (lf 1080990363332509798) (lf 15637749925) (lf 15637749925)) (node (lf 8338874188302428700867) (lf 1026922976333479994) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1080992019110232232) (lf 124807321206846) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5436088337) (lf 3375481) (lf 936856480941473860) (lf 5436088337)) (node (lf 11142328850567661928462) (lf 10603937876) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 113263322349706) (lf 1144040757645852756) (lf 113263322349706) (lf 113263322349706)) (node (lf 13577312605488242360368) (lf 7969876222341210996748) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10268893333) (lf 837768495663366196) (lf 10268893333) (lf 10268893333)) (node (lf 9002857885867424759956) (lf 9371909854331165917228) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1531270608053633044) (lf 1022418280415428628) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 7986683961) (lf 6936804515414115024916) (lf 7986683961) (lf 7986683961))) (node (node (lf 1319071) (lf 125353251864652) (lf 1319071) (lf 1319071)) (node (lf 9224227824150619963546) (lf 8855274924974350483510) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843875) (lf 1022413883576811558) (lf 843875) (lf 843875)) (node (lf 3326229) (lf 7231916398394055458848) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 286739) (lf 3260709) (lf 936836689732173856) (lf 286739)) (node (lf 55528894341157) (lf 1144027563976278094) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228341815) (lf 1035927976699134006) (lf 4228341815) (lf 4228341815)) (node (lf 8707908163813707907236) (lf 1022425978875985968) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1006739467) (lf 3424599) (lf 972874282844225584) (lf 1006739467)) (node (lf 33538124898317) (lf 837768497341087796) (lf 33538124898317) (lf 33538124898317)) (node (lf 98531217785703672605851654) (lf 139646433132620) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958091) (lf 140752723771472) (lf 1958091) (lf 1958091))) (node (node (lf 10134659219) (lf 94568603549701) (lf 10134659219) (lf 10134659219)) (node (lf 131953275011216) (lf 6715425585324827770924) (lf 131953275011216) (lf 131953275011216)) (node (lf 114912858300559) (lf 1022395190134030348) (lf 114912858300559) (lf 114912858300559)) (node (lf 9445818463007429755056) (lf 747675609777618958) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12550660251) (lf 837769595309211702) (lf 12550660251) (lf 12550660251)) (node (lf 135802102669479) (lf 837768491838160948) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415255) (lf 1022435872735952918) (lf 135804250415255) (lf 135804250415255)) (node (lf 1720444884026638398) (lf 7674638250666331865110) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 1597603) (lf 3309875) (lf 7231916401692590342182) (lf 1597603)) (node (lf 3691307043) (lf 139646433132549) (lf 3691307043) (lf 3691307043)) (node (lf 1144019321196298398) (lf 9371981917422762115126) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 9076870068535266394310) (lf 1022425979412856888) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1155085) (lf 3391845) (lf 1153030368606601272) (lf 1155085)) (node (lf 130304007577765) (lf 1035927980457377846) (lf 130304007577765) (lf 130304007577765)) (node (lf 1646665) (lf 113255738146894) (lf 1646665) (lf 1646665)) (node (lf 892973) (lf 1153003977374351372) (lf 892973) (lf 892973))) (node (node (lf 810731505810817156) (lf 10603937799) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12550856883) (lf 8486322023603420708908) (lf 12550856883) (lf 12550856883)) (node (lf 12396576851988690042896) (lf 1022431474018287628) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023603) (lf 7305793436785970806798) (lf 2023603) (lf 2023603))) (node (node (lf 12684894357) (lf 102263641702458) (lf 12684894357) (lf 12684894357)) (node (lf 3825655861) (lf 927840485325258804) (lf 3825655861) (lf 3825655861)) (node (lf 14564384921) (lf 1022407286104293408) (lf 14564384921) (lf 14564384921)) (node (lf 3260675) (lf 1153040261929697302) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1171591) (lf 3522881) (lf 140748629196838) (lf 1171591)) (node (lf 3288670245) (lf 131948912263175) (lf 3288670245) (lf 3288670245)) (node (lf 1441185969645944864) (lf 9371873833230728282170) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 7584161865) (lf 972880880249536572) (lf 7584161865) (lf 7584161865))) (node (node (lf 927820697673220230) (lf 3285391) (lf 1153040264479834172) (lf 927820697673220230)) (node (lf 4228259879) (lf 125354929586252) (lf 4228259879) (lf 4228259879)) (node (lf 14564270277) (lf 1026938369496236116) (lf 14564270277) (lf 14564270277)) (node (lf 16175194343) (lf 792710506539778060) (lf 16175194343) (lf 16175194343))) (node (node (lf 7896026205551489900678) (lf 94564040146949) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101716973740197) (lf 1026915279751970860) (lf 101716973740197) (lf 101716973740197)) (node (lf 5704933395) (lf 1022425976594284558) (lf 5704933395) (lf 5704933395)) (node (lf 8523800663) (lf 7969669061156398088212) (lf 8523800663) (lf 8523800663))) (node (node (lf 105014032031895) (lf 1144016568389681157) (lf 105014032031895) (lf 105014032031895)) (node (lf 34638710399003) (lf 8855464075059188760628) (lf 34638710399003) (lf 34638710399003)) (node (lf 2105561) (lf 1022413883442593828) (lf 2105561) (lf 2105561)) (node (lf 3293453) (lf 1153022670011826202) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1187975) (lf 3375437) (lf 7305766433879904206896) (lf 1187975)) (node (lf 1400875) (lf 1144040757645852679) (lf 1400875) (lf 1400875)) (node (lf 46734412161093) (lf 8486529196882861523002) (lf 46734412161093) (lf 46734412161093)) (node (lf 893003) (lf 140754334236734) (lf 893003) (lf 893003))) (node (node (lf 11879456911) (lf 3187075) (lf 7969930297422576746566) (lf 11879456911)) (node (lf 7583703085) (lf 139648580960340) (lf 7583703085) (lf 7583703085)) (node (lf 59928820162573) (lf 8486529212276024311894) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192074417) (lf 1153049057351761932) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10805780629) (lf 927840488345157684) (lf 10805780629) (lf 10805780629)) (node (lf 1499191) (lf 8486529189186280128556) (lf 1499191) (lf 1499191)) (node (lf 48934106587207) (lf 1022424877485293588) (lf 48934106587207) (lf 48934106587207)) (node (lf 206716105588792) (lf 1153024868632461332) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 2617548835) (lf 139646903238732) (lf 2617548835) (lf 2617548835)) (node (lf 4094124085) (lf 963870381587398710) (lf 4094124085) (lf 4094124085)) (node (lf 1892579) (lf 1022421580158320678) (lf 1892579) (lf 1892579)) (node (lf 3277079) (lf 792721501656055840) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 1153049058693939232) (lf 1204357)) (node (lf 99517413499043) (lf 117656670355540) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523341879) (lf 8412679167994082541622) (lf 8523341879) (lf 8523341879)) (node (lf 65428391796839) (lf 1022435874480783408) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 2885902347) (lf 3342681) (lf 7010609525898806263864) (lf 2885902347)) (node (lf 33538124849165) (lf 963869286907691060) (lf 33538124849165) (lf 33538124849165)) (node (lf 118211393167559) (lf 1144031961552699468) (lf 118211393167559) (lf 118211393167559)) (node (lf 2056395) (lf 140752723837016) (lf 2056395) (lf 2056395))) (node (node (lf 10403111059) (lf 102265185673274) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 7896017206044386557996) (lf 3691421747) (lf 3691421747)) (node (lf 113813078204559) (lf 1022405085738827788) (lf 113813078204559) (lf 113813078204559)) (node (lf 811091) (lf 7231916388498450808846) (lf 811091) (lf 811091))) (node (node (lf 102815008776331) (lf 963870384875814966) (lf 102815008776331) (lf 102815008776331)) (node (lf 105015642742935) (lf 837768492777685044) (lf 105015642742935) (lf 105015642742935)) (node (lf 972895731106496662) (lf 1022408385213284378) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 140204310388927) (lf 7305739397988488773654) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 172037) (lf 3424567) (lf 6936804525309719674918) (lf 172037)) (node (lf 127005875314855) (lf 117653784674311) (lf 127005875314855) (lf 127005875314855)) (node (lf 4228358193) (lf 963872580610654266) (lf 4228358193) (lf 4228358193)) (node (lf 1908841) (lf 124806918553656) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017446539126980612) (lf 3539301) (lf 1153040264211398712) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 927843788423544890) (lf 103915460010125) (lf 103915460010125)) (node (lf 7047028807) (lf 1144027563506171982) (lf 7047028807) (lf 7047028807)) (node (lf 15906676909) (lf 1153009474932572172) (lf 15906676909) (lf 15906676909))) (node (node (lf 84023517546404981246148614) (lf 131951999451141) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550824083) (lf 7600896322462261133356) (lf 12550824083) (lf 12550824083)) (node (lf 14027448521) (lf 140752723214348) (lf 14027448521) (lf 14027448521)) (node (lf 1859795) (lf 7674737325460087685134) (lf 1859795) (lf 1859795))) (node (node (lf 1548449) (lf 102260219002885) (lf 1548449) (lf 1548449)) (node (lf 466997) (lf 1035926877187506228) (lf 466997) (lf 466997)) (node (lf 1558297154224275530) (lf 1022418281220735008) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3514795) (lf 6789122479731647971354) (lf 3514795) (lf 3514795)))) (node (node (node (lf 139271) (lf 3178821) (lf 7231952435987167510576) (lf 139271)) (node (lf 7046832169) (lf 139646433181703) (lf 7046832169) (lf 7046832169)) (node (lf 4765294659) (lf 1035930175722389562) (lf 4765294659) (lf 4765294659)) (node (lf 132506789404873) (lf 1044959920737026108) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1140973581) (lf 3457393) (lf 1153030369009254462) (lf 1140973581)) (node (lf 2886000655) (lf 113260301549646) (lf 2886000655) (lf 2886000655)) (node (lf 15638143177) (lf 125351037190228) (lf 15638143177) (lf 15638143177)) (node (lf 16040911055) (lf 7231952416195958210572) (lf 16040911055) (lf 16040911055))) (node (node (lf 3825410071) (lf 1080958477495304236) (lf 3825410071) (lf 3825410071)) (node (lf 103916265447589) (lf 8412643133699505373228) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134467) (lf 124804099981326) (lf 14430134467) (lf 14430134467)) (node (lf 7986667575) (lf 1153009475469443092) (lf 7986667575) (lf 7986667575))) (node (node (lf 855771900802187414) (lf 113258757996620) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 11584834534455804051482) (lf 9372026952319524274228) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 2105505) (lf 1022421580024102948) (lf 2105505) (lf 2105505)) (node (lf 3244303) (lf 1153040262198132762) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1187973) (lf 3440975) (lf 1153025970023153712) (lf 1187973)) (node (lf 352291) (lf 819749700785061932) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 9371981919621785370682) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909355) (lf 124807723860036) (lf 909355) (lf 909355))) (node (node (lf 14026940557) (lf 3416479) (lf 1153040265150922822) (lf 14026940557)) (node (lf 3288703017) (lf 1080981568917209174) (lf 3288703017) (lf 3288703017)) (node (lf 1695823) (lf 9371981935014948159574) (lf 1695823) (lf 1695823)) (node (lf 132507057856721) (lf 7674521152677973508110) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14563942553) (lf 963869285229969460) (lf 14563942553) (lf 14563942553)) (node (lf 34638307581975) (lf 9371981911925203976236) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 1022435872601735188) (lf 48934106488855) (lf 48934106488855)) (node (lf 3113068) (lf 140747421237268) (lf 3113068) (lf 3113068))) (node (node (lf 11208532131) (lf 113258623828046) (lf 11208532131) (lf 11208532131)) (node (lf 4094124085) (lf 1080963973643862070) (lf 4094124085) (lf 4094124085)) (node (lf 59930430971973) (lf 1022431475763118118) (lf 59930430971973) (lf 59930430971973)) (node (lf 3244315) (lf 7674674284960909033504) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 90119) (lf 3277089) (lf 1153024869437767712) (lf 90119)) (node (lf 8338730055520019054755) (lf 113255738097671) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4094074925) (lf 8412643139197063512118) (lf 4094074925) (lf 4094074925)) (node (lf 13134568224772871192612) (lf 1022418282294476848) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 1384593) (lf 3260753) (lf 7674737344151785357360) (lf 1384593)) (node (lf 12550774955) (lf 963864888861179948) (lf 12550774955) (lf 12550774955)) (node (lf 125357547602052) (lf 1080977167783411788) (lf 125357547602052) (lf 125357547602052)) (node (lf 1958125) (lf 124807858077766) (lf 1958125) (lf 1958125))) (node (node (lf 1204243) (lf 3359103) (lf 1044949469739335760) (lf 1204243)) (node (lf 7583703081) (lf 139648580960346) (lf 7583703081) (lf 7583703081)) (node (lf 61029271347279) (lf 1080990361923141722) (lf 61029271347279) (lf 61029271347279)) (node (lf 132506789224625) (lf 7674566188674247294990) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 50031738707979) (lf 1080962875541815348) (lf 50031738707979) (lf 50031738707979)) (node (lf 93696104730988573316399126) (lf 819754093865517108) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65427317907479) (lf 1022405086409916438) (lf 65427317907479) (lf 65427317907479)) (node (lf 25502253116) (lf 1153009475603660822) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 1335431) (lf 3522861) (lf 8560081973902582349860) (lf 1335431)) (node (lf 125906229502117) (lf 125353251864660) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341879) (lf 1035927976699183158) (lf 8523341879) (lf 8523341879)) (node (lf 108203214782563297027211302) (lf 140754334122032) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13624254603) (lf 3490139) (lf 1153024871048380472) (lf 13624254603)) (node (lf 97318390292645) (lf 837769596852715574) (lf 97318390292645) (lf 97318390292645)) (node (lf 127008023044291) (lf 1035953265466703948) (lf 127008023044291) (lf 127008023044291)) (node (lf 925805) (lf 7674485122781442850828) (lf 925805) (lf 925805))) (node (node (lf 1220629) (lf 113260301500421) (lf 1220629) (lf 1220629)) (node (lf 3959840803) (lf 6863008545114027376684) (lf 3959840803) (lf 3959840803)) (node (lf 1071971074416656526) (lf 828739303894351884) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2056437) (lf 1153018271159943182) (lf 2056437) (lf 2056437))) (node (node (lf 10403094669) (lf 1080963973643681799) (lf 10403094669) (lf 10403094669)) (node (lf 9076653869361651925142) (lf 927840484519936052) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401685) (lf 1022420479841370138) (lf 5973401685) (lf 5973401685)) (node (lf 1148555360443678910) (lf 1153022669743390742) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1351813) (lf 3440955) (lf 1153025969352065062) (lf 1351813)) (node (lf 1035927981128999046) (lf 1080981567373705302) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 4094107697) (lf 1144016568389828666) (lf 4094107697) (lf 4094107697)) (node (lf 7047274569) (lf 1022421581634715708) (lf 7047274569) (lf 7047274569))) (node (node (lf 1171471) (lf 3539303) (lf 1153025970828460092) (lf 1171471)) (node (lf 8707655931444491223180) (lf 1035930179480633402) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7047094345) (lf 1144027563506221134) (lf 7047094345) (lf 7047094345)) (node (lf 925807) (lf 6789194529629104635916) (lf 925807) (lf 925807))) (node (node (lf 100615985488019) (lf 139648581017726) (lf 100615985488019) (lf 100615985488019)) (node (lf 33538930286629) (lf 8486340038001930223660) (lf 33538930286629) (lf 33538930286629)) (node (lf 16174948553) (lf 1022408384407977998) (lf 16174948553) (lf 16174948553)) (node (lf 16443539636) (lf 1153035863346249742) (lf 16443539636) (lf 16443539636))) (node (node (lf 846764701211852940) (lf 1026922978548154426) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 833265998702641304) (lf 8855401024664405458996) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 52232909938767) (lf 1022425977802244128) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227913) (lf 7305703371390492999706) (lf 3227913) (lf 3227913)))) (node (node (node (lf 335889) (lf 3342661) (lf 1153022671488221232) (lf 335889)) (node (lf 15637749927) (lf 1144039658604183652) (lf 15637749927) (lf 15637749927)) (node (lf 13624729795) (lf 8486466146488078221370) (lf 13624729795) (lf 13624729795)) (node (lf 1080992019110461608) (lf 936853182742134846) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 3288473613) (lf 3473779) (lf 7674737355146901635140) (lf 3288473613)) (node (lf 11142112670088564097038) (lf 1080977170870698062) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 6107553867) (lf 1080989262411497556) (lf 6107553867) (lf 6107553867)) (node (lf 13577312605488510992464) (lf 7674701295563557027852) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3825475609) (lf 1144008872412823596) (lf 3825475609) (lf 3825475609)) (node (lf 134702591025301) (lf 1144008871808499756) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972254741) (lf 1022407285298987028) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 7969786154746709934100) (lf 16577781943) (lf 16577781943))) (node (node (lf 158331889188880) (lf 117656804573260) (lf 158331889188880) (lf 158331889188880)) (node (lf 105015911211163) (lf 837769592289312822) (lf 105015911211163) (lf 105015911211163)) (node (lf 140751985574048) (lf 124805576376356) (lf 140751985574048) (lf 140751985574048)) (node (lf 3227925) (lf 6789194540624220913696) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 155659) (lf 3178789) (lf 7674737335355692335136) (lf 155659)) (node (lf 29140078370853) (lf 1035941173053407310) (lf 29140078370853) (lf 29140078370853)) (node (lf 12685058221) (lf 963870381587464246) (lf 12685058221) (lf 12685058221)) (node (lf 128108474179749) (lf 1022421580829409328) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1646761) (lf 3424597) (lf 7969930285327948841008) (lf 1646761)) (node (lf 1417261) (lf 1080958479173025836) (lf 1417261) (lf 1417261)) (node (lf 56630151012419) (lf 125351037141068) (lf 56630151012419) (lf 56630151012419)) (node (lf 1941675) (lf 124808529166416) (lf 1941675) (lf 1941675))) (node (node (lf 5570207763) (lf 3473791) (lf 140753058463838) (lf 5570207763)) (node (lf 97318323159184) (lf 1080990365010231398) (lf 97318323159184) (lf 97318323159184)) (node (lf 100949364581849158054887438) (lf 9372026978707803340900) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8892402629997261095088) (lf 6494001589552452780046) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1270064576834265098) (lf 1144013269854748679) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 105015777091735) (lf 8486322028001467220020) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441748119) (lf 1022424877619511318) (lf 119311441748119) (lf 119311441748119)) (node (lf 1720444884563640414) (lf 6936768487716607623190) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1597579) (lf 3522863) (lf 7674701308757696561188) (lf 1597579)) (node (lf 8412526040113556504708) (lf 126450682986503) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140200551833759) (lf 8855464076158700388406) (lf 140200551833759) (lf 140200551833759)) (node (lf 128108608413863) (lf 1022421581366280248) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11476885643) (lf 3342687) (lf 1153029269094957112) (lf 11476885643)) (node (lf 103915460059277) (lf 963870386419318838) (lf 103915460059277) (lf 103915460059277)) (node (lf 8486466154191170060422) (lf 1144040757645852748) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693645) (lf 7231790286609372577804) (lf 7315693645) (lf 7315693645))) (node (node (lf 10182981059645284720644) (lf 10604306516) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12550840499) (lf 7896026213243641315372) (lf 12550840499) (lf 12550840499)) (node (lf 62127843434573) (lf 1022421578413490188) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056439) (lf 1153024868229808142) (lf 2056439) (lf 2056439))) (node (node (lf 1269901) (lf 1144014369366392839) (lf 1269901) (lf 1269901)) (node (lf 1515577) (lf 1026919677798481972) (lf 1515577) (lf 1515577)) (node (lf 5973385241) (lf 1022431474957811738) (lf 5973385241) (lf 5973385241)) (node (lf 3187075) (lf 7674737329858134196246) (lf 3187075) (lf 3187075)))) (node (node (node (lf 188423) (lf 3350935) (lf 936839988267057190) (lf 188423)) (node (lf 3288670247) (lf 126450683035653) (lf 3288670247) (lf 3288670247)) (node (lf 11806195463340117327904) (lf 8412643141396086767674) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 62129454227497) (lf 1022425979681292348) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 113810124955787) (lf 3359083) (lf 936852082894962748) (lf 113810124955787)) (node (lf 3288686631) (lf 10603888716) (lf 3288686631) (lf 3288686631)) (node (lf 14564270279) (lf 9371981930616901648462) (lf 14564270279) (lf 14564270279)) (node (lf 8523735119) (lf 7305703363693911605260) (lf 8523735119) (lf 8523735119))) (node (node (lf 6715326495144419672198) (lf 837764097616855084) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11363464596172608782372) (lf 94563637755948) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 5839167571) (lf 1022420479036063758) (lf 5839167571) (lf 5839167571)) (node (lf 974935) (lf 1153049057485979662) (lf 974935) (lf 974935))) (node (node (lf 105014166282391) (lf 1080966174076698682) (lf 105014166282391) (lf 105014166282391)) (node (lf 101717040758936) (lf 1080962874132348980) (lf 101717040758936) (lf 101717040758936)) (node (lf 1576312102422495310) (lf 1044959918857977888) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3195149) (lf 1153018271965249562) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598057) (lf 3260743) (lf 7969840213335401267248) (lf 598057)) (node (lf 12416589993) (lf 1080990363466727526) (lf 12416589993) (lf 12416589993)) (node (lf 1613893) (lf 1035930175722438714) (lf 1613893) (lf 1613893)) (node (lf 1080992018976014504) (lf 1044959920871243838) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 5436219409) (lf 3408249) (lf 8560226106682844512324) (lf 5436219409)) (node (lf 11142328850567259275278) (lf 125354929586260) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 44535388921869) (lf 1144046255204073556) (lf 44535388921869) (lf 44535388921869)) (node (lf 13577312604388730732592) (lf 8560172032700990390284) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10805780631) (lf 837768495797583924) (lf 10805780631) (lf 10805780631)) (node (lf 9002839869819446395028) (lf 1026915279752085548) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1531272257522401300) (lf 846758100450377748) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 7047159865) (lf 7010591491709087449108) (lf 7047159865) (lf 7047159865))) (node (node (lf 1319065) (lf 126450682920965) (lf 1319065) (lf 1319065)) (node (lf 9224218816401005428890) (lf 9371783759039157452854) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 811075) (lf 1022418281623388198) (lf 811075) (lf 811075)) (node (lf 3162391) (lf 7305703374689027883040) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548883) (lf 3309861) (lf 1153035864554209312) (lf 548883)) (node (lf 88253503491431971867082756) (lf 1144027563506122759) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 516155) (lf 1080963973643927606) (lf 516155) (lf 516155)) (node (lf 9003056068993060733092) (lf 936845486160740400) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1812045835) (lf 3178841) (lf 1153040263674527792) (lf 1812045835)) (node (lf 33538393350181) (lf 98966650322996) (lf 33538393350181) (lf 33538393350181)) (node (lf 98531217821732469624815622) (lf 1026938369496236108) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958059) (lf 124809066037336) (lf 1958059) (lf 1958059))) (node (node (lf 10403094675) (lf 94568604295212) (lf 10403094675) (lf 10403094675)) (node (lf 131953274978448) (lf 6862999537914772619308) (lf 131953274978448) (lf 131953274978448)) (node (lf 131405666967751) (lf 1022398488668962828) (lf 131405666967751) (lf 131405666967751)) (node (lf 974947) (lf 1153012773601722382) (lf 974947) (lf 974947))) (node (node (lf 12550627475) (lf 100064484229174) (lf 12550627475) (lf 12550627475)) (node (lf 135802102669463) (lf 7600896326860307644468) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 124804636852246) (lf 118211661586583) (lf 118211661586583)) (node (lf 14093884494345342271550) (lf 7969786155846221561878) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 7158066364012550996100) (lf 3375413) (lf 7305703377987562766374) (lf 7158066364012550996100)) (node (lf 6912663591) (lf 139646903238740) (lf 6912663591) (lf 6912663591)) (node (lf 139650796044446) (lf 9372026953419035902006) (lf 139650796044446) (lf 139650796044446)) (node (lf 9076870068535266394278) (lf 936849884207251512) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 42334217707533) (lf 3424613) (lf 7969930289725995352120) (lf 42334217707533)) (node (lf 103915728511117) (lf 1080963976731164726) (lf 103915728511117) (lf 103915728511117)) (node (lf 4899528773) (lf 1026933971449708622) (lf 4899528773) (lf 4899528773)) (node (lf 7315497005) (lf 6493947545257412608012) (lf 7315497005) (lf 7315497005))) (node (node (lf 1237015) (lf 10604306522) (lf 1237015) (lf 1237015)) (node (lf 12282388643) (lf 8855256905078282829868) (lf 12282388643) (lf 12282388643)) (node (lf 101553901283135817486237712) (lf 1022435872064864268) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056419) (lf 7674728318260832927758) (lf 2056419) (lf 2056419))) (node (node (lf 1319061) (lf 927843786745823290) (lf 1319061) (lf 1319061)) (node (lf 466999) (lf 9371873829932193398836) (lf 466999) (lf 466999)) (node (lf 119311374549144) (lf 1022408385615937568) (lf 119311374549144) (lf 119311374549144)) (node (lf 3293443) (lf 1044917583902130198) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1237127) (lf 3547567) (lf 1153049059096592422) (lf 1237127)) (node (lf 3825541157) (lf 131950455947354) (lf 3825541157) (lf 3825541157)) (node (lf 1441185969377509408) (lf 963872580610719802) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 7584161833) (lf 1022435875286089788) (lf 7584161833) (lf 7584161833))) (node (node (lf 927828394321764486) (lf 3375473) (lf 140750105591868) (lf 927828394321764486)) (node (lf 3288653839) (lf 126454441230412) (lf 3288653839) (lf 3288653839)) (node (lf 15638012101) (lf 1035945568885194836) (lf 15638012101) (lf 15638012101)) (node (lf 17114734831) (lf 1153018271025725452) (lf 17114734831) (lf 17114734831))) (node (node (lf 1253401) (lf 94566926204972) (lf 1253401) (lf 1253401)) (node (lf 101716973740181) (lf 1035922479140929580) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107619411) (lf 936826794463068174) (lf 6107619411) (lf 6107619411)) (node (lf 8523800631) (lf 6493974571253223391252) (lf 8523800631) (lf 8523800631))) (node (node (lf 105014032031887) (lf 1144016568860000314) (lf 105014032031887) (lf 105014032031887)) (node (lf 33539064487963) (lf 9371972909123995729972) (lf 33539064487963) (lf 33539064487963)) (node (lf 1777825) (lf 1022418281489170468) (lf 1777825) (lf 1777825)) (node (lf 3326221) (lf 1153024869035114522) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1253511) (lf 3457357) (lf 7674701315354766327856) (lf 1253511)) (node (lf 368683) (lf 1144040758250029158) (lf 368683) (lf 368683)) (node (lf 55530505183301) (lf 8855464078357723643962) (lf 55530505183301) (lf 55530505183301)) (node (lf 892971) (lf 1022425980218163268) (lf 892971) (lf 892971))) (node (node (lf 14026940559) (lf 3219847) (lf 936857580453101638) (lf 14026940559)) (node (lf 401449) (lf 117658348109910) (lf 401449) (lf 401449)) (node (lf 12249124497688531386436) (lf 8855464093750886432854) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 141303419363505) (lf 7674512145478718750734) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12416393365) (lf 98961684070405) (lf 12416393365) (lf 12416393365)) (node (lf 31339772796967) (lf 8855464070661142249516) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106587159) (lf 1022425976996937748) (lf 48934106587159) (lf 48934106587159)) (node (lf 206715166064696) (lf 1153025968144105492) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 2885984291) (lf 139646433067015) (lf 2885984291) (lf 2885984291)) (node (lf 4094124077) (lf 100061598548022) (lf 4094124077) (lf 4094124077)) (node (lf 1859779) (lf 1022424878693253158) (lf 1859779) (lf 1859779)) (node (lf 3326231) (lf 1153018272367902752) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 6789149506826970382372) (lf 1335429)) (node (lf 125905692565667) (lf 117653516222471) (lf 125905692565667) (lf 125905692565667)) (node (lf 1040447) (lf 8486466144289054965814) (lf 1040447) (lf 1040447)) (node (lf 65427989127239) (lf 138000521216048) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 5033385995) (lf 3359067) (lf 7231970454783723536440) (lf 5033385995)) (node (lf 59927477723149) (lf 98966650437684) (lf 59927477723149) (lf 59927477723149)) (node (lf 127007486189767) (lf 125351037190220) (lf 127007486189767) (lf 127007486189767)) (node (lf 1663147) (lf 127558583386206) (lf 1663147) (lf 1663147))) (node (node (lf 12013723795) (lf 102265185689658) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 810742496966901804) (lf 3959857203) (lf 3959857203)) (node (lf 131405532684431) (lf 1022407284762116108) (lf 131405532684431) (lf 131405532684431)) (node (lf 811059) (lf 7305703364793423233038) (lf 811059) (lf 811059))) (node (node (lf 10805797013) (lf 100064618561590) (lf 10805797013) (lf 10805797013)) (node (lf 135802505322647) (lf 8412553066105004310580) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108004270019068054) (lf 1022413882771505178) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1153061709118619886) (lf 7674674279463350894614) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 303109) (lf 3473719) (lf 8560118003799113007142) (lf 303109)) (node (lf 127005875298467) (lf 117656804606038) (lf 127005875298467) (lf 127005875298467)) (node (lf 4228358177) (lf 102260621803578) (lf 4228358177) (lf 4228358177)) (node (lf 62129454243941) (lf 1044959920468590648) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9887797121270329483268) (lf 3359079) (lf 140749837156408) (lf 9887797121270329483268)) (node (lf 130303739076749) (lf 102265185271866) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436416069) (lf 963883575995449422) (lf 5436416069) (lf 5436416069)) (node (lf 1957999) (lf 7231862344203410636812) (lf 1957999) (lf 1957999))) (node (node (lf 10256777044238889312262) (lf 131951999623280) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1482805) (lf 837764094328520748) (lf 1482805) (lf 1482805)) (node (lf 132505178595529) (lf 1022398488803180558) (lf 132505178595529) (lf 132505178595529)) (node (lf 1859763) (lf 7969885230639977381902) (lf 1859763) (lf 1859763))) (node (node (lf 12684796045) (lf 102263507550266) (lf 12684796045) (lf 12684796045)) (node (lf 466985) (lf 1080962874132299828) (lf 466985) (lf 466985)) (node (lf 1558297154224275482) (lf 846764697520144416) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3547567) (lf 6789194537325686030362) (lf 3547567) (lf 3547567)))) (node (node (node (lf 204807) (lf 3195205) (lf 7305739412282139934768) (lf 204807)) (node (lf 7046897705) (lf 139647037456474) (lf 7046897705) (lf 7046897705)) (node (lf 97322144410151951708749891) (lf 1080966172667183162) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 132506789404841) (lf 140750105632828) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2214731791) (lf 3482023) (lf 1153035866567475262) (lf 2214731791)) (node (lf 4228210703) (lf 963883580558852174) (lf 4228210703) (lf 4228210703)) (node (lf 1663051) (lf 126450683035732) (lf 1663051) (lf 1663051)) (node (lf 17114718415) (lf 7674674273965792755724) (lf 17114718415) (lf 17114718415))) (node (node (lf 5972893719) (lf 1080958477629521964) (lf 5972893719) (lf 5972893719)) (node (lf 103916265447573) (lf 9371873825534146887724) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 1044959917650018318) (lf 14430134419) (lf 14430134419)) (node (lf 17114783975) (lf 6789194534027151147028) (lf 17114783975) (lf 17114783975))) (node (node (lf 855771900802187406) (lf 5637767173) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 11584834534455803985946) (lf 837769591349788726) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 17248755921) (lf 1022424878559035428) (lf 17248755921) (lf 17248755921)) (node (lf 3260687) (lf 140747823890458) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1253509) (lf 3457359) (lf 7674728336952530599984) (lf 1253509)) (node (lf 483371) (lf 837764099294576684) (lf 483371) (lf 483371)) (node (lf 97926681115941660810297348) (lf 9372026955618059157562) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 811083) (lf 1044959921273897028) (lf 811083) (lf 811083))) (node (node (lf 11879587985) (lf 3441021) (lf 1044943972181196870) (lf 11879587985)) (node (lf 62125695672361) (lf 1144031963700510806) (lf 62125695672361) (lf 62125695672361)) (node (lf 44535523139655) (lf 9372026971011221946454) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507057856689) (lf 1153003977508569102) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14564139161) (lf 98964972716084) (lf 14564139161) (lf 14564139161)) (node (lf 93696104730989123407855654) (lf 9372026947921477763116) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232641470535) (lf 124804502634516) (lf 52232641470535) (lf 52232641470535)) (node (lf 25502253116) (lf 1153049057888632852) (lf 25502253116) (lf 25502253116))) (node (node (lf 11476967587) (lf 113255335444487) (lf 11476967587) (lf 11476967587)) (node (lf 4094124077) (lf 1144014369366573110) (lf 4094124077) (lf 4094124077)) (node (lf 59930430971941) (lf 1022435873809694758) (lf 59930430971941) (lf 59930430971941)) (node (lf 3277083) (lf 1153022670414479392) (lf 3277083) (lf 3277083)))))))
set_option maxRecDepth 524288 in
private def p36893 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c409487e50f8949fe25785f708d21d0a93ec743024a02ca93dc69b05160a243a192798aba157c01b40b38d361a6405991a8a4ef401c853844d20e5144e2898467095949d63588215054149ce02d859ca4e342fc226901aa4df3ccc16b9046a4db0a1c20681a1059149ae03c8027045949a602b8059075949962f686cd0eb64992933c27f24c710949315265846e1892931c6d1120d498635691d2a4bf1ab43bf482591be209292ec4e72239496e36c85410a5149663fc8188a4af09fc8c4512b84fe44aa154c2a90d41495636c85410e21460e21592368b7f155c2e485be920f1dfc8c1890690ff237c43f48438b921e3a3e0c7c11085494e482885508a146e68dc877e8b1b16343a14823842a208a928d1f3249148ee02180472475493e0228047065e102c1b8524d84f60fdc8c448238bd61ac417982770802181415088b711e6208a925c837069d48c61799230a4930c741d8837ea48f1a5c3885245905a21228a2d1450e45490e10a8ddaa4830934701521fa43e01c291fc071243e02fa91ec6d90a821c2a91dc287245d48e603e8081061d48de36b87a0a46b1b5431b50c1a18240ac30090aea467450c428523184ee0ba2917c40d059522e646f88b88f5f01343d747c791d61f1c038522d9112079c4278808a41314e49048070a41701c49058216a4571ab42f5836f06da08241f9860524531dfc913c8b711e623fa912c1710121488e44b87ef91ea1fba452c8c51149483e0bd920e91c723f447187228f931f24038521783ce485c3f947e591ee1f92910c0710172487e90987c4a43b042409d47cf82e6053a0c7c18f0f9d486e2a48090907b23cc41e48e591e62394391521990021f6647a87d89133226490bc8eb10094856441921391ee1f3a908c17d241f03fc048520d820202425cfc40307f22e7a905c8110f891f263e4812b11aa1fa28bec07122fa226a904c7c711d62212903c26f061d204e4758812a40b299c5358090a4071de43bd8436a40303dc0485117a22e11428ffc17f012147f68e5911ca3f7095410b51f9832a44862069120a3ef1de43af86db0f4122564798894a3eb040c048484d90ae21328f9c83f118b237c4624907920e210c8f8c7910e360f6a8f7c8850a7147b68a188f8a31310548c4518f8bda463a8f5c4910c4547a613783d0a3cf10141798454a3cb135c04851e383ce062440087f991ea1fe28f0c80723bf45f403851dd879242fa8edc62f0cd5234e361878e8d0b234c34251d98dae1e7a47dc7610f3d1eee3dd88faa3af14bc37551d58d66467a3e0c7c123a723e43bf51d1832a472244fc909113d473e36b87a48f071ad420282f30f0611548e6c8fb11fa214a8e5c6750ef9462e3bd8335231547263bd833508520faa8e3c77b085a1e9a414d18310510c56138830e86230c540438310a38b1da40a683ac8b431acc8dd459d8b421ccc2ce51c38da247063ab84270f2146fe36c86a0a37b13ac2748036a3771df48dcd197236f1d4c36487908c4f17b431351b585f61baa8d9c5f50dba12a43b2863a8f0f1acc3c348cf8f82233c34248d18d0a0ba446888fd105546c634288f91212233a453c5f50bf2090a3dec7bd114d46be35991ad8b961df447c87c1113e241c89848a191fa22828a0d1411141048e058846b024600da8d5c3030dd146a62fb85f9006d469e20f8794a34b1d542e6878e90ef237c43b51a38dd2468647d88fd11b11ebe3d787d90191467e48387c1233b23e43be519b8be61af48b151998ed205341d35197a306241a417c7410b451efe3df882ea32b111c1bf48c391e6230a8c9c27f05d1464613b82f505d1463e2488626a31b1a1445288df11a5462e21483e8a3130c841ed518782fe0f428c2c89f2307242447c482d91be20b28c0c0d901ae00ac0428150a2ff045409a424180b209028bec8d50f9145ee19c874302420e9a315c0590c56090a1b9c04704c207f4116436986d21cb41b9517980b2098c120517787220f3a8bac7e5031f23dc401418d831e003c0c65173865e0fa28b8c14f0ed205428b7c32d074d45b639a87410b3545ae02281770121457e31784d122bd18c62fa86310d4145a60fe822aa2cf01641428242a2cb098c13082c4a2c71dec14386a0a2bf01648af516180b20994048515f848a00d4257515d80b61344048515ba03a1b9480b5159856e0c628abc5f50ef21d7c3a15155833e068c1b85153836606e41b851518e0a0f3c046866c902323dc408514f84c2453a008c0110002085c358821aa29f01640fe8244a29b0164131824690d323d4434514b89b602428a4c7550a9e1e168a3878511f21f0442188e107b61a0439151478ce619dc39183db228b23944798846a287242442151418f76242a89fc4250da209fc3ca912d07bd44a62f586b1225144f61d88452a27705342cf5139865e0dc289bc89f0aa211e43e0888b0ad118462f98610a26b1fcc47587dca267082417882a0a2631b3c273878f0e3216f242ac7bf10a944be35a84070efd44b6485884591fa2112895c31f07b544a610a8606a24f0f7c892c6770efd448e44f88a10f821eec47c890b0efa19c43c75121850e0fb21e5c33508710f261e5808b0791447e1de8774a23b15442de511b85e61b4420f911988a21e4488bc851222b242448351138d6a10143c1511188ce12ca333c7630f4d1996332808f0ccd) (ReplayFast.packedGroup 6 0x45ca991c40b264544f6201913ca68b09a418b534389ce1b4c2885341876e1dd299fd1bd0d414a9e3a292a68f271df48cb8792a67b49ec1f7530b8f461e9439a930aa5c71b74971533b8e8a184299cc69707e206c41f45337814200da98cc32126314cd62d38568a6671acc951533182da053a997c2270c254cb611b82e8a6571ad45ac53298eca18da993c75b046e49948f9d1f306fd4c962f6875b11c94c8e19783eaa2771b4c89d53218c7a18da98fc4e709c6321a98ec83111f14c6e3e387dca6330c745d153178d3e0b2298ac5570aa23362989c32107b94c460b98154a61f0994123530d8e4a1cb43d0930b8d2e0fa2984c2f308a14c1e0bd83cea60b10241645303865e0db2957c40d255d4c0609381c6a5ff05bc0a752fd8fca1f0a97dc2270d7a186297cc8ad108d4bde2a78568a5eb0a1c1f452f3865e1d0a1a0c88f115a23942b583410ee94bc63de89110f25448e3a59122a5df1eec3be52ed8d5a1df2975c0ab01b14ba61439172a5cf087416252e58aa24b62971c4a90a414b862328482a5bf1d7c36d879ea5bb18f431a5123a24616f433a867b0efa465c3c752d9a3fa448c2de890b25b14b6e42b8884a5b319ec3c752d7a16a15f47d352d58c7a16943b852d390b61962968d1970efd4b3e1008228a59b224c48152cb88c212aa964c77f258f47b41ee52c589ba18d2961c1af02094b061338240a57f22842de52bd88f6219c03852bb8ee24ae645888eca56f0ebc1b552b581520342959c7bb11dd4ac63208772a55f0a1c1f748a388160fba2c4c589112a228a956c2530f8d170695185c0a55702a406c5271a4e24262954c64123071abc8c152a7844e0daa484c909221d4a9642c847aa54746143bf52a18d6a1dfa8fec8a10f7647f294fc02f01a14a7609e87ef0f714a6e05480d2a533180c2b4889311754a5e359877ca52b169c88652938d664a348c2877ca52303dc06b528f8dbe23ea946c557250b138c2de523f92021dfa90ec2710cd1483e27385bca3f700cc0a751eb823a053a8c8c59d0b36157c0a7518388f2180a8c0c5f30c221854393874504d21a841538228a2b309c433651518dbe1e7a43ec87d112a162289dc2770d09148e34a8522a263414c31090fc921342fc3b7910c91fb118425742dd85ba1a1247bc7ad0f7123d62d3877091e7138c88e48f1807648fa475c055250923a63ac91ea91cf09bc8a848e18b9644c246fc769227523763bc918291ab013c90e48cd84de483a465c03f23f523263639190917f015c8c048b781f64562301c5eb0c0504a601e81288c4717b43114219807e086210dc03f0435085e01f821688fb010423e447b808211ea23fc04108fd02f601d80bc817300ec05c40bb807602ea05fc03b017d04f6027813c8277013c09d413f809e04fa09cc04f027104b601e812c81930134064423980a208e2097c03d025d12060208480825700f4095449580a6125224bc053092d124e02984928937014c24d449980a61262312c5ed0c49223647e888c916b23f445a4831921220c2406c90910191f2e48487ca9163242445f47b591aa1ed2431c8d510c5207646a881c902b235440a47d391aa1f4a443c8d511911f7e46a87de90df2354443486d91aa21ba405c8eb10151ece47587b290c323ac43047f391d61fca3f3c8eb0fcd215e475886c9083215c420482790ae209a449c8b1112521e645888788d0b237c342445f91be117a0fdc8df03f522be46f88dc915b23cc478483991e620e2447c8f3111d22a647988b6909f213c4574867909e219a44ec84f11992226427889c90e7213c444485f909e21ca195c8ad0655216e45688ca903f22b440f4817915a205a3e6c8f70f991ec647b87b090b323dc42f47fb91ee1fea3d6c8f50f5920d647a88a8903323d440c472391d21c8a419c8e70e4520c6470872288bf216c22f480d90b2117a195c8350655202e419832a8f9b20c419541fb901a07ea3e5c80b03f501c63e680708f8b1f2c03847c38f8a01c23dcc7c300e100663dc80188f6b1ed400c47b78f6e00623d9c7b300311ec63d88018a51711e435784fb016a0b2c10486068c0b17ac30246078bd6181a289c05b0a251f3e02b87cea46f1de491b52358bea48d2890c77b224147e63bd91f8a39f1de48e751d98ef2476247dc77911f545c602b91708c57098c315528984c209028bfc04522fd469636791a4a2e71dec8b9516984c245a28afc26722bd090e02c8242848b0164122424980b20922257c05b095d12ce02d84b2895b016c25644ab80b612aa258c05b0961444602d91108f471de43d147a18ef21e823d2c7790f491e7e3bc879e8f4f1de43d346678ef2199a123c059048d08ae023822a87e31dec1f842078bf2081a236c5f708d9035602a80d481b3015406c463b8bea18ea0a8c05702a1054e02b815282ab015c0aa40d780aa035a068c05501a1034e02a80d2818b010c0624135808a04d20a7c057029d184e2f986128c2f17cc30b46398bea18e231bc5f50c6d18d62fa86348453011c1144231808e08c2116c047045908be023822e8907012424144878092121a242c04909091226024848887d31dec1f443eb8ef60faa1f6c77b07d90fbe3bd83ee8c2b17cc30a46198be61862935c04724d5229e02c88a69d870a6c14b8ec28f5b1eb400c528789fa14e2942c0d101564a0e05686a0a503)) (q (ReplayFast.packedGroup 6 0x28a43b786011e5a0d947864f3380a23c5ca1482049ac7014c7a181730c65047e0298f43023e23f60b985930c67133c2db411f91fa3c240b78f4900a23c5c0298f431ac635848bd811f0c5e18cc7a7943d029e073c79994b1260e08163b78f2c823f014478b80531e86358c6b08205006600c408f82450b32023c257420582de014478b80531e86358c6b08153029e16640e782051e660914a58c26304ca3c9c2208f2ca2f7014478b80531e86358c6b0839d07420e6c1c9917b0e8616649ba53a18db20c5a521c76f1e9d23f60288f1700a63d0c6b18d6103ca4e842cc88fd14860e741c98f3308863cb2521c0531e8635849d08d6300a23c5c319874308d250f42cc81e51486054c796808d089a12ac2f38f270a824dda2ccc5970b321d0a9d0c0511e2e52c41cd820529664e8479654b3889a45e479354b184c60994793844d1e5952be40187e50251290e0b8942902a60ccc090874291fb3d240288f1700a63d0c6b188fd1e7652bc8a7915f1e1a185c7a786011452169c52154af80ae0e841cd927f099a179aa56c265048945fe0b6917ea95707f411452c18c764b0431a54a98c3209b430854a78d2e1a3c331870ea94b03cc95a45c58306155c2e254a38856199aa33c47928cd5286139817b07a14b662a885cb25b14cce3ab8790a56f1ab432092b68e2b4ccc94647138e2a1a1c38948e98bda23a2a4fc16f02a152768c285c2a9371df48c2920ea933444c8d091aaa92f1df4a4ad2b30ee1524e18e875d1061524683d843f20e14026254935f290e168c31d87cf04ce00c41204ffd9fe240242208ffc82ab05c40aa548fa5661dd2a46c5ed0c861dcc95c88e8a91722c447c5489920222bc373548789521d942cd48438eaa210aa42c7bb0efd520e3258770a6c31dec9b0548184d20c3aa3fd2b90c4551f63c8867d07b551ee41c88ad11ca0d442b28774a8f31dcca3bc8ad11b50fa619a83e8a3571aac8d554758cb61b5438554738dae23eaa38c76f0ad151be3428832a8db4e543c8546b8ace42f2a34d2e1090611842cd54678c0613dc43cc8791175519626b8488a8c70c7441853d588324f52919d23308a151861968742a8bf0c0c228545d84f60f6aa2dc7670e854ade487890d117222b4302877304124adaa2cc73506d55126a24890ea8af089c35e82c4a8ab22d446c5453a7862432a28c64b0c05513e45a88eea89b44543c8544b866604c41b65449915e1ba2a23c3fd0efd51160ca92aea65f1af4997544382a210bc0a954418696085aa1fc153287b048408f8742a877124c3f0c85f0fc150e6016943781e650d60e680d0a86705cc2c98150a863159ca17c109025948b6076922d0a6950b619d828907dd50ae35e8612a85305c413283930799509e3f78138a84b00ec07487b88c131824242542381ca00ec02781090f9150860bd80f323c9507e1b18134a83b137433586190cda506e35c866aa83317542e98710a82f1d1430c541590be1fda294c56708ba11ea291c5230a51504e36d87a6a823107c20b841b17dd1f5e43387d6a81f023c9cc537781164ddaa06c28f0621502ea02812aa813134425854078c86443aa02c8670fd9500e4288452a3471a9c8d15401897a1f1a9ffc08f062d4ff6353882f88061dfa1d5c769029a20bc8e243a387561cd41d153fb82ca04242be813ca7f300a404853c581e24f129fbc10902554fd6100822c8fd7183411647d580da01a40378217102e1fac3ea800f8252003c05c53f3a7c2085a9f8c8130fa202e29f7c60f09094fb6085812a815702ac06a53eb8fe21f9409553e9801e02ea9f3c10902561f8c3f788d4a7cb086c9f1c2391032203a9f0c8170fd54f7e1bd81f504714f6604a93d88fb7484c3ed53dd82524e1409d53d981924f643ed53db8222062c09d87f30ff94f6690980ba81a7028407880d2a3e344548a191f0a7af1cfc39883a8a7ab4f4c3428849121e47c29e9c7170e3e4f463c8912d07b54f3e134822ca347468c3be5383a37a4e0a9e6c26b04554f2e18e83b1069d479602491e4a79313140769208a78f1dec58b53c5814203129e1c8ad0ee54f062e49122a77f19c43c85145a28a44aa9dec3210f094eee0888138a773038406f8ff0a76f05dc1af83d0a76b026c06453b381da038c78153b1898a12fc84053af8da209fc48353ad82ee0dc29d5c375079d480e07a920311d54ea640b87c4a74f0e3c0aa53a58aae153c67153a3871e4e860b883cea73f0214068539da4f2167a9cdc27f05d54e6604683ce91fb132c47e53978ea646dc9589395915a24329c9c1f5042d4e46159822aa71f03d41874b17880a0fe42018b16a71b05bc0aa538b81e6035a9c4c6dd047e18ea9c3c129270b1f943f853838dba1a829c0c83906a14dfe18e932487db0fac1f687350d2e1e829bec33508560faa9bdc6af26994de63e987e8a6ef021418b537588d215829b9c4e309f54dc60c183eea6df03a429d921501794db608e8150a6d70ec418e8380a6d30a1c20683e8a6cf244448187950ce21df29b2c76308561e829b1c69707e14d8619a87428f271d2c3c9535f8dba1d942548634a6bb1374337535b842a18129acc31d11c94d5e1fe912aa6ab1b443ca53538f7a240c3c053518e9a23929a7c7450e854ce621583350ec64ce43d0532b8d664caa9a6c4790c0d4d2e1138370a69310e499153478816) (q (ReplayFast.packedGroup 6 0x13da906c16f24194bce3bd92f2ab83100c1de925f25664ac2adfd2af22c656f60cc8197235156ee07a88eaab73138427b55b78606444cadad1a10dd556ce17d86e8ab6317dc2fa873d0e62166cad7c4cd095956b657f8ae90b8e2c1aad5c6c705d556a62149322ab4f17b436088ceab4b3cec77c85671e91568e10f8206ab431a9ca23559f8daa18d29f5c10927d5567625f845d0a06555a9fbc15927ed566e241956f08c61482accc6b90c25565e04a80dd01750ab615686a0ab2b1174ab355938a06559aac8c041097e477aac7c4d9012156362678090ab0f00ec076815b2b0d063e0c780baab17133428c84aaab13217c0385587809e56168ef82cd900e079a161c2c30d1e0b32ac1c80303cd5606a0a8496a9af1d9c335545b8ace11749fd94d708fd00c6018824104860ce4a2d557f8c1e19aaabec62f048952bea5781e6aaf7135c242557989a212ba08fc229023e08b2abbc4d50b6d55d60bf957389ba16da9a7c32d269d55c6019845b02a215c4249556f88c2132c241556d81d213cc05d556b812e02eaab4c7612a75559e25c8492aacb056c90b813aa9fb09cc04853eb82b24faca7e556381ba13cc28493d8aac307249b6555f812a0374064555d8d721c32aadc17f079d556626784aaaaaf16142495555822a07640a8438987220e243a1555384da457289ad135276955463b187a2aa9f252c4a38090aa9b1b7c3d2554b84e60f42a00c0532801552600d802301210d961b283550e85003e909800eaa8f118c242554591c62304313554386aa08b21b3c2730cd50d5e09a835706ce1d0a053c16127d9029605280a70d41550628480c8a7df135c9f754ab84c252aaa9fc39d22f11f2601e87c8aa7b11743108494a983075c95a40bd812a13cc05e451b8d76530228ac5150a361a82a9dc6df0f4d54e61fa8417225544663ab841d0762446228fc6b92479147628e851f0d4154de2be813aaa6b042c1a581289133079c44c85b0aa6718341b9553182b6044490b813891132224095552f823a1f3aa96c4b10966022401780d4aa5709340fa821aaa5309cc1358612a7cf05649f35527810a02242db400590da477c0028492aa4b079c8ba812aa297040c8a55523808213048ef552189a6120a45ac8b51181547e222843f1c1545968b28242aa3b5474705844d1c555476224844b1c0d546e05491a8aa271a6ca89551980ae01649eb5517aa2e2b2c20a8ab8aa2f106420e8aa69acf359c6eb8e2b069a35b2a8ac0df1ab1544e16593cf059154466b281651b95543e3218ce4aa1b13cc07480beaa170d240b18128aa130564a7ec10902712f562fa864b0c8232b423c8cea97a717cc2fa8bd30c862f52a7dd4fb1cfe12fc7485241a9fa49046f45507869a4e4aa82c7050cc935f60b481611af9540e02380430595540607294ff812e02e29e7c5f30bf24f3a6b3d4ff1ae20d1c6b354ff86920d2c6ed453588ba14d29d6c3c9275a0f3aa7ec25904a6374aa7dc4c7098639e2905c1f524154e569ca91b6a9f303940768d34a9ef1f1c3e187d1001f1f9400754f581ea0c5aa73c7310e7a166c34886990a4235946e48dc71b96530ca738dcca9e70d8ca5954f180a201346a354ef81420352a76c7f5027553ae043808507a153a6046808f07a1539e2818579196535ce6b985671cc953960af857b244704ec91185b08a6b15e429a54e381ca025c05c818f831e079aa70c5f30bea09cc335808d07a152ce2f985f92965537e71c8e3109e634a2a6ec5190959536e3008dc4a9b3056c09d54d790c61fd2a6ac053009e3642a69c17129a133562f985f519ae190466a54d18e621cf42cf54cf9d42533674e876f1c85532e26e866aa993033429354c78be617e4136822ca5331abc23c9298a98b3a042b38e9ca98737142b38dcaa9830c3438854bf8be617dc24254bd875e1142928c75b0836499411b9250a977134c242517d808a45f2a5ccde91b020d2c71f54b78be617d46748cef0c7e33b2a5ace3f089a3882a59c26b045952c6300834ea85336f46da834b1ac94cbe6e88e43089a389274bce871d2e15f46cb51db84c6090a8bec117014646a2799c6df0ccd358e361874b0f21290e3a2932e913713448ed4061809e018477f460ba2fa16c229ac4c50a06124c102d2db0a69047e35e861080c3014478b80531e86047c03083931e5a081447e8f490c161344521460b8e8a014478b805329623d0a102c0531e86081447e8f48840b45fc77c80511e2e01841c98f2d023e014c7a1860b0ace3cec26582048c17014478b897b06963c341b9860d1485081608f80531e86182c8bd4061823e014c7a182050b263d246b180611e7645ec3a2860b8c163ccc7a74061a9663be40298f43040a164c7a4857100a23c5c2b3806112f6226c2fd83731e1a0d2ca148f2c80c3159c2b8800900be018419f812d11131fb444485b0a967358c0298f43040a164c7a4811f00a23c5c8bf83670e8a3cb4a58c76f1e9e476e13391daa2f711842424d6380a63d0c10285931e9215c40288f170942134426684cb229e3d3c79d8f0d0c02226c2b38ef9145306dc2f3489b801a017c03085b108fe218c44d420580a23c5c0298f4322be3d3c6b18f49040a0234047876f079e3cb2102cd631e92014c7a180511e2e457c7a78a2902a605c41024a29823e00cc08a8ef91e661d142428f3b0ace) (ReplayFast.packedGroup 6 0x23d63a788f4ad730234045866ea643209415248c98d8e20b445788c9264246aab5bc75911c95ad697d8463050a55bc96056b3905a22bc17486e9264308cc99056b191fa148ab57c233075e0e92b25c5ed0e9a592ab56c63d1485081e1988206ad57169c2b556a189ce170a103c285040d118e2f986bd25f6118cb5056a9808e010c16156a78db618dab52c2330c6d5a8e29384df0d095a7ea0b969f0c254d3e97d8a43269e1194b4f56a1a5f6290cb4fc4d70905593646486ab2c9a1b1cad582a12b2e1ba40fa87d10c96204c10d534b8e8a4d2aa2ac47928a95a76346870ead375a4c8f453598ea24d62b4cc5d903ba1c3c0b8954aad2f1d9491a56958da6497428482eaad27022c042830ead23142483d568f81f60312b46c36906da09a43a2822aad17069c16556898d6e1a12b43c40b065e1ea421c9681032a07b41f7868f0d2e0a2c90396810bb21c3c0628273038e04cc1e7568588124ba28ebc6c523ad5a0e1db964f846e593ab40c087010a0f3ab3fc6430dd159f6076809723c559ee2f6875b046e57ca851c55109c6170a82dcf6d2146159c84f4ffba13a416c2258ffaacf3079c90c9540a8ab1a94325945128aa1ba245ec8311165118e23186a0904f22f44139274acef09bc1e75675a3922a42b39c6c70dd108861108036ace3118c241566f88720faab36d56f0c2d59ae1de8bb2acd30ef45525667877a2f42b32c74f0b4e1dd2b31c2f305f62dfab28c1790269129e02d84a7006d51fe1328242a58b16dc31992c4a1770654b28933291af51fc3b948b19162235a0a8c17302a142c613883189f4342ec7d08585216159863218d0cacbf0ef41db8b92acbb15442e1565980ae01540f04561aade1844268965888d711ac2b0565b9a1233f42e38cceacb352a43368610acaf16dc0b9817f074559562d39094aca70fa4b28c6970ccd593e3a686c10c86189495c8772ac9b1aac1525477a8ee5812b25c55111c559261e7836eac8f0654999c33508520fc295fc41d2665210e42185570b924afc48556458d761c42b21c27f064208dc41fc37f05d220b441f54598e4a5162973c28525cd59060668522ac7f04540a8563dac7651dcb1b563b8c9656cab1cc6ad0c0958de3259604ac6b1d2c42988510f7644549df877eac6709fc30286030ee61dc41df83c10982085c407881110321f0c17c845501be4e6c17386cd047156ce36395b2ac0b1d44b025631808e0204022807f079e0da2103c21d040d58be3b3814d09524b8c2d193890abe46f2b16c439086658ae0ca9625865e4abaa24d4490e96111cb1256298d76589e14382c4ac4b192ca29d4531ac5512636186a51ac6192ca24527588020bcc13b9274a6cb4d9434b9608ac470fe413f925f23da4622b10c64124c9587e1fc877f11f2450c20c8757231219f4968561d850e0fa2255c4d10955170627185c0a8f351e4374561b904e2412968d2d10f21486e2a3921aac33511c8f69356a8bb0c7c1fd945caa1f192ca875617876a1d443b947d7866a1f5aaa2c5ed2a894e0e2fa9382a67b1dec99e55c98d4e5722b03c6a72c0d4fe602493f886af05dc1ab400580a60012a92c1612a494f260b493c8a4f71dec93d527f80b649fa919c3f5246502fe25f80beab6f1a9cadb55b38d4e56caab2c1112ac900c64538030a8b712eca2d561582b6079aa11c15b28455076139941ca7a719e49e953338d864ccaaf6c4bb2bd9573e26995cea41b015c906553582c654d2aa0c0e32a8154f6261953ca69f17cc9a7553782be54da05ec0e30179541e1269506ac27056ca71561182c204aa9ecc0dd27b1508613994208a5312ec294543182be50c2a20c25728814ac63a692b0901b17bc40641fb8be207ea3e5c5f10f95117e2f7845eabeb05ccafa448184da1202aefc4d12bbd576613695d88c13136c304451789a2145aae5c4db2b951fae13687eaaa8709acaa1555582da5552abec2672af9583e26a8482a72709349c954518d4a5142a89c6892a25507e0bb941e91d31b2c47454758d7251d29c4c76727114e461349390a773038c9dc53b381de4eca9d3c171274d4cae353932a91ab056446a48b784de22da46ec76311b902ae07a80aa80c30134030517b899645eaa77c0f129dd3cce2178f32ac1b1354a5f54138ebe504a97dc74525f54b2e26592ca8a271334289528983fa4a228b4c04722d1582e20182fb24a64ff2b04c42b07d157268cf933286670cccae45607a5a24ccab02c3b70ee522260b28888a467105c9199538ac072134482878083d307ac0f48090ac0355bc31a55ffa2821e5aafec6710cee4f42afdc7670c7547fe13791feabf3121401780c4abef09a411455f58b2a054aaf9c8e310760dfaaf8c4c501de1ee2abfc4d90b6d1f5e957830e8903135cabf40bf81d213cc24087d7017d57be0e992b4abdb15e42818492abd71d9431c55e9809e057c3e355e784524cec11555e584a61804af1c1f504314a0e07a80d501564a0aaf0c06f00ce02fc3eb847cabbf18bc25655dd8db21c3caedc68d0a4d5766307822ca7f315249fc8482abaf1aec38755d5808221843e3800d08f5574e07a92b4aba300a424155cf809203f404880290909573607b80d4a29703f4062462984e2452a057c0b1015e1a8228bc6290a2e12b2ae5c70722b157261988036ab8f00d411555c588c25482ae1c6b309c6)))) (q (q (ReplayFast.packedGroup 6 0x18522b1c42b26d1154e14382fb2c1611441f996091716290c61244e58d4e4bbc4774235821a08d222bc4132826328211ad1750cae195431e841b2c9e1b1c17d87510d4e1df448088ff11f2241443b882d115e223c41e88ad10aa1bac3ba845701da16bc11a8ca10db61d7c31b823306fe1c848d5423581da1b1c353852f23561c7439085550aa6158c1c0837f009e08d49be88cf05d61394a3bc0c9243348640f3537d8d060a0427d803b11ed46ae48a81e7100a1f1caf48051070945d6a3b95b2831f025c072818ea0c74e1c09c4c85821604a258ecc7514862e8258dc10b02c252ba58ad17503cd245601e80410ad920d6321874d0ee5202e2e8883511010436353877d120a215447f88ad021a2454405818316362c5458b96e32dca2e5459d83bd06065994a2f8459187a104c0f296c715752c560c18b1516421a9c3be890510aa24044578c8516521b1458e91ab2826190c5fd4b1583060c4458a8b21866a10ac9b194a2962b1a9c3be890510aa240445783c9162a2c74a098b21077a2e3c5abc6432b652c8618184050d4e1df447c889f11e6241442a88ff115a599422c85d50bb2418c83085af0a6614bc0f385d1109e202258ec413085a517c1de8a92962b241442a8901115e2c54ad982fb08060ef432184512dc22cd258dc10d122a202c353877d11fe22b4b028657076e0dd41e49637120a21542a88b1b2c9a5b7458c4b1b8d4e1df41ba83c9076e241442a964d0d4e1df447f88ad2c0a190c32b863d076e5994b1b8901115e1544b6e8b1d16420bec363935f0dd614bc58d480b8d4e1df4482885511f2227c48088af0aa2428c2e1867b09ce202c642876316ae2e5459d8c39077a54ec209945e990b241442a88ff115a2e0c5948bf1077a5994a2f8bf5082655a25abc42b0ec6504ca9d8b4d2dce321248ac10d16ae24549be95b6adcf190c8d555b78d4e1df448088af104a23e4b7387632b6e2cec20283032c7656cc13b8c410c7a190c15087451886082436d966d0c6956de3b186a70efa240445796eb2dda199ca09953b0d7e56dc8d5852f0c863142b76c763120222bc209879b085e56cc4648643158d5baead98643168e504c2178a7eadcf2f7c59384e304ee569c5f586db0ebe5b7eb7088c8a6fb060c205832f26464df41f7842d062209d455486a70efa23e42718a7d080a0c0c70486c7119d2456353877d11fe22b41db87512c0a59943ba863d0caa195c32185af122a1a9c3be890510aa5b7cb268b3aadbf1a9c3be890510aa24044578fc12c9b106ca2f4fc1968e2d0417d86c726be1bac2978b3c922b060c353877d120a215447c889f08160cbc99183ef082610b413a945f1f82497448a545f880a517a7e0c183065e0fbc13a8901115e20b417d86c705d6245428486ea922b2404457882d05f61b1c17586eb009a026c07180c9122a4c6a5abc33f0d4e1df447c889f120222bc41688250aa2428c2e186830cf6139c4058b5717be2cec61c8763080a0c0c8d586df0f4e195c209964c96af102c1888b57175f10acb294b5788161a9c594840506060a84b1d8fc104122fe40d587452271202e482885511fe22b41db87512c0a59943ba863d0caa190c2d7880b080a0c0cadb922d08b1202e5a68b5126be2d5a086c28f021a202c5d786a70efa240445796df2dc65b945ca83bd2b66582c32184132826310ab72c7630d4e1df448088af2dce5b92b74c1ed2d8d5b9e1de86a72b660bec363960b0c861bac209852f282654ec62856e5ab66190c5d09413085e2a52b71c6a70efa241442a8901115e2e04ad982fb08060ef4321845117d65b862099412adbf1a9c3be88ff115a2404457855106ea0edcb1b96050792599431e86570c865b74b6d8b94adbb0edc41c840326b238a49e585f1038a08642ee8d27102636ec3e89500adb72e6c5d082fb0d8e4d7c375852f172d2ebe0c186a70efa23e447f8551050e1034b049121255e0f2420987990f3610b418d8baf1526448420996d9877a582a5d7c8ad107a0edc3a89605264a20c41bf863d1c5208cc20186371541202e353877d120a215447c889f120222bc47f85512146170c26f867f09ce202c5ca8c3908060ef49ac82fb0dbe11445ef84130ccd202e143840d2c12202c5f8963b0dbe466c5fc480b915a58dc9ac8baf174e1b7c8cd410dadb2060cb12833f0d4e1df447c88ff115a223c48088af105a1544b1d95b305f61b1c31e86430dd6290c63a8c410db61d7c31b85330a5e08cc627941326be104c63282e905da1d3c2d396650d02027413e80c9106215ac1db87dd021a202ab6cc6a70efa23e444f8901115e154485185c30d0619ecb6c963b2b665ab462056d992021de4143968508261e643cd8463115e20b4b1d95b305f60ba431e8643046618dc65356d7898e4c6ab6ac6c50dd15ade2f696b6ada715b49b98127016a071a371c4790bd6138c35488b910ee1a148c186e309ed5b4620b827f07bd06060a08180a6271054989509f8ede427aa9fc767246a08f411f830f01ea077ca9f81daad9f17b4467487990f24dca919c3bd24655b362f686cb0d095b2e2d288dead931b2c4675529881e1d1497d8a43044e4d2c953952909ae0b0c061916aad8f05340ee56c58ece18e2b61c5c30d060f7a99ac54f26695b062d788f6a8a311e4a2856bf8e9e1dcab5ed41706de5aee23781270ad9) (ReplayFast.packedGroup 6 0x31c1778233074a0ebcb328b6b178e4d3c67b509f87f21e0447c91432a721d8c3bc879b085e2a8c84f86b50d5a2a3c9a78b0aa13f0fe43c088f9228654e4551894104fe0f6c193871b2da223fc4478915120a21544568901105a22e40f98e2d151e4d3c2078b0b2c6618f43208b0f0c6e18d41c6917b213e11e456c509fa13e15a24d3c3f90aa207cc3c088f9228624043bc827f07b61c7c9ed8bfd09c61a1435f86cd134e1d7c61953db8d662ff24d3c3f90f0223e48a1855103e609fc1ed83270e361c7cb689539134e241442a88ff115a223c4808e2d166e4f6c605931f28bf1b4c3424e2d8f02241442a88ff111e240441291e705e6114415283bf0782063c05b8e2ca7b72e4413f89a70aa2245441688b9051e2ff427186850d9a30ccb5a8c2f2c6611e431e856926be169c61049cda76a059cb6b481d8eba1e12184c10d082e04341fc86a70efe23fc41e88ad11f2450c482885506122404457882d139a0fe413f82fb0d8e5b449cd95b305d20f6c04d86570c860c9c194818b047220743ff537d80b2016c31d53138d8259fa184c3b70ea20c8420a93132cca114c22883810612559285dc3c1031d38b60f38b1b100e15aca91856c96af23e48a188ff115a20f41db875106424c4c8c496650eea0e0414185af27b527361fc86a70efe23e444f8901115e20b44e686c504fe0becb4a86ea939b0fe42a886a70efe23fc447891511f2450c4828855120222bc41683f905f61b1cb68939b2b661154228804d01be4ed432a865707824c6a0f9c7512779043608681f316ae2d244e68bed18e21d8c5a4911311f2227c716953b18a6328492e8ac90306171c0f696c718d127361db841b0ea2444c482885511fe22b420287750b5e16b44e689d108a6114407582fd2b0938b62178ac896af31c43bc8e2d159207b4a098c7b21762fb43b18f3318a62d5c5d18403077a1e0447f88f9115a227cb328ca118d2060cb634b57a69e2d5c63b89010c82311445c9182a17717b41db90bb1746100c977c8cb11fe1e0285dc3b716ae23fc4569605256218f45218c769c5b154414784130f321e6c564842f17da0edc7168ba30792100c3c088ff11f2241441c88cb113e21549e585eb0cfe114412a96dd0b8538b63a883b70aa22d5c48088ff11f2231441e88ad113e5994b02877518d218f42d78a4318ee17ac356962111ca31ec192935f0c6e314c11986d31942139c1c2868502760a043f887fb03112d5e3be86b3188907ce08681f316ad330e1db966496af2d5c661878111fe241442a937d28be42ec0ca81ed079207748bf8e2d077a0edc5c84e2d862238b4977845920b23efc7af85d9038a042c0b090612cfa3b1a977d2ef088a36eca574e2d88a238b497794af91960bcc59b545f96ae330c9be878111fe22b447c8b0528be0ef4551545facca2a3c57e86b50ec255a413b94130f4e2b9c58786bf09ce5b3aa2ac2f3151d4df63c088ff115a4d1c991840b0d2e0654b2987a7156e1d841db937c998710146619323032a2a3a9bed66515f94bbe1798b229f830bcc5b84cc3880610145914b57885610b455b83b708262d5c4828855151e10149844b57a2262a3a0f9c10d03e62d5cb42837507925a1420691f91f8223fc6614fc1876e2a8c2018e291195330e55184030f0132862a896a096af10348fc961d156d232e3a888ca83e704340f9446389c613e20f9c42d08562adc1db841316ae23e4482889f10aa07cc228840315b22a8cb12818321462c120f9c42d15b20bdc17c879b085610b455b83b716ae23fc45696050c7a23e444f8901118a22e43cc86b308c607ca529d4e309f107ce55b8751115a1dd42d785ad2cca1de420681f307922a8c71488cb863a51ea0f9c2f1081a5aa419f81f288c71acc17b82f905e210b42158ab70ea20edc5ab88ff115a1dd42d785ad2c0a18f4b3288f9113e240446288b90f361e643bc83f308065aa455181f3850e0a3cb128463030606640cb90a314a629546788d030f86588423c88111a0e181c465863503e6129a5abc79b0ef20a1c3be92ed0f021acc2018bb108c632a2272c1790c6508d60c19624821b04342728234919307f412145538d82190c3a6862489cb1a9c27283bd076e154c3be890117ce1d8c5a188af16ae31bc36d96de8aa71a9c3bc8c3f173a2f9c3b1877d269e240463688b928a1139635384e50efa24041db88af0d4e2d5c45782fb0d8e1bac2a99413198632822a9c4130f321e6c2158b311192309a272c6a7076e1df448088af077a0ebc5ab84e508562e2cb1d832f08124a9c61244e5ad0a504c5e64457a2264734a2f4235821a08d422b86a709ca1df448088ff120a22bc45688552cca20d42a992ef28bd154e3538b3b2b6618f47e044e589ca20d42a992ef8826504c637455389ca59943bc82fb0d8e582c2a98c3d17be2e543b0934f188246ae32591a28aa7582c36382fb09ca20d4b3286a728aa1df48d189010c7a22bcb6d8a4318d9115e35384570efa240447f8905115e22b442a88350aa6104ca098ca10d4e4bba2a9d45f0aa60bec228455387e62ebc59844578d4e1df448088ff120a22bc4568855106a46ac22b963b0aa546ae353877d11fe22b441a8901115e46ac977c41328260bec36386eb198714bc61387632a76330a8d5c6a70efa240445c9451120a21544578553ab6618f42a951758d7a)) (q (ReplayFast.packedGroup 6 0x1da4b63814d24f2178c2cf438585de0cb41ba810d0f520e146238ca5081615441c88b5b0eda104c99187cd832a2b6a3b6c40505e609dc35a9113120220941508209054a241442a88ff111e27dc4f9833f0f0611440728257075e0f041b583690e8a049c655856d0ad617ac10584c10eda1f1c3e188e50fa24fa43e643918ef60cb4b429625030619fc3de890325da32ac9538391269d19fe35d855113f227d42e18ca109be322436c95be870b0bbc08687a90d661df447f88f9111e22b444f8385082619fc99d4d27832a2c1a33fc4130aa2428c0c19323159607b4b638c6b0b4e23d42b4863d1b410e1608687a90d661df4482885511fe22b44478901104a21dc45c82ef065a0e14639840b0cfe2dcc202827705e60a842288209075e0dac1b48745024e34148c184790ede15ba33fc40b14b6297c19686bb050e19fc1d792a71a0a4d34945820909be58a437b95be8cff0a1c35d840b0ef6296c52f832d2cca33cc3b4934f1a0a4a2c95884df1a121b54adf4385821a1ea4359877d120a215447c889f11fe223c480887711720bbc196833f0aa2428c693838513b236ec1d7867f1696478e13b8e2c8cff0a3c953867f18f136ee4ec90a30aa22454229845101d62c6c2b582f70b590e16359877d11f2227c85181830aa20cfc20588a323920e1413a89491c59349e359877d11f2227c47f888f120221dc45c832d021a1ea41f98405070a276c5a586bb0cfe31e4465ca430e0a54a233fc551230611e432885690b5e5a1a1c2d0a303065894b3a42ef821a1ea4177965f07925b6c3c088ff11f222b444f8385194a2ffc5d9875111961dd456d867f1c5216bc0f6965d038a36ec0c78d26870b04343d482ef2db61e0447f88ad1072240443b965f07920e1435991e314b229746158bd1160e1d44b0288cb063a4f2c0f687750cfe36ec1a882590b5a159c07284faa3c71acc3c088ff115a20e4447890110ee04343d4965f0792154448a91e313b22fbc5d28acb0ea25814465831d279607b43ba8dbb06a209642d6856701ca4dca8f1c78111f2227c85181830aa21acc482885511fe223c4808825021a1ea4b2f83c90826448420d89af17262ce42ea85d9216f245413b82f308b20a9415080e5041e16b42b484f3216d16b62d695b8a303042c04b80e523c50bbe1c2810d0f520bbcb6e91812c995b76209933b98e62c1c8f0c195264546063c088f9113e104c08687a92146060c9919410a0b702dc58d4da188de11e463c86b92675275614c937285df0e1408687a905de50421c2c10d0f524604b2f96db0f0223fc47c8905107a22b444f885508a611440758385194a2ffc5d987512cca232c18e867f07025594b2e4385821a1ea4b2f8781120a2154228845311f2227c47f88ad107a36844ea8c7317de0e148514da18d6604343d4965f0f02241442a845105e2240443b83c91b4230ac82d82f3167136863c0890510aa114c22880eb11fe22b441e810d0f5247845e887512cca232c18e83811c5255940d88da0a3c31e04482885508a6114447c889f11fe22b441e888f0aa2428c48a838581d61d44b3287730eea5594264825d0b5e0e140f3805123c1416e35d8287081a0b2405a81c10baa4dcc237905aadb7597c1f984032a462e945c98bd117661aec143875109c61acc3be890111fe23e445c8877115a227c94596650ee61dd48518bd7179218f42d28183255e1cb48b6956f0c21460608687a9230227644ea8c73188e2fbc35983b70ea21df448088ff120a21dc44788ad10aa58143ba84c90b5e5a1c202845308a203acb46c25d2b095a1e31e86b30aa227544ec833f1696290c63c84790ca64dccae1856d01d253da8c0c10d0f520bbc3c088ff120a22b442a918117fe27cc4fb83b70ea2581422984510eea1324075825d2b7316bcac25181821a1ea41778781120a215447c889f11fe22b419f86b323020654b1288a304ea56e461589af1672154471690a2ab73176434b868f076e581422892e98c7a0bc43875181821a1ea4177878111f2227c205832f2b7259ba177c10d0f524ba4202840b065e04343d486b30efa23fc47c888f115a227c17796252646228ca168b7316721a3c34b869f0aa25814b43863d0bb21c3cb4681270ada11bc23c918116f10bbe0c190a305dd20761fc841506422072b6bd1432d2959fe190967eada71b7431a52a7881e4a9ab67c16929c55ad634184e3231230aab50d53915495a56340871f07b559fe2a7881c9dc7070477150058bba4012b3ec5c724b9594e2639584ac9b106c5ff561d883630aaadcc18321462c1a451c32f114556de23c95b8aa47100c2028b24a95f18f4735c46f0c2135ce6b98e6aa7e708249e553db82c615aa176c051009a0bb2974c403080a2ecc5ad8d03ac5a5a12184c4792da5043608687aa85df0fcc201840517a22dccb1692e8821b0434184841705dd29568f69112934f138434242ef87f209fc3c088f922860f6c19483270e425b44a9c88ff111e240417789a71a062dc452a931f8d6a38b2681c8b90ec61de41478d0319461ab484fd18308f2194c2b4856d0c0e16bc9f981289a072f3c9a78d02934f09fc1fc878111f2450c8c48c2885df269c3b183f90f0223e48a188ff115a240441685510ef209fca9c96d107b6060c38f831b213e1e9ca9d86bf263e1a1435a86ad0d662b640f696c703be) (q (ReplayFast.packedGroup 6 0x1d2c1de831f07ea1a04a3d964b908e2434a3e53d3a36e592c48546818d024f4ab39c1e103ba02a406a512bac0644aab35d0d52192159c7ba56698d6a101496855a9832a56a2b33c59f0b3a15742565165859607f48b2564da9de076ab19c263061d58be2f684e72d91582632195b985f6468aa9fc7610f454ffe04493feaa47169c85e54af885e1e863b187a0a94f1d8c2179236a8e3196c38754638aa2252a9f4c761238d19fe1db867ea73b101433f535189a61222333c42f0ccd418e084815920c54d06991909ea6770a1cb04532391da4c863a89462a63f0cb409983c506d94ba636d8634a5170becb39527b89aa12228f1c2fb0d8e1baa899c049008e1862110c2212d3d433621691e0a18b07940e350c3885a47e285bc63d26bd427e3a89340a02710141774f7380ea00da735c54f2d55368619692a68e071e0447c91432da10bbe35a911305e609dc990890083e717b436584e70d09043617783f9021a1ea43c088f9228607cc381953917a1349e8c1847928e11c0e08687a903e63294177833f0d6629741fc878111f2450c47f888f120222e420b827f2da20f6c390831b064e0ca438191e316e51c0e19f828f0d76103c801909f1a0907ce38181f305de04343d48d2707f21e0447c855122865b441fc878111f2450ca9c83f9131e2c9420b827f263d349e1fc878111f2450c69395391765349e1fc878111f21acc693841711f2227c85184e30d7615448a1953911f2450cb4a88ff115a24044c6899104fe0f6c342871b0d7e1b343698bdb176e1d9c2a0962f179223d431e8f73046648d2693d1432d41294e2f6935093b31ae438791330c251c0e4ec833f03e60bbc1fc810d0f521e0447c855122861c0c4fb8b5b082e09fc98f96d08e070cfc2a882ef07f21e0447c889f120221dc08687a90d66138c85181831a4e07b452987450e06105c6d04e2d8b4e23d4a5785688e071ae429687031cd6570a6d0c8f922865a543a286b9065a23fc4478901104a38b413d83db0d0a1c6c35f8da1075e5af410482f3054138b635c827f0d0a1afc3668b7d0cb654fc3874a53882e1acc1fc878111fe223c2a88915120a21544808877117238b49a6918308f2294c328825926e6570c2b6856912ca03a42d794f69c5b0fe43c088f9113e428c359855116f229a413d8e2c9a4f0fe43c088f9113e428c35985511522252420b91e293b304343d482ef07f21e0447f888f0aa207cc19686bb081e400c147833f06ea245447c890510aa450c4568901105a22e44ec8d2713ee32ac20b827f2da21ab41ed871b064e58cc31e8641195e1b543b39235046617647b9c63d120a215447f888f120220b46d0870f0ede0bc42b5845505ce3b8e06f8b1a9a4f0fe43c088f90aa2227c27190a30bb207b41fc878111fe223c08687a90baa3b8c2d384170d660fe43c088f922862404b4a8d271ee5400e11394172d764d2a7b9ca6b14ce33e413f86850d9a1b4c686962f19953b8e2b59003219a03b458d4d278d761e0447f888f120221dc45c918308f24a2c6dd85690d2e1c6c3b78da093b30bbc1fc810d0f521e0447c8551113e23fc44783d315b610dc85184170bba17648008d27218507ce08687a903e60bbc1fc878111f215448a1894b2a722e4a0f9c10d0f520bbc19f89d903e536ee44785eb230611e4472876b0ad13686482885511fe22b422892e90ee5294e2a8934d230611e49b9856905321dbc228494b87f2252a0f9c3f90f0223e444f91430aa2105cb6181f3135e2ffc59c86b323c52766207828f067e04343d482ef07f21e0447c89d903da15448a1889f11fe223c480887707a610cc20b90012d8607cc2ea8bff218a1accb5a85af14a6349e0768b1b0ada3dcc2798ee293b315441fc8ab9129710540f947cd885207b40ca96c68cff106c98445ad8e620cd42149333033a49a40cd91a887231da493d4385832a10e2177c10d0f520bbc1c28391188e32945d9966b08061e0447f88ad2cca32745d984030f02241442a88f9113e0cd42d6867f08261f34b748ada8cff4c245ad45ada55e060c33f4391870a0bbc08687a90d661df447f890510aa0e446398bd1080622b4b33966519e616b42098d272dd22c1a3b6c17123d116b6b3384510b5a0bcc5b945ad850e10348c58b06872304343d486b30efa241442a88f9113e23fc4568839111e0e141778391174a100c1de966518d6428c0c185ad08265ba456545ad877a27642a8891508a6114407582f305ee2d2c2d686bb0eea1ddc2b4871b0c7a11bc23c834f18f2082430a4391870a0bbc359877d11fe22b447c889f2146060c19a92af021a1ea43b6841307e20a24145839104ea548c2a8888f1202209417982a50baa17742ec894b075e0ef4221966923322f242d3856909e6404a4a5c5d90bba1754359877d11fe22b447c889f2146060c1c886970d1e104c08687a92a4615444828855111e2404412966512965b1c5e48a4b216e5a6cb4c494b8d2e1a3c55289491296251c57f9275216e1da493c8b0d29d6481c9ce859b294e1c3c0b8915c8723104c08687a9164a259c4b18a91077a0e44b328b6c8edb0cd4359877d11f2227c8518183255e548c482885511fe22b43b683350d661df447c889f2146060c95795230aa2241442a9309077a263c8f1476da146060c59283bd08a659940f28b6d1522053421481dc8723) (ReplayFast.packedGroup 6 0x7b44e49775139231f45a38beb03c631ec36386a716392d1e217955083c7272463e94a717d6078c6288541168e310a0f1c1e318ce310c6378ba18b8e4a4a5a3c5e70b4a272e899909e9393078c633875518ba5aac637451d8eaa5b921d5c5c92525078e1d58c7d03c631bc2e58c5d093b15448914401863a238a0f1c1e318fa0eaeba9977283c7310c0f18beb2ede08ee3ab841d0475078e0f18c5086730bec22a43378f2a47f448541e383c6104c7998c7d2ede310c3a5823ba3aa1e420f1c14d1392272c11d83ab238a128c19c833703c508ee0a687691392272c2008265047646643a083390b46128c0f1c037019e064c0f14401939627240a688a704860cdc10184010b3a12742d9976c893b1da40a68337074e05fc4e489cb03c203342d9809088031da40a683a7075e272c4e48f3318fa1274bb681e1019a02440bf83c50b3e2e843a5873908025b9428e8b47121e1aec35e88af18f658ec63a576d8ed205341d3817b2ed95df63ba977b91da5de688a96e4aeef127429157738f121d84bb987a32eeb043462e4b1d88362c72bb9d76f082610bc5f58c4318f61aa458ed63d05f61d441db94792c16115c31e8b1d168d5dc61d8960aaedf5dbc3638c7aaedf1b44ba98c7caedb07ac04855bb8a4e13a4abc520b849a482a9d0c0f52b764e8406b576ba12e3dac2b39084aed3403480c85671eb95d9e82d8bc0a6e31114856412d82ca042c09652ef8b22148a43cd18308f221e282dc10d26e20fcc1ba83c9076e0e1c720905b25de2e9282dc3b71c820fcc977840d076e2c940d881c5038606f47ea8ee11ee23ffc82d8bb2aea316942b39750a6e304341ba83c9076e429c2018387174a0dd41e483b70ea204348538e4117a21014592828717664dc494b57658f6a1ffc0c456bdad7a4da2b71c7bd2dc5483e2ab85c7241d584e31e92d3ac72489c976521f89821314ae1509da43e540276dc5c70e290e1e1ba83d308665d0c1908b570ea210541db83f914aa4494b87883b10a623bc1c3838106fe114c228960502b603ac127863d09925d9437097691db60f24bb389610f8a588cb8e92d29db742747b781bf03523b6cb098fd2aecf290cbb3576982121f22bb3d62319d15d96b3187ab215a431c20783c8a24b0fe48924a5594aa4932bb1c4e30d095d862ab881cae1f427c4779125908a1eec8929188a7934f2422955438be65c3aa38c6b928e116b634d85aca6b71ac49ad542180aa5082100c2012a855d7e8ae809100aa148aba3c6412e8e4ac2a27d44f25615d760b087c8ae3b0c84b8e9256a5d31d7c974575b8a162b7abaac08d2ea959b6944966caeb3223c4568e2caeaf196c30a5755810a152ab10d2ed2916588242dc85b0f6d5d4e3d49472aea313dcba7c52d0bcd5d360ac93dd82124f72ba5c27f07b5475e35491d6a8c716742669666a58f0fe4963878096af518c20a83f916ad5cde3b29736ae9313243055747a89e5ceaba2d2270ef95d0e1fc92fc8a4b1b6429254718daa51c29dfc8ef11da1eec88a93bea67f1b6499f522382be488a1c3c051009e0e1a4d3c6b3134d5d0635d9254ae7f1b44b93c27f0d09592eb938846a28322b4b2547978f2e172c8a0573da78a5a3c2758526ae771abc30255fd876e0e0297ec7512bf904b697e812cae73190c47457378952168a3cbc6cf0b961e5aafec321084657f2b9ac68d0d2a1c3215ac2a7056a1a820a4c19102920772191c5f1064620c2b99c48b0b155cc6a28864b11ea3272a2bc28728ad5cbe0b68152ae5b1eec8e583d70f015cae143830e84431ae43a28220ae47154433c52a9a32e4bb245ad621116a4aa2012c0252e455ca635d870cae271f041ed570b8daa5c2a33cd7130ce619e4a26d44d0ef95a9e31e82332d4d581e3619606ad4b1b6c3af96a4ae4f20e41a757258d4e1df2b91c07702695c86137916aa63b17ac98e92ecae3f128c2365381a70223fab8ec237108e20f41bf571ba52e465c8d2570b8d725c2aae4c6c32b915c6613f9708adf709ec1ff96fb23da0f6ab44c4e12d115c5e1338246ae2b08dc2a9571391c6239448588ff277d5c463218622ae1f17d43328ea0ada71d9cb694e2d8a9e38b2b86c42527a31b4413f93d0ae17196c38657098da61384467545f89ce517ab83c69705915c1635c8610ae071aec16353bfa77e1df2a3ed115228651f296ad35f25aa521ab80c6bb05915b262f696c8adff0ffc13d86b524c5472e45087bb23965972b7ed17f038d5bee1ff92a0a2570ff489556f981be079ab7bd0d521b21dbc853534d8d5e4d32b7ac4312a7d5bce3679668ade30ef43a58400a2674acc94b4221a2660882996c27705e64cb2b77c74b2dc95bb6023804506e15bae8e6939ca69b0ebc23c88a9111e4d348c182090ede0da4093856eac7f05b4b1f56e98f12340ab73c4a90eca1b7496056e5883e5a82b71c903252d580636a9600adc31d9499e48d18bda1b3411b88d0a6e3154447f88f911ca227c18d93712145400e35e9002adbf196c9af56018cb6580430856dd86520c9cb6dc7ad101e085ab5ec385255d5aee2458627846e189ab5ac5cb24b9587e3678790abfb57f4b0f4b5796ae1e02b55c5c925c94bc62e492f10b7d5a863688790ad3f23e488a8d62ad331d9c91a568784c2090ab3ac6c30d4e4b42a26d44d11f11006200911aa283450490746818832))))) (q (q (q (ReplayFast.packedGroup 6 0x5e9c52e928086c3216c35692ed120221dcadb852d2f2e04342f3885b25ee5e5c086847909fa1ab43a2872b0e4a07c40db81ed06c2166c8bd90f30a12035cad2436189fa56b496a8cf285cf5eacbcb8adb2f2e5eac64a972d188e2d5c4f989f710b61c94976890111fe23e4482882d112a22b48a1885506c2104c1fc827f0c9a0f6c65887210e360ca436a9199193a169c47a96650c7a194432983c10c6e18d4119848b0b1604e43fa91df05f2115406f82e6a333216cbcb97ab25da23e48a1972d188e0d841fc841304fe0f6c38d86ad11fe22b448085eb25823224a2f8ca486c3216cbcb97ab192a4bb4b968c4716ae2ffc39687252e620d848cc5731993a153c3a785a7120223fc45c8895115a5cc447a9665196218f41d786d50c6a5ccc8b757abae5a216cbd78c3b159e5eacb118bf2af571b6c333572daf2e5eac56d97b12f2e5eac64a885b0e5210a45ff963d076e4bb4658944d11f21b545ad889f2e5a3292bd8d1e12f565e5c56d57abaf565ebe36d97970e4a5eb6086879eaf57504cbd4c42d159d5e9e2d7877502c615babcbd79710b55e9620f91baaf471d2cb72890b0f764a5c56957a1980a5d0c62652f78b4e4bda89fc72b227e15049b3579f87f2106496852f788f24a5c96692f6a72b10749ca9604af3b1b0c3a5890111fe23e445788ad222a1ba43b984411ac55146a28979ba44e4a5ab79c41d2de55cce09b9732af331d2cbbc5797883e5e5636892a8af27242c3dd9297187d4aa63a592a90f215e4621395c8aef35de447c578fa35e2b72bc6caed0b922baabc5c6d90a415dfe457977eaf13194c12b9638854b03bc07482a4af0f07b40ef52e7876e5132604d74318114b76358913a894f1eec97644a389461482057c6bb2c4a1c9c39486d5015e102442d87252c524b9c10484a725ba1812637d1970f291a0e3418c6eaf0b1074bc0d1b703c54d9eb9b84a925c64e240a591bca23b44743de9366ae5b1aecb1291630306137cb2e545f84fe517ab75c7252d5d4976951925cad5f1ea48ec56ab8cd61c4ab53c55108f215b2a7ec72b0e4a168a9c3c10902b24e1aa45c3f903c54ebe3a996e4a7371d54b55513f8dba1d143958725290e12a42d99389227d4c6e0869150a5ab1544a4d52298aae526a414c27f07f20bec92f882905d5310e62192968d4b48a48c1464d85f61b1c35285eb07f2105c13f925f120223e4482882d115e1a148a1885523264e6c8f1928b2da2114422a825301c6140432693b502ce4c6a672c5eb28be240497643098aa20c2265bd1152385216e3a2872510b632dc6098751076e106c96a8ce9275e316c190912507f25c7441d88ef19ca0dfcb539604a75f1d1442d93aea89b5bac8894cb78e8a216c65b8c5b275f4b5467490cd15dd4b5620f86d10e964b54a264cb7a5aa216c3a28cb719d24e762128cdd87f24eba65bc85b0e8a09fc96a8cdd15de3ccc2178cb70efa23e4b17941319c91f061fc87c12da14b563a2885b0d66323a636c8ff115a2404462874d0e5a1c9431296af0ee5216e63688f9222a5bbc42d52c18e564b5289fc63b0c6a4b0411e866e99070fe489f4c6da73a216c94b874b29161d143958c6d25ca4b642e48ad529fa320c64b814d2e6d31b642d874b0e8a5cb4636539da52e1d149ce9625032a2b529cec745252e444c5aa52c583065dba42dd48b10b6471608692dea0130fe43c04d058dba402242dc74510b630c48e292c5076e32ac94b88ff120a22b442a909f2cca169467c8b0d0e8a1cac392859f273a0754b128b7890b74b143a2810d161a10a463c83f904fe1d1458692c508262994534948b0c365e0435992972e2623fc47c87210e3e1c6c1938329111e22b48a197092da2332c68284e3030e233c3638d0f03da15042f385a50eea1dc42b483bf09861964238885aaf031d14655576fadc6428a962c745161a522c3a292c50daa1b746659781238a31e4bb7814d19f2153c3a28d0f0d4e3414bc1c5c729355e069628697268d4b168f08745238a31e4bb7814d25895dbe392916f06c30d8420b810d2edd4b163a28cf90b4e31e48e2948b0e4a050408692c5082e4382b5dc6ff0d41522eb5d874b2dca242c3dd92970e8a522c620972dadca242c3dd929707f25c34b968c9ea9175aec3a596e512161eec94b86d1083e59a4a45874515aa1d1494b872d2b525af45aa56bba9161d14b5d8c7907f209fc68686cd0bda1e044808d0519561accbb156bba9161d14686874d2f06240446297810b4a169c67c8b0d0d9a1cac39288df0b365aec61857818e8a522cbc188ff115a427c618948b0e8a5e02bc1d29719555e06ad48b0caeff111c374548b8f120434a4556098d9a5822a45c7250e8a5dfcbc0948b15660edcb2791d91615522e39287452efe5e04366976d23b25824a455781985a2c245ab976d03c55dfebbf8b4716115dfe39287a323b22d1c2158b0b158a5dd6353864307f231f43bf5773876e58d4229576f87f2431aaffc74d0d4e190ca4b548b98ee2d5c61745538d4e154ca45877c8f1f1b3c2e5878e8b7f1724aff85beaedb10b43d154fd98822d5c5fc51c598622d5c63c512399ce19046754c7d920222bcad94c7b8f120432637c29309f52b1e36f852083c7078c5634c67899e12ba62ec2fb23ad314607f8318988746848f14beb877a114258ec4db29f927261de877283c7) (ReplayFast.packedGroup 6 0x5abc8e28b0e852718d442d81f909f202bcbcb87252d5e043496f82930add18d60fc80af2f2e04345a3456f8e9e169c47a9483213e190461944f9815e18d4ba984f903f25e5c42d87250cfe1a943a286ad021a5eb494786bf235615ba3a2c6a50cfe18d4057975309f207e4bcb885b0d5a043417d928f0adf1d145f68c0b0ade30a23a2cb572c42078a352c0af2f5e07e233fc85b25da240445780af0c6a5d4c27c81f92f2e1c94086963b25be5db455b9621161d18d639280af2d5e13e40fc867f0d4a18d4610467f8cfe1a9642d81f928a213e4b1e8bf48cff02bc33f842d15f919fe27c81f9015e5e5c42d9685021a4c341f9925f1202241445788552c76308433f8b6a8c6b2d5c63445ab95862d5c55844f983f25e5c08684f910b61ab40578635085e10ac39285ab0d4a339413f91d915911a962d580af0c6a10bc352975316091a960578635085e2bda2d5c4f90da616aa326c051241513e60fc8635015e10bc27c97970e4a04348a88ade89f307e405797970e4a5d4c086915109f22b9a2d5c5ab10b518d60fc9797021a1c943d180ae8b1731249078c56894f0fe4b8742a38c8223a20fcc4a703f231640fc885b0d5a02bc39283f90efe0a8cb578ce085472404457963b10b507e60fc885b094e162c36982a318be16ae32595b88b171ab42b7c5eb07f21dfca2f890083f3129c057885b0e4a07e455f8c492d5e3ccc62f963d17c507e6057885b0e4a15bc8a887a903f224b4495864d15e507e679986ad07f2588c3bf81f9182d15be4fd89ff2d5e193465d44a7894e13e642d81f925d9129e05782a3219a2bca151d6eb015d07e63258c7c815f5e5c1518c952266216cbcb82a30d5a28e451a80af067e129c66d874f0ade1dc43b985a9252e240447c88b9113e5cec301978908e62bd467193a509c64c742e181f90226581460c95a918c20fe40c387b12dba1f0c05b82ee894f216cbcb82a30d5a02bc2f59605252e306448088f9118a129c65e84e108be5c64b848b6718c209d4204918b15e9129e05782a32f2e1cac39284f919da1d343b885a50b36122c253456f8e9e16ac3b844f9af2e0a8c51d8a37258244fc3a88c18894f1b34311445f8bd64b721b0c5af27b61dda173c41307490a8e15180af2f2e216c97689011172460c56d42a385ce0a8cbcb83612b522ffa1b0c0af06f2216a173c2a3015e5e5c42d82e706c20de6bcd918286c30fe462342e790b61ab405797970e561a941738bff195e1dfc3a688ff115a23d43b896cb19390a8e42d8293015e5812149c4a711dd04e6363864d009a20a2057c85b0c965e5c0578cb10c823444677863d25ee33fc9af836119a102bebcb833f10b6331c94082e7142e28dc27186ad0bd64bb448088b902722e8466d8af50ade0a4ca2f913b18c22d9c0cd80ae85275e5c19f885b198e4a041738a17027217ac35692ed0e8a240209cc85b05261804bcb8cc725020b9c23992ed120a215447c889f11fe22b444a8901104a21dc19f8a17147228d427187250daa18f431a848b0d5a194c3258cbd26be336c3a793a5263a170c089818306f213e41518c61030e0f5c1ec81390ede4f22151d62516ce09dc17982a286f3331c42d979725020b9c27192ed11f2227c19f8a170c7a4d7c66d93a50b861d3c98e811315ea0a4c239890510aa23fc4568895147228d439286d50c6a122c3298651012e04e43b785ab06f23064190838386465d921bcc097022628e451a95a918c20c9c1eb83d90f5a114417c87b882735e5c57a874f147228d439687250b161dd409b837902ba0ebc60c8139074e1fc421487b1064e3182149ccc710b65e5c94082e725da23e447f88ad112a240443b88b9067e285c51c8a3509c61c9436a863d0c6a122c35686530c9619442f586072b8613ec074838308be0a4c65e935f19b61d3c2c5877502ba4822149ccc710b65e5c94082e725da23e444f84e3067e17ac31e86530d5a1b5450b89011172181c43b95c309f6117c2de852d1742141c66d89a715ea0a4c2b795d716cd117e51c8a35274a15642ad8cdb26be32f4b84828103ee0a4cb6d438390b61ab4663979725020b9c976890110ee138c27d95c301d223fc41e833f142e28e451a87250daa18f431a848b246a08cc329864b0ca21cac2d2876f0ed6117c39093a519b6182c0af83831832237c57a445f8d5a4bb4480887709c613ecae180e91172181c47c889f0bd6117c2de85c3263a025c08981f90f6e1ecc40b8885042e4b5429c4a178d5a194c328863d0bd6154423c929725ee5dbc48088ff11f222e443b888f113e4dec6dd95c326e65a9c2b4891511e6044c074809702ca46640948a4b0fd24d7c3e98a1701724b5628382932d114a0632986410ca20cfc6578a7514e233b48ccc4790aa21ab494b976f120223fc45c8877111e36ecae193732d4e15a408980e902ca4a02663c85b0c825e5c684919905ce18f4bcb885b198e4d7c97b8cf2998f4664173979706c2331a8ccd79719c545ee1fc8c608adf5e5c51b87250c7a48d413186d526fa18d442d86ad0bd64d7c2508cbd09ce43cc048830d0add43ce39587250b6a050c2cf474589ce1d14a2f8c608e8b58942b7d13b16cd155607a963286c3216c35692ed120221dcadb84e108f213ec07488b926f600fc8c186530ca223fc456888f2f2e0cfc1b085a50ad215bc38c85510aaa)) (q (ReplayFast.packedGroup 6 0x17cc2fc971d081e334453ad4b51b9e29c634886890e1a17943874a69808e1a6c34482c9044603f40484a658bea17dc2c984ae8ca317d42fc91db2f725464398873f0be61ca49e7971d27220db408a963f2aaa4c3405942e78bea17e48ed420b8c7a4aec173820b0d121a44be142e7a9a6082c2f9863d05ce5e5ca6742e78be6082c2fa92bb0c7a534cbdc8d0d0c92191c398873f0b4a05cc3288a69240a0c345bc8405114e0b9c5324a698be61a4434484d92f2e1c2a532c5f50be6343436682f114d229945bc830f0d6a444c13b80db2f7a24041e083bd104a20b43e282a12462205ca95465185e217d42f98d0d0e9a29a453292bb0e621cfc185826316f20e9435a840522260bbc13b86cd0826240447f8783104a20b445680e5054248c43ba911f2a560f049d4420ba9a6546495d83750e621cfc2fa86ad2f9a0bc43208a7114ea194432997c52db60fcc3bf8901120a209442a94cd0616098cbe783a505de09dc20982a12f7e1154300820b0ede0f0407287c5103e08e46fb960d1bfd53362fa8641257618f4a6997d12f9a5464bdc97c50d221a24be3870b2e765334081816d2b1d5b6e39f85f30bea1ca41b596db077a100c71557c58bea5f4434886990e7e17cc34485f92e3a09a411597c507f256fc0f157c58bea5f147305731aa321cc439f830b056e229cb9883a4af9b5f3495d57d18c8229cabe6c63d0d121a44be3870ca9a718f495d86910d1217d4a69870d2f8a5f32921c40724855f3e3208b7caf9b18f434492bb0d22534cbe1c70d0be65e5aa69d7cb29a617d4be192bb0c7a1a24348870b04de5f3cbe68e60af9f5c746f586011d02134ca5f57cda57618f434486910e161cfc2f985f50e520fcc20196db078a5bb490d54d3a57618f434486912f961c2c13785f30bea17e468694d31d1618841218e04a9a717cc5358a67020609bc398873f0e6e17d439484cd240a47fca69927eaf9717ccbe39796af9317cc5358a670d221a6439f868907f256fc63c57bd8be6299c17892bb061a2de48898405120a215422884172f795f1e2fa97c5821a5f02be1c64114ed5f063208cecaf7f494c92f57bd98f216b458657bbab7a0fbabdcc5f50bf2476c9eb57b783b210daa6dd4db1b695cc6398869b0e7e1a24163979b06160ea421b9731028e0764059579b8d361a24163830b114d5d16ba28602a5774aec3d5979aaf6b0c7c1fe834eaf6735ac2b38e10acc34aecb308ea0af6337ac71282991a795ebe6f58e430696360abd5c267114d5e9e2f985f50112021c334579d821a33b2bcdd6612a855e5e0868ce8af1352fc73f577fa96a373ab30c64b0be617d4b30575999b632f42e38ce2ae771cfc394836f0be617d47508deb1c86360c1a596daae6756fc21b57318e621cfc2fa85f904860e949868436ae5b0b240d9951daa3a37046de84471b715c762f985f905625c4e134822aae1f390c2248dd0a5775c3ca8d85f31a1e17d495d8d10ae1f17cc2fa8664aa370434677509d9b8a34c46d580e502c24272a5bc11d2a354aee3208ea08c4b1d3432092bb0c4938be08694b69b8738bc707844d1b8557ee36e84a92bf55bae3b4842b0f455b7626d91aaadb72f5c3208bdaadaf1a3c34b870cad972c4c3218b10ad6f0a2c0ce9332acdb03fc903520189b248029e1d3c311fd592e35391acabb71a1caed55b989ae566a9c0d3810efd56961fc877eaa530d7c1e354898d66190ca449296936b016c02a952913b656e4ad289b4ac933d1c28590faaa5351dc0f1952913a61694aff55b99376174c2915529ab72276c3d49528ab7326d402a805b24b626ecad2d1af1389563631e9704aaa7442488085051e9954a602a805b24b626ec02c96af28ee51cc3b181e313822654a41c491046e41328d3c6cf234d51de36d875f26f9517603b807b0b6d514e26784d90a413b9e35386c30e963b9ca29843b087a51e2a29cee70d4e1b0c3a58d6328a65dfc4874ee78d4e5e743bf4edf808e554a762cec51dce3b7c1c682650481514613b86b5083e1b442719113120223e434291150e2f1c5cb5053db8eae107492453c980ae016c2d15331821a2bca14fc29f0171465604a9476a327112c22290c6918f0454998484180b656323dfc6d3064210543ae823711d2230446388450f7e210492b919523254f060ea952e914b229447453ad883251729d2c5572d6d36ee3668dbaa4c70ffc13d9262a61b0e940ea83a8a60f133425752dd863e5c4a474c75911d14b562978c42a58308fcafd52818eb65c72922c55111c946c63bf890111f25b5ca2f471f8bd61ab48d8925e8e3b1c7438b871f0f0946ae2fa85f30cd5118e3598462996f32dc47c5199a52e489c9bd490784f60ffc20c8906a31f1a9c3bf513f8d5e1dfa31dc63b0c6e119c2554dbb8842495c11b924505d1339618f935707fa592a668c26d0455331e19d828907e1292e1b58a1784ca4eb24ffc0af06e20db4135930691a309dc17988d093f70a6468e48e98d96463a44ac55727810b9620190a685bb0b9416e485b8836582a414c0a3006d1ede390871907f25c323a2c0af008e01141b746a5832a228a33fc0af0102011c022807f2c9118d65558b57157915be5608b57155d13e63af86db25d259b431b42938d725d620fcc6bd2a5102be392885b2f2e02bc27c81f905261d3c2d392ed11fe22b43b894830c82) (q (ReplayFast.packedGroup 6 0x1a2472e950314d205dc6c08567260a45ea534ca69078d4aee10585f50c7d29a6344869b2a061a44048830d2bae29a41624991a54a082c95d81772a520f1c72e85f90be608ac4c852bba54a17e42fa820b048a380c74c8e7f1c5f3604688c567257529de6308387183118fe4d8823714ed0676952819d0f563a820cec5f90be60674135822b29660d7402385f51a2238bc73083f92f9218fc53b930503c534462f985f51a221904687419d8f560672a27d4c31ac950767508e810c0237aa0cec19d0bea082c2fc826f048a4a942f98ea11d0237ac70286011a1a08dc61849dba9b6373a0ced2a50be63a847408deb1c4a180417d8d0e8337066c0ce91a893230fcc34d8689080a0fe4a2789db283a2644165544f8d361cfc34483ef034e534a9dbd7b31c394c1634d873f2f754aee676823718314a962fa820b04e617cc9cc866aa3572ffc64a8b57188d3dce262853a9c2b137432849678d221a243868711265e09ccb6e465184e246aa2d6c5f30bf25c4a240c7bb24bd082e240865104164aec4b385ac94d7100c1fc8ba492cf0ebc2f985f514d609cca70866b2dba4edc03d899129421a4434489670e2129ae39886910e7a1a242fa85f714d6023c137870f0e1a04342ef8541095a166cbac8e9e94d705dc34d873f276e0f4472e83f91322276c0d383ee9323010c34d873f22fa0fbca0e80c1026246a22d6c5ad13220fcc1058651075e259c75049918902010c10592bb0d221cfc2f986890bf21ca472e840307f210144c8837127221c343878e210bca112c6e749918d221a6439f8689174a2644adf8b248b5b12040e285ac92cf17cc2fa92a48b5b1944240820b257609cc1d786910e7e17cc34485f50bf21ca4a7096dd06e208249c88711021a33a4a278cec8903194434d85f30d1217d42fc85ad12ce0f0c535836304560d741648f73090238527b9c5f90be619442d68967078629ac115835d04120ebc10585f51cba0fe4be4944f03c538562f985f50cd65b74a8284dd1c2929ae32885ad12ce0f0c10585f30bea29ac7b993b7260a19acb6e84d7296953166968e4b09e6394aa5ac5f30bea50746ed8d2d1c96394c2798b5b0532382ca50d5051cc150761fc840516954c1669d8de91cba0a741fc8b4a9ee719442d6896704161cfc39483711ee617542fa8729260a507475053058be617d426a83671d413dce7b984878be617dc2434f7387e619441d785f30bea3dcc952c10d19d233b4a50925e9ee716b44b386510786082c70a96dd1d41385674a8d3d1d02296c7b94a6b8b5a259c34d8689081e0b2a52dd4c51b05259e328820b06ea1a6c34494b329c253a44b382cb058e09bc8f493b702fe05c46c08e991b324fac2b3978892cf104458b8e5c8b5b194410592bb0b5a022434d85f30d1217d4a7583671a76296c4b3830d2609259e34d89671145296e04385f30bf20a3c1158de9053a102c72e45ad94b6194410592bb0b5a0a3c90382f30d2217cc34485f50bf2388469182732f56334433584d109ae137401d80e51bda375425a84db1c2a384470e8051049a1c4470c845d02d21f0c08684f3254916b634d86890b5a011c91789628b5b16b4548820b0d3617cc34494b508125894165820914d656f2a27d44f2c7129ae9698a6aa96b1034a8954a1a5664ac27b9c4f3192929c668e8db9053236d252dd4b5051e194434d873f2a320fbc0cb81991ee6296c9038d1d1b820a6c6dc4a5b832e06647b9828f0ca24aec39f87292cda52845388a5b22a93dce2fc85f700fa3dcaa8cd4b5051e194495d869b0e7e102ca8c81a307e20e3ca50807d00ea5702a50c28f29415466328840b041653846e754b5aa321034a5a55c18e621cf439f87370e5206d493e80f32943481ca508a70aa33546439f869b034a0fbaa8cc73f0d360fbc328820b0d12373c52d94d38596259e4b389632b79296e2f985f5008e56f403d83668faf367c6d1844d1b3519463eb8a5b2a3a071432853a9821a2bd24fdc74d2b811946328873f0e521f5c52d935706de547434d8689058e1044a5a93a913f636e46ea8d6b08860d2c6e18429154952d64b185ad15214e960868b66a6af070ca8e49fb889a27ec6da4a5b8fae082c95d8a5b26ae373c3828dd0a6af534c2248e3f0e0a390a52dd4b5081a1cfc39892bb296a194415b979b074a104cbdc85f52e6210dc3a2898d14e6275c0a69357063e292442393a514b552d6bdc86512a321cc439f8729296a10443a2836f035204c40df80b30aaa5edc1d254b5a4725ee4328951904161a6c2f985f5081652d49999633061e4e3c04480fb01660454335960cac6709c48bf960da9722a92a5ad5190e621cfc1f195bd074a01f4b1947d78bea17e4a5a91db0fad563e0da836ea9a739743828e608faf52d4bdc80ff0ca2546410592bb0e621a4434c869b0e7e1a241d281cf29a61f5c21b830f2a0656fa3ebd7b9039e03fc0d187d7086d534e20981e50d361cfc040830b04e210dcade83ef114606d4a5c8783164952d695d86910d121774a5a54cd84ce090aa5ac5db0e214ea67038dd7053234a253ac25704b63752328c20b257619449e794c714e9194602395190e621a4434c873f0be61a242fc93a92f7209a411588a7074a19440a69732a7531cfc39493a906da082c34d85f30d1217e4a5a972d19a152d671f8e21088e39729d4c20b2576) (ReplayFast.packedGroup 6 0x37dc01e80510e1a20448a9824f090237140b08e791c1e111473282d71aa63a643e3888503ae4a1c95544818146384438688111c5e37dc8a99213090206ec6984481856e53fc0d28daa856f17cc2fc828f05324f346ef40a38e1a20447178df722a6484c7218d53014634c404a82b71b8a02e414785ad2342377a15bce431aa6028c69880950e1a20447178df722a601447079213007a05842408ddf049a5612051c26f01f6028c15b830e814717e42f993911bbe38bc6fb870d10221f94725834d2a0e0a3cb4780a31b56042c09481612cda371231fc10b0c7d390e38688111c5e37dc8a987e500aa482c6ef8e431b8a05848bd8043014246a408381c51c964a961a68128a2f700f47178df70e1a20448a9920b1bbe093470780511c8634c48bd8e4b24860a3c0d8909ca48703d4903520b80aa09bc38692130be617e402394b304564e4419f828f1a62003ca7f81591b5652dc6c74e438e1a20447178df71bbe390c69891a1837a392c8bdc29d2a0d390e0dc93c51c86392a8a9ce790be617e407780e301d203b47088d531a6237140dc9391278a392c6ef8e43851e541a717c265114d383e25a8e0e8e1b1fc43868e2f06011c363868d8f0fe2235471e8e7c9c1f17cc2fa917a8e1b383c3868e109c1f454c7328e0f01b6039c07580e11a6237146a980a1039e0342707cdf7049e454c7328e0f1bee014401e85f30bea46843e184b51c85468634d816102ca371473d81cf2a5e10c445183c8a2f70d9ca7d515382e2383c6fb82d52cee384274cc5f30bea1b8437286651cfd1c36740826f02e2383c6fb8051007a17d4473870d1cfe0f1caad82531cf605943e180db1d3239e4858c709062d3a6639f85f30bf21ca407680e91b8a34c49c891529c1f383c1c78e650e621a443d3841f033539ce07681e69c8726441b38e7e9c1f0dd43f88e0e9c7b15c42fa85f70af6161473d8c671ced38be1c983751c1f54246c74df580a2094c3e1470d8be617d425a89910e1a39fa4c8c4b5132212f46e1ca651ced368e39f87292e3a0db49e74d519aa239fc3b78e7b0bc63a026a8c5f30bea541474049b19b8a1794740470d84e21c14334463f82c204a2240c5ad051e02e2105c44d1c21067614e93928327064c8d4419b8336106c0ce41cb8dd246848c7419b841626b44d8819d08261a6c39f941107e2066c55c419d833a082c0e584811aa218fc730932f0be630c439f87290e1a18f4721925f120222e4b1c82092b1e597a6a8c20b039626b44d883f31b8518fe2408e610902082c2f981cb18625c747398deb1aa210ca240c20b0bea072c61a85f3186237d431e8da307e61ab492f8901115e18fc1788705090230da6b5cd6d089a35aa31fc69b0d12082c2f981cb186237d431e8da307e6497c48088b92c72082431f81c5058d18fe10585f3039630c46fa863d1b460fcc92f8901117258e4104819d0e7e1ca459c863f26b62e4c1b781b526ad18fe382863e9b4737d40e5863d041617d461a85f318624b4c1048da305e21c1461b86c1234537d610585f5039630d42f98c310c82082c0e585f3186237d41f9925f120222e4b1c82090386082c2f98c31033a1cfc39494b924562e4a6a8c40b081a35426fac20b039626b44d88e5d1b870fe49828bee9b47082c2f98c31033a1a6c39f86890e520b141b58b3924862e4a6a8cb39042a2e4a122c5f50bf2098c1224d0d8e8a2632386c6910d121c34b304117808a17e42fb80a9022e00da684c1d9024918febd390b08b7717d42fc82670489120636086e887c7584c38741cb8bea082c2fc8249039610cc6fa85f3046e3434b118e2e83971a6c39f85bb03960fbcb8e83e3046e17d42f98d0d0e7e1a6c1f7819d08164abc5ed8b7d076208546eb43e38e7e1a6c0e583ef07e616ec17885f50bf2082c124819d0be637bc1d8840b255e2c945ed8bd704ee1b3417484811055072e2fa85f9041609240ce863f1bde37d421c83e3039637cc2248db68c7f082c2fa863f046e29ccade45bb833a082c2fa8e990c7e08dc53985bb033610e46e18e0f294a0b5c6a845bb8bea08dc105819d0d361cfc1f884390b76381c1d886a517b516ee39f869b07de0fcc2fa85f3046e34340ce82d9059e0bcc5be962517b60ec46d18e3d0b76342274cc5f50bf2082c124819d076e37ba2ddc5bb0e3d38be11b81e29a231d6c36684212c8529a65348dc6833b0674105940f297d29a66db86211b9d264626184c91cf50c062fa85f929590a5e6988d370ace345a0cec2972f960c0414b819d254a082c34886890e1a59dc0bb8a5b0be617d4be08ce886030674952820b0d221a240bf899102fe1a443448300932359dc3864297833a4a9410586910d123a8414b817f060359dc2ef870e852f082c14b939913210a5e952820b0d361a242fa826b04de09946f48e211c060c0472e82c5052e2ce411b8b7c86034a941328e0300a209bc710826b1bd2092c73f8e99098201042f98a69038636042b38ce916ce08541808299025a34ec0d68db294d34a9474c8e7f0d361a24137826b058e4a9453481bf1b0129a695282651c06082c2fa8d1093234a9473f8e99098201040ce820b0bea17e41228e0300a2264414792bb14d238bc1e39529067e0d746c08de902ca159c9058a3701b60242717d2a5041617d40bb8e2e94d317d410585f9048a4a9470192bb0d36)))) (q (q (ReplayFast.packedGroup 6 0x17a427e851918ea34047448d991c0636cc6f4845d035a365c0fa8d810f4e39bc0cd878b0f1a3a8438488b702521f8c3f488690ff21eb440a8493013e0274008857f0b921a140c683d9106522de6c085f90be64e446f4834d297222dc72e4d019b8602846fa851901b6340417387310d221a6c39f85f51b3a36146d68d970c421e9c1f88da90cd2078a680c0a100aa010c8d480db1aee365c68080d09b2f07640684d778e7a1cfc6e24d018bf2370c2f993910faa028402a80432352041c6fa84fd0a3231d439f873105ce079403286910d361e9c0ee83f1033606b46808d771bf2378474587091b2e20543f481292a6a0d3471a88b71c9d365e004940d2bc9340602a8043014246a40838dc305ce17e42f9939100ba0194034800908ba34046b48e050e12365c3f18869092615e42ef8dfe9b2f0b9c2fc85f32722374c02a8043014246a408381292a6a0d346f788b71be53406004845d0bea1884a9e81e310d634042128ddc9a03002402085f30bea07d430087b1030e340263ac73f1b860b9c02e800900821a6c2f985f51c02379c6d88d971d0e3a7c0fa845d0c021884a9e8b091a0221ac0ec87b107e2061c63a47d589b61f526fac0a100aa010c8d4873d0e7e04dc6e24ddf9bbe04ea6f6c45d0925377e3fa886d0925370e07580ed1b8638626e2c1c10249370e2ec8e249b57039405393792ad5365608595249b2312e48ef4d8f897a477a6bace390892394a6a9c0f529811f265ec830129a9121e08587c88013121c0044d5184e647920d6c057035934c61268dec9a1305a40ad8d9497b3014c0288df897a700ac0a380d09363059c71d499181da5452453c6910d321484a7748298bea2f4c320864b17b11f6e08892228d6309cc8b544238846066a0c9c6b124c506460c881928fab17cc2fa870724390c061c983008e1b1ab48dc4669884a066a1b9c3731d1e141474345bb8d5a5d122aace970aaa15e42bd8d908aab3a142c28d94896b05bcab043738a12142c74142d98fb602e2005c50527b100260048d75036e371400581691cf61754740400b801235d40db8dc5038234c40d58dab0386392c00594e284170394ab241b980aa4cda0d6c1152351045e02a8116814717d42fb9306802b484ca7f400b851e0a7414d8ddf0b5a3842004c009014638c4093825b04ae38446d18dde801306b473c80a31c62058c0048d8f0212005469881b902521fa4005881501de454c7088df72f7209120dcc0a31c6217cc2fc833f06960d246ef8e4b057a08ba00ac0091b1e042402781ad1cf2028c7188163024e1a442f986890bf203a40058129067e0d2c1a48ddf1b460dcca63822f1c2237dc9eb8e7f29f61c3c147837b0dca23c461784ef05b20b3c38f400b8212013c73c80a31c62058c01e85f50bee1f8c3f487ef23be12d4a7d84b91cee12bc2b8813d06ea0dec2dd8df6801306b473c80a31c62058c01e80570372002c3f4820b0012354c02687c3102215546ef834b2a6a04a46d58107002a085c3348d31053a06c472546698bf217dc02188288aab028c71881630012354c00587e9024e1cfc3948555067e0db4094810b036236aa2aac0a3024e368c70885f306e60b5c6fb4009835a39e4105800b0fd206e402b80a31c62058c01e85f30bf2155470880091bbe011ca5b8dab021604a419f834906e6531c1178e4b1bee39fc14782bd1bea34c4909870c8013002c3f485551c2206b473c820b0372015c0518e3102c600f41a59535025236ac0048015296e1f0c02188111a620a6410b4555814638c40938da31bbe54d46d581d32ba5082e06d80e301d203b46a98d311b8a0284a1a400b835a39e440a800b01de454c70882e71bed002e0d68e790372028c7188163007a477c0288df70016023c453400b807a06b473c81b9014638c40b191df00a639dc0058007102a1f4c43781270bea17dc25684fd0a72082ca2080b91bbe34c46d181bb038a5472105c04d1aa601446fb828f0606155470841b9896a131425c8dc31cf506b605181270e7e1ca40d6836f1b463844718844d136106b60518e310372371410581ad1b56042c0518e3102c619a409487e9102a049c6d18ddf0bea17e4740870923b60c446fb828f272506e60518e311aa226446ef81ad1b56042c0518e3102c619a409487e90fa638440dc8d3105321c320dcce11014638c40dc87d4932306b46d5810b014638c40b1866902521fa43e981270be617e46d1822f1c220a3c3868d31057a1f562238e4a8e1b025c07380b88cd306b46d580a31c6219a40b18127007a1cc439e873f0e6e17cc2fa85f90bee1ca41a583491bbe392c0238da3045a531c935822f06e60af4708808f1cfe0a3c6fb8d3101ce0144a7f87d10f8e50044c88e7729ba49f20d6c1ad034a37120d6c0a31c62058c093870d01d6039406f8e111a62354c6d18043035a0154a5b8d671cfa363c71e93dc8e1b028c7188163007a17d42fc8449089a3a047258e110e125c740d691db1bbe34c46fb834b03ea0c4414787d50c9919a62f985f50496097c12d8e7f1c221c1c26d866881473a042ec80a28903025405c42b7858e1042051c1270e7a1cfc2fc85f71c5e37dc0518e11090237142228e6505ae354c02a870d056e010c07880a1006e342406842b78e1a12047178df70146384412780511c1e00f469882b721391c360518e111c5e) (ReplayFast.packedGroup 6 0x59a488c895705e234d620696a89a6710743ab972306360c7448c86d12cd251144a649c38eae25b44e18d2f863a5c8a690c757015e5d0c20e8d1f13861b44b9196690636253c20796ec9a3f02bc9274d1badc623ca68cc6b3254623ca68ac3af2f7d343620e8303222e4afa680d08509e63b5a673c6b90c29335627990b89993013c94e4c758d7218622e0c6b30b8129a6279959694cb1e34b184a61876e0ef44b44991931a0cb4686495b8d5a1ad44ad467f935a416c4d6867f070e0cbc4eb48e7a5661dda45bc1ed03b9229e89988f4912f11e489447b58d4e46ea334c4190cd11e36057832d2dd919a61fc87910bd3465c3c045b19252172c49b451981ee133428c854a8aff4f84a9a442381c656421ecc76322a10df69af81e2848b1abca3340a3814643b428290e88147142c28490e68033004400c80a30376361a0dcc00908de296a0d6d7431731062e3a593bf0ee5028e00c81c1003206bc05180190086004403280db001211bc39e873f0be617e4092818b035a35946a1810901c603846e48db909b24e443ea82451b6a276c6db81c51b820d3409493e12a5506b60dd8018814700640d681bb002201940048dcb1aca350c2b3810901c604ac6e487e329a2028c3f795371b8d06b600c804301b61cf439f8055031604940c892b48317010c2fc85f70371045e2b393ea8033006408b85d301d200446e485e31d29045e398873d0b3e0064008811703160df40d685db1b0d0df62ed8dca835b039c008806500d200242f985f50bb636e46e387d505ce11742be8a69092e326467a886908f2225c2d8418b822e006406e80e900221a4434c8dc91b26356474681ed1d1e148403480db035a4a6c6d7411780320374074801100d200242fa85f7014655e46e48d931ab23a347488e8f0af607b40d68daf022e35ec2b38cd48033004468e80191a66062c69a80e31a2a07b41be418b8bc2062a1bec0191a66004468e806906fa178c69e437d801211bc69c8d190e621cf42fa85f71a6e167c2bd95791a7606b468d8117052e33520d6c57b001217cc088922315f211e4568418ba9a2028a00ccd19003234e42c28d170212002422e80111a3a11bc2f485031a6a178414b93e6803300440db8d1c802301a400480e501be370c00894f91a2a1f541738d3b1a420f64699845d0c42006468c818b1a3604440d68497282a53620d6c3d91a66161469c418b80120f64699845d022e345c69c858500bb560446a401981ca00446e194f90faa34ec06f8d1505ce34841ec8d330c42017402a94b70031017600485f30bea011c0c58a60803300440728dc301be34541738d2129f21f5469d83d91a66188402a80090e621cf434d873f0be617d468d8019008a05b402e8d2d07de078c1ea8d2f03b255542cd920104d22c240c5c6011a3d017600880e51b86037c68a82e71a4253e43ea8d3b07b234cc31080090be617d4b8e8d1f0c0201740ec8b0880bb1cc4348869b0e7e17d469783f103c61e9c334401981ca004468d8dc301be34541738d2129f21f5469d83d91a66188402a80db00121cc4348869b0e7e17cc2fa90c52e3a347c300801914c2365c8d48d2f07e2078c58481470f4e108c6164019802203946e180df1a2a0b9c6908d1f03ea0024a7c87d51a76345c08583d91a66188422e805d00d2010404980190f6a217c3ff953d092e062c2e38d388023370c07680db002226440e2805501420b9c7298dfd035a15fc1be8d97114d15fe2fc85f3272237948be8d7b0f1a541a1bec0ed0022370c00485f90be64e446f2857f0c023a444c88055008602848d480db0e7a1cfc1be8124914f10fc734437d84e2010c398873d0bea17dc453957922ba05e42cf41ad81da004400485f91b8617cc9c88de50afe1804748899105ce37f402a8043014246a408381c500ca036c398869b0e7e17d440788150fd206b46c9942706fa0dd41bd8e691c72239ca6080d522a20fbc21941ad9ca6010c0d6457f81da17e46e185f3272200446f2899105ce37f402a8043014246a408381c51ca601942bf8e69116e203c40a87e906fa364c0d6c1ad254a35ea1bec06506fa509a45bc1f500ce036c10c878d851e03122bfcdc30afe09bc07685f90be64e440088de513220b9c6fe81f500aa010c05091a9020e019403380db0e7a1cfc6cb938f2982229c6c98125051e45ac10c8e8f099e203c74687ef0e1315ec09d457f802203b40e28d748023037c008857f1b861f5406d870904de42c46b047099ab6357c3b78d4a8aff037c008857f1aaa00246e187d51abe17e42f993911a8a180402180db0bea13643848d41048a351c3108a6323fe5ee46a5837b18591c2626c87090012037c008857f1aaa11746e187d51abe17e42f993911a8a1804021806901b61cc42fa805702e647fc0488d4b04c6351c3108cc90f16152cb5788711aba066c2e684968f1707d4033881f102e08e41da952a8e1300442bf86910d3214aa122c059048a47fcbdc45e980ca01a46ef457f8e621cf4051857f0ba6167a2bfc0df1b86004400487d51abe17e42f993911a8a1804266809f14ca356c6af80090afe159c0e08d3e8aff17cc2fa85412a1e339a1ecc519013d00460d780a101b6004406a409f8bea17dcad740119bea015402180a12352041c6e182e70faa17e42f9939100ba0194034806701b6002402087310d22)) (q (ReplayFast.packedGroup 6 0x34544c842d1842a064c4eb96231359085668f801a803b1d8cb57401b842a18f400d867f0326011c024801d13da185c30a89e10e4a1a1cbd6401d803600744f8864b042b007400d89f1042a0b3e63e93fc84873d3c87282e120ad006e12185730036064c08689fc8487007403e80430092020412182cf062e3402167c5730036007417d8a10848715cc00d801d14220bec03e801d01020c5c2b9801d00fa020c2a590928037006c12140218a16421a00dc6b704ee138433f8215003a006c2978407225e240448296cd10aa29b4a098413003f0ef4984401b80fa007404080210626020c2b9854b0036035410a8043059e0bd41698299003e3a9a167c6b704ee01f400e808100420c4c36980830ae6152c10a8045008e3d948128e17069a5a2491f424380420074167895c803f0114021801f008e3ac47608ed106960b6c16b8ec480430b4416f8413048601f4041801d0ae6152c33f801b01aa010c0108049282612b405184f31d52140c7524243882619fc2b9801f0042020404185090a0a0b84a098243095a412a16fc2cf003a1acc10a9619139e01f400e8081062e34d2168c01d059e1acc10a86d300fa020c2b9854b0cfe006c06a807f008a020416982df1dee355c1a592971e56240447c89a72e320c5c1e389cf1e4210ac1688f3085bf0b3c00e86b300fa020c2b9854b127e122c16d82df0a1e5c248ce450f803a01f404083171c2d122e00e86b30cfe0854b0c90c3139d0b4e00e86b30da601f404185730a9619fc00d80d5008e378c785893f252e240447c89a72e320b7c4e7842d205d0b3e354877d0a5e1aa436984e100fa020c00e85730a9619fc00d80d5042a007c040890111f221fc45786eb0dce18f4169850f1aae122cb8492e9059e090c78942d38a5e1aa4022801f008e020416d82d305ae5c246fd8e671af2378c120838d069638da33fc193003a29e42b98a150d4e4b544fa4573832600742b98a79042a4ff447c91432a72275c33f84132c160ec44d68429128d19fe2b98193003a29e410a93fd120222bcad988f9228654e44eb863d00fa020418b804700921bf453386170c2a28dc396868f0cfe0fc40d883e88dfb064c9fe88f9228654e44eb8901104a010c023927511ea258a2b9c6fd05f615ca47ac40d05851bf62b982f1003a010c02386fd05e6257416188f52256085237ec01d08361bf247ac40d139d1bf64d28f33127d15ce10a807d0102007418b819300fe0f442b983bd20ce04345194573842a4ff44828855120222bc353808100fe0f44201807d003a0c5c27e804500860124ad991e3098e15cc7af905d1d8e11642798161245915ce1de8215803a064c0238049131a261c35386c705f6246410a8f3312d2106c53087512c7a115ca3c8981129a18f48ba421592e6006c03e80d5003a261c17d8081062e064c4c680210106085479392df2132142c256908c842b064c0868978803b00742b9896d07f21bf43bf8979003a085447f88ad0326263447a975312f91bf600e86b312e115ce00e8215032626342b988ff115a58144b487a911b915ce00e91131a6e253210ac01d0c7a15cc4c08193131a19044c1899b123100760c9807f00fa020404183d1003a0ef420186fd0c7a15cc902821524be258c47c86bb228654e491d89d6944f155c2e146fd8326100c1de8a2714ce350437e4a278326100c1de925f11fe23e445691432c0a1dcca9c89ad0e9e275c52487cd128d1bf60c98a730e9a1dcc6a388ee8ae7011c0248ce6803b020403f83d10102020c00e85fb144e00741de804700921ea4860401d808e012400e8ce7003a0ef420180450086011c02487a92ea640ac8578e411dc23dc452089ed068a1d3c2798787217223fc45688e50ba6447c2b98908803b0ef404080830dfa1ea4ba9801d144f19ac50ec75f2d5d00760228f71009242bc03f801d0042011c0418d410c3216dc2578725217a48dc2b3944325ae287237ec04300921ae437d86fd13da42bc66a8ee0937f22b41de96be93371d7c36b801f010248d43338240842b011c14782f3042a48e48104997a0e63b5c14e902892af09fc6dd4953846e23a2051c0a31e6e3ce42818f348f1b1d2c1de977b0ee513c629691e28327107c4ab895303261a9c361874b1ac64b4448583f30f1a13c24abc9570325254e0c98953132e255eb4f929692a757240c9478d83261eec9fe471f8d4e4e72278c78d12e10bbe3dd918e832734cc6ac86b312ae011c0248cdd03260bbc35c86151a4225e44a986190c7a28b4203912f0e961b449688413084e31b44cd42ef99ba255c4a9819312ae289c20282770da235644ab925f0e3e240445c82ef09e244a44bc419399ba255c0398d1f12a6289c0c989be80e701cc00e801b0042088266ec045008e33740578d5b081244e26adcd590d66255c6af86d1083e356a6afc3f9137d33766ac86b3083e337435d8d5f07e6540c143840312d9357e368841f1ab21acc6adc74b25a129962078a649ab3255c4f04d558b9649726a0c6b91a41255e4ab8d41083e1d2cb50890b0f764a5c4cb4d4b883e17a4b504d478f761e026a0cd410f1a0fccbcc87809a83107c6a08d4591f244546a1c74b2d41350694b8781080625c269bc6bb247534cebcc929713e1348602380492ead270e11b93da92ff100c96849579a425d0c3ab841d138634cc4bf86d10806) (q (ReplayFast.packedGroup 6 0x4345b14d7b8a82179a6bcc27f084a0f7a6bbc31f07ea0f6a6bacb6316f21b7c08687a5085a2a2a6b0cb5716c5357e44a8b690f9a2a2a2bac74f118622b452986230aea1dc2313c6cd0c4d356e10483af06d50ed61da87510ee935667d984f31d69355e75e900d09e6405a6a0c26d04e60dba69bc3af06dd34d636486689a67196cb824d2186ba08a268fc2852b45345604b818899bb00ec07391de999b0fbca16873f067a292237ec3fd0df93286196836a917b00f40b080eb0f711c2608887088e4309a41b543dd8e420f721a1c5eb069a0d0c45e8606941b24e427e85cb2cb62c443e681e3141a104c369827f07f21c7465786b32ec648fa506cced0f9a078c0a683f91a2a4d4c6504939927233746668a0c9a2b060c45b4ccd968e199c36b86970f12043467586a71a023452506c6670dae1a5c7998cdd13de333450682e91a2b591c0f142e9882e0ba249cccdd12722b942e38afb0ec65abc58786a70f1234040f196eb1a0b04345784d01882e298249cccdd0ec65abc587893913de1b7ca9d94a30826078c174c3f905d1337666e86db2946199c96f878919cf043455f4cdda8264b7c36d86670f121ea408684130db61d8c65b8af299ab138ca4e9296996f09fc1fc86c705f61a9cb598901231d29861fc91b0939b049c1d7836c84c30984464470387f21c0a16cd55f012a0b6232fc13306dd08fe2a294c8814b0294062423d847a197cb4c414ba6be57ec133823f09521d9c36e937d14c2166cb9b814b02e627c4533852a8d0b1024b128287065e4d2c35e82272d151406316914e85d31c7413f86a70d8e0bec3bf890111f2241441688af0d0a450c42a95ab05d2478c94596d108aa1144071850104a6273263ec03b00823bbc76e876f1dd931be13583c698db14bc4d24c43885a473a5eac549061a1c4a53cc5511229293e8c2920e94571ab492f922714f127be5278a2b13de22462a88915112221dc58ec03b00821acc9b94a79807e01043034a738aa22454966972494db100c1fc8b9490fb541c1a688150fd201120c8c75909221b2c2e384e70aae21f4286401b80360642533c01b2401299600d930483d3006c0f4484180362102530c01b26cd295600d975e9493006c99f4a4180365b821c8c01b072128de00d921a9467006c906433380360cca516c01b23fd18a600d8628942b006c9c14a1180364cf24fec01b24f102ce00d80b28247006c09149f580364842466c01b119927c600d91bc93db006c8d449e1803645824ebc01b22b900de00d80368123006c04849cf85e62d424e3cee5053240b2058c0b109d926de99196169367006c39d833d06760a1c99f49ad98de463a4d3c01b09b247d209cc417027126963598c429233014c48c499b81ca58524c9c3fd25b9193601f864c93231abcadb46838cee1a0a2dfc7550b7d26363a895fc88470134211463b8d2a18ea4c3c789238921e63578878884310849404983815e4552022c15900892606085950a92fb12dc6f6413b865e04ea4bcc55d2e3d25ce057931e92e302bc981496d815e4bca4b4c0af28950dae057836a86e302bc1b8436d815e0db23a3c0af0e8d1fae05787ea8e4f1c9c394872b0e4a0d5a4b1c0af256d232e35c88ca92bb1d94682495b815e48aa4a7c6b92c0125362a393f8928f2f5400440bb803613741389210808b0424094400789e657543e880bb000e004c022446588ca55ea49fc91d0c5e49fa48ec0af2a6524660768d90922713cc16948f582b204242c2850f29d921fe23c8b9890970fe42028a7e8e8b401c22190a68dfb1eec422831f288e19dc1ed46a9996e4a5a351c7552e1919fe0b481670ee90dbe057836e8ceb02bc8bf466f80362c72306c5852ac915ce06f8d948a1f1f7c43680c90026124a245c45d096e11fa1b2c26b0e860d943f5860d0cde0d9c36a92c087c705e4abb437f81ca03b477843298112021c33643138b9a2bda16fc44d088641d2169c0e52ad50b4625f84c721d50856456883d0ea20ed4b0b837f0c7a5a920c9c6bb05920b0c34b820907c504ee057840906d5020e041900b08823ffa041c44d26e102060e494a480ff057c09d407d909621343de89050b8619d43bf40738036015c9124049a5465972023c65d0e15011602084f3097e4af2021c6870d2e0b2a01cd25723da1e1a00dc039042a006c0398a65129d00e600d8a65008601cc48980388087006c02380490d46505c4ad4039882e0fe413f807300360cfc02280430072011c3bf87c111fe23e4482807f115a450c42a82f905ee0f6c18d871b064e0ca43a283af08a61dcc3ba84c902d2477c3e287c30fd2205c9098129042e5404756407384ee101435a8073042a01f40408417083624744e389931e6617ac92f89b711f25c244d9408180fa0bcc2028215003602044e397bf075e1d1419683b71325020613b82f3080a1ad43bf807f803623e4482914310aa0f6c228831b075e1d1203ec07f082e01f203fc0470092006c05786170c7a505c35c821500fe273a03ec0470092006ca0b86b905e6101435a807d14aa1dfc4d28905065a2154a5e874480fb011c024801b015e020430b4073803602bc0c98047009201f44b182f305a2299c039861714f2020631e807f8d8e526203ec193003601fc03e80490102020c97d920505a20bc420796a885a3064c10a89d7082e0fe400d833f05a2) (ReplayFast.packedGroup 6 0x38845b7952701ae3bb25b7cebf25be2d1c1238ebb1cd20f3c73f8dc31d152b1e5b78e790baa4b7c3708ef10ba62b1a5b7cec316de17540e28ef122a21d8c7578c669de3174c5b78e790baa4b7c2d282bf01a63bb678589c7938e5924aa94ec383762dba73cc5d5168e2dbc37081ed038a3abc7548c67aab637b2563ca7127fe2b1a5b7cecd0ba617545b78e791d864b7ca938eed253e319a776d1510e621b7c3bc8ef70a413b0e5b78e792a4e035a73cc5d71c422dbc2ea92df0dc229c415f8ef102e64c44abb9551071e38bc1ce8e790cda3afc7618dc31dd93bc62ea92df0dc219b42ea92df14e20afc5b785a51de2271c785d5ff15c93bde34688ea9d8b039c07490929d633bdc3d14b6f8baa4b7c5a38eaf048e1b843368ea903da556c5b781c7014e174c7078ec51c423afc0f388051e1600ec70785d525be0afc7584b6f8baa1b8496f866d1d5207b42e98ec51d86388475f81b102c22dbc0858ed196360cfc7684f0baa9a075c5384d599ab23eb2783c42d2eda3bde3d2873526c53bc67188fb31de23de487d910911ea3d1a6d6c5031b593bd635395b5231d3bce0eb92aa9ddf138c0244ed1812e538c0f3828f10023b442084eed82c23a2a758ce311d613bae06f80e51d553a2e16895851d323a2a76ecfff1f0e0dec7f24ed187a649626fed09b207618848464de79bfa379a766c6e11d5138d612890429bdb37b471a4ec59dae3bd43728ef09d873dac7bf86e51ef13b0617d95aa9bd337a48494ebfa2b63fda1acc359259d00860108f20888311047f44e838e7e1cf47414ebd86660db275dc1152e5d3ad63a787510e9a307a257c6df28a612ba74cc2d11d325612757c08f1d5d1e6e3cd86df2ce53ac66e18e690f8d39ee020803b1cf519b626e866d1d5f022c2db4ead821a543a754d3ff26ee16da053c173014d0aa615c82a89d4f09c46b04ea58d121a6c1654ea385560aec3504e9f8d1a4c5a71ec6872e0d078621681e0994f192c3218ca69c1f383c71e42bf899e12c2156c2bf05593a6626184bd21cd38467fe8e11089a11148544e97a02a3c1c285900e9cf3014c028804d1e2138be01e804100763aba08fc11f27ea39e2710ce2f1c413a2e87c84b721dd38f671e8f5102ba3d62563c0f501a2035c01780ad095f12bc5634e8793e2148273fce8702b6059c7c686e51f4939ee73d8ecc9c5f03ac7174e219c5e03bc0738eba94e3148c2678e7e93b7276c5388a8a96f300241618d231c1638845bc8dd49d13192c3218b089d0f056c0b38f9e9d0704944f64e81a0da10fc83b42cd81da013c0ad9591059939fe36f8e7d8a4e148c27484ae85a303b40f38805100e1f1c48c82d09cd3013c7344dfd81d637f26f3cde71bf9383e0b08e0e9bcf03bc6f34e7b9dde1b947754e798bf21d0a73bc02f095d39be02888f09cd3014c0288f889ccf016413180909ccb0ac41884e539f2213cc7ca4e4b81d203747a34e43a172110c86f4e41812a550271ec16302c205647c144819de212047a34e37aa1a02e404a8f3a9ac301546b040c5aa92031271acff720e611248334e319c62442c25e90fa9c63131c25c91029c5f38bc07280ed1da138be75c80e91fe1385e70b8e2f01d2038c7514e2f9d7603747834e1781ca03b406f8ea69c23418422190769c1f059c0ad8f529c03015407880909bfb4ee49d98f209bf709a4137836e890f134c2434df983de07c404846ef88863efa376c6ef0ce21bb20e5c6a7039537de8338ff7088641f26facf271fee3dac2b98fce890f03f42434ded85e249dc22584471ffd37a685c844d202d377e0b08dde9bcf03847834de58cda51dc04844cb80b6132c0484de3822253926f0c1711bc104f6084813c962b058458a812e9bc301cc1e181529bbf05940ac8f849b1f056c0b48f54890f55248a5447b80a6363a053c11d02a500360b080a7090e1fa4006886308f51cbe39c872f09ba13442cd4427884a109c5f34ddd98e61054615435b815e0d6c3a14dc585665a3a6e1cdc31b8a0974127903e9b8b370c818825320c9370e128825f04b640e26ddd40509150eee2be9537282a12621c8c33507210e061dd838102be1dd2473c403077a239c3bf48f58a1623d26dacef309e643c24e3d5530a12140c7a14007897e001a4cbc9971d86271a686c3b71a1916262ab8589241d36be05785f50ece5182337c17b020219ba533c05514cd23d606e88f49b5b12e4aab4da9807a53da44cc16911310806307820108ca1d0a6cbc0f700aa05fc3374d9382061c1c26d854a8c5707f431584d70c1e45a4aa382b49b0b0424a6c46a3863e0fd43514b7b96922cdc2108b7a9aeb0c7c1908b9294ab590452a4d6181ea02426afc05904ce02422a1d137214514f62a1853d012114ae346868700aa016c2954b79853a18045454b6f9f9e3f6c3728fe096d3010401f803b1d7d2d8e4cf842114a12d565ef831d17292d165ce831d17cd2cce5f7831d17492a2e5458b7916de2d8c5a28b6916aa2cca5bbc6d10cd12dd63a589c896d32a2c6af8b7896c72a2c5bc8b5d87f210643c088f90da209fc8f84b558d522d52545ca8b0f122d8a545ca8b168a2d746b08b3296bb4b7c5ba876323b22ddc33283110c860bec84d4a8b8f122a2c6ba8b5c95174b7c545976d085a1d848e78b6f16d2171c6c24d919f724e9c85f4d8596ea2ddc332940696c7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23263b388c906dd466e0578735065a50fa74fce3d05863a7c8cd822ca3ff0ef41db8a92a13b1d443a58ab8874f42741d351f58972125496d8538a3e71c4ca0d87109d0b12dc2608e84a3db1d2ca368774a38b05940b48f56a25344a463951bf84a611ea6efc41b183122ae61b905b19dd1f7e3a88dde8ba317443ef88aa9053550cbd78828a37b31c42e58c529e6b3cd483e903b05c23c9a8d4c68f248d468636c95db0e21467628593b49c6b097c71a501f8c5e53326efc74d1869363e12a825b049e407a160cd8f1bbd0abe15782c10d41464e2628de2a06b1c94395859e9eb7038c7a8c5092769341e17d8d069e0b0ef48c945919e0a45822c6c5910b19000e0278801100a1fbc00187c69e0b34bc2e5965e9d2f3c1474b4ddf9bbe3d6c0af8f508493014481a42478492091c016808701a941b68368c549e3f14242818f1ea32f04345e0519584da08a2305c4c50c15464e1db8b86a31b0edc5c447df8fbe557a488c9112d69454e3ad86cd22a52ef63a583bd063e1064a3e9402971f2ef40f18b57171d45f65dd8b9d16ae2e2a7e2c27b2d913ef666f8b57184d0bd617a8ef48a4f3a9c29344b388d212ca377c6ef1f790eb61d683a729d2278275bceb71f8a13cc7e4454399de32c42a18d0ea2f70434671515d876e45728b5c5ed22d31b34bb15161877a0edc5c5515d883611428adc5ed063a08dc1d8841b2be545560c18cd4a2a708dc20d831d076220fa60dccf32386306a743c53d1d0d453e20d86cd2659452e17982770541451635a913a91d312444745141821a325289cc10d197944de60d8b5719a544b64479002a2532d5c6155127ae8630422c5cc5718922f8c373858aa23b1d6424885c70b4e1622488c7bd1222469a88bc41d17c1443e27384e31871442e1db8bdea2132d5c6025103ae862ca287dd74317e143c6ba18b2aa1df4ae441a50ed84fe4f52875d3770c510486090846a9d83593c0f147b784fe105c760465d99162d5c5fa4577882a15da24fc65d093d0f76b568c7880fb1edc20c807d224e46141ee48e991d243a61709342a1cf0c7c8a250c5815e34ca836ccbd16ae30322f4c5e9234d32e61789728914b4b3499a46e7846e22922bbc3210aed188e363906d197115de2bb84a689ff17b435386430e9a463c48088c5115e188c37384ff2e4d43068a184172d2a5c6265bc31b200515de40e91250aee20ec4c64575882e32da058c4670161085618e821487bb0f74b614377906a0ddc2ba50b18eba08dc20d91f311d1216e1d8885a916322c43734d79884a35e2854c4e7231a483a84ed47f0759426e86a8fa90af6435a836c2fb20cb190c0e5449f893e5b4a830c3b708414176a4a8780a0af0ec418e841b2cf5410e3de8903231d40fe20b96188e8b1d148634d79ad4244b46bc50398d1a1a543854f5b9b1e377c7ad50319dd60374784502f85520c3a815c26b0451409639f85ad06e140861fc8403152940561fb94fe9fa7198c330809083ff07fcb894fc389a659c2377cfc3088a1bba7e1cfc3089a3f4a807c68d0d2a1c3a806c32d06d9400671e95d69ffb1a3c34b870e825305940944fb39b8a0acc01695f688833ecc80084411ff13f968c99073087e41f27f1d0d708964262751c0fb1d4602927b9c0ed01d6423a7a9c86f1ee52d167a98b449fc302bca30456f8ade2baa79cc6b51e713f6e06181049f7f2afc56284791575241e35386c3120d3ee63648fb78d6a241a7d9cfb3087a10ec7f34fb39ff6111c7f54fb181be48649da4fad95962ae45ab8af49f4b1aec8df4f9f8d1a1a543884f8d98fe0e1c61b4f8b86960a6458c4e8ba5de3a2a7c4cd7f2d553e1e3a58419063e450488f4e8f82fe47a26d8d101221e188482a4d7f89ba13643894d39801234e46e68d7f1b623a3c6d5c4f31b5534be1db83bd1709002e279800a8f2b1d5c20e8d2e8cf744748fe867b12161e527c2c05500b6148a7c1c14d08653dfe20b912a861b0c2c18680909ef31b64b4e85209ebb323435992669eb3450c7aac4172e9523863c088f9113e44544704f5386420c7c5c54f398d5a2a2a6ccc00908de53ec6e78e911a76561c6cc435984d20d62721ce43202d3c1628485031e09168e3b485a30e824c340ed4f378d861b045884f35a4de0b5416d8f169e63026c7614f2b88ba12dc24b4e539ca63aca76ecf5d1ffe3e1c7f18edd0696418a327c64f08f93c2e08894d893671cfc4d9400781d2001a761c0ed2cf126b636189ac9aeb0584761495d82962572198d30f06612cce6ba8b329def1e2498d423f8db208fa384c1690e113bc607f94808627172c1894eed849a4f7a766c159285d04f60ac813c9b1f05846c74d21849a578a4bcc26b1a4113a6274897886131abc184412d807a04b24b1c74d12c53b0e072919491a3106c4684ebf8d825222553c41b082e2a9a754d2e12ade168a6fbc4d52b35020e0418df69d17148c2c686990d22149a001c00329b139ee7d88fb70c423e2a633cb4b070e2ce25b7c0ed01d63f22563cf5702163eea198d28904920cc41b5466d8baa319c56381790b6e4b7c36f945309d655fc538952701a22b1c0e085d50bae05e42db84d50c6655fc37092df0cda3abc7548e7b1c422dba73fc0f72569319e7668c669cf358fc5a38eba98cf2b1c0e085d5158e05e42eb85a525be1b84336957f057e3abc2db84d51cf6) (ReplayFast.packedGroup 6 0x17cc08f400d8382001c2ea86910d12071400685f30bf24e4439f83711c2a1c2c7478828801b001c2ea81c50bae3892003c6910e7e1a2400385dd037a06dc0dd81ef03e207b4532800d045e1c2c007836d2a263a12007c2712cee1a44398879f03361a6439e873f0bea17e44eb859b0a4210dc1d388bf03720dcc56e400d8d361a241648e2a800f003400381ab03860b147468009001e04b44d88131051e0b9c71f80b31b9234746db80e909e639ba059c2c5000e070c0d5800d025a04c44d88e8d0166375a098c73f0b5a0dac6f540b38bf217dc14795131d4a04c413480370166024c004846f29ea11243708e3929be4dbc694412da9e605dc8f48ea50262490c059400f8be617d4a82800f13625c3c6eb400f8ca20224a798ea5240d003600381c3058a1a6c34482c9035637ac09880b3001a003ca79951c801f1a24348870f0d360b24004846f0be62de44ed844b1c15003634d86890592291474680090e621cf439f85f30bea17e4668836b06ce13442cd87c928fe00340078dc91b96373468e85351b8d003e00480412b0a34240b495551c8e3872006cdd31a623752003c2c5000e2994006800908de1cfc007836d1b46544c58b8d671cae53146b885671751003e162800714ca071c00d800d1afa3a34004812d056e0a3ca89800f067e0b9cae98dc91a3a35949128dcf1c2e53c46d48653017d0ade00487310e7a1cfc39b85f50e5240942d6876d29d20f2458b92390b3e49fc1ba8e571ae2393ca2d8d8c801f00441479513067e574c0079582845f00242378a5b0602550a096c5f30bea5414a70833f2ba6385c6c1400f801e04b468b80951a7d04b6909800f0172345a006c69b0d120b2439f85f30bf200341b6822f162e34b2006c69b0d120b24348800d0e1e36e46ae8e0a801b1cfc2f985f919a20dc4a704007801a35f416280090be617d42fc80072a0a04b48ed8e3f06ba0adc163435d80a2380c6f7876f1bfd0ade0088d7d246d04b62fa85f3001a0b140d880072a0a5c746be8e8d00120b9c920812d2d360cfc15b82c79b9235b468e42b780220adc0288d691636367215bc011245504b6b8e82e7248235f4004804108de1cc439e873f0e6e17d4394840f0eda53a400c859f1b12366493f8e9929cd001eb8e8d7d000d00360d882c50d221a2443f82b714422914746922714ea003439f836f285204b2006c7d7148a3a34004846f1ad60d749db8e191a4613cc00642b790fe0adc004846f0d2217cc34485f912f20b1c38789db0f561e24086800906023a446c08d3b1b5636ca180c5f30bea27b2163c5f30bea19941b384d10f52503c0cd800908de539c398873d0b362e7c180838d03ba04bc1638445276d2e7e3e4800908de539c5228d7d1d1a01040f38d9f2b090b1ebc68d38856f1a4434d873f0d124abc20782c7298e0adc510c70f0f561e242f985f52efe04344f6d50f1b7921fe34885f30d1217d43888a21023f199408f8d9a858b3a340e281c1035e0b1414bc73f0be617e49c8837114ca0a5c9e28b171a9d0a5e39f85f30bf24e441b88a65001217d414780c11d061db46b391db052e29b45cf83f910fd0b160e281c1035e299439f85f30bf20b149e28d4f1aba2c5c6688db906d90b16532869b0d12030406182c513da3a0ca8e80090be605c413583cf028e2f4c6a783f91f7d353e0048dc11cae35c46d38d4f0ae7159c2b94d83801211bc6e88d8314b62c52003c2e7001211bc52d80069c571a442f986890bea1c4451086651cd9382e004846f0be617d4a6292391cba361e6538ca8852f361c6e08011052d36f62f985f52245001e0048e951a7a36f40034ddb8012010471d8dd094431a442f986890bea1c4433294ce8aab1554510453589e614d2696c73f06da544c004846f1c1635c46ed8d2d298a3e2c71552398012376c3008e5c9c7f38fc12f82531bdd38fe71f82511c05486e004846f0be63984a0e8b9e9d0b2c5c7304e259c4a3742736cdb91b3538ee6de95849b371a6c34482c7001211bc2f9921a97b30b9c5ec412d9b9635946cd922512f604b26b6d225000d0d765228e8d001211bc3eb844d1ada38eca6f85670019047e004846f0e621cf439b85f30e5209ac1ae811e9c4b39b47124e47aa3e112c7234e6d889639826dcc00908de1a242fc826b2bcd29160088dc901de36e215bc69b0d1252cc15b4a21801217cc4f38a2108f229121afc35f004938160ed89309be73a140044deb8d361cfc1f7917f162e34246ebc00908de3704a628d2d031e369a6decdeb049a38126cfc8031ba6484c6918e191226367a6c3cdc102d2395a6b9cdeb0c9a381214bcddb0c9a37ca097c00908de39b46b9978c801f1f94004846f001e0a5c0974d5d8e7e0dc434d8689058a2c5a53acd5d14ea09546eb4d099a12361a4d8cdbd1362372a91bce8d245700240209584a44f17cc2fc94c7081e3342746c009097e13047464d7d9afa5442912c00908de513a703c26d06d536f60b581691b79357653a8e0686e70dcc1898d5c9b0f372c0af8d869b1301440278d889ba709541278dd2a44708741538a48a43b0acca40516fa40a2aaa1d1d16f19420e8c3b39686a4375074bd88a8a91930cb48b788c90745486620f8417188d484636b91f2a41b51d48f94529a8625014294520b85f65152766d3851d991bd637a96baa40b2af4900d74315d1)) (q (ReplayFast.packedGroup 6 0x103c801455587b24ce42aa85890a5e4a5c75f8901115e475c96f8d069273289451182e918b124b61b380b30f122bb40868aed15622b4c5ec893915ed24ae05784f88a67301465f898d189913668848c4c874f12a497191910a461a3404287d486cf02cc3c484d9074e13641b380b309b21e2408680b309b224b42b8878912562ab45678533076e5c9468288ff282622b420996052c6e115c10a863d15de2a145218a9a925b1e2453083a796424cc43c4810d0f1224b449583a696432ebc0d88b2094c31e249988789021a29825dec40b12e129865758729155a2b3c684855728260edcb928cd50826115c47f8183042a2a14b128a9a89b302cc26c8ccd0ec254fc94792df0bce104cbaa8bbd26722b645648ae70d662982666c4d9199a0f6456c8afd17422b9a66bc3f908062e8a666cab715e6278e56c8afd127344cc66144d98d4e335c99c84d911f6179c35f852d2e4a240445791b489b30f643538ccd12722b4426c85c7159924e668d89391a2e179a4efcc3b13be278c1744cd797b2335a68bc52d1d7d342655f8aeb19cf15dc5564cd799ae29d4b9288ff115a2b446618aa889e324042f388af09e1335e96f872899a3286c2998cd6999b2afc56e8aeb07f2410c9074bd98ec24a3c96f85e72eaa2ef68c884cd2b5e47ecb334b9f987a30e488e81e294cb2d5c549458b8b16078a51eca3d05d102ce0598b0514ca2e0ebcc972494cb2c1c059c7ab0165248e0f189218dba4b8ca4384a92582157c4f8480b8816202a059c0b31706299456c892112460ba455d4a6589c61acc5328ac9045f0fe41174a65a52e24042f3852d115e1acc5cf42f58d8e0bd2059cb83016629945678ad927361b0cb25841f05f61ed45688acd234642dc56b4a65866a1acc2f3852d14ca5dbc94b818312024abc4578b9f28a22a3a5cfc6c3236929964d28af281672e0c0598ad91552107453240b3970602cc2f3852d0b92138c3598b9f2ede4a5c0c18901269221dc1e491ff08c63ffc85e80e52aca5d447d388c71ee12e7e5799791155902ce5c18d1b01662bca5c1cadb0bce14b43599297120222bc8f18b1296f3416c55c4a75ae9e2692532d5c91551202e057832f101628442a6915494b7449c62c4a4985f63f020c8c5a70321291605686a086fb18f4321837c8417082c76b496d94421cf44b64a2198760e1c5f94a07a2062cea502c3b717d127b60ed85190b3927ae61d85a7187927a65ab8b8293b72aec5ab8aa893670fe401c49b187f241824c6c3f92cfd13fe1fc84fe92f3416cb0280af2b1925b687d8c3892cf0c4c570494788f22bd237ac0f72535001e00386f4927f001c9114911800e466a2c6c0070b190abe00382ae91d7001c75148d3800e40ba1adc00706b522fe0038fa4914b001c7f042a9800e0aa2156c007055918ae003862a8403001c10040a5800e029215ac00705690d96003836490ff001c9d04835800e2922414c0072505202e003896c8a2b001c28a4389800e0e221abc00706ad166600385988fbf001ca1e47db800e4d823ebc00724051f5600388ea8f93001c8b146a1800e1a823a1c0070e851cfe35a86b316b51cf62e589108e6f107cb344731a26e318a394caeb15e62ab41bb8af08e2b117424b469b912a2bf234cc53303c51a4640585388d131a3c34b870a8ca72b6c57a8aff114a4a5a2fcd1150bf10b9e1738b128ca32b6c583871515fd192643785388c171b3c8e045f9ae865e122fbc6b90e1d0efe3a683bf0c921dca2fac98d0fb6427a2f9caf50b4e2bfa2d6c6bb050e006a29ac535160d0b1e56d8a9715762b3c5688425058d117e674845f16cd0dce1b98c7e8b1327ac4f482e9187d15566268a07140a0ba22a9cc47235a30e2299d72511fe22b448088af0d4e57fc2a98ebf262620d4028824f0a6615521ddd0ef07750ddeb9288ff115a1b0432183770aa50eee3a683ba8aab05ac305453595b64a4c57f44d995a248a456643bb8d825c421d3c2e919cd0e064578c5c86e72fb43548c4486cf1eac3c4933086bb043466d4359821a2fca180cadb15fe229c57a42e795b614bc57442d98e964f0a164c41f021a377a163c31f22910b1623c80a2801b12fc00642b7877a463214bc3f5177908be36890ec80fb0fe403e41ff8e0e43aa0dcc0b52061037606e82d883370fd47c341318d7626ca097c74b0fbd04b615381fe823f0ac41ac40b3a3aa234c27187192dc616f204fc7510701006e3bd8ccc8033134449f401189760eea007c5c70b11003627980e92ada485429d4007800e016c02b87310e7a4f24a2e85548013040c26c8a2c800f00640068007001e17642e985db001217d42fc8dd11d3a398400884c102d25c3ca7991db080610146b940198386003600385d90d1200642e9800f0faa003491e95b10d22151c08187310f3e176c39f809f14ca071c00d80b31b460dbc90d40b394ca066c13782b70122544c4b984372a2e04ba04fc0070bb21a2400c85d3001e1f54006923d013e37cc2ed81af052d0066007971d000e17643ea800d0ba61a2491e809f0a8e040c2ed94cf17b237cc6be826f05ce01cc00c8dda801f001c00785d90bb6070c712400f800e17642ed8967001b174c2ec822e800f003434880070baa00242f986890bea003c70a870b1d423a5469e894709e6361a007c00d0d22001c2ea85d70d125064712932f0bea) (q (ReplayFast.packedGroup 6 0x1b443549669169d0e0e3a581952e460c6c95783831a86242c3dd9113252e2ca21c1c1950e965c8c18d92af0e7a4efc18e83830a82350c354890b0f76444c58c96050c7a0654957840b0d4a1a7c7fe823f240e1c841874383a55e1b44354966916990dde2ba83770aea0a943a583830b5e32343548c108b5f10e4b5e91212d0a0c6c0d583c922c219e485585651edd15d6152841f032a0e0cb128d450f024a5c2b0c40317590e0e19182c99a8a1df2152c0b30aea0a9420f82c905fa2882164c74b16ee0b245ef82fd9a8a4a5a164c2c91af61d2cb91831b0d522d5436888cb25523102164c6a912d90a960598575054a0b242b042a58aea0a94164cd7b0592351431142a58e7a0a9420c9116854b25b4359873d0c4623fc4478a79120a215447c9115115a24044128877117222543a585510dc246dc3c8867d07060a9487883870d0230241fc8c03170a1d94057894f180e349c23c97bf13aa4662152c9b917c22cf4b0283b7213e101415284c708a216bc17e920887075dbc3a59723022644548db85512b86118c237847908e2025c1c183870d02302460390c517090e0e4dc838317c1188e8899297140d15d6213874b0da215d22c4cfbd03c515d63c886692f2515862b0974317e646bc6004561987646bc62445538d661ab464f4519adfa0772278d1af0d5230021bbc41d15610c8e35a86b316a504c609896bc816702cc0248789045e2d1c5908323021a24e46704323885e504c5a38f330f1204341918cbb18be324c1b9c6b31a010c8e35389df06ee0c8c1fc95a5149e188a191cc6d189108be117832306e612966708c7116ae30a21b9c589127231ec53a43238f12065421690c3219a3c1c0ef81dd062229249e283c922c245fc2ec810d1c423d7c7f38d950ddd0bd660b8c5f0aee3362117c22f05ea0d642a88c7b25be179c2968323188a252c5fe43238aa21acc94b88912ede240447f88f910ee118cae1809708e20c8c1fc8417129609fc38e916918650c8e5f689d103c61d44992832314490d6660b8c931366317a17ac789032a10b48618f0728264cac3be8901105a043460b8ceb229e2d92117c7890d4e08bc1b982f50f120d643b0857106ee1b6c2ba8c6d0d8e0bec8d190b718910dde35386c706ee0fe4ad2827f082e1c74bb1890086ef26f434c42f58d4e1e2417a837393be0434278972485eb1e2417a8359821a29d217ac6ed06b22f8c17a86c708360becbb8963d23462e6462d863d12550d6635395a5120221dc4168b1d05d30ba402687b685eb078c1bb8be2845f1e240ca842d2186433478381df03ba504c18893c50bb245fc7109725038e24041f988c505ea08bc9f486870d2e1afc1f8872d22da158475682fb03950bd61ac810d2e2a3242117c42d03ba45fc18894130f120434271972511f2227c1e48cd105f63c145138fe71b2a3d7a024c0b3009208bc6858ca30d660bd49ce8c7085eb328c94b88f9222a1aa461487cd0a3a33c2117c04901660bd41178373094a05342ce85890e3e5c9447c911518da313420f84a92f01129649c84a52e4a23fc44785190e321d5448a8a3c8a331b0c33444a5ae4a23e488a851d18c50dce6398a5914ba0ba2117c2f5009202cc0ca9647050e08bc8e483f314921b0c1b943678a3a334a17ac049045e0bd4bc88bf685eb4a5c48088f9115e445417a841f2b921ed46138c6d2b6642dc60242f58d86107c60d87550f2108be652917b14e90126059822f05ea12940248367192631149cd83f90832326c3c088e1029a23e4643859d222a12a48db8cac86cf138c35985530f5605342ce92972ede346c48088f903064454b6381db082614648dd8367124646f23d5c6b327364e746344553a73a317a024cc7f19de32c427186b32a360fe43bf8049120223e40c188772286179c29695c308de11e4687855319fe05344f64553aa722f7497d83112cc6169c84b44a585ea08bc05984a50f56277c9cd8a7313ca05342ce871f0d4e154c20f84a90f6a078a4f2c9e505d230f23d5c71709491e560b095848e2f5e6494b46ed98ae287c50d82e8894b0bd438b87ab14e90bd611780b3032a591c3e691c9050e0fcc0e1932b05ea4c54252877f11f2227c3768c932736326a376d2850b921556a288b6a894b0c446778cb12a36598c3c3890110ee179c29695c308de5daa17ac22f016606548e483f305ea1b0c17d83739dea14b43d585e685eb08bc0599647050e0c449958195239207140e183f305121a7c34b82752d6e10a4b3181dd03be051c0a0803706e614b42ec95cd0a3214f412582f50efe240447f88af111e29e476b90971fee1bb484680e509924714029958485eb0bd45b343738bce45043c384e3120223e445795a723ae44e429084a52f3908be3d585550f2a3e341b98bfd17da138c359822e86e75d0c1b947958aaa02cc0ca8a230e9629045308bfd0f2a0edc5d8944d2c4a2d62530d779252d290660b86a91925289619297649447065461b88ab076e5894a268b7e925b3dc47ea8ee123023ffa2aac0b30aaa2e0c53a91aa8aab06545c186a72e4a240447f8905115e22b442a855514ea0bec5ff931322ba330c82d8caf07e63274057832f1481155660c8ddf076e58dca26960b0aa91c5e4fb89f305d2311a2aacbc119d21a145b343678e2e5cfa059c367016624b458287890aaa2c840868938931b) (ReplayFast.packedGroup 6 0xc3c35d92af26d21f240cb837308d651d43b387470fb50ea619a8eaf2a4e1034205830f230e35fc2db8173058e0a9427842c79f3e1c4c36c978b241a47cc44d8767075102c62e980ad086e02c416384370db216242db897302fe40843a240b1886e174c0e180b1058f0a94871841f0a6902c61f9878111fe22b421b8eaf0b4a1b6408c85890b6e05fc4648411058e1aec058923d0e9618f43b8458989ba40e4a29457582e623f42db978b09ba40e2278c7132aea49c208cd52711fa05445e9852281630c0432880b10c7a0a9406bc51f161902c64a38652815b02dc06b92df0cda02b439489e3156d02b696f8eaf2ab6549c2e993110dae5abc299873502320c3c05686bb255e1f2453881ab01622ef48ff89c7217e3e9c85a858515bd046621891ce81af02dc757955b2622035c27881c3035605e4b379349023204d2278c3d31c1e2ef48ff90bf09e2429c0d881c51259035e684856f01ae3eb2257c69b1609035e9cd85aa815b035c068802f015a12ba299cd7f242113c62018a9f154a13662e48a9c89472bf458285c715cd117e57e85c916090f760d581da877f1acc3568ca8874f15ac0c1930086e71b6418987d701ea1a340688e772f150c4e36c8e7c85cb2ecc655927516b5003e248800e854b56b44b395ad0626172456f4279850e103495781af2e0102de05980b70f524b7c01c80b3016e06443d4975305ca151cb5791cf09621cd4152837315da09e41ee4373885a0ddc2c583a719660dcc64543a78b16155c1d385c7129630021d3c58b0aee0efa1bbccdf19a6304465a87bf18b10a9622f8377054a102c19883a709462abc57d83b72c42513457c8685150d128e2e38ae5159a169c27843a7a52a346c56842a5854a0e9a22fc413067e10b422f85510946136420783310aea14cc2a88b9f03c62f9494b88b511fe44b463245758b4e43541fc8b9f03c613c689888a689b31544216841309b213c4299c3f91296402432e871d18062404359945e89e3443c5cf81e317ca2d0435988d089b3169c80c90fd0b0a3ed473c81d503b23dec7ee8ee31e91128e22f92951a3619745cf445f8e6213642d390fd09221622172c0b305ca02da1eecacf25262baa1dfcbf32526303a1d3cd1b13b50e0e35d87c886ef16ac5818af71562102c2d38331046e414a1a8c6b91fa61c2a172c7a90bcd00e605980b7007206463d48d7a8073064417280390f525d4c13c8f0523b909e656e85c715d5064617280390f525d4c96f85e72d5e473c29685410a8e1d24258819106ee2aa45578edb15550646209852d0aa20f24948838304f2064454b915b15ad06463c3890111fe21dcae1846308ea064441e8839063a0ec4922936b06a2352447a8e3284f3346413c43838a5a0dde201819195422a640c88a9c8657101453d42798aa22b5c54b827922b500e63d497532d5e35ec96f85e7239e1d24209842d065600e45f98c0f18020e0c76d40398656162c19083770f0a155c01c8c8a865715441958383074e1e1418f89e9170a3b6c5c443a7973e2f945f085c71a310e0e20183f917010cae2a8837706560e0c3c38901118a4ef40f18b9b12a62e5a1c1c9e9173d0dde1e483f3080637b41fc8d9317362e5c2e389088657154418e8785173e078c3c3937f11fd0b961728aed05ca45841e487a92ea60caa1b0c403080a2c7a195d52315ed0b968b087a92ea65abc6bd92df239e1d24209842d168a1cc48be840305ca3234608803918b10b96299854f0f0a2f9c85881e2854b15bc2e3863484f31d743ad8c98822727c42518036816f0a941bb80b702262bd460c83b714ee0b94b15827885cb29dc0ca8c19192a1acc3be88ff076e465c1e4840304f210348528e291fa216e49ac4279a89a2d9a089c2a5016e306464a86b30efa23fc45696050c7a24041bb909f01662bd443b921f09c630641db8a771af632f42f38ba10a5a570c231846f02263ffc1e480af2c565c1422f411381ca226205bc2a506ee02cc08680b702262de46818fac82272ae456d8b792ede060c9a485e70a820e0a05bc2a5021a0ddc0598d7b05ca02dcb1591ab20da044c3598d0117dd044e207855123561acc4a5877d2ede240447f818310ee223c456830907ba581205bc0af067e35ec2a8873f074e26bc5ff89ab181a2ce427191132ede240447f88f90bce21dc44788ad0a5a570c231899108de11d405b8c311a661ae43088c350c7a3f141df96cd14a60d843e2827902260caa1d3c73f1af60e0c197840b0d4a1a3c34b877d11fe22b4b02863d2dae1c2c08192070e425caa1c1d1ab20da319c2028787120223fc47c8877115a450c2f3924d0a5a570c4c8846f12f231e2172c10d0792597c1c183a7081a416c1728b92874f597c1e4810d0e7e416c5ff8b931672138c2019113214e42f448081c310ee5d447b84383acbe0f2408691ab166629ac3c3890111fe21dc41c85e70a5a570c82d8b9328d60d421bbc2a5160e338c8948c2b032a416c1db9625289a2dca152c41f07060ddc152874b277e2b3c1d3863d2c0a2ab21d3c6b3235e1e4c8dd978d15e24d7c56e42a587060ddc152877b0166225439e84f1155e2aac55485410db21acc8dd8ab50eca0e9a278c74b2e460c6cb5e83b70d5251345404383883e0a940ca837701660e0c278857517e6514459644f1ac4a04c42788ba91902100c47045758e96)))) (q (q (ReplayFast.packedGroup 6 0xab40938b1a8417039406f8ed7278a3c9a093c10b051e079c40087f9024e3b5c0e293c520e63c9c1fd8686824f079c40087f902160cfc093828f0306079405a809709de071a0bbc05d1f3605dc0e98fcf04163dac0b0810b0802071476b80e51da113be0c483d3082112262419084880301747cd817703b23f92105c05d1f3605dc0ec81c31fc905de0f2805d1f36015c79381771f9e082c0e184012126174c0ef80b7071e37b2200c1c11dae01747cd917f0386026c84c8ec30a12059c06e848920cd082e79381771f9e037c0f28f6b1bea05840f388010fb24ed410587272125082e27e805d1f36015c2e99099016e5dac285814d0c9905de02e8f9b036207547f2406982c23cc202ec7850802424c2e99097213215ec7fb815b04163dac6c2974d0fe21fbc3f2880127ee079cb7c976b00d2039479384d32ade120c76b8055211a116c1de81c5016e02cc02e90671fca0e340bb86f31bf9082e0d581c104163f3a200c40103823b5c20087851fee03b40ad81e71006484c27a956d210a55bc84690990c1a13ba27ac09709df06ac7e744018f0a3fdc076815b1c463dac08485811dae079ca9288011006201c3ec87ef24261f9442c886f29b25424022854f06ea1d7418e8401106220cc46c888b09de3c9c02a80b70b4a15a425f84f3059a55b4a86922d0a76004c355864f2da913beacb955f012a13bc27a913b017116067b581090f0a3fdc0768e230f6e425c84c87ab2c2a2c6c40095650c1a54c4a9287d90b02161c846831d099e20c44458569059a092c1d9906702fe380439847b78f0a14b42d285e68f5706bc7e747858bb606947e781110bae426484b857b00fe1fc490987fb036e3dac3c281bb1dad1e160888ec5012e53fc0c4974d07f606f483947319ea23c9a393c50921311936965908c89130d8c4cb42afa0e60cfc1a68e9f205640a2156ce2702d2059c0ad8161212e419c7cd8f6b050b231c08a963f072e0e2c393858f0e8505de0bb80fd1c4e134c39880c11f8657347938ff701be0ab481482af20e61aec3509729051e3dac1a6816126a255bcb858663211a459c4a6903b10fa19347cd84bb02e6425a0bbc4d32ce2134c2448e2701fa134c39888bf050a0ab481482af20e613f4b94828f0bf65c2c33194cd2076348440787d902ee479470080571e4e3e6c43e8f6b0366069c7fb8fcf01be4ed20bbce2701fa134c39882af20e61aec3e482ad00ee05dc0ba817b03d20da481041779c4e0ab481482af20e60a3c0bb8f6b10fa3e6c0b88dec82ef389c15781771bd91cc605286b92bf1120613989d6867b392c2408e4b1c6d046608c8fa0832f0cf40cb92ae8e535d9c5c9471f8d8e190c45897148ddf08dc1798277107d146e2a4851a8ddb01ecae842c595d20b14586469b81f6487234cc0ed2ca51a1e04d81888cf3405468a46739e2e0dec77f465d8fbe1f3a32bd28f0cda02da329c96b12ae2612328c577013d18d633f83c108a5188e3a593ad25f22722102c4b909e608144be46118a1235d22f4cecd11a916be35a92a12c360a822d5d4952225162e02b927287974abc1e5912087531d641d4436f83860dba2a9c3f9231d14d60ef8f8303b5143e360906485a70b4c56844af8e9659d2251c3b1080644642288671064f521442942d385a6128c64e84af17ea4744ad4840d064d12be2518c9d0eae143c5d58403095e0ec488d8b508a1f128c64e841d0eae58ac5a884f18da259a2257c40d080647e48e8841317ea5dc436891c31936446448686bb05e220e49f99626864f2eacb788b5085a730f425782d3192e1ab41fc877f24ce240464e88af2c76326c36b866715a10b4e2578c3d09e20b4c9198baa85a717ec61e83f9082e09fc19f850f16a2444c35a90130f06240447c89050f820b4c412914310aa1f441508f5508a2204c12b83270435143e61e83f9148618f42878c990cb6326c36381ca8a1f290c97d84d70c7a0cb461e83f913ce1b340e58c9b254e07e41e2830c89e330f425782f105f6273c64d84f10c7a196c64c874d0a1e0ebc1de8da11755143e1fc841713ce1dcc47788450dfa3d545d5831b03f113c61fc841714862eac18f83bd2a72586467288470ce60824a1591750e4a322cab7947b2b3e1d3464c44af8cba30f204fc3f904fe46248a18851108e22b441e8321082e45742538b572c0a027c17c82f72e91128e2578c3d09462d1c96f8bf513623262257c42d282632642518b47239e2fd4b418c9a894731ec645446ba5d6291406c445f920a215448088250542356c22843a9892217b42ab84e711c65514a37887b21d2451a180c0e30a0a143a08cc57d0af642ca058c5ab15d902b605680b107b20464059866d09462bf456c929316090466056801d016302b405880b30ba6549c757811920360c5c84c8535088a112c4d684ae82333abca9382a5062e04641808b8308bd0c0656d83a90602194c58989a51fee3e6c32b82cc87530bec58942c78d660c8c2a98685175902c605880ad06ea179c2a085490a8e0a949488535221a406c7a6816901be079c40087d9058e435c7f18403089210fc85f90e32e420dce1b98d90858f0fcc0d88fdf0bd24ed2058c0ad06ea174ca938eaf01620cd41d482c7054a435c80d84f1089210fc201830f21c64abc6c881ab06e7418c7be42c7866a3abca9386d9023216242db817f058e) (ReplayFast.packedGroup 6 0x105c3bf827f0d8e240447c882d115e450cad591e32d2a031c29696a286df0fe422882ef10a50d7e2d49584845f07b41174215869208541aad60903c508561a48215015e3ccc3c492df021a1a9c5f186c705f658f43a883b718b651e431e84f8842b0d24799878906aa078c96f941308260d7c086941308262e649fe821511fd0d561a48f3306aa55a4209968306bf5b645c043559e6619b4b41899503da02ca1a4c1ed085a3ccc866954d2cb200e62ea8038868f0dbc1b5433d87f225ba15ec91d0e850a6e13f83a883eb065478341bf860606e6188805c836b096c12f86e8835319742ca9310833b18f465c413d8d663bba093c11d25fd039e307846506b5030608a81532bea0302062c0c51e5e039c796812706be3be2093c0571dfe039c796807700f2049c1ba9063067e0f42093c0e71e5a01dc03c83ce818b031478481bb018a3c240db8eab01ce3cb402d8f4300b23c5c02b8eff00ee009c77c813d1e1a049c0ce95d91e9e188463796c5080626120cec02900f6121477c80571dfe0cfc02287e9110e016478b813d1e1a039c796835502b2031478483f300b63d0c03c80610bf64d2c3078f4f04a6188425e8cdd0cb201743708c50824f015c77f80591e2e3aac09e8f0d018a3c2402d8f4300ea009c03c8f3b096e1174093833f015e01140ce87e9051e0a6c431822b00ba17ec23e831909e634ccb8295cb1e8d049e02b8eff00b23c5c09e8f0d024e49aa0cec05b1e863cec25b80571dfe3aac07380450fc61fa443487d310c60cf42f08f490afa159c29487152e8e122a09ec29d10f9049e79d80571dfe056408480c51e12016c7a185fb024e159c2eb8f48824f36ec09540c580b63d0c02c8f17004e01e409380c51e1a08a4935828f0bf604f47558eeb004a3be43768f3b08ba067412995e11e9e13cc2c38f46833b016c7a18f3b096e0a3c02b8eff02b60184478942309e6159c2778f46827b049c0628f0d00f2009c11482b308960172062c12700ae3bfc0ad805b1e86016478b807700f200fc12680c51e7604f40128ef910fa100414787e9090e24647a3413d80b23c5c09380571dfe3aac14e887d0c99031602c8f17049a00fc02b8eff02b6016c7a18061096e03147558eeb053a1f0c43e92131df254040d58f00818b031477c81270049031602c8f1700ae3bfc03b807500f201ec062412780b23c5c02b8eff00ee01d403c807b024e3be409e8eeb01d601740ce8f0d018b21f414780c4833b008c6e2413d867e015c77f81271df201143f488630fa61f9401e815b07e6039c796805b1e86016478b807700ea00a403c807b00c246fc7a7813d1e1a0d540ce87c327de3cec22e81a90bf64d2c245847d09ea3d1c06284f31d5506a602c8f17049e0174013807904564e441478eab0b0e0cf20cec05b1e8600a425b8678827b0cfc02b8eff024e3be402287e9102a00f40ad805b1e86016478b807700f2018412681f5033a086c48c91df1d5617ec7a384b72b9e3cea093c13d00b23c5c0738f2d06c63c34126803f00ae3bfc0ad805b1e8600a403081a91e8e548409341a989725612093c1271e7504f60738f2d06c63c3419f805b1e86016478b80571dfe01dc03a807900f63bac0d38f01018a0a3c9c9880f0fde3c2c2c28f4c81cf016402b8eff0ce6193c073813d0bd23be209ec13d1d5600ec02d8f43005201ec0db8f09037206a425b84831e7506a6327805900ae3c5c77f815d0b0204442248f0103523cba09ec1b3037e0d1c78440e7804e01e419f81b51e1a08a407382bd05663cbc223805c81cf01e419f8027036a3c34114864f00b2015c3398f1704a23bfc0ae805b1e860184755803b0d0e3be409e83490fea3cbc158805d01ce337423d84b71e9e576479d4687867e00921a3c4491e5d06d632780571dfe0d2c1a38ef91e5e06d40df81a91e123bacab28f008cf34fbc79d464f80ae3bfc02d8f430afa3d242b8945c8c9b009477c460d862e01722f4d3870279161e125824f00ba040c38383168b0309441bd8cc889eb159c277c5d31e91122637c88d288030d3402243fb86c652aa157d0392f150ab602892ac853f05e4b1f88c7022a45fc8b8858f11490a56a1d93b484170dec102c15b277505de19f85e8824f014c02084b72b0903660b484c92b09030e20f961c8183163c1ab40a989b6357a02ec05d1fee176c2eb81a503da06ec0db81bd212e3b5c7b58ec502ca3f3c08590731dae02a43f38c8513020cfc1a69067204240a4135942d055d02a63e887fd0cf1017602e8f9b1c4607940bb82ad01823f3c08e81af035606c476b8f6b20e603940f38803242602a47938d75012a565c05c829f09c20a54b8488750186425cba884071629030e2e99433138d02a60bb82ad01823f3c0d78ed701ca079c400886903ca01747cd80a9273e4db42b880d91cfe4ad427e90930112179c47e908d09720814ab88488818305dc156812729c63b5c0e08f6b0416030c06083fb01a23c9a1fdc177055a049ca718ed703823dac10580c30216071483981e500ba3e6c02b80df01362c6c0f38349069a200483390290ff205c4135818901220f5483e93a7071e16cc05b420b9dae2a145448a81278a4a5c68d8f27120201a443b8462824f060c0bb805d1f36015c14781271ed619d40e1811502da231cb1f917f20e645c41968a111095049e147820b02ee)) (q (ReplayFast.packedGroup 6 0x257a014c02300960fcc04f802928ee119453789a913a626241d88420813f01d403c840f0632027c5a380c51285027e03a8079063251dc0628a6f1352274c4af924d109220b48a7404b804600a4a3b805908ca29bc4d489d3046e0fe48224029968e062a013d04506f6429a011d4770ef2000c03b8075004600a402a805700f2150436b975309de529c0fa96af03da076c1e787250e92473c27681830826009c35d86a104ea08ac1788707091223ac15a9459285614a4a5d8b69067a13d402581e322a62652025c04b07be0a3418f884d0e46155c04f899c89eb194c4b7433d88060cf2146d16116c508ae27796af0e6a009c03c94a700ee0f3c03d94770dae5ca433592a700aa07b402b81db036213d2013c0030a82008c01484ef09da5abc39a8079294e01dc1e7805503da015c0ed81f50dae1de403a8027061e0a3435086b9045606c41a384f489df5d4c36b80030a82008c01484f909da0e0c27744f9aea647643b1891b126215dc48f44f580ee01e41e88dec89df51dc494893b126e245c49289310d9617b413b86b72151137e26f8a3b00ee01d402a805700f201ecaa781db14be060cbb789f889bf01dc03a807900f607b4aa7402580ea01e418c80c48007000c012846509ea3e1450942dd885e08ba0c5c4651285028e3b1842b0145031617d805c804b000c27784f9004a473c7c2841f1431009600184ef239e13e4277800300b6016402a8025143214944fc84df0d664a5c0628e71208e0b74480402589f213bc370800300b600a402a807b018a437c86e84b9004a3ddc29b85810906436a012c025067e13bc00190df00b6437425c8055018a038c02b8fab09f21b8402286490fd10096277800321be13e40128f7700b6437425c8055018a038c37091ef00ae3eac0ac803d00b2411c02587c7055a09440c5453781c614dc44088830fb2484c9da95971fb2069c774458189e6070477444f989de000c27c8055018a016c170853da1be141486e45298bd617b453144ef800613bc02a805b0a46271c50085292ea6162c50c805500ae175c4ee8a090b624b140ed452980b601544e38523140201dc014807b140616dc2d385e713ba120c88281bb1b6913e602a80c500b60164826850520a113be02d800300aa13bc7c284f9138e286227cd75300063e1429484f9141224a4a53842d13325d844dd452980b601544e38a0289df3e1400184ef09f3000c27ac05500b6271a277c41326aa1d2c487890d1216231445687bb25da282ca3a8a0f09de1dcc1d7911312a249944cc89c91b4225d2277d475141e016c02c863d1b61028e19a926880fb18f4ad9400380fa1e24a3b8003021a28c2001c05500b6148c03e852100ee01d403c87a900f63794294800309ea016402d84f92096094c05181ed0c86250a051c05b21ee00a402a807b20220b3424180a2800701dc03a807900fa1ea403d8de500aa016c29185210a52016429e850b0a12412427782530b0e16042c585e31d2e037c0ad96f90c8e000a2c3c05b0ae2171c2bd85a321e914f603b807500f201f43d4807b1bca015402d85230a4214a429e85030b0e15c42e3857b1e7e168e3368a568b0f016402a805b0a4601f4290807700ea01e43d4807b1bca14f42818f111e82094c26385290b02162c2f18e9701da056c00181e68b03190c523453d80b6016402a84ef1e26188479e452980b6016402a80571cf614a428585031df914a602d805500ae3ebc2848efa8a431e240868a0080fb148403e85290a7a17542c5453d949a46bc16945298a4201f423d85c709ce015402b939b234a242c49788a103da17140ed452180fa016c02c805500ae297c367893703da59640ed8413030606544e28521147e162c2d291ed2e860ebc2d1899e8a431734641407d80aa016c2918a0900aa016c2918a1900fa280c9cd8a0080fb1d2c02a80570b16178c50092e50b62076c0c1819500fa26ea27cc05900aa188478a8505209d13d602d805521fe3d2c282910689df016c02a90f90a163d12245c349211511ee0868a3a88cb1b8403a807905f61832225c6cf1f6d10063ad862681633eb48b785cb0161052e3b286dd23664d7c9be826709ba16d40a5853d0122496c29080f50d1a50620a5c14b26be13748d982670eca1b749be85b526ba14f452a85212b721a344ae92890e5618620a5d35f2366099c3b286dd26fa4e240a5855f0b6a3a1a1acd35f2366099c2c581450a7a24821a4cf250a0a4242189c3112cc601720cec3211a22067499342a788a247343c341e98c86078a0ebc3bd0e9e0fe437e885311de18d422884531392447c07584c92d19064617a81259e661de43d492df22a2473c94787250e6a1ccc092928f05ea4b7c36f81d703da06420ebc5412a4e3abc7c485890cd60c3c35d923c824b15047c286b90a3e495433186612e2e07a418980b703ae0764753938f02f2347c092883513e20a9cbc5956f18e90bd61a486df042a23ec0638f330f1204341ac4215818e0d2479986df0f120bd40868ef7130e1e9439a8749082608545f68c6903c60edc661854f0b4e1b3411b944d2cf623bc3128b49263222344c68c76842b0fe45ab89a9184230cc2a785ed03da439c05b8b912a4e3abc18b955b00ba37b4179840f166d031e36f821505f6031a1d4c32107f21a9c2bb9125259220ec47796050caa17d2063c3f90d4e) (q (ReplayFast.packedGroup 6 0x224c85196a709f2025c0858c850fc61fa43fc886f0fa6477c05c824b051e084411881f70a72141c0c4827b119d07de147824b0dc20bfc0598c51204e5194811409997660264480929681332f04357847909c622e443b937b09ee4dcc12c80e9098e0a7404c868327e207da14ecbc108f21abc43b937309c613dc07488b926f6085c4c5898f0bd65d8c37185070a724824441921309f2222c447889f11fe59743bf829d29fd13e62a884792d4e05942b44217978223cc3de890325d907de0fb8683042d13d668d8abe89df523c88944578c7a55721fbd16722c90e8e21b83a287eb416c61542238786088c65043bb8ed2229200dc195050e006a04ec09d04fe09f4bb242158dc206e617d81b8809706740258ba90806085464a841f095d012e10a8c95009630ec1dd8bf32b522b3a1ddc19d042a325436183f6842b2b3c1fa8c8b033a1b8410a8c81077632443af86db2826471c333841318760ea45f943f5959e06741fa86c507ee2fcc33387cd0db630ec27f8c9087ef106c0ce82fb0d4e0edc3a8885b2c7a115ca3c84ef17510fd60ce86e119020bd4567419d992613d436b83f519221ea427c8c3b082e0fdc5a7852517e60edc0ce45258f521b5c29243f789f230ec64984f50f521b5c1fa8c9105e60fdc4ab8bf30a4b52bc56744f989ea324c3d483f519221b3446e8bf3046e106c27c8b4f246220ac3dd911289f3324c27a87a911ba2fcc35d84f917525ea4b4244f989ea324cba98c8b0f520fd4648831d07624944858863d247a320227ac3f519221b3464a8753083e012c3c88c3b121a242c41e87bb09ea2ea44e1912f17e613e45a744f587ea32540258c3b19221b343a9841f0f220cbc27a8b4f0d0a10244b18c8e89eb0fd464a8c910d9a1d4c39b44ef8c7a2d3c5218c8e87eb324c1fa84f5192a012c61d874b09de2ea436a96f12dca107c5a7890d107a22b44e4863d265208cc567924909be2fca27ad75309df13bc5d484f52de22d3a27acba919161a8c61d84f509f3137c56744f59752322c3518c3b0daa0e0c35d878917e6107425182f1081a589cb5e813125121cd431d40478daa151c02343f599262b3c1fa84ef943a32521fac04b187656a4b158bf325ce2d3a025d39d0d4e1ab46478c93083213bc0578ba907ea012a277c3d30f1213d464884ef129d13d63a98d3489df1d9c51043ff87fe09ec2d7437786ee33841b3893886ef13bc1bb8ce289df13bc3598c8c89df0d9c9ce8c5885df0fe4177436789f20d9c2778aec86cf0d9c27a44f989f22d82290d1a906f65b5a27cc36705e61014889890510aa457460884f5a3a22bb21b3c4f519c61b441f9840b081a2eec5b082f3223230441b38aec89eb0fcc2058bbb09ea0ddeba9837719a513d6670885b182210ac1bb8cd32ad25d4c65a8ce128261b4c17d906519bd0dde576837719c613d427c8c11076e296ca2684ef16c113e66718aed09f2474462c44f987f23d7227ac37719c60fcc27a8f5d18b113d627a8aed06ee338c214840b17760d9c8fc8b6089eb2bb41bb8ce314b6102c5dd84ef2de22d821bbc57115da334c1bb8ce1042a32d41dd8cdf0db61d7ca098667238e104c60883a918b10eee35397390922230446183bb0f76236c8c7844726250dde3d481250dae52bca3991cf25be10b41bb44ef850e304486186a523f2338c5dd8413191a1d5c36886b312fd137e21491f886cf44bc47c911522864eb462c87cd06cd0d66254814b06b21672244c6c107f2419223dc15b242e04fa0a5c4a9029511960b9828c837f17742ea80b280731b840df4003800600e2210c0030cad0126001804887bf000c40541138006044a1a8c00306a10f1e00189208167000c05940b7800602da098c003026102b600180ac8723000c2d64009800600221bdc0030cdd0cf6001893e83ff000c0ff430d80060c32199c0031d790c660018df88037000c00d42b580063542146c003134d02ee00180ba8457000c3584221800620d20fcc0030441078600183908317000c4654123800607e2051c003146d027e00183328123000c516407b800618a203cc00323c901de0018a1480eb000c508405b800627f202bc0030245015600189f4806f000c4664029800600da011c0910007008c014800300aa07b4498405580aa015c70240598d9e0cda001c0590005008e01480230006176c02a805703b624bc9cd893680970c7c3a593d080530694011841f005224dc01481830006012c49880598ba6162a025c02300061d542ab85bf0f2e1b0c4948541128500a60c180230006016c02b9659032a104c01489b5138a16744e087550aae16fc3cb86c3137615044e94029acb2060c011841307f235e438d92c6804b1d549784023804611ec03a8023004a1ea400180570bca51dc296804b0f360bd433385210052274c0f19683132900a601482fb14de26c44d4402987f200a45378957135100a63538d010051012e4a1891f0d8e0fe417d8ef48053294438f899e804b015c02a8023000617940f0810d125d008e03a805900f2137ca3b80230052028c18b804b081601dc0128a6f1352257c11b840505e640ca03bc0230052012c205807500f20c5c051800300ee01ecb12854b0a560f3c9368dec8097008c01480a328ee01e403b83c700ea0c5c02c80c514de26a44c4875b0836100c1d8831d0d9a08dc377903d081a) (ReplayFast.packedGroup 6 0x97c2c795731cb5055e0058d1304a2093412981571c52376472d87690b1e164c1c584dd06c9055e12882531c5255d472d400b8016058c6df83750be217b40ab8df104722064400817300be39ccabf8e508017058c1ba85f10bda055c6f882391042217c00585ef0ae205342c98e591c9a564c24d8e5109fa142c6a680d30dea071a0b1c3750be217b40ab8df10472208442f85ef02c615c40a685931cb23934ac9849b1ca213f428592911a99058e1ba85f10bda055c6f88239103601440058d6f007a17bc25a8da502161ec4049809b286e35320abc1571b7e178c72f415d84c601520adc5931c9a014c02f8063097a56220abc39d1c8a0e4c2218e28824f03b40758e511c12098c146406b9a26094412f82571be2396c6ec839b07420af2032d3ed1b49018e2f785ed0ae2164c72684bd092d006612782531c1202ec72d400b801601946df8d1303da0a7a005c0631c5205cc689824b04b6094412f82571c1237c472d8dd9051a0e6c1d0917f01ce13741ad8e511c92008c6b0858f01f6353400c8d2b00163932032d17f00c638a41ba85f10bda019440c82391be20e742218e4480cb018c6508e2902e6017c400844d1c1209a41468e731ca1018e0b9805f1a260a141c9814d22fe37c41f183c306c60144a938e4910823764aba957f008209340f68e5105a236fa02fc5f10bda01ac02f8dbf02c2059c0ad8d6f1c52362c0328375072645fc6f893e300c5019602f8dbf02b6362c0b08d6f02ce38a40b48e5502ae344c060405f80be01940368d8b02b2067c6b7406d8392049a032c05f00ca01b42f78da5035238a40b5816302ba39546b78d8b118e3aec72c81cd0ae2164c6a68e4d0a160a520d4c1b71ade05646c581651caa017c68981fb015e07b40d441fb80be0f22031c5f10bd6018a02fc05f1caa05940fd4063867e0d8c031405f80be362c0ac81fb836e35ba08ec1b31a55018e10d8dd880bf07b41ba806300be01ac2f885ef0bda07ec6a6820d020e047408a8da51ade026c0b187b11c52206c1c982391be108361ba806d00d6055c68985f10bde17b4a4f943322e215c42c78e4d114a125c438881f047208320fdc06d00d6055c68985ef0bda03cc5e9949f286645c42b8858f1c9a229424b8871103e07ec106cdf1072638a48bf81631add07ee2f885ed04720dd4068802b0f9d02e63609478816b100c4e492b30f0d026632581ca8037085c05c818518c2006c26f8af48037061402580b918c2085c00d809918320c7435784e31472100c1d89381227e240447f88f9120a21dc41c889f10aa0d3ca58810f0412084c27d84f7098e03a405a8cef0dca5d7422c40b5816a0a1c35d922e830f07b405b4185813206142a884790036061c2b4856d0d5e1dac1a181fb11724dec1a2931c83f724043c34187911e23fc94b41858172085c00d8099188e061430085fd08061dfc47f883927962ffc26f8ada830b006c04c8185111e23fc356882e830b1ab40c28607115223fc41741858d5a15442b685690bd60d341a2877f053a23fa05cc01b013207ec2ff80b911f2511a05cc01b03f6180404c820d0bfe00fc10b828f113e0b2c271823314720a0c1fe82450b824a144808185030e156405c4283846628e404c801b042e07ec16591430c0208342ff803f063e0a3c2f582e3059e20c42ac855b0b72138c18f83fd048a0f844808283017321dc3d984f709f61f4407480b8859f28e4271889f0e3209142e18901030a061c43b84f709f6131c07482cf29fd0b8e1198a390132006c10b81fb0596138c44f8601041a17fc01f831f051e17ac2ab8831048a160c2e18901101a06140c388770f6613dc27d87d101d253fa119c099003607ec16585510c0208cc2b4888f11fe0912167c7d110ae1ecc40685030c3e1262119c09900360c7c2f58232859717ac64a85510c0217fc1fe877f11fe223c2b4831f046715443b5883083f709fc0fd410f821e042c2e141fb813207ec2a8804b046623e4122423383f6154402586af09c628d451c855b0ab2026418f85eb2286233c1fe89930efe0f8447f818710725ed41a9816302561f8c3d682e30f9507ee04c831f0bd608cc0fd8830846708cc04c424587fa1e1a119c3fd24c107ee04c831f228607ec1fe824507b507ee3a4801b0bd6138c35788cf0c3a1abc2f584e3119e1afc04c889f063e006c31e83fd0f0e170c515890111fe06140c388b910724dec3038353069e28e4676847302c604ac31b87e3046607ec3d6424587a6486200ac0150f85085e10b8b5b013217ec8978901104a0b9210bc099042e2d9c8978901104a49d210bc01b0132085c4b0896504890a763b59244848b11e435784e308061dfc09e890111fe22e443b888f26f613ecae184f90426025c26380e92441085e04c8827112d006e00d82cf013107de0a59486803702640fb804b0d5e208c201877f120222e4b1c86030412084c23b804b08061dfc482885511f2450c480887719de2d9c57a801b042254e46304211881a58a200dc4030d7628d451c82f12a723184143840d032a474400d82cb255e30646ef8cbd016a0c6c1d884632702113c298879483ef026435681f708061dfc1de88ff270222b438d89c883ef026435688e70ace16ea04cc5fb0bd62ecc4c7898b1782138c23c86af0aa2085c04c887923064a6412280e9116622ec2d284c5113e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e2005c00b00f201b46d2803f1c9201042f885ef0216021c0e68d4d009a026c3d6885d0436175c72a4087801601e40368da5021600fc724805f0bda4e342b8808710d63cac72685931caa159ca05821a810f002c03c806d1b4a042c01f8e49008217c42f78859043639542c98e4d00a61ec404b81bb1a5501e60ab80738baa397a035ce5100c7177c72f405581be467201fc06b00e636940058063118e35bc02a8e091b7e00fc3f4863f089a0cfc1e48e28807f018c01f8e51001617bc4368079262215c42c98e592b26393203cc86d0016018c6df803f1ca2015470485ef0bda3954262956f1c9a113424b8e290ae20552039c00b00c601b4a97815d1ca9018e02a8e090016018c03681d500e5018e0318e5880e7041c6df40639b4a018c032d56f1c99018e01f8e5100c6395426280551c1203bc00585ef0a0615e414a8d4d039a02da031c0551c12002c689817301a636fc0328da500c635bc060816280cb0154704800b2782074c039406381a636fc02a8e0900c6026c0a740638216034c6df803d007e394402f85f10bde39cc40087ad00a6019201fc0551c12002c01f8e5500c636fc03c808680c700fc72a800b00c6021e04387ce80c7571472680551c1203ac01f8e5502e6002c02f81e7100221a472c806302a6021e019952080c705cc2f785ed0ae2018c24d8e5b0a1607246a68df104ce299a01fc4d300aa38240708dbf010e036401f80e702e2058a073c00b118e008c8f580fd038d036601e803b1ade34ac0b680fd004500fe01f8e5b09920154704825d010e03846df80eb09a607fc726846101ce050c01180f71a9a013406c40e780be562c6a6804d2b0900fe0708dbf00aa38240058d13039e056c6f8816b1c9a00fc0ff825b04aa38a46ec81fd0fd61404100403f9a2617b401e803f13de07ec6b78dd90c5a00d407395d883ff014c075805f0bde17b43dc8869092e15e472c41fb807e4fbc6ec416b88c2145c304816a839f0154704800b1a2612ec72684610a2e18240b581c91be105aeabe862f0406144c350408780aa38240708dbf02d6021a0e4c2d505ae39140ec8d4c82d7056c6f8826502c71134714415b85ae053e6a681d9020f111472240878496022c04380e11b7e134c02a8e09001617c42f791eb029e231c6d2802b020e35bc0ad803d1c520ad44f08e5b1be2132402880d1117a353404d87ac81c3134c02a8e090016017c2f885ef02de28cc03681010496369406992ff118e00ac0838d6f007a056c71482b513c2396c6f884c900a203446a680e1013623da0adc02b0ede396c0548df105ae03446a640d380aa382403cc1cf039a01ce72282db1a99015602a80731c52034c6df816f00f6396c2f0807881a701540398e290016056c75d8d6f02c6395423280a7049609a46d280d31bb1058e00581e502b9056e02a80731c52134c0b1815b1ca9058e081817308ca01ec733824b04d2396c6f8816b1bb101ce137807282bb169405b415b80aa1dbc0ff8e5a80f31dbc72a405580aa01e40abc00b016d01e602a8dbf02ae38a4728817309aa056c72d82711d4e01e46a680fb1a5616dc2f785710b2639647268e410fc2564a0adc17301da002c02f85f10bde097c263815d1bb209a40118d6101f63534695804d0076509404a815b0f5a041c0a9415d84be002c01f815b014e3aec6d28d6f01a715fc106405582ae38a400581631caa135405d805502ba396c71a82691be237640b59311039e07340698e4482d700fc2f685eb00c6056c3c5887082c703fc0b781571c52058c011827102d5058e26b816a82af002c0b8967680cb23f4726400b82ae37c40fd8171071e39140328e490016092c129824f1cb6382403c80f501a70b846a6400b82c635bc01e80651c9207ec0b881571be201440058e5506ea017c2f885ef0bda08e44108819103e217c0e4826b042e38240398e51098a50943e28d2b01b603b407184cb1b7e353472681cd01a613f424a407389a6040c039421783f6072413583750be217b40ab8df1047220640b18d6f007a0194724838f1c8a01440058e5500be57c472884d3146611146df41c986ea17c42f681571be208e440d881100ca39240fd8171001639542f58dd91a420a3c0e484c50992394472d807b04e6382424382991a5507261ba85f10bda055c6f88239103620442f58dd91a4207ec1c5816306e2208444e881f1ade00f40328e4902e2014402f87c501b60ad472d8659060a1db4704416383f6055c6f883750be217b42f5811522fe507c19f8dd9049a4f92032c1fb02ae37c40328d6f022a0724126941f1bb101960058e55098207ec1c78e4502ae37c41ba805f0be217b42b3816310ca219c40f87ed0472093c1708e091a9a03d4af7806483f7055c6f8800b1caa0dd42f885ed1c52094411c881b10b207ec6b782171c92086e2608162842f38a40ab8df104a20dd42f885ed0472206c40881fb1ade08346ec900d001639543b78e5b0427135c30795d9006a1212106c5f10bd60d2c10d41fb8016395471481571be209443b78e5b1a260724724917f09ae3284073826d0c1e535a0e4c3750be217b40ab8df104722064028800b1caa017c02084c10f7206dc0e08dbf03530394695416b8ede396a0b1c5ef0bd6159c23f4157873a39141c98e29088636fc035c5dd1cbd002e0b9800b02ae37c41c98e2900d6) (ReplayFast.packedGroup 6 0x18486880150bce164c86584b900a6163c2ca900701da398c08a829f06ae45fc0e0814d214e0d6c772806b205a00ec0314061802a401c03385d321aa02dc0598169029a1da40a285470a82028ca34824b21920104260929100c25612035c173002a401c731816702c2429c0608f7480cf03ac07280df20e63b940338f2e806301c42e98015200e13f4038806f006201ac2b890d5016e02cc3b4854728d24324b3584c1113101ae27e801521ae01ac03c81510ba600cc86895590a06432a03cc0b701660074152406b802a13f486b806b03a63cbc284850b21a2432c26684b10ba601ce05b80b3028208f4051406b802a401c0188f7509fa435c7eb810b00e201bca9285d32cd6071c965806b2196142c7974071802a435c86885e70a0623f4865406f81ca037c77294ef1e5d00c6018816d022a00548bf806f016e00540a685e7016615242a380a31bc2328413696f680df45fc018816d002a435c73188fd2196140c28590d11e5e0764533874507860302018ce632c7e13f486b803121a24a44797850b2196165c0364031ac7e005486b852d0a06432c2c985e6802b06dc7ba85d721aa176c86884c5006215c40d28fd702162224b3581ed03763b942ed90d101d2042c03787fd012e00540c4406fa1ae176c86885d721aa1314ab790cb0a06014c0b2803d02de215c3f387c72ae232140328483067e53a200ac1e50bae435401885710bb6434426290d72ade01bc865850300a603a40b2803d07a64e2c9478071218e545c20c83c70d221b8400a8f372d96072a038c031251e10da037d0d721a2432c2818097021605942628f2f0ba20c043f487ff190a0a5c0c440318bb6175c86a81ed2c7e3dd40b2803d271a527c25a8fd721ae4344262807100c23cbc04d80e30a1203243ee87c7049600c49d1839300de431a038c1ed293e01c49c64015860e0c0c00a407181e62f4a018d0a704a2096c12f825700ca411483990d9205a00c4864406dac7e01b44634039851e00e2032d0a704ae0194816406f85c24112036c3bb22fd01ae05080f101a207b403393c501e2028406a97410ba602ca033d3c51cc60aac15d851529dd01968538e6304a2096c12f904520e618ac86c406384ae5612026c1a51fad00c648e846f04d2398c07f80bb21aa00c47ba966b009a429c0bd84812196018c3ef8fa90afa05dc1e84063872a1402018c91d04d2398c08d8030809b02ec1d7802b006611bc13483332cd652ac159804d00bf176c868404d9dca07f411685fb29560a3c05f403582ea008a00cd5eb2d8a3aea005c26d0c1e571c9f7400980e63954026800b1b1600d46b781090012392403f87f72ade006425d8e4c806b01cc01a404d8016362c2bd8e5880330024724800b1b16217c00c403f86ea11ea00cc0650bde17b42be84968013006472a8009043635bc01ac00b1b1606ac6d281b71b7e02dc1ba81c1035254c200cc06b001217bc2f584bf08fa13cc6958019035e369200cc0090bde17ac25f847d003235bc2798d2b037636fc07680351c52002c6c58b1b2a620ecc16640358bde17ac00484bf08fa13cc6958035037636fa01ac5ef0bd6002425f847d09e634ac00c8d6f008203b40bf800b1b16013c02f81af1b4a00d43f2863f067e079c40088050fde1f1c102824b06ea0f3201ac04f0fe21f0c102824b2755006600485ef0bd6006472d84c308fa018c01f401980d617ac2f78009003200d423e403f9ca200d627981c11a5500660bc85f10bd601bc25f84b71ca2393403d8e09003236fc036810110363b7c4088dd904320a6408e401982f201ec70480191a9a365c0b1401982f201ec70484dd0032357c01a4019803200d616b8df0803318bc00c854506510066aef8035203d002600484bf1ca213042e98e54801300646df885d0fde002c6c5803f1caa019c6b7817900e203ac0768127009a38247288df11b4a00241058e2880e3019c6b7804110ce00fc72a800b1b16013c02f8071049601e4704825b04aa38a46ec8363230d01e60058d8b009e017c433804100e2092c01f8e5500ce35bc0bc885d10d20a3472880791a9a03d4420808680f300fc72a80671ade05e443087d110ba21a402080911c9a01e407d8a691a5502462f785ed0129019e00c8dbf007e395442c880300ce024204ac5050929019e00c8dbf10ce1fb443288170016362c03380eb01ca03b47048d2b1ca200240228e29067e08347d98dd88123002cb0a8d8a807f00646df88670fda002c6c5803f1ade04242b39610809b03940d38d2a807f217400c8dbf007e369400c8dbf10b2200c0058d8b034e266c695403f8fde002c6c587091cb1006642e8041009a006472a8567007e35ba00cc865103e01b443087d110ce2174020800b1b16013c02f85f10bde1784728809101b603fc07980f900e238246a68d2b0032096c12a80bd012a37c47148dd9051e1eb41fd81091add02462f08e5102fa219440f806d10ba21a4020800b1b1601e4043ce4d2b3a396203cc86710ca002c6c5804f00be17b42f584cf1082092c03880ef1c12399c04882691be238a43c58dd880db002c6c585ed098212fc26184b71caa394472d8e4d02fa0404054837b1dbe37c47148eed1bb1013643387ed0016362c02693f71add013642e8041007f002c6c5804f0be217bc0d9819f1a56369404b81110f59002e0058d6f036e)) (q (ReplayFast.packedGroup 6 0x3e847d185791f39031e2208ffb087e111482c40bf85e62d92053c10d0095029619789fe812b103c1874089883e029a027c04f18621d2cb72890b0f764a5c5fc404f9566022460e8075185e1b5c3b0804f0f4d02266128ab300ea30bc0f6808918621ea40c896af25be02dc6038749185a16940074089a736304a03ac07501120434609408980ea30c496f9609185901d603a809517d22e3404495a080eb2acc03a88f90aa6444c5f4962b1515025604a890b0f764ff45c64095971a2acc6b1841323f22a2c897808991f201d688a841f1ac5013e0278c2f085a2fa44d089a3082601d45c681d72ea6307203ac191180e10b45f4807507f2013c617840f0f52001203acf391a023092027c42f085a104c353804f00ea2fa44d189a1180e1b1c17782fb07f2018442988d92daa3bd40da83c10d320ce203ac42d082601d41db80611d8101d63c49413082610b496f810d0752316a02bc3590952052cb7385230b3a50e405b40358de21bec3504007806a001c6bf832f005246a41f791730e263e7c057877b03560db4aba858d2f163504aad80bf1de64b0a003c007065e031c0578035035658941f780572e56549cba9807503c216540ed966e80af0cbc063938e800f0cbc1b680c7005202bc00386d711ba02241e7940f2d261a1435d80570e16455c3354089865e0db406396252d260f3a003c32f06e2001c34d81c6800f0cbc1b8836d018e00a405780072d0a45ccb49830f025a0224a3a83cf04c20784b2b85e6800f00a42f38385065e0db41c680a50f9a1dec05780c7011e15742af87330052354c745858d07ce104c1d785b300521dec0cc84ed090607e40038639138e0254572939715c50296197836d1aa60f9c1d780c700520cfc01a817f079e18cc1ba918b0a460a941b9408f8712556a01ac5e700530cbc2e980350052040c063808f06da151c052408f8266028a014c0350052176404780c92dae45cc6f685490a8e02fc21c40c98bb200d46f685d309b61524052c0bf016d00d62ec832f0a8e0c6406380d107de5b5c2908e068053176419795a90d4a0324b6b84db0052040429089ff006a0daa014c6a501921764b6b82870d2e1a3cad484db0ef606548f080292d0208ac05281c6806b09b401a408f8f525abc04785d30ec602da047d6af0ec60cbc4ff819f02660fbca1680c907d6589434785212dae023c703831880af0cbc057838300ae08745258206811f023c26d84d32bce45dc1b540d1833e260c135836c81930cbc081972b018f09bc39040c186da0dc4135955a80530cbc1b58429085a5af401481d11bda00ce134938e80530654352828905161a7c34b868f12e204cc197842d08525af44b4836b015e1dec06383112e263bc4060870b0c1e076c01481530b3200ca063c1ed1bd903060819480817f0f0c1e28022817b290c15a92fa81770c34b2240a9877a2eda053c4171595026e04d8ada81431aec1fb409b85a61724569409595ea0b1456d409195222a242e48a86810f12a40a5859c80ff1ea40df407983da02ca039c5d30bb602ca038d1a715c101be9cd804a80d701ac566873d009501ae68d978e80cf104458b800480cb0f6421840638eae5bca030c2fb06dd017e09b811880b71074251405387b21082001c5dd0005013e37080c6809b1a9c1df40458e76244201fc5c711d100ce02d846c80632efc5ab8ba2804f42b4870876f21c900668708fab21be3f648c990e2802b13746af4005800a00540319006802b00140dd8ee501d2017a002c02721aa00147d480151eea042401e8009006200cc2b2803f219612ec00c87e70fe657a409493fb063a26dc99083b904b2492a00cc0151eea00147d48159100a221400c81e7200d006602f804d004e435401f90cb0976005401880332cd600147d48f750212056401e804f21ae00642818f2f0a7201fc00887f50c86477c86c942100c900fe0188015004e00ccab7966a806700147d4801527ce3dd2018c027000a426a013c0051f5200547ba810902b200242eb900700c6009ca9281e71002200c3f787e511aa542402285710a9e0c741d99493214e20dcaba834f04b24362013c5d7200e018c0028fa9002a3dd40ac803d009e561401385d321a1009e2eb900700c600147d480151eea056425c84c7219643640f388010fde2354a848571004d006686a80051f52044486b909b0a1244d403f4015836e005400c857121ae00147d4858509ca432a013c375000a3ea4aba915f004d00660028fa9200e018cab281ab1fad00560028fa9200e426c05b8063007d001600290d511fa00548038063000a43540b980610062432c029806f21a212e400c8ebb014e054c0358f751fae00cc0f3922d007a3ec440088072b0a3cbc434886f2c1e092c29c90c908ba13cc24a8ee50c8a380426e90d88033432c25c8053002a401c031817300c200c42db957709ba432486c804108ba019cac2816702c2429c7ba8393022a19d482280190382507c3108ee50c2e47d42798ca680cf097c129806680df001486a817300c255fa033d0a707264112031c0ed00ce4342002c0610062005480390d70b4a05a42f380b70166019c2a485470a8201e4039814103ce12c401188072196092c25d85790009018600a900700c63dd40b080610bce164c86590d10ae200c400a90071ce6200443495952ace432422d960e80c7) (q (ReplayFast.packedGroup 6 0x86086807f15e9005e9ca81e280271a9421c40118022176402e401181f6004403881ed01e21b8400981ab036206bc0ea81d31c4200d400b956f004200f47f48eb91e06101406e403da922010401e8ec9087e3b2a020cf19087e3c6a01ec61101ba10147b040359d023fc200bc0171fea3ae478195631fd9005e9d8801710e620240f3816902c23d9a00bc5390a7603240798509087e3c62009c071002207b405b80f10dc203dc009956f002e05a401a8fc916de39cc2628807007a21bc75b853a806b01c400881ed016e05340a3801326ea03dc07886e12ade005c0a080351c3641fc02088a5026a3d942b385731b2a03e47904041873e0e5c708403580e200440f680b7029a051c009937501ee03c4370956f002e05a40a085e701da13140f38803100e484c437853909fa00f402081d900a2015401a87672a5900d627e814d028e4dd44528519012e12aca0484670c5e00d41d283e50089025e0a6814726ea229428c8ffd201e591c02284110d765c0c318826080ab0e4c1cb88a529d2552c91a84b080a3384c4898d24808b05040a683a5008a1464208828f29c63b2c2218ec6808303b437081e7100e21bc29c84fd0282053408281df071e0e740209409047a275a020c0ed18fa370cac28041049100f607686e103ce201c437853909fa55bc0a0814d038a0704a7781df071e0e7c1cc839d201a00f46e180411e3a1424841404181da079c40380412b0a108c0288f0e807b1344255940908d251c411e874700461d0c7ed93c71c19005e84a908f1ee642047e593b1007a14e429d850909e63c8c76981d9038a005c83c403d910621cc90988091226079c769816103823d9a009c0f700e207b400880f10dc203f40099095211e3f2c8448503097214e444088730fb220247ad81e71e4605840ec8f6720f2070c00bc43f20dd004e03881ed002202dc07b80fd029a03c42f386e101d605a40f38801100e1fe4437801321223f3484584c50a7214ec1a481d920f6005c0c6841922f5005e8d7929306b9004e03881ed002203dc07e816903ce201c43780f10dc2004c7e48fc7098a140c29c401380e205a40f3880710de20043fc8805002207b405b80f10bce1b8400984c50a72140c01081d920ea0b7c21f905f20d60e4c0e181c5206e3d8c767803d0216365458d96cf012e0ab408686230311004e3ec8071002207b405b814d0bce03ac84384bb00aa15e4790835d03b241dc20c87f910d206342e584930026005c0c440fd81da379c07cce2103b2071474040f780e200440f680b7029a179c07886e101d63fd47f98ff11f76131407b8fed2ade3fbc281857906ba03e429c8de71c4207640e28feb23a23fa41ea8109189503e6ab78fef1fe23fd4442888110ae1f643fc95ed1eb6004c00b8f030312076420c8fea81ef3eec7f880f901fa070407b8eb881fb13147ab8ac7238a159c1bb812b11121fa42e3864881f305346f38e2103b207140e08feb23a23fa47ab83d50ace0ddc62b85c918c1004603881ed01e21b8407d80b706ea03f40ed81011fea3fcc7f88f810af6057c262813f0fea21bc008859d2ade041c07c81c11c4214ea008c07103da03c407d80b706ea03f40ed81dd02023e047f9815f1fea15ec09f87f7109e1fd4436886f0fe21fec7dd8ff1098a378c08884130bce1b8407582d306ba03e4ab78fef0a0636b400885390b9e004c9e98e21031207141eb8fe881f3041c0e08e2101f1040637081010206046471081c1022d0466a98847b1f9a15ec7e5411781da3dcc83f81171ec9040eab781031c4253bc084c6d92b723de2081d53108f63f342c28fc682033e647ca8f9701da13140b481e7100e21bc29d853909fa140ca778f932ade394a07ec6e1035606c40d781950582388407e8103067e2c5c14782c32002084c08381e71002200c3f7921302023e54759950d1f21040623d95090201041e7f98f811eae045c7f641039c420b040818f8120c63d5a081c1e7100e21bc0818f991f2a3e5c262853b0a72394c281956f1f25040e831847b02033d9c2bd8f6881fb41c47f4906f1f1e15ec23d40f99ca63adca988ff11d7213cc7f640f7812e0032038c0f101d601c407c80f681f7175402e40f980ba1b8407c819d27522bacbc6929281f303e4169871706b903e69cd93a881ef01c407880eb06ee01742ec85d515ee5954152809b0db2229c97b863d0bee2c02038c07100b903ce76a84f3210501c6078807101d617742ea80b706b203cc9d4841f0e9603e407b8669157616840f140f78e9619f433886c90efa2bc456b81e3120223fc2a897230d020fe445c888f06362a8415383af1a4e0d1c5848209024616bc07b40f98e960cd413c84f101ef2a342d08a8081e717742ea80b706b245ec5698b030d665e92038c57101d601742ee85d90baa02dc3b480f31c3e424484a84c500e201ac89c91410d66346ca4d854d0ab60eec2cf888922fe3da2038c0f31c3e17742ea80b722f601c448587bb252e1e043be92ed193e15849a7832281e703ccbd1917a81e74ea42e58717159900862458f1f004103c60df805c81df2b245ab8af281d701fc02e400f8eb2003a074c40f0009010e9a2804281cf10741db91ec81c320a40ed40df8c7a192c521804e81b30fe42028b3e81a70ebc1f98449088103461db8aae81935a4478d40a58816067c052405f80be) (ReplayFast.packedGroup 6 0x1040378cfb00a6582c95780a5178901be3b0968300de100c5e386852c4233da020c6bb0a361f54020410781ae1d8c3b080eb020e2a1c03f87630ec25a141e482b72159042603f954c820f106c5574101a5d64aac1f840d781ae03ae0ca807f1e0d035e3b1876101a32abc068944c80df1cd420692f50f32001202dd113080a0bcc929401781ae311c61f806f0b920b4c00b8bdf0b9630e41ac81e30ea603ac1f9805b009615445368405083e5b941968b3b255224348968c4081d730fc00b8bdf01ae311c03785cb0b9230e4169835903c61d4c6a5406f987e012c06b849d188d016e06b86d1188d005e06b8c472f22005c62080eb06ea035c6238c45221610749cb81e30a82015c16980d7188e01bc61f401780b62cec35a8017015e035c62380eb0eae107420291131a1a46e4b348901188a078c33e86bf104a196c2a089d880b7005c06b8c47148618f47739395188a196c0f1401781ae311c3ab8017188a1a9c361805b14da4b4202dc0d7083a311a00bc10116762e5407580d7188e1b642a0805b05e2575ca38863d002d04065ca912f080e23fc41c88ad2796585c1da82090c7a16940808c450d72566430a89eb0e4a1cacab7859a820303ac1be89ea81ff4b6402540eb9872035c623875700964b6461f40d79576030e61f80d72ea6030a06bc0c30dae199c169807f03224b7c61c81e303da171c24880b7057e4402061cc4505ea1a9c61c80c305a6155cbc140c380fe039c5a3910b03c6593c5ef4055a2f6004c639805518560c8407583f901ae2f44002840f2df62dca02ac01318e60fe406b8bd1000a103c5b982f3002631cc13d86b501ae2f4419683f925422404482882510aa0a841048347075e105c22840138026035c5e8840b00a9004e06180d717a2102c19796bd16e60bcc20286b5002609d422f92a081af100c06b8b7301fe10348bd800481ff31cc13f8c73080603fcb018d7681ff105c63940d7867e0a3c06b917b00cd035e1de911311fe22b406b8b070f9a33ccb32837681af0cfc1fa8376813b035c04e8b0681af052c588874d0ba616d42d985a50baa57fc58986d901762a442d5863d0c82035a04ec5d50bae2ba42738af50aa2174c2d28adb0d66335494b890111fe23e443b88af111e227c2b58569021e11c423c8b0d013a2c4c17386c523ae3a4c80b84632ec6058414894e2813b2b6c94b89010d6617542e98945129251d4588809d2d99031e362948c8027004c9a3406d818e1c0438281c7022a19d40b6963f00da45c439c873b074a098c2ea859b22fe55bc650970503fa5c4c1fb84a1061901b60b6811522e258fc063870500da45fc3a0859719420e94acf826081f707b403f88fb2ea606f40dd80ef062203fc0214051862203ba018c10101f60144018810702122d5c5c496af0e4a03f44f44051820e00c40848b57020203ec5c8866d045e0142084c1091746040407d80310cda08bc54a410980622e6c083810101f65abc39280fd172900c60188a9500a200c608080fb2ea6039c03c8b8f0b4a04241db964f00610426aff8b90820f2e1c5cc897b12ee1942080c101035a2e1a080c10117021aa45ca410180a20404ba1874b22fa4b645c281ed020634d45c74103829602da080d74317124e6c8be40fb974a2e4c5ab8bc081df03ec0778af3018b01fc06240ef80fe017407d80ef05f601fc96f8b0f15fa0be417b920b00fe4a3c573953f08262c142a881010d5a2c2c081842b15920fe48958005020b103c551410380fe5bd455b868520ae2a8a080c5510e9a17b449e89411a021df4564890111fe10ac46281f3115a239455b840104fa0a04192909f091a123cb6040ef80fe017407d82fb160a01fc96f8b0f0bda169c2a7800f15ce0f6455b80ef19864d044778aa3241608d48e540fb81f6040455f975315d601fc8ec876319cd03ee08097530dc201fc8ec87250ec615bc07e80fa820301fc8ec874925be017446e86d72ea604045758aad15e20edc36682f3150a1aecb9492550c7a2b7424888d68203476439292df00ba237408082d315522b5c2a785a70d9a08dc17990570c4a2a0454b8ad50812515a080c6d7252e23fc45680fd155e2becb10960508ae2be207ed29711fe22b444788a725ee4cd4661863d08de5c1402740fb93b6067207cc0fd01f22ce420f80fb165615040808b2f00ae2cd48dd86b31651040607c8b39112a2cc207dc0f91672107c3688b3101f22ce42e580fa81f301fc07c8b312ea62cbc0818b27201223e444f920f0201040e03f81f514f903f607e8b3682032cac0c88a7c81fb1b8406480f881f70cdc59640f983722cda07bcab717da30cc197842d0d9a1d3461b87912cd22cdc342840912c6013a03ac3af0dc21a9c36382fb037e017418893ff01be45649458ee70396290c46d83f3089201d4454901d0c0a03fc104813b28b20da45f781b300861e7a079c0f727fe12c48ac8a4301e503de02e83f31fca111c80590ad02f6503c25880f32d0202f2079c665208e439486e8621291501668b080591a5d03c62a683ba81a7006c5eb40c78882031c0698443089a41a2075c4271bb9039e36d807f11f503761fc8d4681931b840df40b98b4a039a04bc5ed0d925d8a01ac74d006901c65bc8af480ab4744583405194ca2a6a022c31124160172020c541247a56ec92d403d8ec6129201ac6430171)))) (q (q (ReplayFast.packedGroup 6 0x1b45f0909f00be4812036c5cb17de2b2c84f805f83da057200cc3f307f2017c0638019065a25cc00b9297120222e403681ed03e206dc05e837104122afc9bd8ac480db0fe405f83f300be031c0448041002e4a5c47c911500da0154626874b2c3d01b647c9115113e23fc447890110ee0cb46a18c610aa2428c8018183061231e2024c6b30f26015468d8c60808301241fc80c7002e00641d78089017e017c05783f3252e23fc47c888f115a4454036804100aa1544b328c6b00e6078c9588a53196e31e2020c3f901120102039d1b309520d640a5916d142d01b66a18c6080930fe4063801700320ebc04480bf00be08241139297120223fc45c88ad0092351463040498d664decb328c7918ca46ec56281e3008f07b41ac810280830bf400b4019811202fc1fc8017252e006447c91151a8604346304019803207b41f98ded00920fe400b8089018e02fc02f929711fe23e444788ad222a010421980d680830c2c35d832d12e6328480680a3061a0acc5148047099e13742d981e301420abc6d891b700825d62024c01903da022406380bf00be0fcc0df80491bda01cc03690ac80e70fcc0df8ded017e0224063805f0892402c036d3ff26ee58b42db8223201a0534a7a83dc8033022405f806d016201cc00c843701af42b4224900a80330fe400b805f07e625a406380bf036e175c0d2900d06d210d497f8209044e42b400c9199140902c603680c707e61aec0588ded0376176c71e8710816301b404480c7017e017c21b86bb07e625a48568e7521c6112480581b7201a0da419e80b080db017c1f980c7017e06fc2ea85dd016e3284806821d0356070421b806d0745022621d843d087e104c06380bf00be0fe41f9808903da107c02a8c61021a01747ff8017252e5dbc48088ff030621dc44781df03ba0c2407a817101ad022605f808881af02f463c4041808231aa063c0bf07f210145a587171675031694b92f711fe0a4c54540c38862003a05fc0bf00be0fe41f9800f00fe030c00b80c503da064421792df016e0cc40f185a5018e5d4cb5782bf0e92035c6268c6329062f9a06bc6b300be0fe4a4b863d0c82290c6d88c4f0b8e3192063c9cb17d9031600784310ec601fc3cf83f9017e1b5c56440c387f2005c20283f916860fe420280bf16925d4c5a080c30b8e2cf4092884a8187346c06c40bf87f21b1c17d91a300fe4b7c0f4407580fe06e202fc40307f201d466b8017017e29ac4d280170a5e2e5c17a805e817f01d466b83f90d8e100c5ce801709c646bc4218b9717362694296805706a901d61fc8403172a01d438b8a6a80eb0fe42018b9d2ea62e6c54a8191172e2e84061406583b25ac202fc00f00fe0192021c54100ad010673589cd2cc900f601596b702a500de13f84250da247c2013caab15be15dc55e400f80fe54fc01b87a30082473c5a391f70212009c0f680b30b4a174c15f803d0086003c6054043807a08dc0218c5316ae32ea021c9c7048e010a01ec1e318662d5c675400f80fe2d1c610800f0079010e82a904d0a06414201bc07f239e009c01b8b04807f175c0564037808a009c03f91f72a7e04243bc8b0f15ce2bf456486d309ce171c01b84911546010c43d88c10a22143401f89530a5a14f455b84b30ec62292021c5c723fa2bca01bc3fd063e0a6a013c07f2a7e19b403c8045008601fc084953f0cda017c8fb80c5017e031c0f881ef27fe0c4418b8e651cce00dc15c82710486009c7448aa70c261d8c03a4043817e068402140c780fe0fb400281f11096408403f953f0cda47dc077831727fe4564111826f154e009a021c07f23ee54fc08480bf008a07c40d180052042212c02187a106622a9c07940bf80fe54fc33680b280eb02bc39693ff1cce47a41d24043808638f202fd38b0165014617d80be808b01fc96f805f006a01fc8a881f500a219b4022840d26ca1034002840305f601749ff80b3063200dc134813b1d6a2a7455091ff018e2a62022c07f03ea0112028c07f03ea2c3c028803500fe45440fa8ae7160a017c57e85c7081a2b649b2928d0dce2ada02fc03500fe07d4b7588fb00a61b6c2d280ef06221034002840300be2c1456c83df1545017eaff8b0315ae0f7c550405381f602da01ac041085a1d8403f80ad00a6010421687630ec24e3401a875f00ea15042a385e10962017c205802880bf0f248ff805e80eb06940f8805300fe1cd4957806f037a0fba037d1a9062a1a22029c1a5008210b403f8735255e0112020c76300a601041e496812d0a481a020c7630ebe014c8a68735021203ac080807f00824da4188800723fe42b479682e12081010603f804080a701fc029808300830104758405380fe1cd408480eb02021d8c3af930f1e6901060d1930a800f102c00340358ec21d8c03f8107085a01043bc879d0ebe035c54380350d7611ac1c1911100a601bc78b904d2eb64152037cafb046e2aba029d717229a5cd201ac7610ebe1d8c06b8107082610b454383d300a6307c61086a72db20bec01a80751711014e57e83b72d0658f467a960b0d0a2f12020c7790ec21d7c03f81070f3a10b43b180d708262a1c02083d300a60adc1db807501ed014e3b087790ebe1d8c06b807f020e10b454382d30d661e740208053183e308417d803480a71de43b0875f00fe041c3ce842d0e6a1d8c06b8413150e) (q (ReplayFast.packedGroup 6 0x1c4c00a9195001b3b746f4844d001900ce2418e2f079245e475380332d2e12b47348e0f1dba38c41bf95848107001c75795270b6e03546bf802b061e594420681c6807b07b40ca81df03ba05cc04195270aea00f406a408383da001c0ca91f903be4f1428c81dd02e6331c0fa81490b2a163c05e80830e5a0fc405591a881071dec0418742817b1b640678112810716cc1e48083278a0f24370811f01ea3a9c72180d52b32024c93d8f39001a597c8b091ad1a5d0036770800d215d02e62878aa080a3014402e40b182d2079c7a98806814b01fc9d48aeb07560dda048c1bd015901d603f88dd00fe004c002800f0826102c206807523fe016a03ec07f081a0012039d113003100fe048801d00fe2c1c3a5801300e500d635980132182474a00ec07d15a60294013803f15d65c6c57a800f2d5e007401a8430807f02c4052802700fa2b4c57b929711fe22b444786b90e9e169c2a7971b1c5a1c94057803f06825abc552403f807e3a6a058c0b1014a009c03e8ad30e8e2be4577971b161a007407e40b195a6029401384e100fa17ac058929725ee0de4480863d0c8221dc57d89910daa14b438586bb228a2a1a058c0a5004e01f45698aeb252e240447c88c5222a0a8c8d28af1143a2bd2052c07d15a60ddc57b88a725ee18f428f8b008143004c002407daea601ac583402780fa2aac0138abd240201f4061802780fa2aac009802715ce463c47c9115257e0114574407d80fa2c84574841f004e01f45908ae9002612bc573407d804e2b9c3538927157a0284574807f001e00e42098077027258641778ae31532236403e8a428143009c5738013157a1064257402795ba01ac574810d2ea62b7c566857115c24a4c15291d9006a1d8c013409780262382048c6b315a50226ab787690b3a1354754407780ea4e9400c831300eb00640268013001e01fc0fa842f25be03e41db81b916f50106009878080330064020806b009a01540f6873f16b62d9c009877f11fe22b447c8901009a04f40c1807516da1f34b638b4b08261c74b8c827f16be45ac1ac8b7c80eb1d3c2d380c5223e02bc5924073aef21dfa035c74b0026352a020c01901f2106c0358751076e004c3ba85a5016e079402084530e7e0c9a036c0130e260bc422c91cd0f0101ae00988ef11da1eec88a877f0ce2470439f4019809a00640c8807f2ea6529c62180f903da02dc2d284a7002e2d045d08b3c809b2a140358a87009a2a4400c801315021e1c76d88ff150601fc45683d9198603e2035c04d152201ac03a8a8e80d70134ba98a9080af104c007404d80262a04359804d151246bc541877f00d623e45469115275d0136540804d150646bc544404d95122a2c026806d151a1d941ac814b09524d7c02b91910a825ae2036c01324be240454086b30ea61b2438680972f3e104c13a8a7f268e27ec53d406b809a4d7cb6f863d1dce2a3a026ca8715124e6c542404180265dca00cc01915120096217800e80332a2407c895512b219440758b428027101400c80250082004c007842d1511004e2028025008200641b0806b00260654544401381f20134009406b804a1014020801907e64744544404180821014012806d274a0104202802500da100c59280190626001c0f68a90809300d48a840418e965b9400c80410306242c8e58195004a10145424041804a101402080f9083a1d5cb50919f0082101401280f90eae012435386b3033a4b645a64041804a00641f991d1066a01041f7404980320fcc024833507de0fcc00c91d1004a0106020840500320fcc8e8841f0f12009405781e1012219ec9aa91d5009501263c480190ef60fcc024854100d602bc19788a326921a7c0f6978b016e16343198133018101ae0248003080a009407c87890032100c03586a9163101ae9a481ed000d0126202802501f21e2400c8049009b4d240f686d1017202da024c41d004a100c20295c916450096026840301121d2c0358077004a00641f98049255e44841c8831b08265c8c5c395c9177d0126201808900ee013400c828707e6060c0ca804900e62a5a035c077009a006405096252c56060c03585cb159a5dbc56e40a180ee013420180a10e9603fc5d340a1880601dc012804d235e1aa45c24077804a013420180891716158403b8bb50d9e08ea03bc04d080600940448b8b083a45843c4801900ee2f2c0509449272e2f0c5e78043179901de5c58197050e1dec35e80a5044201dc5e796831799029619d96bc8143100c04480190ac22f2c97b83668113006401296e90099009602680190806107c01282c7059101ce35991af19aa1e4c8dd854d09b22a840fb8a98804b009400c83f3009a1e248e883cb0306100c54b976f1535009600c83f3009a1e248e883cb0306107c3bd8685004a01ccbca8ad480e75dbc66a80f115d5013600c83f3009a4cec8e883cb030601cc009877b15b65dbc66a854d0aae0eec66d40738032004c2018bb32ede2f02026c019080601b4026810d0e5258ac57a404d803201b400983f300e658943428183014a001c026877d11fe22b405985a50a86427c0448c3117fe4d3460c4089a13e037c3bb407388061ca2036c019006a5abc022405f8a7e5dda024c413083a0fa4549404188060caa00cc089017e0fe40208019002e4a5c02488ff11f222b488a805f00aa5e843058be680bf) (ReplayFast.packedGroup 6 0x32401c96e52db2015c5654039804200743a5874f159602e45604021804200f400e801300de01ac0028acb081e03dc01c804c807b004c205806f00090086009803d0136102c00290050bb203242ea8021219e00fc869874b01da02c497280a48137007456184f5002d00f6009803d037a1774002403d802600f402692a111f2445405696ef004100f6009840f000a01fc2078013000a026c3c397990041007600e8b5d004100760748013000a0074026840f01d6003c209803d153e24cc49a81d715ed00f6074809d0ec6035c3538d01007a009a075c01d009a004c002840f01d202e600980f7001e104c96f918f01de2414178885508a20ef405c40e996ba004c002801d009a103c0098aa5063e1e047ac88f88187004c92f878715a900be009840f005d02761e98431001e030c00992fd013a2bfc40e854f15e902760618415224a214c00992fd01d22a9489e81e5013a02da061c0f307a6030a074c01d009a03a407580f380d62ae2074c01300fe03a2075c01325fa0074026840f01230084002408184f6004c17983ff0412241442a88f922860f6c228831b1a6d007600e807f0026020407b806c803b0074040c907004200e200ec6b5003a009c22580210101007600e804300265bfc010806d8122001200ec06d051e186c079801d01d6009a079c303091103ae7dc8013011a03cc00281bd0122027407540f39f72008200ec04d04f6444c47c86b5089603cc588962f00420072079c07f0103340400e4011809a44bc47f88ad077a00440408afb2cca2bc2040c0f700db01ac5884011867e00440378066802301b4026912f0e9a0ef427788f9222a00fc040802700225b942f9408180ea1e3c2f9406d809a44bc47c86b500da009c01f82772c5d01b6026912f11fe22b43a689c90c7a0ef427785a5067e023404080b703ca000c0364081809a44bc4828855067e1da419a808d002603ac0f281f103de114c22c841305e20eb4079811101020fc2075c5e700df01ac0104031a3fe01bc07583bd006101be035965e805b01bc0164007800e00b2022c6e1008900be370802e80671b84019407580ea00b200cc0190059010e021802c807f00fc016406d80da00b2039c07300590036006802c803b0074016405f80be00b2059c6e1016500a6014802c817702ec0164127842200b2092c6e10625048e2ba802c823f14cc016406580ca00b208ecd7b0059046e8d0802c823346a40164117893e00b208ad59f0059044e81c802c82233ff4016410f9f3e00b2085d6450059042611f802c820f2f540164105847a00b2081cd33005904060c9802c81ff5b5c01640fdae0a00b207dd6af005903e6110802c81ef5d4c01640f5831600b2051c0a3005903ceaee802c81e3575c01640df8a3e00b206dc6e126ed035e8ec802c81ab196c01640cb8e0a00b2063c6ff0059031637b802c81831b6401640bf8dae00b205ec6bb0059024e35c802c811b150401640838e1e00b203dc70b005901e6389802c80df15040ca868926660032003d62b0d4a001c0f5806e80d301fcbcb40658db21622030c07f06b9016603f919680a301fc89c4049882e018201ec07f22a100de007842f030d00be0df8004805b00bc01681bf006e004c0178005081e10345df8c5f00f21694253819b19de2d1c60b403786220142019c40d062500be016802f006600f402480130efe23e488a805900ca01a401b8b71198a33c422587cd18e100de009877f11f2355466087cd006d01a6009877f11f2016426f80691aaa00de01b8c5280d3137c009803718e101969cd91a519890166009877f11f24454032805909be147401b8c6880b3147402c406580261dfc47c87cd06b2107c8dc803703c50166678855505a5012601e802d005e00cc35986710cee004c995878109be23e4622841923e100f6017810d002632c400286b3062600f42068c7e807b004c0028313207e103c5ee4033806607b401e80491f1a004c470939b2e861e046298c6911f2040c2fc404997da2d7461b403d802600cc0f6803d186e23849cd87811816308447c8103222a107c8db8c32807b06540098033083600f402487571a9501260868312807b5894957831b11561d5cb9140339a1630a43548ca2805f00b4022801300fe003c16e85a505ea2d1c3c088ff115a427c5f68c0b006a2ff2016c013005a003c03f804508262b24077800522560414188402d80d62c4a015ccdb19e6061467c401580f6149a008c07f009100360ca81ed016e174c2ea800703ea00f4209800d02621b640328df703b603349e280b70ba61b642ea8589079200442db83510ae20054b2f874b2d423ce48cf40159ffe0dfc0154011816e174c36c85d50b120f2404585b502f25a4c7cf80110e264834bc582311136363c76e80151f4e42e416690ae802b597c8b08f0527360ada006c1ed016e174c2ea803d000e0f240ca86e1006653bc0ec8015011a022c042817901aa071c017802d01261034241824104524e3c006801080670f240ed917f11fa271c6978fd5217e3ffc7b890b900d23cb200ac1ed016e174c2ea803d0826001c0fa819529de07640418571002a035406d83c90056597c2c880591e0900ae7ea8fff2aca3e9a00ac1ed016e06542ea85d3007a53bc04185b303b2001c1e486e1005e00b401580930196120cb288023038e092c20680330022))) (q (ReplayFast.packedGroup 6 0xd2015c03d005500d619f80b90f02241442a8bea806740fc043402b802e4a5c47c91151a860144086800d806a0112001c001000600340084003867e000c01883c9005e029485640278aae16f200ac63d0f1a00ac00a8055004e00cc3a880390022000406a833f009e0cfc3e6801b1efe015a01cc74d015a283404740338c7a00fa013c0550c7a005c00980b50e32009a015c02b077a004c31e80c3002d00ae015833f00f60204000863d01aa025c3a6803e805700ac00b4015802e0054015c63d252e26fc47f4029867e225405c8004802b005c00a863d0026000419f80310d661dfc06188ff115a02d4b0b80ad0086020a00ac001011a03041ba8033019609c401580172b7200e42f384dd0b6a00546b084eb0052148c47e8e171aae11ec6ac40398002031c13881ed06321cbc43f805e8057000431e833f002e1e3401580b501aa0312019c033007202fc31e80a8807f02d400b40398002023408c8038806700fc19f80670c7a000400b80a9008600ca01fc001011a030431e810b01520004021803f002e18f4019d29711f24454019841f236e2d740f1403380661d3405a40a9802e4a5c47f88ad16ea018202ec6b3225609fc8b5805c8103006c02640078002001a03ec3f300f901a60f680b080130044004806b00a9002600985d500d61e040f68081019202dc000878111f2227c028920f00c2139c480800903da0cb44b995a911be05342a68739228a170c03b8183017a088c07a964d0162028c03480a902010326000890100d607b404080b712e656a400b86b3021a011413f916b0e0600cc0c181050086045c0118109019a1a740ed81211b5d020620580c9021a0114207807707e64a8420b81c301010326207874b00021b4439b8018818b1d3404b40c385b21e1a019c10d006502fe3e680108097012c5d0804c80ff02fc03f40a9818a20a2027c01b009d009601280a8805700940154055804a015205fc02501a5006e012801a8173009453540b3804a1ca2058c0250a6902b6012812e814f0094bac40a5804a504204ec025131d026e0128a38813300946354097804a33f2048c0251791023e0128cce810f009462a4083804a308a03fc02517a101ee0128cf280db00945db405d804a2f6a02dc0251749015e0128c78809b009467c404b804a332a024c025178101160128c608083009465e4037804a336a019c02519d900be0128432804f1e1c8c29284804b0004036401d8d161a4c03d400f81824f14b9e811a80030044009918f120222bc0008c5d002d000600080c900660282000cb8303da003c00986c705f6000462a80c90142085402e80b30132072c15880db18f218f41be957722e9000617d86c700261a9c13f82ef082e0124415885311b206d417682eb08aa1bac37480e302ce131c0f39585100200043d7400f804e00740c88045006e003c0128b97082600c4b05402780261a9c3bf89010702005a00ec02f0039005e0138057194a00440258017004e015c0ca81ed009a2ffc26f87cd0852010416988f9113e483c64488b700b6029c092405b80ae023405381230bcd01360098057083601340258017004e015c205840d17662d6c1d8805a80970044013805713e627dc20b804b05a6075c5d9807f16b61cfc02d8783202642ec3e0407f8026015c207804c8097105c0138057070e2ffc009814d009632bc0438c89194a029c8d880050e7e44ac2078bb28097009c02b8ca50e9a17b420b80130096029c2a890e7000a03743818bb3081e214c4778b5b23ce18d40c79012804f01b40228037002d001e013800680af01fcb77890b0f7600f4039841f00ae0044041807f0b92172c16995c90f6a1f345fd804717e1020e03f80132c0e59d45fb87550f9a0b4a03fcb5d002d00de01b806c80fb2c5c00e91d1001901d63a7949680e30364002406f9bf6350403c405388f213da01bc0530cda00dc00840538022039c037802500a6169403895ff13de3054517865080e31a9c3be8a73120220b4174406f8022039c01297751f79014e012805280db02fc3bc800f00fe03dc00880fb085e064439287350e661d7c0f680370ba6549c757808f023e0c3c05e807b1052532cab992a702e605e401880e1035e06c400990a51e5242847b68ff90c223b62031c2a90821015e00989ac807b00f4b158010807b10341438039002600f2026c0a7000900fe1438039ac8e0042014c695021e02ecb474027881600a2010c1dd002100760648214802300840138011003a004c035807d1549009e01c8011017a0074143877b0026013419a819726d2104c1de80270182023407c803f2c6a114417881270106087c31e80c325662dd201fc013002200742068090804f00e4026805700220074009840d007e001401380972751015e00e83350ac60042026c02100220074009840d007b000c0024011809a444c48088250d6a00e4009803d00ae004403187672de249d48a58b0d0412024c06a86152ade0452031c03900ae004401e804d222623e488a909d00da009c037878f00c62ac2037c03d004201c2036d11311fe22b484e89c90c7a0ef49af80d12cca5bc457a40578042013488988f9222a00f4b778aa4807b007401c8074803b00e400e806b1596004c07b807f00d900e60358039008a2bd40868013000a00e4019c04500d600ca01cc021003a2a549fe88f9222a) (q (ReplayFast.packedGroup 5 0xc00080a30ba600040f680b70ed2053408294628007001c008806b001207b400b8055014207140014007801e00440358009002a001c00b800d0081000e00185e70b4a004c3c388ff111e04f42a885690ad611bc00e400f800200440358009002a001c02a8005002607b400b878711fe223c00580c1011a04742d285b31bee02ec274800f003201c409e8551074d0066000808d03da04742d98007001606c40e18069019a033c011809f00dd0056001806b00aa00140098011002e1e1c48086b301661f3402d8d01082e0174023806c8013000c0048058800b005c002871700a90016008800300260064035810d000a005c09e878111fe223c53c88ad120221dc2a8800b03da00540e181c50036179c2d295770ad600766ab837f1635006e00080031a36138c359852d0ba6028c27b846300a602dc125810508de11d402580392ed2024ca54867f01ca5614057809c802b000400a4019802e000c00080130016006444a91af177232cc00880090029006600180010f0e23e444f84e3009200dc00480270022029c00ac1ed011a047403285b68017000400d85a5002a0214045801d12e60024207801900161d2c2d5863d003d002e00e801512e6006c1968001081e006435a817f0cbe02bc0bc85b50b4a01cc47f88ad004218f4005895b0ee201d4026874d0206025a010c00100120214045801f8ba6025403c401d80060004009801b0b6a1694035805900aa024403f80490e9e1e0447f88f920ba22b444f863d0eea59f406f80248037004c00b878711f24454b7780030002006c00981ef003a005c3c3890110ee179c046852d002a01540368ba12b8602442378769028a01fca31903502050076001801b0026005c3c388f9222a5bbc02c401b802a07bc09983c50302004200ac1ef016e000c2d28015016600c43a5977c802b00240bc817f177a05cc0f780a1036200bc01040038022007c035802b003a3dfc0008055067e000c00d814d0112005402b80670126185407e8107044a53f4879884120690076035802b003a3dfc04c401d800201ac19f802b0172015400f8015002e1acc76d802d0182023403c801d0226018c014402d805601ac019402b8002007c0088003002a591c2148195005a03fc0559786803f007c20f8011005601dc35a801f067e01f43c0890510aa23fc4568901104a000c80982f3021a0ef48a5803b08b2083c072809b006a00fc3e68060806b1d3c88f867f06bd007e008833f005601f43c0890510aa00d400f8076806b004419f802b00fa35143c0402b807a00ac01a803f821a105c0224035883e00ae000803d002a00ac060808d01e2005c17892971a8a) (ReplayFast.packedGroup 0 0x44002800b001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36893 : (runProg 6 (evenMask 217) (s36893,get4 s36893 0) p36893).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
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
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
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
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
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
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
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
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h32 h58 h60 h62 h64 h78 h87 h96 h106 h110 h111 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u78 Z2378 78) 110) 112)
  have u102 := (R u112 (R u110 (R u78 Z2389 78) 110) 112)
  have u126 := (R u112 (R u110 (R u78 Z2390 78) 110) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have good : Claims4 f s36893 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3469,Z7444,(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R Z4516 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1511 32),(R Z5454 u106 106),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2576,(R Z6438 u111 111),Z2576,Z2576⟩⟩,⟨⟨(R u68 Z166 68),Z3689,Z7662,(R u68 Z166 68)⟩,⟨(R u53 (R u23 Z1039 23) 53),(R (R Z4909 u15 15) u102 102),(R u53 (R u23 Z1039 23) 53),(R u53 (R u23 Z1039 23) 53)⟩,⟨Z1738,(R (R Z5653 u102 102) u106 106),Z1738,Z1738⟩,⟨(R u53 Z2732 53),(R Z6626 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3877,(R (R Z7831 u64 64) u111 111),(R u68 Z378 68)⟩,⟨(R u32 Z1196 32),(R (R Z5030 u15 15) u109 109),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1981,(R Z5823 u109 109),Z1981,Z1981⟩,⟨Z2900,(R Z6931 u64 64),Z2900,Z2900⟩⟩,⟨⟨Z595,Z4290,Z595,Z595⟩,⟨Z1364,Z5313,Z1364,Z1364⟩,⟨Z2202,Z6162,Z2202,Z2202⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),Z7190,(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3506,Z7501,(R u65 Z23 65)⟩,⟨Z899,(R Z4556 u106 106),Z899,Z899⟩,⟨(R u23 Z1564 23),Z5477,(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨Z2623,Z6486,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z202 65),Z3735,Z7691,(R u65 Z202 65)⟩,⟨Z1098,(R Z4947 u15 15),Z1098,Z1098⟩,⟨Z1799,(R (R Z5682 u102 102) u109 109),Z1799,Z1799⟩,⟨(R u117 Z2752 117),(R Z6710 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4073 u15 15) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),Z5083,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2024 u111 111),Z5978,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2928 57),Z6976,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4345,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1387,Z5335,Z1387,Z1387⟩,⟨(R Z2240 u111 111),Z6249,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3259,Z7243,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3579,(R Z7587 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z964 u87 87),Z4598,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u32 Z1611 32),(R Z5526 u102 102),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u60 Z2668 60),(R Z6529 u64 64),(R u60 Z2668 60),(R u60 Z2668 60)⟩⟩,⟨⟨(R u78 Z262 78),Z3786,(R Z7732 u64 64),(R u78 Z262 78)⟩,⟨Z1122,(R Z4970 u15 15),Z1122,Z1122⟩,⟨(R u4 Z1833 4),Z5721,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2807 53),Z6800,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z525,(R Z4107 u15 15),Z525,Z525⟩,⟨Z1291,Z5106,Z1291,Z1291⟩,⟨(R u112 Z2064 112),Z6034,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u121 Z2944 121),Z7020,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),Z4388,(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R u60 (R u32 Z1413 32) 60),(R Z5381 u106 106),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6310,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3341,Z7333,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3635,Z7637,(R u4 Z147 4)⟩,⟨(R u68 Z999 68),Z4674,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u65 Z1689 65),(R Z5550 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2704,(R Z6566 u64 64),Z2704,Z2704⟩⟩,⟨⟨(R u4 Z340 4),Z3833,(R Z7790 u64 64),(R u4 Z340 4)⟩,⟨(R u23 Z1146 23),(R (R Z5004 u15 15) u109 109),(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨(R u53 Z1874 53),(R (R Z5764 u106 106) u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2859,(R Z6838 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z557 4),Z4185,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1327,(R (R Z5149 u106 106) u109 109),Z1327,Z1327⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z6098 u64 64),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u121 Z3037 121),Z7108,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4474 u102 102) u106 106),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R Z1472 u61 61),Z5420,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u112 Z2498 112),Z6374,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3390,(R Z7397 u64 64),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3475,Z7455,(R u1 Z9 1)⟩,⟨Z864,(R Z4524 u109 109),Z864,Z864⟩,⟨Z1531,Z5459,Z1531,Z1531⟩,⟨Z2598,Z6453,Z2598,Z2598⟩⟩,⟨⟨(R u68 Z170 68),Z3696,Z7668,(R u68 Z170 68)⟩,⟨(R u117 Z1067 117),(R (R Z4913 u15 15) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5662 u102 102),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u117 Z2738 117),Z6646,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3881,(R (R Z7841 u64 64) u111 111),(R u1 Z389 1)⟩,⟨(R u32 Z1202 32),(R Z5042 u15 15),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1986,(R Z5831 u109 109),Z1986,Z1986⟩,⟨Z2905,(R Z6945 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4300,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1368,Z5318,Z1368,Z1368⟩,⟨Z2210,Z6182,Z2210,Z2210⟩,⟨Z3211,Z7220,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3536,(R Z7511 u64 64),(R u65 Z27 65)⟩,⟨Z911,(R Z4567 u106 106),Z911,Z911⟩,⟨Z1591,(R Z5484 u109 109),Z1591,Z1591⟩,⟨Z2645,Z6493,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z212 65),Z3750,Z7699,(R u65 Z212 65)⟩,⟨Z1104,(R (R Z4954 u15 15) u102 102),Z1104,Z1104⟩,⟨Z1808,(R Z5694 u102 102),Z1808,Z1808⟩,⟨(R u53 Z2756 53),(R Z6728 u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4080 u15 15),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u57 Z1254 57),(R Z5090 u102 102),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2028 u111 111),Z5986,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2932 121),Z6982,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4356,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1391,(R (R Z5353 u102 102) u106 106),Z1391,Z1391⟩,⟨(R u60 Z2250 60),Z6258,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u112 Z3298 112),(R Z7256 u64 64),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3594,Z7612,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z969 u87 87),Z4618,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u32 Z1618 32),(R Z5532 u106 106),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u60 Z2675 60),Z6537,(R u60 Z2675 60),(R u60 Z2675 60)⟩⟩,⟨⟨(R Z303 u15 15),Z3797,(R Z7747 u64 64),(R Z303 u15 15)⟩,⟨Z1126,(R Z4975 u15 15),Z1126,Z1126⟩,⟨(R u4 Z1838 4),Z5738,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2817 53),Z6819,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z532,(R Z4119 u15 15),Z532,Z532⟩,⟨Z1300,Z5111,Z1300,Z1300⟩,⟨(R u112 Z2076 112),Z6057,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2999,(R Z7030 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z732,Z4402,Z732,Z732⟩,⟨(R (R Z1442 u96 96) u124 124),Z5389,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2413,Z6326,Z2413,Z2413⟩,⟨Z3355,Z7337,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3642,Z7643,(R u4 Z154 4)⟩,⟨(R u68 Z1008 68),Z4691,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u65 Z1700 65),Z5555,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2715,Z6578,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z347 4),Z3841,(R Z7800 u111 111),(R u4 Z347 4)⟩,⟨(R u23 Z1151 23),(R Z5011 u15 15),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u117 Z1909 117),(R Z5778 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2881 u64 64),(R Z6855 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4254,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1335,Z5159,Z1335,Z1335⟩,⟨(R (R Z2157 u46 46) u58 58),Z6118,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3041 121),(R Z7115 u111 111),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z785 78),(R (R Z4481 u102 102) u109 109),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1495,Z5425,Z1495,Z1495⟩,⟨Z2507,Z6394,Z2507,Z2507⟩,⟨Z3417,Z7424,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3489,(R Z7471 u111 111),(R u1 Z13 1)⟩,⟨Z877,Z4538,Z877,Z877⟩,⟨(R (R Z1548 u96 96) u126 126),(R (R Z5465 u106 106) u109 109),(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,⟨Z2607,Z6462,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z174 68),Z3712,(R Z7675 u111 111),(R u68 Z174 68)⟩,⟨Z1079,(R Z4920 u15 15),Z1079,Z1079⟩,⟨Z1782,(R (R Z5667 u102 102) u106 106),Z1782,Z1782⟩,⟨(R u117 Z2742 117),Z6666,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3885,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z5050 u15 15),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2003,Z5865,Z2003,Z2003⟩,⟨Z2909,Z6964,Z2909,Z2909⟩⟩,⟨⟨(R u78 Z626 78),Z4312,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1374,Z5323,Z1374,Z1374⟩,⟨Z2223,Z6206,Z2223,Z2223⟩,⟨(R (R Z3233 u61 61) u64 64),Z7230,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3555,Z7567,(R u65 Z31 65)⟩,⟨Z916,(R Z4572 u106 106),Z916,Z916⟩,⟨(R (R Z1600 u87 87) u96 96),Z5498,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2658,Z6502,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z219 65),Z3763,Z7713,(R u65 Z219 65)⟩,⟨Z1113,(R (R Z4958 u15 15) u109 109),Z1113,Z1113⟩,⟨Z1816,(R Z5704 u102 102),Z1816,Z1816⟩,⟨(R u53 Z2760 53),Z6742,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4088 u15 15),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u121 Z1270 121),(R Z5094 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2034,Z5998,Z2034,Z2034⟩,⟨(R u121 Z2936 121),Z7003,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),Z4368,(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨(R u32 Z1395 32),(R Z5359 u102 102),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2264 u48 48),(R Z6282 u111 111),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3319,(R Z7275 u111 111),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3614,(R Z7622 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z978 4),(R Z4632 u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5537,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u60 Z2680 60),Z6545,(R u60 Z2680 60),(R u60 Z2680 60)⟩⟩,⟨⟨(R Z328 u87 87),Z3803,(R Z7758 u64 64),(R Z328 u87 87)⟩,⟨(R u23 Z1131 23),(R (R Z4993 u15 15) u102 102),(R u23 Z1131 23),(R u23 Z1131 23)⟩,⟨(R u68 Z1854 68),Z5749,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 (R u23 Z2821 23) 53),Z6823,(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩⟩,⟨⟨Z541,Z4148,Z541,Z541⟩,⟨(R Z1311 u58 58),(R Z5129 u102 102),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u57 Z2089 57),Z6066,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u60 (R u57 Z3003 57) 60),Z7038,(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨Z739,Z4407,Z739,Z739⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5396 u109 109),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2426 u15 15) u48 48),(R Z6346 u64 64),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3375,Z7343,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3649,(R Z7649 u111 111),(R u4 Z158 4)⟩,⟨(R u68 Z1015 68),Z4705,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1717,(R Z5562 u109 109),Z1717,Z1717⟩,⟨(R u53 Z2721 53),(R Z6597 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3860,(R Z7811 u64 64),(R u68 Z361 68)⟩,⟨Z1182,(R (R Z5016 u15 15) u106 106),Z1182,Z1182⟩,⟨Z1931,(R Z5792 u109 109),Z1931,Z1931⟩,⟨Z2890,(R Z6873 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u68 Z580 68),(R Z4266 u102 102),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1339,(R Z5168 u109 109),Z1339,Z1339⟩,⟨Z2189,Z6130,Z2189,Z2189⟩,⟨(R (R u60 (R Z3073 u58 58) 60) u64 64),(R Z7127 u64 64),(R (R u60 (R Z3073 u58 58) 60) u64 64),(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z4498 u102 102),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1499,(R Z5443 u102 102),Z1499,Z1499⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6409,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3424,Z7428,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R Z7482 u64 64),(R u1 Z18 1)⟩,⟨Z887,Z4552,Z887,Z887⟩,⟨(R u32 Z1557 32),(R Z5472 u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2611,Z6470,Z2611,Z2611⟩⟩,⟨⟨(R u1 Z181 1),Z3727,(R (R Z7686 u64 64) u111 111),(R u1 Z181 1)⟩,⟨Z1088,(R Z4941 u15 15),Z1088,Z1088⟩,⟨Z1790,(R Z5675 u102 102),Z1790,Z1790⟩,⟨(R u117 Z2747 117),Z6682,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4058 u15 15),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1234 u96 96),(R Z5076 u102 102),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2010,Z5962,Z2010,Z2010⟩,⟨(R u57 Z2921 57),Z6972,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4328,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1379,(R Z5330 u106 106),Z1379,Z1379⟩,⟨Z2235,Z6226,Z2235,Z2235⟩,⟨Z3244,(R Z7235 u111 111),Z3244,Z3244⟩⟩⟩,⟨⟨⟨Z35,Z3566,Z7576,Z35⟩,⟨Z941,(R Z4587 u106 106),Z941,Z941⟩,⟨(R (R Z1604 u87 87) u96 96),(R Z5521 u102 102),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2663,Z6510,Z2663,Z2663⟩⟩,⟨⟨(R Z249 u14 14),Z3780,(R Z7722 u64 64),(R Z249 u14 14)⟩,⟨Z1117,(R Z4965 u15 15),Z1117,Z1117⟩,⟨(R u4 Z1825 4),(R Z5712 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2780 117),Z6781,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4103 u15 15),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u121 Z1277 121),Z5101,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2055 u48 48),(R Z6018 u111 111),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2940 121),(R Z7013 u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4379,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u60 Z1403 60),(R Z5373 u106 106),(R u60 Z1403 60),(R u60 Z1403 60)⟩,⟨Z2308,Z6302,Z2308,Z2308⟩,⟨Z3327,(R (R Z7291 u64 64) u111 111),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3621,Z7633,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z986 4),(R Z4645 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R u32 Z1632 32) u64 64),(R (R Z5543 u106 106) u109 109),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2689,(R Z6557 u111 111),Z2689,Z2689⟩⟩,⟨⟨(R Z333 u87 87),Z3827,(R Z7768 u64 64),(R Z333 u87 87)⟩,⟨(R u23 Z1136 23),(R (R Z4998 u15 15) u102 102),(R u23 Z1136 23),(R u23 Z1136 23)⟩,⟨(R u68 Z1862 68),(R Z5757 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2835 117),Z6829,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4159 u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1319,(R Z5134 u102 102),Z1319,Z1319⟩,⟨(R u57 Z2100 57),Z6078,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3013 57),Z7071,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z748,Z4419,Z748,Z748⟩,⟨Z1459,Z5408,Z1459,Z1459⟩,⟨(R u112 (R u110 Z2494 110) 112),Z6361,(R u112 (R u110 Z2494 110) 112),(R u112 (R u110 Z2494 110) 112)⟩,⟨Z3382,(R Z7369 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3677,Z7655,(R u68 Z162 68)⟩,⟨(R u53 Z1030 53),Z4718,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1729,Z5576,Z1729,Z1729⟩,⟨(R u53 Z2726 53),Z6606,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3873,Z7821,(R u68 Z371 68)⟩,⟨(R u32 (R u23 Z1190 23) 32),(R Z5023 u15 15),(R u32 (R u23 Z1190 23) 32),(R u32 (R u23 Z1190 23) 32)⟩,⟨(R Z1948 u46 46),Z5806,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2895,(R Z6900 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z587 68),(R Z4274 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1344,Z5182,Z1344,Z1344⟩,⟨Z2194,Z6145,Z2194,Z2194⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7162 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4512 u102 102),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u62 (R u32 Z1504 32) 62),(R Z5448 u102 102),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6422,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3441,Z7434,Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3470,Z7448,(R u1 Z5 1)⟩,⟨(R u65 Z849 65),Z4520,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u62 (R u32 Z1513 32) 62),Z5455,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R Z2581 u58 58),Z6442,(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R u68 Z167 68),Z3690,(R Z7664 u111 111),(R u68 Z167 68)⟩,⟨(R u53 Z1043 53),(R Z4910 u15 15),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5657 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u53 Z2735 53),Z6630,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3878,(R Z7832 u64 64),(R u68 Z379 68)⟩,⟨(R u32 Z1197 32),(R (R Z5031 u15 15) u109 109),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1982,(R Z5824 u109 109),Z1982,Z1982⟩,⟨Z2902,Z6934,Z2902,Z2902⟩⟩,⟨⟨Z599,Z4294,Z599,Z599⟩,⟨Z1365,(R Z5315 u102 102),Z1365,Z1365⟩,⟨Z2206,(R Z6166 u64 64),Z2206,Z2206⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z7191,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3530,Z7504,(R u65 Z24 65)⟩,⟨Z901,(R (R Z4557 u106 106) u109 109),Z901,Z901⟩,⟨Z1566,Z5480,Z1566,Z1566⟩,⟨Z2634,(R Z6489 u64 64),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z206 65),Z3737,Z7692,(R u65 Z206 65)⟩,⟨Z1099,(R Z4948 u15 15),Z1099,Z1099⟩,⟨Z1802,(R (R Z5683 u102 102) u109 109),Z1802,Z1802⟩,⟨Z2753,Z6716,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4075 u15 15) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1250 57),Z5084,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2025 u111 111),Z5982,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),Z6977,(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u78 Z681 78),Z4347,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1388,Z5336,Z1388,Z1388⟩,⟨(R Z2241 u111 111),Z6250,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3260 u111 111),(R Z7245 u111 111),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3589,Z7595,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z966 u87 87),Z4599,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u32 Z1612 32),(R Z5527 u102 102),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u60 Z2671 60),(R Z6530 u64 64),(R u60 Z2671 60),(R u60 Z2671 60)⟩⟩,⟨⟨(R u78 Z268 78),Z3787,Z7735,(R u78 Z268 78)⟩,⟨Z1123,(R (R Z4971 u15 15) u109 109),Z1123,Z1123⟩,⟨(R u4 Z1834 4),(R Z5727 u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2808 53),(R Z6805 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z526,(R Z4108 u15 15),Z526,Z526⟩,⟨Z1294,(R Z5107 u109 109),Z1294,Z1294⟩,⟨(R u112 Z2065 112),Z6042,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 Z2945 121),(R Z7021 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R Z4390 u109 109),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1422,(R Z5382 u109 109),Z1422,Z1422⟩,⟨(R (R Z2320 u46 46) u61 61),Z6314,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3351,Z7334,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3637,Z7638,(R u4 Z149 4)⟩,⟨(R u68 Z1002 68),Z4676,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u65 Z1692 65),(R Z5551 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2705,(R Z6568 u64 64),Z2705,Z2705⟩⟩,⟨⟨(R u4 Z341 4),Z3835,(R (R Z7795 u64 64) u111 111),(R u4 Z341 4)⟩,⟨(R u23 Z1147 23),(R Z5006 u15 15),(R u23 Z1147 23),(R u23 Z1147 23)⟩,⟨(R u53 Z1879 53),(R (R Z5767 u106 106) u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2865,Z6839,Z2865,Z2865⟩⟩,⟨⟨(R u4 Z560 4),Z4186,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1328,(R Z5151 u106 106),Z1328,Z1328⟩,⟨Z2138,(R Z6100 u64 64),Z2138,Z2138⟩,⟨(R u121 Z3038 121),Z7111,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R Z757 u111 111),(R (R Z4475 u102 102) u106 106),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1476,(R Z5421 u106 106),Z1476,Z1476⟩,⟨(R u112 Z2499 112),Z6377,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3412,(R Z7410 u64 64),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3477,(R Z7460 u64 64),(R u1 Z10 1)⟩,⟨Z871,Z4532,Z871,Z871⟩,⟨(R u78 Z1532 78),Z5460,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2600,Z6454,Z2600,Z2600⟩⟩,⟨⟨(R u68 Z171 68),Z3707,(R Z7670 u111 111),(R u68 Z171 68)⟩,⟨(R u117 Z1069 117),(R Z4915 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1765,(R (R Z5663 u102 102) u106 106),Z1765,Z1765⟩,⟨(R u117 Z2739 117),(R Z6650 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3882,(R Z7842 u64 64),(R u1 Z392 1)⟩,⟨Z1221,(R Z5043 u15 15),Z1221,Z1221⟩,⟨Z1995,(R Z5834 u109 109),Z1995,Z1995⟩,⟨Z2906,Z6953,Z2906,Z2906⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4309,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1370,(R Z5319 u109 109),Z1370,Z1370⟩,⟨Z2213,Z6193,Z2213,Z2213⟩,⟨Z3230,(R Z7224 u111 111),Z3230,Z3230⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3538,(R Z7521 u64 64),(R u65 Z28 65)⟩,⟨Z913,(R Z4569 u106 106),Z913,Z913⟩,⟨Z1592,(R Z5487 u109 109),Z1592,Z1592⟩,⟨Z2646,Z6494,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z213 65),Z3754,Z7700,(R u65 Z213 65)⟩,⟨Z1105,(R Z4955 u15 15),Z1105,Z1105⟩,⟨Z1813,(R Z5697 u102 102),Z1813,Z1813⟩,⟨(R u53 Z2757 53),(R Z6730 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4081 u15 15) u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1256,Z5091,Z1256,Z1256⟩,⟨(R Z2029 u111 111),Z5989,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2933 121),Z6986,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),Z4365,(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1392,(R Z5354 u102 102),Z1392,Z1392⟩,⟨(R u60 Z2252 60),Z6262,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R (R Z3312 u96 96) u124 124) u126 126),(R Z7264 u64 64),(R (R (R Z3312 u96 96) u124 124) u126 126),(R (R (R Z3312 u96 96) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z88,Z3595,(R Z7615 u111 111),Z88⟩,⟨Z970,Z4619,Z970,Z970⟩,⟨(R u32 Z1620 32),Z5533,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u60 Z2677 60),Z6538,(R u60 Z2677 60),(R u60 Z2677 60)⟩⟩,⟨⟨Z309,Z3799,(R Z7753 u64 64),Z309⟩,⟨Z1127,(R Z4978 u15 15),Z1127,Z1127⟩,⟨(R u68 Z1848 68),Z5742,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2818 53),Z6820,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z535,(R Z4120 u15 15),Z535,Z535⟩,⟨Z1302,Z5114,Z1302,Z1302⟩,⟨(R Z2079 u102 102),Z6058,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u60 (R u57 Z3000 57) 60),(R Z7034 u111 111),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨Z734,Z4404,Z734,Z734⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5391 u109 109),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2415,Z6330,Z2415,Z2415⟩,⟨Z3357,Z7338,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3644,Z7645,(R u4 Z155 4)⟩,⟨(R u68 Z1010 68),Z4692,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u65 Z1703 65),Z5558,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2716 u124 124),Z6582,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u4 Z351 4),Z3854,Z7801,(R u4 Z351 4)⟩,⟨(R u23 Z1153 23),(R (R Z5012 u15 15) u106 106),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u117 Z1913 117),(R Z5779 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2883 u64 64),Z6857,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4256,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1336,Z5161,Z1336,Z1336⟩,⟨(R (R Z2159 u46 46) u58 58),Z6122,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u60 Z3060 60),(R Z7117 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u78 Z786 78),(R (R Z4483 u102 102) u109 109),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1496,Z5426,Z1496,Z1496⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6398 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3418,Z7425,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3491,Z7474,(R u1 Z14 1)⟩,⟨Z879,Z4540,Z879,Z879⟩,⟨Z1553,(R Z5467 u106 106),Z1553,Z1553⟩,⟨Z2608,Z6464,Z2608,Z2608⟩⟩,⟨⟨Z175,Z3713,(R Z7677 u64 64),Z175⟩,⟨Z1082,(R Z4937 u15 15),Z1082,Z1082⟩,⟨Z1787,(R (R Z5668 u102 102) u106 106),Z1787,Z1787⟩,⟨(R u117 Z2743 117),(R Z6669 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3903,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1231 u87 87),(R Z5053 u15 15),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2004,Z5914,Z2004,Z2004⟩,⟨Z2910,Z6965,Z2910,Z2910⟩⟩,⟨⟨(R u78 Z627 78),Z4314,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1375,Z5326,Z1375,Z1375⟩,⟨Z2224,Z6210,Z2224,Z2224⟩,⟨(R (R Z3234 u61 61) u64 64),Z7231,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3557,Z7568,(R u65 Z32 65)⟩,⟨Z917,(R Z4574 u106 106),Z917,Z917⟩,⟨(R (R Z1601 u87 87) u96 96),Z5499,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2659,Z6505,Z2659,Z2659⟩⟩,⟨⟨Z225,Z3775,(R Z7715 u111 111),Z225⟩,⟨Z1114,(R Z4960 u15 15),Z1114,Z1114⟩,⟨Z1817,(R Z5708 u106 106),Z1817,Z1817⟩,⟨(R u62 (R u53 Z2761 53) 62),Z6752,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4089 u15 15) u109 109),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 Z1271 121),Z5096,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2046,Z6002,Z2046,Z2046⟩,⟨(R u121 Z2937 121),(R Z7008 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4374 u102 102),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1396,(R Z5362 u102 102),Z1396,Z1396⟩,⟨(R u112 Z2273 112),Z6286,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3321,(R Z7282 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3615,(R Z7626 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z980 4),(R Z4633 u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5538,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u60 Z2681 60),Z6546,(R u60 Z2681 60),(R u60 Z2681 60)⟩⟩,⟨⟨Z329,Z3806,(R Z7760 u111 111),Z329⟩,⟨(R u23 Z1132 23),(R (R (R Z4994 u15 15) u102 102) u109 109),(R u23 Z1132 23),(R u23 Z1132 23)⟩,⟨(R u68 Z1857 68),(R (R Z5753 u106 106) u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 (R u23 Z2822 23) 53),Z6824,(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩⟩,⟨⟨Z543,(R Z4150 u106 106),Z543,Z543⟩,⟨(R Z1313 u58 58),(R (R Z5130 u102 102) u109 109),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R u57 Z2091 57),Z6070,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3010 57),Z7042,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z742,Z4408,Z742,Z742⟩,⟨Z1447,Z5403,Z1447,Z1447⟩,⟨(R u112 (R u110 Z2491 110) 112),Z6350,(R u112 (R u110 Z2491 110) 112),(R u112 (R u110 Z2491 110) 112)⟩,⟨Z3376,Z7344,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3651,(R Z7651 u64 64),(R u68 Z159 68)⟩,⟨(R u68 Z1016 68),Z4706,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1718,(R Z5565 u109 109),Z1718,Z1718⟩,⟨(R u53 Z2722 53),(R Z6598 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3861,(R (R Z7816 u64 64) u111 111),(R u68 Z365 68)⟩,⟨(R u32 (R u23 Z1184 23) 32),(R (R Z5017 u15 15) u106 106),(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨Z1937,(R Z5795 u109 109),Z1937,Z1937⟩,⟨Z2891,(R Z6877 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z581 68),Z4270,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1340,(R Z5171 u109 109),Z1340,Z1340⟩,⟨Z2190,Z6134,Z2190,Z2190⟩,⟨(R (R u60 (R Z3074 u58 58) 60) u64 64),Z7128,(R (R u60 (R Z3074 u58 58) 60) u64 64),(R (R u60 (R Z3074 u58 58) 60) u64 64)⟩⟩,⟨⟨Z811,(R Z4509 u102 102),Z811,Z811⟩,⟨Z1500,(R (R Z5444 u102 102) u106 106),Z1500,Z1500⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6410,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3425,Z7429,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,(R (R Z7487 u64 64) u111 111),(R u65 Z20 65)⟩,⟨Z888,(R Z4553 u106 106),Z888,Z888⟩,⟨(R u32 (R u23 Z1558 23) 32),(R Z5473 u109 109),(R u32 (R u23 Z1558 23) 32),(R u32 (R u23 Z1558 23) 32)⟩,⟨Z2613,Z6472,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z186 1),Z3729,(R Z7687 u64 64),(R u1 Z186 1)⟩,⟨Z1090,(R (R Z4942 u15 15) u106 106),Z1090,Z1090⟩,⟨Z1791,(R Z5676 u102 102),Z1791,Z1791⟩,⟨(R u117 Z2748 117),(R Z6685 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4064 u15 15),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,Z5077,Z1235,Z1235⟩,⟨Z2013,Z5966,Z2013,Z2013⟩,⟨(R u57 Z2922 57),Z6973,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z637,(R Z4330 u106 106),Z637,Z637⟩,⟨Z1381,Z5331,Z1381,Z1381⟩,⟨(R Z2236 u111 111),Z6234,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3246,(R Z7237 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3574,(R Z7577 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z945,(R Z4588 u106 106),Z945,Z945⟩,⟨(R u32 Z1607 32),(R (R Z5522 u102 102) u106 106),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2665,Z6514,Z2665,Z2665⟩⟩,⟨⟨(R Z250 u14 14),Z3782,(R Z7724 u111 111),(R Z250 u14 14)⟩,⟨Z1118,(R (R Z4967 u15 15) u102 102),Z1118,Z1118⟩,⟨(R u4 Z1827 4),(R Z5713 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2783 117),Z6787,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4104 u15 15),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u121 Z1279 121),(R Z5103 u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2056 u48 48),Z6022,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2941 121),(R Z7015 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z4380,(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u60 Z1404 60),(R (R Z5374 u106 106) u109 109),(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨Z2310,Z6305,Z2310,Z2310⟩,⟨Z3331,Z7295,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3627,Z7634,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z987 4),(R Z4646 u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1659,(R Z5545 u106 106),Z1659,Z1659⟩,⟨Z2693,Z6561,Z2693,Z2693⟩⟩,⟨⟨Z334,Z3828,(R Z7775 u64 64),Z334⟩,⟨(R u23 Z1137 23),(R (R Z5001 u15 15) u102 102),(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨(R u68 Z1863 68),(R Z5760 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2843 117),Z6830,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4166,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1322,(R Z5137 u102 102),Z1322,Z1322⟩,⟨(R u57 Z2102 57),Z6082,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3014 57),Z7077,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z753 u111 111),Z4420,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R Z1469 u61 61),Z5411,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u112 (R u110 Z2495 110) 112),Z6362,(R u112 (R u110 Z2495 110) 112),(R u112 (R u110 Z2495 110) 112)⟩,⟨Z3384,(R Z7387 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3682,(R Z7657 u111 111),(R u68 Z163 68)⟩,⟨(R u53 Z1032 53),(R Z4905 u15 15),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1734,Z5577,Z1734,Z1734⟩,⟨(R u53 Z2728 53),Z6610,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3874,(R Z7822 u64 64),(R u68 Z372 68)⟩,⟨(R u32 (R u23 Z1191 23) 32),(R Z5024 u15 15),(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨(R Z1949 u46 46),Z5807,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2896,Z6910,Z2896,Z2896⟩⟩,⟨⟨(R u68 Z589 68),(R Z4275 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1349,Z5183,Z1349,Z1349⟩,⟨Z2196,Z6146,Z2196,Z2196⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7166 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z833,(R Z4513 u106 106),Z833,Z833⟩,⟨Z1505,(R Z5449 u102 102),Z1505,Z1505⟩,⟨Z2560,Z6425,Z2560,Z2560⟩,⟨Z3443,Z7435,Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3471,(R Z7450 u111 111),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R Z4521 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u62 (R u32 Z1515 32) 62),(R Z5456 u109 109),(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨(R Z2582 u58 58),(R Z6446 u64 64),(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨(R u68 Z168 68),Z3691,(R Z7666 u64 64),(R u68 Z168 68)⟩,⟨(R u117 Z1056 117),(R (R Z4911 u15 15) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1762 u106 106),(R Z5658 u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6634,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨Z384,Z3879,(R Z7836 u64 64),Z384⟩,⟨Z1198,(R (R Z5032 u15 15) u109 109),Z1198,Z1198⟩,⟨Z1984,(R Z5827 u109 109),Z1984,Z1984⟩,⟨Z2903,Z6939,Z2903,Z2903⟩⟩,⟨⟨Z618,Z4296,Z618,Z618⟩,⟨Z1366,Z5316,Z1366,Z1366⟩,⟨Z2207,Z6170,Z2207,Z2207⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),Z7197,(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3531,Z7506,(R u65 Z25 65)⟩,⟨Z903,(R (R Z4559 u106 106) u109 109),Z903,Z903⟩,⟨(R u23 Z1568 23),(R Z5482 u109 109),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2635,(R Z6490 u64 64),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z207 65),Z3738,(R Z7694 u111 111),(R u65 Z207 65)⟩,⟨Z1100,(R Z4951 u15 15),Z1100,Z1100⟩,⟨Z1803,(R (R Z5686 u102 102) u109 109),Z1803,Z1803⟩,⟨(R u53 Z2754 53),Z6724,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z436,(R (R Z4076 u15 15) u102 102),Z436,Z436⟩,⟨(R u57 Z1251 57),Z5087,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2026,Z5984,Z2026,Z2026⟩,⟨(R u121 Z2930 121),(R Z6979 u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),Z4354,(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1389,Z5339,Z1389,Z1389⟩,⟨Z2242,Z6253,Z2242,Z2242⟩,⟨(R Z3261 u111 111),Z7246,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3591,(R Z7596 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z967,Z4600,Z967,Z967⟩,⟨(R u32 Z1614 32),(R Z5528 u102 102),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2673,Z6533,Z2673,Z2673⟩⟩,⟨⟨(R Z277 u102 102),Z3789,Z7736,(R Z277 u102 102)⟩,⟨Z1124,(R Z4973 u15 15),Z1124,Z1124⟩,⟨(R u4 Z1836 4),(R Z5728 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2809 53),Z6812,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z529,(R Z4117 u15 15),Z529,Z529⟩,⟨Z1296,Z5109,Z1296,Z1296⟩,⟨Z2066,Z6046,Z2066,Z2066⟩,⟨(R u121 Z2981 121),Z7025,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R Z4392 u109 109),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1423,Z5385,Z1423,Z1423⟩,⟨(R Z2321 u61 61),Z6318,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3352,Z7335,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3639,Z7641,(R u4 Z152 4)⟩,⟨(R u68 Z1004 68),Z4689,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u65 Z1694 65),Z5553,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2713 u124 124),Z6570,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u4 Z345 4),Z3837,(R Z7796 u64 64),(R u4 Z345 4)⟩,⟨(R u23 Z1148 23),(R Z5007 u15 15),(R u23 Z1148 23),(R u23 Z1148 23)⟩,⟨(R u53 Z1881 53),(R Z5774 u106 106),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2878,(R Z6847 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z561 4),Z4187,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1329,(R Z5153 u106 106),Z1329,Z1329⟩,⟨Z2140,Z6110,Z2140,Z2140⟩,⟨(R u121 Z3039 121),Z7112,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z758,(R Z4479 u102 102),Z758,Z758⟩,⟨Z1478,Z5422,Z1478,Z1478⟩,⟨(R u112 Z2500 112),Z6378,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3413,(R Z7422 u64 64),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3483,(R Z7467 u64 64),(R u1 Z11 1)⟩,⟨Z873,Z4535,Z873,Z873⟩,⟨(R u78 Z1534 78),Z5463,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2601,Z6456,Z2601,Z2601⟩⟩,⟨⟨(R u68 Z172 68),Z3708,(R Z7672 u64 64),(R u68 Z172 68)⟩,⟨(R Z1070 u87 87),(R Z4916 u15 15),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1771,(R (R (R Z5664 u102 102) u106 106) u109 109),Z1771,Z1771⟩,⟨(R u117 Z2740 117),Z6654,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3883,(R (R Z7847 u64 64) u111 111),(R u1 Z395 1)⟩,⟨Z1224,(R Z5046 u15 15),Z1224,Z1224⟩,⟨Z1998,Z5856,Z1998,Z1998⟩,⟨Z2907,(R Z6958 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4310,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1372,Z5321,Z1372,Z1372⟩,⟨Z2217,Z6194,Z2217,Z2217⟩,⟨Z3231,Z7227,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3540,(R Z7530 u64 64),(R u65 Z29 65)⟩,⟨Z914,(R Z4570 u106 106),Z914,Z914⟩,⟨Z1595,Z5494,Z1595,Z1595⟩,⟨Z2648,Z6497,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z214 65),Z3756,(R Z7704 u64 64),(R u65 Z214 65)⟩,⟨Z1108,(R (R Z4956 u15 15) u106 106),Z1108,Z1108⟩,⟨Z1814,(R Z5698 u102 102),Z1814,Z1814⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6734,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨Z464,(R (R Z4083 u15 15) u106 106),Z464,Z464⟩,⟨(R u121 Z1265 121),(R Z5092 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2030,Z5990,Z2030,Z2030⟩,⟨(R u121 Z2934 121),(R Z6991 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4366,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1393,(R (R Z5355 u102 102) u109 109),Z1393,Z1393⟩,⟨(R u60 Z2256 60),Z6266,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3317,(R Z7271 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3596,(R Z7617 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z973 4),Z4620,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u32 Z1623 32),(R Z5534 u109 109),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2678,Z6541,Z2678,Z2678⟩⟩,⟨⟨Z316,Z3800,Z7754,Z316⟩,⟨Z1128,(R (R Z4991 u15 15) u102 102),Z1128,Z1128⟩,⟨(R u68 Z1851 68),Z5743,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 (R u23 Z2819 23) 53),Z6821,(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩⟩,⟨⟨Z538,Z4126,Z538,Z538⟩,⟨Z1305,(R Z5127 u102 102),Z1305,Z1305⟩,⟨Z2083,Z6061,Z2083,Z2083⟩,⟨(R u60 (R u57 Z3001 57) 60),(R (R Z7035 u64 64) u111 111),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨Z736,Z4405,Z736,Z736⟩,⟨(R Z1444 u124 124),(R Z5392 u109 109),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2418,(R Z6338 u111 111),Z2418,Z2418⟩,⟨Z3359,(R Z7340 u111 111),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3645,Z7646,(R u4 Z156 4)⟩,⟨(R u68 Z1012 68),Z4694,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1706,(R Z5560 u109 109),Z1706,Z1706⟩,⟨(R Z2717 u124 124),(R Z6590 u111 111),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u4 Z352 4),Z3858,(R Z7805 u111 111),(R u4 Z352 4)⟩,⟨(R u23 Z1154 23),(R (R (R Z5013 u15 15) u106 106) u109 109),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5782 u106 106),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R Z2884 u64 64),Z6858,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4258,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1337,Z5164,Z1337,Z1337⟩,⟨(R (R Z2161 u46 46) u58 58),Z6126,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u60 Z3062 60),Z7118,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u112 (R u78 Z788 78) 112),(R Z4490 u102 102),(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨Z1497,Z5427,Z1497,Z1497⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6402,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3420,Z7426,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3493,(R Z7476 u111 111),(R u1 Z15 1)⟩,⟨Z882,Z4550,Z882,Z882⟩,⟨(R u32 Z1554 32),(R Z5468 u106 106),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2609,Z6466,Z2609,Z2609⟩⟩,⟨⟨(R u1 Z176 1),Z3719,(R Z7679 u111 111),(R u1 Z176 1)⟩,⟨Z1084,(R Z4938 u15 15),Z1084,Z1084⟩,⟨Z1788,(R (R Z5671 u102 102) u106 106),Z1788,Z1788⟩,⟨(R u117 Z2744 117),(R Z6670 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4049 u15 15),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1232 u87 87) u96 96),Z5073,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2007,Z5954,Z2007,Z2007⟩,⟨Z2911,(R Z6968 u111 111),Z2911,Z2911⟩⟩,⟨⟨(R u78 Z628 78),Z4316,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1376,(R Z5328 u102 102),Z1376,Z1376⟩,⟨Z2225,Z6214,Z2225,Z2225⟩,⟨(R (R Z3235 u61 61) u64 64),Z7232,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3560,Z7570,(R u65 Z33 65)⟩,⟨(R u23 Z928 23),(R Z4585 u106 106),(R u23 Z928 23),(R u23 Z928 23)⟩,⟨(R Z1602 u96 96),Z5502,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2660,Z6506,Z2660,Z2660⟩⟩,⟨⟨Z228,Z3776,(R Z7717 u64 64),Z228⟩,⟨Z1115,(R Z4961 u15 15),Z1115,Z1115⟩,⟨Z1818,(R (R Z5709 u106 106) u109 109),Z1818,Z1818⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z6763 u64 64),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4091 u15 15) u109 109),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 Z1274 121),Z5097,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2052 u48 48),Z6006,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2938 121),Z7009,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4376 u102 102),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u60 Z1398 60),(R Z5365 u109 109),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨(R u112 Z2275 112),Z6294,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3323,(R Z7286 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3619,(R (R Z7631 u64 64) u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z982 4),(R Z4635 u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5541,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u60 Z2683 60),Z6549,(R u60 Z2683 60),(R u60 Z2683 60)⟩⟩,⟨⟨(R Z330 u87 87),Z3823,(R Z7762 u64 64),(R Z330 u87 87)⟩,⟨(R u23 Z1134 23),(R (R Z4996 u15 15) u102 102),(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨(R u68 Z1859 68),(R Z5755 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2833 117),(R Z6826 u111 111),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z544,(R Z4157 u109 109),Z544,Z544⟩,⟨Z1316,(R Z5132 u102 102),Z1316,Z1316⟩,⟨(R u57 Z2093 57),Z6074,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3011 57),Z7048,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z743,Z4417,Z743,Z743⟩,⟨Z1450,Z5404,Z1450,Z1450⟩,⟨(R u112 (R u110 Z2492 110) 112),Z6354,(R u112 (R u110 Z2492 110) 112),(R u112 (R u110 Z2492 110) 112)⟩,⟨Z3378,(R Z7352 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3671,Z7653,(R u68 Z160 68)⟩,⟨Z1023,Z4707,Z1023,Z1023⟩,⟨Z1723,Z5572,Z1723,Z1723⟩,⟨(R u53 Z2724 53),(R Z6600 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3866,Z7818,(R u68 Z366 68)⟩,⟨(R u23 Z1186 23),(R (R Z5020 u15 15) u106 106),(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨Z1940,Z5802,Z1940,Z1940⟩,⟨Z2892,(R Z6883 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z583 68),Z4272,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1341,Z5178,Z1341,Z1341⟩,⟨Z2191,Z6138,Z2191,Z2191⟩,⟨(R (R u60 (R Z3075 u58 58) 60) u64 64),(R Z7136 u64 64),(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4510 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1501 32),(R Z5445 u102 102),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6414,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3427,(R Z7431 u111 111),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,(R Z7488 u64 64),(R u65 Z21 65)⟩,⟨Z895,(R Z4554 u106 106),Z895,Z895⟩,⟨(R u32 Z1560 32),Z5475,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2618,Z6474,Z2618,Z2618⟩⟩,⟨⟨(R u1 Z192 1),Z3732,Z7688,(R u1 Z192 1)⟩,⟨Z1093,(R Z4943 u15 15),Z1093,Z1093⟩,⟨Z1796,(R Z5679 u102 102),Z1796,Z1796⟩,⟨(R u117 Z2749 117),(R Z6686 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4066 u15 15),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),Z5079,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2016,Z5970,Z2016,Z2016⟩,⟨(R u57 Z2926 57),Z6974,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z639,Z4336,Z639,Z639⟩,⟨Z1384,(R Z5332 u109 109),Z1384,Z1384⟩,⟨(R Z2237 u111 111),Z6242,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3255,Z7241,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3575,Z7578,(R u4 (R u1 Z37 1) 4)⟩,⟨Z952,(R Z4591 u109 109),Z952,Z952⟩,⟨(R u32 Z1608 32),(R Z5523 u102 102),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2666,(R Z6522 u111 111),Z2666,Z2666⟩⟩,⟨⟨Z251,Z3783,(R Z7726 u64 64),Z251⟩,⟨Z1119,(R Z4968 u15 15),Z1119,Z1119⟩,⟨(R u4 Z1828 4),(R Z5716 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2786 117),(R Z6792 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z517,(R Z4105 u15 15),Z517,Z517⟩,⟨(R u121 Z1280 121),Z5104,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2061 112),(R Z6026 u64 64),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z2942 121),Z7016,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R Z4381 u106 106),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R Z5377 u106 106),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6306,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3337,Z7296,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3632,Z7635,(R u4 Z144 4)⟩,⟨(R u4 Z989 4),(R Z4647 u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u1 Z1663 1),(R Z5546 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2698,Z6562,Z2698,Z2698⟩⟩,⟨⟨(R u4 Z335 4),Z3829,(R Z7781 u64 64),(R u4 Z335 4)⟩,⟨(R u23 Z1141 23),(R (R Z5002 u15 15) u106 106),(R u23 Z1141 23),(R u23 Z1141 23)⟩,⟨(R u68 Z1864 68),(R (R Z5762 u106 106) u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2844 117),Z6831,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4174,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1325,Z5142,Z1325,Z1325⟩,⟨(R u121 Z2123 121),(R Z6090 u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3015 57),(R Z7081 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z754 u111 111),(R Z4472 u102 102),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R Z1470 u61 61),Z5414,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u112 (R u110 Z2496 110) 112),Z6366,(R u112 (R u110 Z2496 110) 112),(R u112 (R u110 Z2496 110) 112)⟩,⟨Z3385,(R Z7391 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3683,(R Z7659 u64 64),(R u68 Z164 68)⟩,⟨(R u53 (R u23 Z1036 23) 53),(R Z4906 u15 15),(R u53 (R u23 Z1036 23) 53),(R u53 (R u23 Z1036 23) 53)⟩,⟨Z1735,Z5580,Z1735,Z1735⟩,⟨(R u53 Z2729 53),(R Z6618 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3875,(R Z7826 u64 64),(R u68 Z373 68)⟩,⟨(R u32 Z1193 32),(R Z5025 u15 15),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z1977,Z5810,Z1977,Z1977⟩,⟨Z2897,Z6911,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z590 68),Z4278,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1358,Z5186,Z1358,Z1358⟩,⟨Z2198,Z6150,Z2198,Z2198⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R Z7171 u64 64) u111 111),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4514 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u62 Z1507 62),(R Z5450 u102 102),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2572,Z6426,Z2572,Z2572⟩,⟨Z3445,Z7438,Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3472,(R Z7452 u64 64),(R u1 Z8 1)⟩,⟨Z859,(R Z4523 u109 109),Z859,Z859⟩,⟨(R u62 Z1518 62),Z5458,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2585 u58 58),Z6450,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u68 Z169 68),Z3692,Z7667,(R u68 Z169 68)⟩,⟨(R u117 Z1058 117),(R Z4912 u15 15),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5659 u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u117 Z2737 117),(R Z6642 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z387,Z3880,(R Z7840 u111 111),Z387⟩,⟨(R u32 Z1200 32),(R (R Z5035 u15 15) u109 109),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1985,(R Z5828 u109 109),Z1985,Z1985⟩,⟨Z2904,Z6940,Z2904,Z2904⟩⟩,⟨⟨Z619,Z4298,Z619,Z619⟩,⟨Z1367,(R Z5317 u106 106),Z1367,Z1367⟩,⟨Z2208,Z6174,Z2208,Z2208⟩,⟨(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),(R Z7201 u64 64),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3534,Z7510,(R u65 Z26 65)⟩,⟨Z908,(R Z4566 u106 106),Z908,Z908⟩,⟨(R u23 Z1571 23),(R Z5483 u109 109),(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2639,(R Z6492 u64 64),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z208 65),Z3739,(R Z7696 u64 64),(R u65 Z208 65)⟩,⟨Z1103,(R Z4952 u15 15),Z1103,Z1103⟩,⟨Z1805,(R Z5693 u102 102),Z1805,Z1805⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6725,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨Z440,(R Z4077 u15 15),Z440,Z440⟩,⟨(R u57 Z1253 57),Z5088,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2027 u111 111),Z5985,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2931 121),(R Z6981 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4355,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1390,(R Z5352 u102 102),Z1390,Z1390⟩,⟨(R u60 Z2245 60),Z6254,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3263 u111 111),(R Z7247 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3593,(R Z7604 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z968 u87 87),Z4608,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u32 Z1617 32),(R Z5531 u102 102),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u60 Z2674 60),Z6534,(R u60 Z2674 60),(R u60 Z2674 60)⟩⟩,⟨⟨Z281,Z3792,(R Z7740 u64 64),Z281⟩,⟨Z1125,(R Z4974 u15 15),Z1125,Z1125⟩,⟨(R u4 Z1837 4),(R Z5731 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 (R u23 Z2810 23) 53),Z6818,(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩⟩,⟨⟨Z531,(R Z4118 u15 15),Z531,Z531⟩,⟨Z1299,Z5110,Z1299,Z1299⟩,⟨(R u112 Z2073 112),Z6050,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z7026 u64 64),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z699 78),Z4398,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1441 u96 96),Z5386,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2412,Z6322,Z2412,Z2412⟩,⟨Z3353,Z7336,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3641,(R Z7642 u64 64),(R u4 Z153 4)⟩,⟨(R u68 Z1006 68),Z4690,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u65 Z1698 65),Z5554,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2714 u124 124),Z6577,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u4 Z346 4),Z3839,Z7797,(R u4 Z346 4)⟩,⟨(R u23 Z1150 23),(R Z5008 u15 15),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u53 Z1885 53),(R Z5775 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2880 u64 64),Z6850,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4188,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1330,(R Z5156 u106 106),Z1330,Z1330⟩,⟨Z2151,Z6114,Z2151,Z2151⟩,⟨(R u121 Z3040 121),Z7113,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z4480 u102 102),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1487,(R Z5423 u109 109),Z1487,Z1487⟩,⟨(R u112 (R Z2505 u111 111) 112),(R Z6390 u111 111),(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,⟨Z3415,Z7423,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3488,Z7468,(R u1 Z12 1)⟩,⟨Z875,Z4536,Z875,Z875⟩,⟨(R u78 Z1543 78),(R Z5464 u106 106),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2602,Z6458,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z173 68),Z3710,Z7673,(R u68 Z173 68)⟩,⟨Z1076,(R Z4917 u15 15),Z1076,Z1076⟩,⟨Z1777,(R (R Z5666 u102 102) u106 106),Z1777,Z1777⟩,⟨(R u117 Z2741 117),(R Z6662 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3884,(R (R Z7852 u64 64) u111 111),(R u1 Z396 1)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5047 u15 15),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2000,Z5859,Z2000,Z2000⟩,⟨Z2908,Z6959,Z2908,Z2908⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4311,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1373,Z5322,Z1373,Z1373⟩,⟨Z2219,Z6202,Z2219,Z2219⟩,⟨(R (R Z3232 u61 61) u64 64),Z7228,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3543,Z7533,(R u65 Z30 65)⟩,⟨Z915,(R Z4571 u106 106),Z915,Z915⟩,⟨Z1598,Z5495,Z1598,Z1598⟩,⟨Z2649,Z6498,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z218 65),Z3757,(R Z7711 u64 64),(R u65 Z218 65)⟩,⟨Z1110,(R Z4957 u15 15),Z1110,Z1110⟩,⟨Z1815,(R Z5701 u102 102),Z1815,Z1815⟩,⟨(R u53 Z2759 53),Z6740,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4084 u15 15) u106 106),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u121 Z1268 121),Z5093,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2033,Z5994,Z2033,Z2033⟩,⟨(R u121 Z2935 121),(R Z7000 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z4367,(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1394,(R Z5357 u102 102),Z1394,Z1394⟩,⟨(R u60 Z2258 60),Z6270,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3318,Z7272,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3613,(R Z7620 u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z976 4),(R Z4629 u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u32 Z1627 32),Z5536,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2679,Z6542,Z2679,Z2679⟩⟩,⟨⟨Z322,Z3801,(R Z7756 u111 111),Z322⟩,⟨(R u23 Z1130 23),(R (R (R Z4992 u15 15) u102 102) u106 106),(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨(R u68 Z1853 68),Z5746,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2820 53),Z6822,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z540,Z4134,Z540,Z540⟩,⟨(R Z1310 u58 58),(R (R Z5128 u102 102) u106 106),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R u57 Z2086 57),Z6062,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u60 (R u57 Z3002 57) 60),(R Z7036 u64 64),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨Z737,Z4406,Z737,Z737⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5393 u109 109),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R (R Z2423 u15 15) u48 48),Z6342,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3373,(R Z7342 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3647,Z7647,(R u4 Z157 4)⟩,⟨(R u68 Z1013 68),Z4696,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1712,(R Z5561 u109 109),Z1712,Z1712⟩,⟨(R Z2718 u124 124),Z6594,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u4 Z353 4),Z3859,Z7806,(R u4 Z353 4)⟩,⟨(R u23 Z1155 23),(R (R Z5015 u15 15) u106 106),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1928,(R Z5785 u106 106),Z1928,Z1928⟩,⟨(R Z2885 u64 64),Z6861,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4260,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1338,(R Z5166 u109 109),Z1338,Z1338⟩,⟨(R (R Z2162 u46 46) u58 58),Z6129,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u60 Z3072 60),Z7119,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R Z4493 u102 102),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1498,Z5430,Z1498,Z1498⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6406,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3422,Z7427,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3495,(R Z7478 u64 64),(R u1 Z16 1)⟩,⟨Z885,Z4551,Z885,Z885⟩,⟨(R u32 (R u23 Z1555 23) 32),(R Z5469 u106 106),(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨Z2610,Z6469,Z2610,Z2610⟩⟩,⟨⟨(R u1 Z180 1),Z3725,(R Z7681 u64 64),(R u1 Z180 1)⟩,⟨Z1087,(R (R Z4940 u15 15) u102 102),Z1087,Z1087⟩,⟨Z1789,(R Z5674 u102 102),Z1789,Z1789⟩,⟨(R u117 Z2745 117),(R Z6678 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4052 u15 15),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5074,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2009,Z5958,Z2009,Z2009⟩,⟨(R u57 Z2920 57),(R Z6970 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4322 u102 102),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1377,Z5329,Z1377,Z1377⟩,⟨Z2230,(R Z6222 u111 111),Z2230,Z2230⟩,⟨(R Z3237 u61 61),Z7233,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3563,Z7571,(R u65 Z34 65)⟩,⟨(R u23 Z935 23),(R Z4586 u106 106),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R (R Z1603 u87 87) u96 96),Z5505,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2661,Z6509,Z2661,Z2661⟩⟩,⟨⟨Z244,Z3778,Z7718,Z244⟩,⟨Z1116,(R Z4962 u15 15),Z1116,Z1116⟩,⟨(R u4 Z1822 4),(R Z5711 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2763 53),Z6767,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z493,(R (R Z4092 u15 15) u109 109),Z493,Z493⟩,⟨(R u121 Z1276 121),Z5098,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2053,Z6010,Z2053,Z2053⟩,⟨(R u121 Z2939 121),Z7010,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),Z4378,(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R u60 (R u32 Z1401 32) 60),Z5372,(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6298,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3325,(R Z7290 u111 111),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3620,(R Z7632 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z984 4),(R Z4636 u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5542 u106 106),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u60 Z2684 60),Z6550,(R u60 Z2684 60),(R u60 Z2684 60)⟩⟩,⟨⟨(R Z332 u87 87),Z3826,(R (R Z7767 u64 64) u111 111),(R Z332 u87 87)⟩,⟨(R u23 Z1135 23),(R (R Z4997 u15 15) u102 102),(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨(R u68 Z1860 68),(R Z5756 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2834 117),(R Z6828 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z546,(R Z4158 u109 109),Z546,Z546⟩,⟨Z1317,(R Z5133 u102 102),Z1317,Z1317⟩,⟨(R u57 Z2095 57),Z6077,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3012 57),Z7070,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z745,Z4418,Z745,Z745⟩,⟨Z1453,Z5407,Z1453,Z1453⟩,⟨(R u112 (R u110 Z2493 110) 112),Z6358,(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,⟨Z3380,(R Z7361 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3675,Z7654,(R u68 Z161 68)⟩,⟨(R u53 (R u23 Z1027 23) 53),Z4708,(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨Z1724,Z5573,Z1724,Z1724⟩,⟨(R u53 Z2725 53),Z6602,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3868,(R Z7820 u111 111),(R u68 Z367 68)⟩,⟨(R u32 (R u23 Z1187 23) 32),(R (R Z5021 u15 15) u109 109),(R u32 (R u23 Z1187 23) 32),(R u32 (R u23 Z1187 23) 32)⟩,⟨(R Z1945 u46 46),Z5803,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2894,Z6895,Z2894,Z2894⟩⟩,⟨⟨(R u68 Z586 68),(R Z4273 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1343,Z5179,Z1343,Z1343⟩,⟨Z2193,Z6142,Z2193,Z2193⟩,⟨(R (R u60 (R Z3078 u58 58) 60) u64 64),(R Z7144 u64 64),(R (R u60 (R Z3078 u58 58) 60) u64 64),(R (R u60 (R Z3078 u58 58) 60) u64 64)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4511 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u32 Z1502 32),(R (R Z5446 u102 102) u109 109),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6418,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3430,(R Z7433 u64 64),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,Z7490,(R u65 Z22 65)⟩,⟨Z897,(R Z4555 u106 106),Z897,Z897⟩,⟨(R u32 (R u23 Z1562 23) 32),Z5476,(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨Z2621,(R Z6484 u111 111),Z2621,Z2621⟩⟩,⟨⟨(R u1 Z193 1),Z3733,Z7689,(R u1 Z193 1)⟩,⟨Z1096,(R (R Z4944 u15 15) u109 109),Z1096,Z1096⟩,⟨Z1797,(R (R Z5681 u102 102) u109 109),Z1797,Z1797⟩,⟨(R u117 Z2751 117),(R Z6702 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4068 u15 15),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R Z5080 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2022,Z5974,Z2022,Z2022⟩,⟨(R u57 Z2927 57),Z6975,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4340 u109 109),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1386,Z5334,Z1386,Z1386⟩,⟨(R Z2238 u111 111),Z6246,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3258 u111 111),Z7242,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3577,Z7586,(R u4 (R u1 Z38 1) 4)⟩,⟨Z958,(R Z4592 u109 109),Z958,Z958⟩,⟨(R u32 Z1609 32),(R (R Z5524 u102 102) u109 109),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2667,Z6526,Z2667,Z2667⟩⟩,⟨⟨(R Z254 u14 14),Z3784,(R (R Z7731 u64 64) u111 111),(R Z254 u14 14)⟩,⟨Z1121,(R (R Z4969 u15 15) u106 106),Z1121,Z1121⟩,⟨(R u4 Z1831 4),(R Z5717 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2806,Z6798,Z2806,Z2806⟩⟩,⟨⟨(R Z518 u15 15),(R Z4106 u15 15),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1288,(R Z5105 u106 106),Z1288,Z1288⟩,⟨Z2062,Z6030,Z2062,Z2062⟩,⟨(R u121 Z2943 121),Z7017,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4382 u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u60 (R u32 Z1412 32) 60),(R Z5378 u106 106),(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6309,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3339,Z7332,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3633,Z7636,(R u4 Z145 4)⟩,⟨(R u4 Z990 4),(R Z4648 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1680,(R Z5547 u106 106),Z1680,Z1680⟩,⟨Z2699,(R Z6565 u64 64),Z2699,Z2699⟩⟩,⟨⟨(R u4 Z339 4),Z3830,(R Z7786 u64 64),(R u4 Z339 4)⟩,⟨(R u23 Z1143 23),(R Z5003 u15 15),(R u23 Z1143 23),(R u23 Z1143 23)⟩,⟨Z1871,(R (R Z5763 u106 106) u109 109),Z1871,Z1871⟩,⟨(R u117 Z2846 117),Z6833,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4176,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1326,Z5147,Z1326,Z1326⟩,⟨(R u121 Z2125 121),Z6094,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3036 121),Z7107,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z755 u111 111),(R (R Z4473 u102 102) u106 106),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R Z1471 u61 61),(R Z5419 u102 102),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u112 Z2497 112),Z6370,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3386,(R (R Z7396 u64 64) u111 111),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3684,Z7661,(R u68 Z165 68)⟩,⟨(R u53 (R u23 Z1038 23) 53),(R Z4907 u15 15),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z1736,Z5583,Z1736,Z1736⟩,⟨(R u53 Z2731 53),Z6622,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3876,(R Z7830 u111 111),(R u68 Z377 68)⟩,⟨Z1195,(R Z5028 u15 15),Z1195,Z1195⟩,⟨Z1978,Z5813,Z1978,Z1978⟩,⟨Z2898,(R Z6916 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z592 68),(R Z4282 u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1363,Z5189,Z1363,Z1363⟩,⟨Z2200,(R Z6158 u111 111),Z2200,Z2200⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R Z7172 u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4515 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u62 Z1509 62),(R Z5453 u102 102),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2573,Z6430,Z2573,Z2573⟩,⟨Z3446,(R Z7443 u64 64),Z3446,Z3446⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36893 ok36893)
