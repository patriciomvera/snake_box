import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s40367 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490127) (lf 6789149504627947126816) (lf 90117)) (node (lf 3825606697) (lf 119855693889626) (lf 3825606697) (lf 3825606697)) (node (lf 51132458688525) (lf 963882476215320652) (lf 51132458688525) (lf 51132458688525)) (node (lf 811083) (lf 103366441852984) (lf 811083) (lf 811083))) (node (node (lf 13624254603) (lf 3473779) (lf 103365904924720) (lf 13624254603)) (node (lf 3288702993) (lf 1144052852273938437) (lf 3288702993) (lf 3288702993)) (node (lf 14430134419) (lf 1144039658134208590) (lf 14430134419) (lf 14430134419)) (node (lf 16175145169) (lf 7231916387398939181068) (lf 16175145169) (lf 16175145169))) (node (node (lf 12147957909) (lf 819754097288069172) (lf 127558248530024) (lf 12147957909)) (node (lf 135802102669463) (lf 9371954890327439704108) (lf 135802102669463) (lf 135802102669463)) (node (lf 123159866572952) (lf 1080987063925211232) (lf 123159866572952) (lf 123159866572952)) (node (lf 13872496543863466164280) (lf 999906878945787918) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1812127759) (lf 981896878013235276) (lf 1812127759) (lf 1812127759)) (node (lf 112713432342723) (lf 9371954894725486215220) (lf 112713432342723) (lf 112713432342723)) (node (lf 1859779) (lf 1022425976996937748) (lf 1859779) (lf 1859779)) (node (lf 3162391) (lf 855771900197208086) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204363) (lf 3277145) (lf 103364831182880) (lf 1204363)) (node (lf 352267) (lf 1080987064931844192) (lf 352267) (lf 352267)) (node (lf 1062963875027697804) (lf 8265123241897275113548) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1663147) (lf 118759873077336) (lf 1663147) (lf 1663147))) (node (node (lf 7527046280383705464964) (lf 3441021) (lf 882808893406216248) (lf 7527046280383705464964)) (node (lf 3557187619) (lf 7527091331768779194412) (lf 3557187619) (lf 3557187619)) (node (lf 12544308438262711205956) (lf 8855446079352376918102) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 2056437) (lf 7674512145478718750734) (lf 2056437) (lf 2056437))) (node (node (lf 2214797335) (lf 1035926879268028468) (lf 999907982081310788) (lf 2214797335)) (node (lf 8120639541) (lf 7527091336166825705524) (lf 8120639541) (lf 8120639541)) (node (lf 6510321755) (lf 1135033558257041510) (lf 6510321755) (lf 6510321755)) (node (lf 1139548161054703804) (lf 6789095454835348815892) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 3422871587) (lf 112159246712908) (lf 3422871587) (lf 3422871587)) (node (lf 98530627489893313900199942) (lf 918834384776822838) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029942616135) (lf 1022413882771505178) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391789) (lf 999900282412793878) (lf 3391789) (lf 3391789)))) (node (node (node (lf 122887) (lf 3375461) (lf 999913477223612448) (lf 122887)) (node (lf 97318390243469) (lf 1135032459483644004) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843434569) (lf 9298185946023162839116) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175177901) (lf 1044959921273897028) (lf 16175177901) (lf 16175177901))) (node (node (lf 5436088337) (lf 810742499852582956) (lf 7674737348549831868472) (lf 5436088337)) (node (lf 11363716797751741530132) (lf 8486421102795223040044) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 122610110881943) (lf 1144031961552978006) (lf 122610110881943) (lf 122610110881943)) (node (lf 991349) (lf 7305604285601620901902) (lf 991349) (lf 991349))) (node (node (lf 12416458905) (lf 918834388602028086) (lf 122059750080592) (lf 12416458905)) (node (lf 172626681348122) (lf 8486421107193269551156) (lf 172626681348122) (lf 172626681348122)) (node (lf 123160269373654) (lf 1022435872064864268) (lf 123160269373654) (lf 123160269373654)) (node (lf 16980517089) (lf 7969822183543728963604) (lf 16980517089) (lf 16980517089))) (node (node (lf 99517413499043) (lf 8926462030) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436416069) (lf 8265105215404137693238) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243913) (lf 1022424878290599968) (lf 62129454243913) (lf 62129454243913)) (node (lf 3424567) (lf 936831192039817238) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1384581) (lf 3391851) (lf 936838888621211684) (lf 1384581)) (node (lf 16040468647) (lf 1144040758250029158) (lf 16040468647) (lf 16040468647)) (node (lf 132506252353681) (lf 1135024762163740750) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114718439) (lf 15235530844) (lf 17114718439) (lf 17114718439))) (node (node (lf 3422724115) (lf 1035922479140667397) (lf 127556101046376) (lf 3422724115)) (node (lf 9002839869819446395028) (lf 8855401020266358947884) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120901719) (lf 9371981937213971415130) (lf 8120901719) (lf 8120901719)) (node (lf 8121147447) (lf 7969741115451901263886) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094669) (lf 1080963975187660854) (lf 10403094669) (lf 10403094669)) (node (lf 5033746499) (lf 8855401024664405458996) (lf 5033746499) (lf 5033746499)) (node (lf 123710025179297) (lf 1022425976594284558) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178761) (lf 882786896999645204) (lf 3178761) (lf 3178761))) (node (node (lf 100616656707747) (lf 117656670634070) (lf 100616656707747) (lf 100616656707747)) (node (lf 8560262142083443769540) (lf 9298167919530025418806) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789404841) (lf 124809469263908) (lf 132506789404841) (lf 132506789404841)) (node (lf 3506497) (lf 855785094605373466) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 286731) (lf 3342673) (lf 7969786161343779700768) (lf 286731)) (node (lf 11879653543) (lf 1135026961791287386) (lf 11879653543) (lf 11879653543)) (node (lf 51132727140365) (lf 1080976068271784012) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958125) (lf 1022424879901212728) (lf 1958125) (lf 1958125))) (node (node (lf 11476885643) (lf 3375481) (lf 972881984928546864) (lf 11476885643)) (node (lf 11216124826914660876304) (lf 6715425585324827770924) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6241853523) (lf 1135039055815114830) (lf 6241853523) (lf 6241853523)) (node (lf 8892402629997261095088) (lf 7674674273965792755724) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5838659603) (lf 98965106835508) (lf 122058945577028) (lf 5838659603)) (node (lf 7010591510958326464662) (lf 9298185928430976794668) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558296054712582170) (lf 9372081019704308629600) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 2072827) (lf 999913476015652878) (lf 2072827) (lf 2072827))) (node (node (lf 157232310435854) (lf 1008918475777507404) (lf 157232310435854) (lf 157232310435854)) (node (lf 8412634141899923931268) (lf 9298185932829023305780) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731139018789) (lf 1044959918052671508) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490079) (lf 999887088273063958) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597587) (lf 3473755) (lf 936853186835775520) (lf 1597587)) (node (lf 1400995) (lf 1135030260460388448) (lf 1400995) (lf 1400995)) (node (lf 44535523139599) (lf 981896877006602316) (lf 44535523139599) (lf 44535523139599)) (node (lf 8389533805) (lf 124807724646468) (lf 8389533805) (lf 8389533805))) (node (node (lf 9961593089371192508422) (lf 3359103) (lf 122058408656952) (lf 9961593089371192508422)) (node (lf 12282405043) (lf 8264961094718503436332) (lf 12282405043) (lf 12282405043)) (node (lf 12544308438262711091220) (lf 8486529212276024311894) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 2023651) (lf 6493929531958414721038) (lf 2023651) (lf 2023651))) (node (node (lf 3825410069) (lf 1080962875676033076) (lf 972885277826285636) (lf 3825410069)) (node (lf 101717107974313) (lf 8264961099116549947444) (lf 101717107974313) (lf 101717107974313)) (node (lf 8389369947) (lf 1144046255204139120) (lf 8389369947) (lf 8389369947)) (node (lf 25636626550) (lf 7305631310497920057364) (lf 25636626550) (lf 25636626550))) (node (node (lf 12013854883) (lf 1135019265344110668) (lf 12013854883) (lf 12013854883)) (node (lf 127008023060679) (lf 8412634131997808754742) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214755541699262988326) (lf 1022424877887946778) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3522861) (lf 936853186164686870) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1171591) (lf 3506533) (lf 122056528855072) (lf 1171591)) (node (lf 103915460010125) (lf 1080990361923141637) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192781) (lf 9298194953222417596492) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980484301) (lf 124809469542470) (lf 16980484301) (lf 16980484301))) (node (node (lf 11879456911) (lf 819749699241558060) (lf 972878680756518968) (lf 11879456911)) (node (lf 101716973740181) (lf 9371864818334892130348) (lf 101716973740181) (lf 101716973740181)) (node (lf 118211661586583) (lf 8855446081551400173658) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566517) (lf 6789122473134578204686) (lf 8389566517) (lf 8389566517))) (node (node (lf 1269787) (lf 981884780365135877) (lf 127558247841884) (lf 1269787)) (node (lf 16980091053) (lf 9371864822732938641460) (lf 16980091053) (lf 16980091053)) (node (lf 1843297) (lf 1022398488803180558) (lf 1843297) (lf 1843297)) (node (lf 139654890127584) (lf 882808890990297108) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 125906229469349) (lf 139647037456462) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047094345) (lf 9298122883533751631926) (lf 7047094345) (lf 7047094345)) (node (lf 62129454227529) (lf 124805307924512) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309881) (lf 1044917583902113814) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1646737) (lf 3539307) (lf 999906880556400678) (lf 1646737)) (node (lf 11476983951) (lf 1135039055815114759) (lf 11476983951) (lf 11476983951)) (node (lf 1080987069898653840) (lf 1035947767908483150) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 62129454063665) (lf 639588119074684940) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161191059) (lf 1080958477629521964) (lf 122058945560644) (lf 14161191059)) (node (lf 31339772796967) (lf 8265123224305089069100) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120967257) (lf 1135026961187274842) (lf 8120967257) (lf 8120967257)) (node (lf 7986798679) (lf 7305739393590442262542) (lf 7986798679) (lf 7986798679))) (node (node (lf 12684894357) (lf 1135007169977434117) (lf 12684894357) (lf 12684894357)) (node (lf 14161584323) (lf 8265123228703135580212) (lf 14161584323) (lf 14161584323)) (node (lf 15101272273) (lf 137998239498254) (lf 15101272273) (lf 15101272273)) (node (lf 3293449) (lf 999913476418306068) (lf 3293449) (lf 3293449))) (node (node (lf 15503515811) (lf 1135024762902249558) (lf 15503515811) (lf 15503515811)) (node (lf 5302214723) (lf 1026920778652483638) (lf 5302214723) (lf 5302214723)) (node (lf 1080992019110461608) (lf 1022425978204897318) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3195205) (lf 104466222366746) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3473749) (lf 7305739403486046912544) (lf 1138821)) (node (lf 12416524453) (lf 1144034161046044762) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114947084) (lf 8043744298613848326220) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941675) (lf 101161714286648) (lf 1941675) (lf 1941675))) (node (node (lf 9887652990688889487364) (lf 3473785) (lf 882802290162434096) (lf 9887652990688889487364)) (node (lf 16174686377) (lf 8043591158634331406380) (lf 16174686377) (lf 16174686377)) (node (lf 6241804309) (lf 1144052852273938510) (lf 6241804309) (lf 6241804309)) (node (lf 974947) (lf 882809989965053964) (lf 974947) (lf 974947))) (node (node (lf 118209782161559) (lf 981883680853491717) (lf 972891881472720976) (lf 118209782161559)) (node (lf 9076653869361651826838) (lf 9298194935630231552044) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066907) (lf 1080989262948466788) (lf 122610245066907) (lf 122610245066907)) (node (lf 1711436585663037532) (lf 1044957168870948878) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 270353) (lf 1035940071326973957) (lf 270353) (lf 270353)) (node (lf 1630279) (lf 9298194940028278063156) (lf 1630279) (lf 1630279)) (node (lf 107598678076771388835266596) (lf 1022424877619511318) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227941) (lf 846773497035620374) (lf 3227941) (lf 3227941)))) (node (node (node (lf 172037) (lf 3318163) (lf 7674728328156437577760) (lf 172037)) (node (lf 26941055082509) (lf 1035953267547095140) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322920481182758551566) (lf 8486511192379956658252) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7315693645) (lf 124809066823768) (lf 7315693645) (lf 7315693645))) (node (node (lf 1140973581) (lf 3473791) (lf 972881985465417784) (lf 1140973581)) (node (lf 12282388627) (lf 819749698234925100) (lf 12282388627) (lf 12282388627)) (node (lf 12618104419557713788998) (lf 9371972927815693402198) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2056403) (lf 7305586271203111387150) (lf 2056403) (lf 2056403))) (node (node (lf 5973155865) (lf 98965107179572) (lf 1044942872669552708) (lf 5973155865)) (node (lf 833265998702641304) (lf 819754096281436212) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 68725987057741) (lf 1022399588180606988) (lf 68725987057741) (lf 68725987057741)) (node (lf 17114783935) (lf 999887088138846228) (lf 17114783935) (lf 17114783935))) (node (node (lf 55528894308389) (lf 119855827861582) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466154191170060422) (lf 9298077847537477845046) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8781695141208057757862) (lf 122056126259226) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375413) (lf 7674728322658879438870) (lf 3375413) (lf 3375413)))) (node (node (node (lf 79791760605869320014184452) (lf 3424615) (lf 828752497564123172) (lf 79791760605869320014184452)) (node (lf 8707709976289488486540) (lf 126452763656294) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101553901350691461298454544) (lf 9372026965513663807564) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523751535) (lf 124808529150032) (lf 8523751535) (lf 8523751535))) (node (node (lf 14026940557) (lf 981879282806915077) (lf 1044936275599786040) (lf 14026940557)) (node (lf 101716973625493) (lf 1026915279751987244) (lf 101716973625493) (lf 101716973625493)) (node (lf 8191327264458147414166) (lf 8486529214475047567450) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549861) (lf 7674566188674247294990) (lf 16980549861) (lf 16980549861))) (node (node (lf 745499) (lf 1008906381015384118) (lf 745499) (lf 745499)) (node (lf 3825606689) (lf 1026919677798498356) (lf 3825606689) (lf 3825606689)) (node (lf 53332287299617) (lf 1022407284896333838) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195139) (lf 1044938477575929876) (lf 3195139) (lf 3195139))) (node (node (lf 8412526037914533249156) (lf 1026938371845161046) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270279) (lf 8486484158687564480566) (lf 14564270279) (lf 14564270279)) (node (lf 108807456308923179341512744) (lf 1022408385884373028) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473723) (lf 855771900465643546) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7379454317793767374980) (lf 3441009) (lf 122056931508262) (lf 7379454317793767374980)) (node (lf 855780697633505422) (lf 138546787581957) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 712787) (lf 1144034160575987790) (lf 712787) (lf 712787)) (node (lf 13577312605488242360368) (lf 999880490532110348) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12013756563) (lf 94567060668460) (lf 114361826508880) (lf 12013756563)) (node (lf 11437512781245968695318) (lf 981879284820557868) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 103972048137830297584074776) (lf 8855464099248444571744) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17114783959) (lf 103363623223310) (lf 17114783959) (lf 17114783959))) (node (node (lf 87971266199692) (lf 1144014369970962486) (lf 87971266199692) (lf 87971266199692)) (node (lf 8338874188302428700867) (lf 981883682867068980) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013431976446263456) (lf 1022401787740766228) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3244301) (lf 6493947550754970746902) (lf 3244301) (lf 3244301))) (node (node (lf 1384489) (lf 1008926169741606919) (lf 1384489) (lf 1384489)) (node (lf 13758980291) (lf 1035927977907241014) (lf 13758980291) (lf 13758980291)) (node (lf 1080992018976014504) (lf 124807187660848) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3211591) (lf 972881983452151834) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 999900283083882528) (lf 1138823)) (node (lf 15637881001) (lf 1026943869403299936) (lf 15637881001) (lf 15637881001)) (node (lf 130306155323533) (lf 8855401037858544992332) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859787) (lf 1044959920468590648) (lf 1859787) (lf 1859787))) (node (node (lf 13758472331) (lf 3219847) (lf 999913478297354288) (lf 13758472331)) (node (lf 1080961228892078224) (lf 8855247897879028072492) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6241853461) (lf 981902374564741206) (lf 6241853461) (lf 6241853461)) (node (lf 811059) (lf 972854491500707852) (lf 811059) (lf 811059))) (node (node (lf 963870386017198214) (lf 1008905281503756340) (lf 122060287754328) (lf 963870386017198214)) (node (lf 66524279136309) (lf 9372026947921477763116) (lf 66524279136309) (lf 66524279136309)) (node (lf 1126021967331868826) (lf 1144039658134372452) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1711436585663037532) (lf 7674521155976508391444) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 123156108083344) (lf 1080976069815566412) (lf 123156108083344) (lf 123156108083344)) (node (lf 47834057990211) (lf 9372026952319524274228) (lf 47834057990211) (lf 47834057990211)) (node (lf 9003074085041039229092) (lf 124809469149206) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211559) (lf 999895884366217238) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1220741) (lf 3473761) (lf 7969885240535582031904) (lf 1220741)) (node (lf 97318390292645) (lf 125352379449349) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750412365) (lf 9371954907919625748556) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315497005) (lf 1022431477776384068) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214731789) (lf 126452897726469) (lf 7674728341350577111096) (lf 2214731789)) (node (lf 29140480991253) (lf 7896125292435443646508) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610110882003) (lf 1080981566367072342) (lf 122610110882003) (lf 122610110882003)) (node (lf 9224480056518695862450) (lf 999881590177972238) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14563877015) (lf 1144013270325116980) (lf 122059078991942) (lf 14563877015)) (node (lf 21072592938) (lf 7896125296833490157620) (lf 21072592938) (lf 21072592938)) (node (lf 140202833862875) (lf 1022418279878557708) (lf 140202833862875) (lf 140202833862875)) (node (lf 9408965512754617893054) (lf 846773496901402644) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88255274414891845003001860) (lf 126452897726542) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4899528773) (lf 1080963973643878454) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243941) (lf 1022413883174158368) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506485) (lf 7969885235038023893014) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1384583) (lf 3228009) (lf 7674728330355460833316) (lf 1384583)) (node (lf 12819243179) (lf 1135033558256893959) (lf 12819243179) (lf 12819243179)) (node (lf 132506252353741) (lf 981902372551442510) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523735119) (lf 138003205554264) (lf 8523735119) (lf 8523735119))) (node (node (lf 7674638256168252850316) (lf 1026915279751708677) (lf 114361961513040) (lf 7674638256168252850316)) (node (lf 134702322458773) (lf 1144008871808450604) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 9371972930014716657754) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 6789149494732342476814) (lf 2023543) (lf 2023543))) (node (node (lf 119857170497674) (lf 1035927978779656246) (lf 119857170497674) (lf 119857170497674)) (node (lf 175925618933792) (lf 1135006070466002996) (lf 175925618933792) (lf 175925618933792)) (node (lf 1585320401054597152) (lf 1022418280012775438) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3416479) (lf 104463537504276) (lf 3416479) (lf 3416479))) (node (node (lf 10846928731713944436742) (lf 1080981567239487574) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 15638012101) (lf 9371927874227233570870) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404901) (lf 1022424878559035428) (lf 132506789404901) (lf 132506789404901)) (node (lf 3375425) (lf 999887088541499418) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1812062219) (lf 3539313) (lf 828759094633889840) (lf 1812062219)) (node (lf 1071961176731336846) (lf 139646433427461) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 6107619411) (lf 1144037459110920270) (lf 6107619411) (lf 6107619411)) (node (lf 16175194289) (lf 720652912367501324) (lf 16175194289) (lf 16175194289))) (node (node (lf 3556941843) (lf 1144008872278605868) (lf 122060287737944) (lf 3556941843)) (node (lf 105015777091751) (lf 8486511174787770613804) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008925627905540248) (lf 8855473106447699329120) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16577650871) (lf 104463134851086) (lf 16577650871) (lf 16577650871))) (node (node (lf 103364831641740) (lf 963882479369502796) (lf 103364831641740) (lf 103364831641740)) (node (lf 5167980613) (lf 8486511179185817124916) (lf 5167980613) (lf 5167980613)) (node (lf 811075) (lf 1022413882368851988) (lf 811075) (lf 811075)) (node (lf 3178773) (lf 7674539171474529533974) (lf 3178773) (lf 3178773))) (node (node (lf 7046766631) (lf 1035947767908483077) (lf 7046766631) (lf 7046766631)) (node (lf 14698504331) (lf 9372026953419035902006) (lf 14698504331) (lf 14698504331)) (node (lf 892971) (lf 1022435874480783408) (lf 892971) (lf 892971)) (node (lf 3457357) (lf 999913476820959258) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 7969741125347505913888) (lf 286725)) (node (lf 7046832169) (lf 119854821228551) (lf 7046832169) (lf 7046832169)) (node (lf 51132727140421) (lf 1008918473160114252) (lf 51132727140421) (lf 51132727140421)) (node (lf 811051) (lf 124807187726392) (lf 811051) (lf 811051))) (node (node (lf 10403045515) (lf 3506547) (lf 122058408591408) (lf 10403045515)) (node (lf 7583703085) (lf 1144052852743716988) (lf 7583703085) (lf 7583703085)) (node (lf 14698569923) (lf 126451891093582) (lf 14698569923) (lf 14698569923)) (node (lf 16175145137) (lf 7674638245168773726220) (lf 16175145137) (lf 16175145137))) (node (node (lf 810731505810817156) (lf 918833288956182580) (lf 936856487383924804) (lf 810731505810817156)) (node (lf 105015642841255) (lf 8486529189186280128556) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794139) (lf 9298240000213807661152) (lf 1794139) (lf 1794139)) (node (lf 13872496543863466033208) (lf 891790797719519246) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1288047087359016974) (lf 1008918473160097797) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 125907840311491) (lf 8486529193584326639668) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859747) (lf 1022431474555158548) (lf 1859747) (lf 1859747)) (node (lf 3211543) (lf 7305631311597431685142) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335435) (lf 3359067) (lf 122058408460320) (lf 1335435)) (node (lf 1417387) (lf 123154228772960) (lf 1417387) (lf 1417387)) (node (lf 1062962225558880396) (lf 8412697194487219961932) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9224444023323630321834) (lf 124809066807384) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1171471) (lf 3473789) (lf 936852088934760504) (lf 1171471)) (node (lf 450611) (lf 819749695416352812) (lf 450611) (lf 450611)) (node (lf 12544308438262711205908) (lf 1008923972329013334) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 2007267) (lf 999880490666328078) (lf 2007267) (lf 2007267))) (node (node (lf 3825410071) (lf 1035926879402246196) (lf 7969930296323065118788) (lf 3825410071)) (node (lf 8120639529) (lf 819754093462863924) (lf 8120639529) (lf 8120639529)) (node (lf 53332555817037) (lf 1144040757646000230) (lf 53332555817037) (lf 53332555817037)) (node (lf 2089087) (lf 6493974571253223391252) (lf 2089087) (lf 2089087))) (node (node (lf 11208532131) (lf 1135019264605519877) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 7896125297933001785398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273252903) (lf 1022418280818081818) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440941) (lf 104466222333974) (lf 3440941) (lf 3440941)))) (node (node (node (lf 188423) (lf 3391845) (lf 972865486616985632) (lf 188423)) (node (lf 103915728511117) (lf 1144039658604183652) (lf 103915728511117) (lf 103915728511117)) (node (lf 62128917192783) (lf 9371972922318135263308) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980484325) (lf 1022431477910601798) (lf 16980484325) (lf 16980484325))) (node (node (lf 5436219409) (lf 810742494416699399) (lf 891813887463702584) (lf 5436219409)) (node (lf 11363716796102272647188) (lf 8855355984270085161004) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 119311441649815) (lf 9372081014206750490710) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131061) (lf 7674539167076483022862) (lf 8121131061) (lf 8121131061))) (node (node (lf 14563942553) (lf 100064484245558) (lf 1044957173300133968) (lf 14563942553)) (node (lf 12685058221) (lf 8855355988668131672116) (lf 12685058221) (lf 12685058221)) (node (lf 139653010940122) (lf 124803965747212) (lf 139653010940122) (lf 139653010940122)) (node (lf 139654890127584) (lf 828743701471100948) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 125905692565667) (lf 9060679758) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973286981) (lf 8412679167994082541622) (lf 5973286981) (lf 5973286981)) (node (lf 66527500755017) (lf 1022425977802244128) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522871) (lf 999913476552523798) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1646725) (lf 3441003) (lf 972867685640241188) (lf 1646725)) (node (lf 12819243151) (lf 131950321795184) (lf 12819243151) (lf 12819243151)) (node (lf 1080987069898653896) (lf 1144031961552699470) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1958119) (lf 127558583386204) (lf 1958119) (lf 1958119))) (node (node (lf 10134659219) (lf 1035922481221517356) (lf 936856487249707076) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 963864886311043116) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973401625) (lf 1080983765390327898) (lf 5973401625) (lf 5973401625)) (node (lf 8523800679) (lf 747675609643401230) (lf 8523800679) (lf 8523800679))) (node (node (lf 12684845205) (lf 100064484589622) (lf 12684845205) (lf 12684845205)) (node (lf 97322144410151951708749891) (lf 963869284357554228) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15101321425) (lf 1022431474152505358) (lf 15101321425) (lf 15101321425)) (node (lf 3211529) (lf 999906879348441108) (lf 3211529) (lf 3211529))) (node (node (lf 12282306727) (lf 117656804851798) (lf 12282306727) (lf 12282306727)) (node (lf 1663051) (lf 9371954895824997842998) (lf 1663051) (lf 1663051)) (node (lf 132506789388489) (lf 1044959919126413348) (lf 132506789388489) (lf 132506789388489)) (node (lf 3522881) (lf 7969822186842263846938) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548875) (lf 3375445) (lf 792721501521838112) (lf 548875)) (node (lf 12416524455) (lf 1135026961187028999) (lf 12416524455) (lf 12416524455)) (node (lf 51132458639373) (lf 112158239735884) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941731) (lf 1022431476971077688) (lf 1941731) (lf 1941731))) (node (node (lf 13624369291) (lf 3408249) (lf 104465416552496) (lf 13624369291)) (node (lf 11879686313) (lf 7527082324569524437036) (lf 11879686313) (lf 11879686313)) (node (lf 5973368901) (lf 1144046255204073550) (lf 5973368901) (lf 5973368901)) (node (lf 974965) (lf 828739303424589836) (lf 974965) (lf 974965))) (node (node (lf 5838921751) (lf 963869282075574277) (lf 1044942878441013316) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 9371972904725949218860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765561280206010400794) (lf 1035953266674679908) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2089211) (lf 972855591012335630) (lf 2089211) (lf 2089211))) (node (node (lf 157231907782670) (lf 1026932874152804428) (lf 157231907782670) (lf 157231907782670)) (node (lf 1026930679425286276) (lf 9371972909123995729972) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598678076773038304280644) (lf 1022401787874983958) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522847) (lf 6789149499130388987926) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597603) (lf 3490139) (lf 972881983854805024) (lf 1597603)) (node (lf 1400971) (lf 1144037459580928096) (lf 1400971) (lf 1400971)) (node (lf 44535523106831) (lf 9298140910026889052236) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194637) (lf 114361960783952) (lf 7584194637) (lf 7584194637))) (node (node (lf 9731956875) (lf 3383707) (lf 1044938479991849016) (lf 9731956875)) (node (lf 12148170915) (lf 8412535047308448284716) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 8855464093750886432854) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 6789077437138304417806) (lf 2023635) (lf 2023635))) (node (node (lf 5972893717) (lf 98964099989509) (lf 999917877686108228) (lf 5972893717)) (node (lf 101717107974297) (lf 8412535051706494795828) (lf 101717107974297) (lf 101717107974297)) (node (lf 68725718605901) (lf 1144052852273938552) (lf 68725718605901) (lf 68725718605901)) (node (lf 25636626542) (lf 7674566191972782178324) (lf 25636626542) (lf 25636626542))) (node (node (lf 8338730055520019054755) (lf 1144026464598868044) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023044291) (lf 8486421108292781178934) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563297027211302) (lf 1022431474957811738) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211569) (lf 972881983183716374) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1237127) (lf 3539301) (lf 1044957170078908448) (lf 1237127)) (node (lf 6936768500368374268044) (lf 1080990363332509798) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843418129) (lf 9371981929517390020684) (lf 62127843418129) (lf 62127843418129)) (node (lf 16980484269) (lf 1044959921408114758) (lf 16980484269) (lf 16980484269))) (node (node (lf 14026940559) (lf 918828890909671468) (lf 999917876880801848) (lf 14026940559)) (node (lf 103916265447589) (lf 963864884029276204) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976533143) (lf 1008926171352268890) (lf 122609976533143) (lf 122609976533143)) (node (lf 958565) (lf 846764700405596174) (lf 958565) (lf 958565))) (node (node (lf 221203) (lf 981884783251111990) (lf 221203) (lf 221203)) (node (lf 138551150149804) (lf 963869282075787316) (lf 138551150149804) (lf 138551150149804)) (node (lf 53332555800657) (lf 1022399588314824718) (lf 53332555800657) (lf 53332555800657)) (node (lf 17047617760) (lf 972880883537870868) (lf 17047617760) (lf 17047617760))) (node (node (lf 125906229502117) (lf 981902375571374166) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047159881) (lf 9371909859828724056118) (lf 7047159881) (lf 7047159881)) (node (lf 62129454227497) (lf 137999447457824) (lf 62129454227497) (lf 62129454227497)) (node (lf 3359035) (lf 1044957169407819798) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1384601) (lf 3285391) (lf 999907980068044838) (lf 1384601)) (node (lf 12819193999) (lf 1135039056553410672) (lf 12819193999) (lf 12819193999)) (node (lf 1080987069898621072) (lf 1080983764853276750) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 13577312605488510992464) (lf 6051198665889813790732) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403111059) (lf 94566053412869) (lf 1044942878306795588) (lf 10403111059)) (node (lf 31339772698647) (lf 8412697176895033917484) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288921) (lf 1144034160576233562) (lf 6510288921) (lf 6510288921)) (node (lf 7986798647) (lf 828740402936217614) (lf 7986798647) (lf 7986798647))) (node (node (lf 12684894349) (lf 1135007170581987382) (lf 12684894349) (lf 12684894349)) (node (lf 13624729795) (lf 8412697181293080428596) (lf 13624729795) (lf 13624729795)) (node (lf 123709622460577) (lf 124809469083662) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326217) (lf 999917874464882708) (lf 3326217) (lf 3326217))) (node (node (lf 127005875298467) (lf 1144031962157006934) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107553867) (lf 9298185933928534933558) (lf 6107553867) (lf 6107553867)) (node (lf 8855486620552901755048) (lf 1022435873809694758) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3227973) (lf 103364428529690) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 7674674284960909033504) (lf 1204357)) (node (lf 15637749925) (lf 1144034160575987719) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939107644646129676) (lf 8265105227498765598796) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958115) (lf 124806918537272) (lf 1958115) (lf 1958115))) (node (node (lf 9887797105876965343236) (lf 3506553) (lf 999907980739133488) (lf 9887797105876965343236)) (node (lf 16174686353) (lf 8264952087519248678956) (lf 16174686353) (lf 16174686353)) (node (lf 5570600981) (lf 8265123247394833252438) (lf 5570600981) (lf 5570600981)) (node (lf 974931) (lf 7969876222341210996748) (lf 974931) (lf 974931))) (node (node (lf 118209782145171) (lf 981883683739484212) (lf 114361960726608) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 9371981911925203976236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245001371) (lf 9298240002412830916708) (lf 122610245001371) (lf 122610245001371)) (node (lf 208915598835820) (lf 6493929535256949604372) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 794657) (lf 1035940073407561804) (lf 794657) (lf 794657)) (node (lf 47834058006599) (lf 9371981916323250487348) (lf 47834058006599) (lf 47834058006599)) (node (lf 134705812644005) (lf 1022431474689376278) (lf 134705812644005) (lf 134705812644005)) (node (lf 3260709) (lf 7674638250666331865110) (lf 3260709) (lf 3260709)))) (node (node (node (lf 303109) (lf 3375457) (lf 7969876233336327274528) (lf 303109)) (node (lf 11068532859376786292772) (lf 1035953267681312868) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12322920481182758518798) (lf 8855446073854818779212) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7315693613) (lf 15235268700) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214731791) (lf 3506559) (lf 104465953423416) (lf 2214731791)) (node (lf 819754100241744018) (lf 9297978762848117375020) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 12618104419557713788950) (lf 1035945570093285462) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1859795) (lf 7674521152677973508110) (lf 1859795) (lf 1859795))) (node (node (lf 10268893333) (lf 1135006071070359604) (lf 999913479773749318) (lf 10268893333)) (node (lf 101717040758936) (lf 9297978767246163886132) (lf 101717040758936) (lf 101717040758936)) (node (lf 8389369933) (lf 1022405085738827788) (lf 8389369933) (lf 8389369933)) (node (lf 17114718431) (lf 6789140490831622602772) (lf 17114718431) (lf 17114718431))) (node (node (lf 55528894341157) (lf 123154362794062) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035945575462789254) (lf 9371864823832450269238) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9076843046387410583718) (lf 1044959918455324698) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391797) (lf 882787996511272982) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1106053) (lf 3457383) (lf 104466222448676) (lf 1106053)) (node (lf 8707709974640019669132) (lf 126452897874022) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 101553901350691461164236816) (lf 1135019264605880396) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584211023) (lf 124809469624400) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879587985) (lf 981879282806915079) (lf 1044957171689521208) (lf 11879587985)) (node (lf 134702591025317) (lf 1080958476085739564) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571222) (lf 8855464095949909688410) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980549813) (lf 7969714093854136991758) (lf 16980549813) (lf 16980549813))) (node (node (lf 6107127827) (lf 1008906381149601846) (lf 6107127827) (lf 6107127827)) (node (lf 21475295280) (lf 1035926877187457076) (lf 21475295280) (lf 21475295280)) (node (lf 1585320401323098192) (lf 1022408384407977998) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3260675) (lf 882809990501924884) (lf 3260675) (lf 3260675))) (node (node (lf 8412526040113556504708) (lf 1035945570965700694) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638012103) (lf 8855419040162426601526) (lf 15638012103) (lf 15638012103)) (node (lf 108807751456828358694338600) (lf 1022413883442593828) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3506491) (lf 7305631313796454940698) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1138699) (lf 3457393) (lf 846777896827027504) (lf 1138699)) (node (lf 1071961176731369638) (lf 138547391594616) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 745555) (lf 1026943867054456910) (lf 745555) (lf 745555)) (node (lf 13577312604388730732592) (lf 675616916093714444) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14161240211) (lf 1135001673023848492) (lf 122059750867024) (lf 14161240211)) (node (lf 11437512781245968597014) (lf 9298140892434703007788) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 123709622509769) (lf 1026943868396666976) (lf 123709622509769) (lf 123709622509769)) (node (lf 17114783927) (lf 122058408312846) (lf 17114783927) (lf 17114783927))) (node (node (lf 103364831690900) (lf 112159112151116) (lf 103364831690900) (lf 103364831690900)) (node (lf 1613893) (lf 9298140896832749518900) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 1022405086275698708) (lf 1859683) (lf 1859683)) (node (lf 3260685) (lf 846761402407534614) (lf 3260685) (lf 3260685))) (node (node (lf 2751782949) (lf 1008926172358901850) (lf 2751782949) (lf 2751782949)) (node (lf 14698520779) (lf 9298194941127789690934) (lf 14698520779) (lf 14698520779)) (node (lf 909421) (lf 1022424879364341808) (lf 909421) (lf 909421)) (node (lf 3375437) (lf 104463940157466) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204359) (lf 3473751) (lf 104466222415904) (lf 1204359)) (node (lf 1400875) (lf 1035951068523839584) (lf 1400875) (lf 1400875)) (node (lf 1062963875027697860) (lf 963882478497087564) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1859755) (lf 15235268796) (lf 1859755) (lf 1859755))) (node (node (lf 11611021453) (lf 3375485) (lf 972874282710007856) (lf 11611021453)) (node (lf 1466419) (lf 810742498980167724) (lf 1466419) (lf 1466419)) (node (lf 5973254165) (lf 9298140915524447191126) (lf 5973254165) (lf 5973254165)) (node (lf 679987) (lf 122055186677772) (lf 679987) (lf 679987))) (node (node (lf 963870385950048390) (lf 1008905281637974068) (lf 1044953873557291096) (lf 963870385950048390)) (node (lf 3825655833) (lf 1135001672419835948) (lf 3825655833) (lf 3825655833)) (node (lf 1126021967331803290) (lf 9372081021903331885156) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1711436585663037532) (lf 999881590580625428) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 2617548835) (lf 112158239719429) (lf 2617548835) (lf 2617548835)) (node (lf 56630151012419) (lf 1135006070466347060) (lf 56630151012419) (lf 56630151012419)) (node (lf 8707908163813707907236) (lf 1044959918186889238) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3309863) (lf 7305739397988488773654) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1351813) (lf 3490145) (lf 891800693324169248) (lf 1351813)) (node (lf 103915728511147) (lf 125353252028516) (lf 103915728511147) (lf 103915728511147)) (node (lf 62127843434573) (lf 8486529206778466173004) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175177957) (lf 1022435875822960708) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473613) (lf 131950455947269) (lf 7969876246530466807864) (lf 3288473613)) (node (lf 31339638464533) (lf 8043699245025388494892) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748119) (lf 9298239994716249522262) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007157) (lf 6493947546356924235790) (lf 2007157) (lf 2007157))) (node (node (lf 10805780629) (lf 1144013269854748679) (lf 1044957172629045318) (lf 10805780629)) (node (lf 21072592922) (lf 8043699249423435006004) (lf 21072592922) (lf 21072592922)) (node (lf 140202833862871) (lf 124807321583628) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114833137) (lf 855780696156143636) (lf 17114833137) (lf 17114833137))) (node (node (lf 95119098552483) (lf 131950321729614) (lf 95119098552483) (lf 95119098552483)) (node (lf 5436416071) (lf 100063611830326) (lf 5436416071) (lf 5436416071)) (node (lf 66527500755045) (lf 1022418281220735008) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522869) (lf 891795195766030358) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1646727) (lf 3260777) (lf 7969876235535350530084) (lf 1646727)) (node (lf 11879669903) (lf 1135033558995271782) (lf 11879669903) (lf 11879669903)) (node (lf 123709085556881) (lf 1008923970718318670) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194343) (lf 124809469689944) (lf 16175194343) (lf 16175194343))) (node (node (lf 1204243) (lf 1026915281966759980) (lf 118760008024152) (lf 1204243)) (node (lf 6936804533563976614036) (lf 8043744281021662281772) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777753) (lf 8855473103149164445786) (lf 1777753) (lf 1777753)) (node (lf 8523817079) (lf 855775198195269646) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805797013) (lf 1080963973643681797) (lf 10805797013) (lf 10805797013)) (node (lf 175925618933792) (lf 1144013269854961716) (lf 175925618933792) (lf 175925618933792)) (node (lf 12986944727638820388896) (lf 124807187382286) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3514795) (lf 122058542579732) (lf 3514795) (lf 3514795))) (node (node (lf 10847144904496058220550) (lf 1080981565829988359) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14564335817) (lf 8412724203990356328502) (lf 14564335817) (lf 14564335817)) (node (lf 128108608659657) (lf 1022431475628900388) (lf 128108608659657) (lf 128108608659657)) (node (lf 3408193) (lf 747682206713167898) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9597722763) (lf 3359091) (lf 104466222546992) (lf 9597722763)) (node (lf 1071961176328683662) (lf 139646903238776) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 5839151171) (lf 1080989262411497550) (lf 5839151171) (lf 5839151171)) (node (lf 16175177961) (lf 7231862344203410636812) (lf 16175177961) (lf 16175177961))) (node (node (lf 3556974613) (lf 1144008871808172039) (lf 1044953873423073368) (lf 3556974613)) (node (lf 105015777091735) (lf 8855446056262632734764) (lf 105015777091735) (lf 105015777091735)) (node (lf 123159866687640) (lf 1035951067651424352) (lf 123159866687640) (lf 123159866687640)) (node (lf 66528440295513) (lf 122058542530574) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 2214813719) (lf 963882476215304199) (lf 2214813719) (lf 2214813719)) (node (lf 6778593349) (lf 8855446060660679245876) (lf 6778593349) (lf 6778593349)) (node (lf 811043) (lf 1022418280415428628) (lf 811043) (lf 811043)) (node (lf 3195157) (lf 693636812161368086) (lf 3195157) (lf 3195157))) (node (node (lf 3288670245) (lf 1035947770123173978) (lf 3288670245) (lf 3288670245)) (node (lf 981896882577490058) (lf 1135007169977974838) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 909411) (lf 124806381666352) (lf 909411) (lf 909411)) (node (lf 3490125) (lf 972862188082102298) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 90119) (lf 3211601) (lf 747685505248051232) (lf 90119)) (node (lf 7046897705) (lf 119855828107354) (lf 7046897705) (lf 7046897705)) (node (lf 44535388872717) (lf 1026932871938031692) (lf 44535388872717) (lf 44535388872717)) (node (lf 614443) (lf 104465953480760) (lf 614443) (lf 614443))) (node (node (lf 11476787339) (lf 3539315) (lf 1044938479454978096) (lf 11476787339)) (node (lf 7583703081) (lf 1144052852273938439) (lf 7583703081) (lf 7583703081)) (node (lf 14698569875) (lf 1135033558256894030) (lf 14698569875) (lf 14698569875)) (node (lf 132506789224625) (lf 792710506405560332) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1237015) (lf 918833289090400308) (lf 972885284402954308) (lf 1237015)) (node (lf 105015642841239) (lf 8855464070661142249516) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558296054712647754) (lf 1135030259722158176) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 13872496543862660726840) (lf 999907978457432078) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 157232310468630) (lf 1008918475643289676) (lf 157232310468630) (lf 157232310468630)) (node (lf 125907840344261) (lf 8855464075059188760628) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 1022435872601735188) (lf 1876069) (lf 1876069)) (node (lf 3277079) (lf 7674566193072293806102) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597579) (lf 3391835) (lf 1044938478381236256) (lf 1597579)) (node (lf 11611234467) (lf 123154362990688) (lf 11611234467) (lf 11611234467)) (node (lf 1062963875027648652) (lf 8486484170782192386124) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1941613) (lf 12617277532) (lf 1941613) (lf 1941613))) (node (node (lf 5301739535) (lf 3506557) (lf 972880885953790008) (lf 5301739535)) (node (lf 417827) (lf 7896026213243641315372) (lf 417827) (lf 417827)) (node (lf 12544308436063285182484) (lf 9298167937122211463254) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 2007251) (lf 5903633721598635327502) (lf 2007251) (lf 2007251))) (node (node (lf 5972893719) (lf 1080962874132037637) (lf 999913479639531588) (lf 5972893719)) (node (lf 8120639513) (lf 7896026217641687826484) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057755) (lf 9372081023002843512934) (lf 68725987057755) (lf 68725987057755)) (node (lf 210015244697710) (lf 855771900062990356) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 11476967587) (lf 1135019265209892940) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 8043699250522946633782) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798918) (lf 124807187480602) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457325) (lf 103364160094230) (lf 3457325) (lf 3457325)))) (node (node (node (lf 319495) (lf 3424613) (lf 999917875270189088) (lf 319495)) (node (lf 130304812916909) (lf 1144039658134208519) (lf 130304812916909) (lf 130304812916909)) (node (lf 53331750412305) (lf 8855473095452583051340) (lf 53331750412305) (lf 53331750412305)) (node (lf 15906676941) (lf 1022435875957178438) (lf 15906676941) (lf 15906676941))) (node (node (lf 9731956877) (lf 810742499986800684) (lf 936849883737489464) (lf 9731956877)) (node (lf 103916265447603) (lf 918828890037256236) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804250415255) (lf 8412724223781565628506) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566565) (lf 693632414114856974) (lf 8389566565) (lf 8389566565))) (node (node (lf 14564139161) (lf 100064618463286) (lf 122060286951512) (lf 14564139161)) (node (lf 139100905971885) (lf 918833288083767348) (lf 139100905971885) (lf 139100905971885)) (node (lf 139653010940118) (lf 124809469067276) (lf 139653010940118) (lf 139653010940118)) (node (lf 17047716080) (lf 8560117993903508357140) (lf 17047716080) (lf 17047716080))) (node (node (lf 125906229436579) (lf 138547391594574) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028805) (lf 8855401025763917086774) (lf 7047028805) (lf 7047028805)) (node (lf 66527500754985) (lf 1022431475360464928) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178809) (lf 999917874599100438) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1253521) (lf 3457387) (lf 122056797290532) (lf 1253521)) (node (lf 16040583345) (lf 131950456012912) (lf 16040583345) (lf 16040583345)) (node (lf 1008921229187940496) (lf 1008926169741606990) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2089199) (lf 138004279394396) (lf 2089199) (lf 2089199))) (node (node (lf 10403094675) (lf 1035922481355735084) (lf 972885284268736580) (lf 10403094675)) (node (lf 9002857885867424645268) (lf 9298122878036193493036) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526963769431) (lf 9298239996915272777818) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800663) (lf 792711605917188110) (lf 8523800663) (lf 8523800663))) (node (node (lf 12684845197) (lf 100063611633671) (lf 12684845197) (lf 12684845197)) (node (lf 13356277955) (lf 9298122882434240004148) (lf 13356277955) (lf 13356277955)) (node (lf 123710025113761) (lf 1022435872199081998) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227913) (lf 999907978860085268) (lf 3227913) (lf 3227913))) (node (node (lf 127005875314855) (lf 1135024762163740677) (lf 127005875314855) (lf 127005875314855)) (node (lf 5302231115) (lf 8486529194683838267446) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388457) (lf 1022413883576811558) (lf 132506789388457) (lf 132506789388457)) (node (lf 3547567) (lf 828747000005984282) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3391829) (lf 999895885037305888) (lf 286739)) (node (lf 15637749927) (lf 1135026961925505114) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939109294114947140) (lf 1135019264605536332) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056429) (lf 972878681226281016) (lf 2056429) (lf 2056429))) (node (node (lf 1155085) (lf 3424633) (lf 1044939578966605872) (lf 1155085)) (node (lf 11879686289) (lf 810742496161595436) (lf 11879686289) (lf 11879686289)) (node (lf 5973368853) (lf 138546787582030) (lf 5973368853) (lf 5973368853)) (node (lf 958547) (lf 104466222252044) (lf 958547) (lf 958547))) (node (node (lf 84023517546404981246148614) (lf 963869282075574279) (lf 972886383914582086) (lf 84023517546404981246148614)) (node (lf 9076653869361651925142) (lf 8855473077860397006892) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558295504352788506) (lf 9298194966416557129828) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 2056411) (lf 999917874062229518) (lf 2056411) (lf 2056411))) (node (node (lf 1318945) (lf 1026932871938015239) (lf 1318945) (lf 1318945)) (node (lf 1026932878448541828) (lf 8855473082258443518004) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598678076773038304280612) (lf 1022405086409916438) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178789) (lf 7674593214670058078230) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 104464342810656) (lf 7158066364012550996100)) (node (lf 1417261) (lf 1144037459715145824) (lf 1417261) (lf 1417261)) (node (lf 61028331806735) (lf 9371927886321861476428) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584194605) (lf 124808529952848) (lf 7584194605) (lf 7584194605))) (node (node (lf 79174434898054) (lf 3408255) (lf 882809992917844024) (lf 79174434898054)) (node (lf 12148170899) (lf 8486322023603420708908) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587159) (lf 1026938370838528086) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023603) (lf 846759202847375374) (lf 2023603) (lf 2023603))) (node (node (lf 3825475609) (lf 98964972961844) (lf 8560262135479863541828) (lf 3825475609)) (node (lf 101717040857256) (lf 8486322028001467220020) (lf 101717040857256) (lf 101717040857256)) (node (lf 6510321741) (lf 1022395190134030348) (lf 6510321741) (lf 6510321741)) (node (lf 210015244697710) (lf 7969714097152671875092) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1351717) (lf 117656670355534) (lf 1351717) (lf 1351717)) (node (lf 963880284776317062) (lf 8855355989767643299894) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9076870068535266394310) (lf 1022435873004388378) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244337) (lf 104463671722006) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1368199) (lf 3359079) (lf 846777896021721124) (lf 1368199)) (node (lf 8707709976289488486564) (lf 1080990363466727526) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 101553310987325458780586000) (lf 1080976068808933452) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906480301) (lf 972891875365814352) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805715085) (lf 94567060324396) (lf 8560262128882793775160) (lf 10805715085)) (node (lf 103916265447573) (lf 981879282807193644) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116066455) (lf 9298167939321234718810) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852564533) (lf 855771899660337166) (lf 7852564533) (lf 7852564533))) (node (node (lf 6107127827) (lf 981884780365135879) (lf 6107127827) (lf 6107127827)) (node (lf 17114325175) (lf 981883680853704756) (lf 17114325175) (lf 17114325175)) (node (lf 53332555800609) (lf 1022401787338113038) (lf 53332555800609) (lf 53332555800609)) (node (lf 16913400032) (lf 103364025876500) (lf 16913400032) (lf 16913400032))) (node (node (lf 6641602578041397330052) (lf 1008923973335646294) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490512069) (lf 8265123229802647207990) (lf 13490512069) (lf 13490512069)) (node (lf 66527500738633) (lf 124809469231136) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391803) (lf 6493974574551758274586) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646745) (lf 3375473) (lf 999913477626265638) (lf 1646745)) (node (lf 16040386703) (lf 1144046255673950320) (lf 16040386703) (lf 16040386703)) (node (lf 8855446076609772716176) (lf 119854821228622) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312605488510992432) (lf 7969660049559096819724) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013723795) (lf 94566926450732) (lf 122059079778374) (lf 12013723795)) (node (lf 65424767508519) (lf 8486484153190006341676) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120901705) (lf 9372081016405773746266) (lf 8120901705) (lf 8120901705)) (node (lf 7986667575) (lf 999900281875922958) (lf 7986667575) (lf 7986667575))) (node (node (lf 12684796045) (lf 1135007170716205110) (lf 12684796045) (lf 12684796045)) (node (lf 14161600707) (lf 8486484157588052852788) (lf 14161600707) (lf 14161600707)) (node (lf 15101272225) (lf 1044959917650018318) (lf 15101272225) (lf 15101272225)) (node (lf 3178765) (lf 8560262109091584475156) (lf 3178765) (lf 3178765))) (node (node (lf 15503646887) (lf 1008926169741606917) (lf 15503646887) (lf 15503646887)) (node (lf 5302214667) (lf 9371972910223507357750) (lf 5302214667) (lf 5302214667)) (node (lf 1049465172316979368) (lf 124805710577702) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3342661) (lf 891817190159335450) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 7969822190140798730272) (lf 1335429)) (node (lf 12416589993) (lf 1144034161180262490) (lf 12416589993) (lf 12416589993)) (node (lf 114912724082829) (lf 8412679180088710447180) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958091) (lf 138001058070584) (lf 1958091) (lf 1958091))) (node (node (lf 9887797121270329483268) (lf 3539321) (lf 7969930285327948841008) (lf 9887797121270329483268)) (node (lf 132503030833321) (lf 8412526040109193527340) (lf 132503030833321) (lf 132503030833321)) (node (lf 6241853509) (lf 8486484176279750525014) (lf 6241853509) (lf 6241853509)) (node (lf 974899) (lf 999906878811570188) (lf 974899) (lf 974899))) (node (node (lf 819738705199775878) (lf 981883680853491719) (lf 122059750883408) (lf 819738705199775878)) (node (lf 1515577) (lf 1080958476622889004) (lf 1515577) (lf 1515577)) (node (lf 120410684874907) (lf 9372026978707803340900) (lf 120410684874907) (lf 120410684874907)) (node (lf 208915598835804) (lf 855766402504769556) (lf 208915598835804) (lf 208915598835804))) (node (node (lf 15100813465) (lf 1035940073541779532) (lf 15100813465) (lf 15100813465)) (node (lf 56630151028807) (lf 1080962874669400116) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108474179749) (lf 1022435872735952918) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309861) (lf 7969786155846221561878) (lf 3309861) (lf 3309861)))) (node (node (node (lf 565253) (lf 3408225) (lf 882793494069411872) (lf 565253)) (node (lf 11068532859376786292748) (lf 1080989263820882020) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12322920480632667160590) (lf 1008918474770874444) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8389501005) (lf 127558584090728) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288473615) (lf 3539327) (lf 122058542874680) (lf 3288473615)) (node (lf 1482805) (lf 9371765739143089799212) (lf 1482805) (lf 1482805)) (node (lf 103367511405016791359471638) (lf 9298194958719975735382) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1859763) (lf 7969669057857863204878) (lf 1859763) (lf 1859763))) (node (node (lf 10805780631) (lf 1135006071204577332) (lf 972886377337913414) (lf 10805780631)) (node (lf 101716906541208) (lf 9371765743541136310324) (lf 101716906541208) (lf 101716906541208)) (node (lf 12839492374438441861196) (lf 1022407284762116108) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 17114718399) (lf 7231862348601457147924) (lf 17114718399) (lf 17114718399))) (node (node (lf 88253503491431971867082756) (lf 125353386082382) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035945575395639430) (lf 981884780365332534) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870067985174806694) (lf 1022407286104293408) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424565) (lf 999906879482658838) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1187975) (lf 3506535) (lf 103365099618340) (lf 1187975)) (node (lf 8707709976289488437388) (lf 1135033558256893957) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085556937) (lf 1144026463994839116) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523735143) (lf 1044959922079203408) (lf 8523735143) (lf 8523735143))) (node (node (lf 14027071633) (lf 981879285827190828) (lf 107764891746372) (lf 14027071633)) (node (lf 134702591025301) (lf 94566053691436) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076770979996205891734) (lf 1026940569861783642) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443547829) (lf 720654011879129102) (lf 16443547829) (lf 16443547829))) (node (node (lf 14698111123) (lf 1026920779524898870) (lf 14698111123) (lf 14698111123)) (node (lf 21475295264) (lf 1080962874132250676) (lf 21475295264) (lf 21475295264)) (node (lf 1585320401323098144) (lf 1130494775464869902) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3293443) (lf 936853186030469140) (lf 3293443) (lf 3293443))) (node (node (lf 8412526040113757855876) (lf 1035945571099918422) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14027399365) (lf 981884782378696758) (lf 14027399365) (lf 14027399365)) (node (lf 108807751488355205487591464) (lf 1022418281489170468) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3522875) (lf 7674566195271317061658) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1006739467) (lf 3482023) (lf 7674674293757002055728) (lf 1006739467)) (node (lf 1071953479747289230) (lf 138546787581959) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 680003) (lf 123153356161102) (lf 680003) (lf 680003)) (node (lf 16175194345) (lf 7231844329804901122060) (lf 16175194345) (lf 16175194345))) (node (node (lf 7748434236364146507923) (lf 1135001673158066220) (lf 1044949475376562256) (lf 7748434236364146507923)) (node (lf 11437512780695877238806) (lf 9371927868729675431980) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709622509721) (lf 9298185957018279116896) (lf 123709622509721) (lf 123709622509721)) (node (lf 16577781975) (lf 936853185627815950) (lf 16577781975) (lf 16577781975))) (node (node (lf 103364831690892) (lf 112159246368844) (lf 103364831690892) (lf 103364831690892)) (node (lf 5167947843) (lf 9371927873127721943092) (lf 5167947843) (lf 5167947843)) (node (lf 827491) (lf 1022407285298987028) (lf 827491) (lf 827491)) (node (lf 3326221) (lf 855768601662275606) (lf 3326221) (lf 3326221))) (node (node (lf 3288670247) (lf 1026940570734198874) (lf 3288670247) (lf 3288670247)) (node (lf 13758980235) (lf 1080963974181027894) (lf 13758980235) (lf 13758980235)) (node (lf 893027) (lf 1022425978875985968) (lf 893027) (lf 893027)) (node (lf 3391821) (lf 122058542628890) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335431) (lf 3490135) (lf 936852087324147744) (lf 1335431)) (node (lf 368683) (lf 1035951068658057312) (lf 368683) (lf 368683)) (node (lf 936861435992506508) (lf 9298122895628379537484) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056395) (lf 124807724630084) (lf 2056395) (lf 2056395))) (node (node (lf 13758505101) (lf 3391869) (lf 122057602596912) (lf 13758505101)) (node (lf 3691421747) (lf 9297969755648862617644) (lf 3691421747) (lf 3691421747)) (node (lf 6241689621) (lf 8412724221582542372950) (lf 6241689621) (lf 6241689621)) (node (lf 13651122103079349665842) (lf 5903624714399380570126) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1253401) (lf 1026919680013271092) (lf 14899724380) (lf 1253401)) (node (lf 8120639543) (lf 1144008871808794668) (lf 8120639543) (lf 8120639543)) (node (lf 1126020317460381850) (lf 9298240003512342544486) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 16980549821) (lf 5903651739295679725588) (lf 16980549821) (lf 16980549821))) (node (node (lf 3422855203) (lf 112159112495180) (lf 3422855203) (lf 3422855203)) (node (lf 56630687883331) (lf 1144013269855305780) (lf 56630687883331) (lf 56630687883331)) (node (lf 9003074083391570215076) (lf 1022405086678351898) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326247) (lf 7674674279463350894614) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1613957) (lf 3514795) (lf 999907979665391648) (lf 1613957)) (node (lf 97318390292621) (lf 125353386246244) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523155985) (lf 8855464088253328293964) (lf 44535523155985) (lf 44535523155985)) (node (lf 16980517101) (lf 124807723843652) (lf 16980517101) (lf 16980517101))) (node (node (lf 5435957261) (lf 138547525812229) (lf 882806688208945208) (lf 5435957261)) (node (lf 11363446580124630417428) (lf 8265060173910305767468) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122610110881991) (lf 9372026971011221946454) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389599349) (lf 846761401870663694) (lf 8389599349) (lf 8389599349))) (node (node (lf 12416393365) (lf 1144013270459334708) (lf 972891874896052304) (lf 12416393365)) (node (lf 21072527386) (lf 8265060178308352278580) (lf 21072527386) (lf 21072527386)) (node (lf 140202699612375) (lf 1022424876948422668) (lf 140202699612375) (lf 140202699612375)) (node (lf 17114833121) (lf 846777894947979284) (lf 17114833121) (lf 17114833121))) (node (node (lf 99517145063587) (lf 131950455947342) (lf 99517145063587) (lf 99517145063587)) (node (lf 5973286983) (lf 1135007169977630774) (lf 5973286983) (lf 5973286983)) (node (lf 57731273498697) (lf 124807187529760) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359031) (lf 999907978994302998) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1187973) (lf 3309929) (lf 882795693092667428) (lf 1187973)) (node (lf 12819243175) (lf 1144040757645852677) (lf 12819243175) (lf 12819243175)) (node (lf 132505178579089) (lf 1080981565829988430) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114734831) (lf 1044959922616074328) (lf 17114734831) (lf 17114734831))) (node (node (lf 1543675923) (lf 1026915279751708679) (lf 12752224348) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 8265105209906579554348) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288983) (lf 1035947769116541018) (lf 6510288983) (lf 6510288983)) (node (lf 8121147495) (lf 7231871352502177021966) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805797005) (lf 1080963975053443126) (lf 10805797005) (lf 10805797005)) (node (lf 1597507) (lf 8043744285419708792884) (lf 1597507) (lf 1597507)) (node (lf 123710025179345) (lf 124807321600014) (lf 123710025179345) (lf 123710025179345)) (node (lf 3547567) (lf 7305793440084505690132) (lf 3547567) (lf 3547567))) (node (node (lf 10847144912192706764806) (lf 1080981567373705302) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 15638077641) (lf 8855446061760190873654) (lf 15638077641) (lf 15638077641)) (node (lf 128108608659625) (lf 1022435873675477028) (lf 128108608659625) (lf 128108608659625)) (node (lf 3440961) (lf 855780696558796826) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10403029131) (lf 3391859) (lf 936852088397889584) (lf 10403029131)) (node (lf 1450033) (lf 139646433427463) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 125352379449422) (lf 14698602707) (lf 14698602707)) (node (lf 16175177937) (lf 738667310877016076) (lf 16175177937) (lf 16175177937))) (node (node (lf 10182836929063844724740) (lf 1144008872412823596) (lf 14899707996) (lf 10182836929063844724740)) (node (lf 135802505339063) (lf 1008900882584829996) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311374549144) (lf 9298194964217533874272) (lf 119311374549144) (lf 119311374549144)) (node (lf 66527500640313) (lf 7674728318260832927758) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2214813711) (lf 963882479503720524) (lf 2214813711) (lf 2214813711)) (node (lf 6778626117) (lf 1008905280631341108) (lf 6778626117) (lf 6778626117)) (node (lf 1876195) (lf 124807187431444) (lf 1876195) (lf 1876195)) (node (lf 3277077) (lf 999883789738131478) (lf 3277077) (lf 3277077))) (node (node (lf 3825541157) (lf 1080983766396960858) (lf 3825541157) (lf 3825541157)) (node (lf 1679437) (lf 1144014369366933558) (lf 1679437) (lf 1679437)) (node (lf 909387) (lf 124809469362224) (lf 909387) (lf 909387)) (node (lf 3440975) (lf 999917874867535898) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 155655) (lf 3244369) (lf 7674638256163890004000) (lf 155655)) (node (lf 11342766245) (lf 1135026961187028997) (lf 11342766245) (lf 11342766245)) (node (lf 59929625501773) (lf 1035940071326990412) (lf 59929625501773) (lf 59929625501773)) (node (lf 13355938164704931299370) (lf 124807321944120) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 13624270987) (lf 3252619) (lf 936853187909517360) (lf 13624270987)) (node (lf 7583703057) (lf 1144052852877934716) (lf 7583703057) (lf 7583703057)) (node (lf 981902380672499858) (lf 131949449314382) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16174948529) (lf 7231952416195958210572) (lf 16174948529) (lf 16174948529))) (node (node (lf 5838675991) (lf 98964972617780) (lf 107764890959940) (lf 5838675991)) (node (lf 105015642742935) (lf 1026915281094344748) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558296054712647706) (lf 1144037459111116896) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 13872496542763149099064) (lf 936826793993306126) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 157232310468622) (lf 1008918473160097799) (lf 157232310468622) (lf 157232310468622)) (node (lf 918844288368394372) (lf 1026919679140855860) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 64328477483045) (lf 124804502618132) (lf 64328477483045) (lf 64328477483045)) (node (lf 3359007) (lf 720658409925640214) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335443) (lf 3440987) (lf 891817190561988640) (lf 1335443)) (node (lf 11611234443) (lf 1135030260326170720) (lf 11611234443) (lf 11611234443)) (node (lf 44535523139655) (lf 8855419052257054507084) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584194661) (lf 15235252316) (lf 7584194661) (lf 7584194661))) (node (node (lf 5301723147) (lf 3539325) (lf 103366441795640) (lf 5301723147)) (node (lf 417811) (lf 8043600165833586163756) (lf 417811) (lf 417811)) (node (lf 12544308438262308438036) (lf 9371954913417183887446) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 2007219) (lf 6124994650483552600078) (lf 2007219) (lf 2007219))) (node (node (lf 2214797333) (lf 1080962875541815348) (lf 8560226106682844512324) (lf 2214797333)) (node (lf 94300641405253634983526424) (lf 8043600170231632674868) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6241869901) (lf 1135039055815180400) (lf 6241869901) (lf 6241869901)) (node (lf 210015244697710) (lf 7231844334202947633172) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 12013838499) (lf 1135019264605519879) (lf 12013838499) (lf 12013838499)) (node (lf 118210990497987) (lf 8265060179407863906358) (lf 118210990497987) (lf 118210990497987)) (node (lf 108203214782563847118798886) (lf 124807321698330) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506477) (lf 122058408378390) (lf 3506477) (lf 3506477)))) (node (node (node (lf 581639) (lf 3457381) (lf 8560262115688654241824) (lf 581639)) (node (lf 130304007577741) (lf 1144039658738401380) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843434513) (lf 1035940072535146572) (lf 62127843434513) (lf 62127843434513)) (node (lf 15906676909) (lf 124807858061382) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805715087) (lf 819749699107340332) (lf 999913478834225208) (lf 10805715087)) (node (lf 101716973740197) (lf 9298077842039919706156) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976631447) (lf 8486511200076538052698) (lf 122609976631447) (lf 122609976631447)) (node (lf 1024117) (lf 999883789201260558) (lf 1024117) (lf 1024117))) (node (node (lf 7969822190145161576596) (lf 963870384875814966) (lf 1044953867785830488) (lf 7969822190145161576596)) (node (lf 16980091061) (lf 9298077846437966217268) (lf 16980091061) (lf 16980091061)) (node (lf 139652943790294) (lf 1044959917515800588) (lf 139652943790294) (lf 139652943790294)) (node (lf 17047716064) (lf 104466222317588) (lf 17047716064) (lf 17047716064))) (node (node (lf 99517413531813) (lf 138547525812302) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973352521) (lf 963870383869182006) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642341) (lf 1022435873407041568) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277113) (lf 122055857766422) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1384593) (lf 3506539) (lf 828753597075750950) (lf 1384593)) (node (lf 16040468623) (lf 1135039056419192944) (lf 16040468623) (lf 16040468623)) (node (lf 1080978823225868432) (lf 1026940568519524430) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1974385) (lf 127558584352872) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 1080958477495304236) (lf 107764756742212) (lf 12013707411)) (node (lf 1499191) (lf 9371909854331165917228) (lf 1499191) (lf 1499191)) (node (lf 6510288969) (lf 9372026973210245202010) (lf 6510288969) (lf 6510288969)) (node (lf 8523800631) (lf 999895883829346318) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805747853) (lf 100064618807350) (lf 10805747853) (lf 10805747853)) (node (lf 13624713411) (lf 9371909858729212428340) (lf 13624713411) (lf 13624713411)) (node (lf 15101321377) (lf 124804099964942) (lf 15101321377) (lf 15101321377)) (node (lf 3260681) (lf 936830092528189460) (lf 3260681) (lf 3260681))) (node (node (lf 12282290339) (lf 1135024762768031830) (lf 12282290339) (lf 12282290339)) (node (lf 6107537483) (lf 8855464076158700388406) (lf 6107537483) (lf 6107537483)) (node (lf 1080992019110461640) (lf 1022424878693253158) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3490115) (lf 999900282681229338) (lf 3490115) (lf 3490115))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 846777895753285664) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 1144034160575987717) (lf 11879653541) (lf 11879653541)) (node (lf 100344827885064449117683724) (lf 1144026463994495052) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941707) (lf 1022435875017654328) (lf 1941707) (lf 1941707))) (node (node (lf 42334217674763) (lf 3449251) (lf 7674728336952530599984) (lf 42334217674763)) (node (lf 16174686381) (lf 7896017206044386557996) (lf 16174686381) (lf 16174686381)) (node (lf 6241804357) (lf 139646433427534) (lf 6241804357) (lf 6241804357)) (node (lf 958515) (lf 1044938477039058956) (lf 958515) (lf 958515))) (node (node (lf 100615582834835) (lf 963869285364187188) (lf 122059079794758) (lf 100615582834835)) (node (lf 9076626847213796245654) (lf 1035922480349102124) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066955) (lf 9371981942711529554020) (lf 122610245066955) (lf 122610245066955)) (node (lf 2072701) (lf 122055320895502) (lf 2072701) (lf 2072701))) (node (node (lf 270361) (lf 1026932874287022156) (lf 270361) (lf 270361)) (node (lf 1026932878649892996) (lf 1035926878395613236) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 107598678058756990325784612) (lf 792716004433461270) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3195173) (lf 747680007689912342) (lf 3195173) (lf 3195173)))) (node (node (node (lf 106501) (lf 3244381) (lf 122058542678048) (lf 106501)) (node (lf 24741897609229) (lf 1035953265466703877) (lf 24741897609229) (lf 24741897609229)) (node (lf 12322920481182758551622) (lf 8412724216084984234060) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8389501029) (lf 118760007295064) (lf 8389501029) (lf 8389501029))) (node (node (lf 1187857) (lf 3441023) (lf 936853188446388280) (lf 1187857)) (node (lf 12282388643) (lf 8855256905078282829868) (lf 12282388643) (lf 12282388643)) (node (lf 48934106488855) (lf 9298185951520720978006) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056419) (lf 855766402102116366) (lf 2056419) (lf 2056419))) (node (node (lf 5972959257) (lf 98964099989511) (lf 122058944774212) (lf 5972959257)) (node (lf 101717040857240) (lf 8855256909476329340980) (lf 101717040857240) (lf 101717040857240)) (node (lf 8389402717) (lf 1022398488668962828) (lf 8389402717) (lf 8389402717)) (node (lf 17114783967) (lf 720657310414012436) (lf 17114783967) (lf 17114783967))) (node (node (lf 55528357404707) (lf 117656804573262) (lf 55528357404707) (lf 55528357404707)) (node (lf 1035937878814244998) (lf 918834387595395126) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870068535266394278) (lf 124804905271322) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309873) (lf 122058542596118) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1630343) (lf 3408231) (lf 7231952429390097743908) (lf 1630343)) (node (lf 8707655931444491223180) (lf 126451891093509) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 101553901283135817486237712) (lf 9298239989218691383372) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584211047) (lf 1022435876628267088) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879456909) (lf 963864887317676076) (lf 122058139467832) (lf 11879456909)) (node (lf 134702859493557) (lf 1008900880974069804) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076798002144061571270) (lf 9371954915616207143002) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958517) (lf 7305631307199385174030) (lf 958517) (lf 958517))) (node (node (lf 221195) (lf 981884783385329718) (lf 221195) (lf 221195)) (node (lf 17047216310) (lf 1008905279020580916) (lf 17047216310) (lf 17047216310)) (node (lf 53332555735073) (lf 1022405085873045518) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162371) (lf 122058408362004) (lf 3162371) (lf 3162371))) (node (node (lf 8412490009117514285188) (lf 1026938371710943318) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027399367) (lf 8412697182392592056374) (lf 14027399367) (lf 14027399367)) (node (lf 66527500738601) (lf 1044959918857977888) (lf 66527500738601) (lf 66527500738601)) (node (lf 3440955) (lf 846764701210902554) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1646761) (lf 3408241) (lf 999917875672842278) (lf 1646761)) (node (lf 16040583311) (lf 1144046255808168048) (lf 16040583311) (lf 16040583311)) (node (lf 1728595) (lf 1135026961187029070) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510795824) (lf 666609716838957068) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161207443) (lf 94566053412871) (lf 972891881338503248) (lf 14161207443)) (node (lf 11437512781245968695334) (lf 8855419034664868462636) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 8120901657) (lf 8486529217773582450784) (lf 8120901657) (lf 8120901657)) (node (lf 17114783975) (lf 104466222268430) (lf 17114783975) (lf 17114783975))) (node (node (lf 846764701211852940) (lf 1144014369836744758) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 14161633475) (lf 8855419039062914973748) (lf 14161633475) (lf 14161633475)) (node (lf 15101206689) (lf 1022399588717477908) (lf 15101206689) (lf 15101206689)) (node (lf 3195149) (lf 122055723548692) (lf 3195149) (lf 3195149))) (node (node (lf 8486322021408760414342) (lf 1008926172224684122) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6107521035) (lf 8855473083357955145782) (lf 6107521035) (lf 6107521035)) (node (lf 1080992019110232232) (lf 1044959919260631078) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3162439) (lf 936853186433122330) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 828750298540867616) (lf 1597573)) (node (lf 15637815465) (lf 1026943869269082208) (lf 15637815465) (lf 15637815465)) (node (lf 112713566560397) (lf 8486466156383682871372) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958059) (lf 1044936275599843384) (lf 1958059) (lf 1958059))) (node (node (lf 11610988683) (lf 3187075) (lf 936845485690978352) (lf 11610988683)) (node (lf 132503030833297) (lf 8486313016404165951532) (lf 132503030833297) (lf 132503030833297)) (node (lf 7852499033) (lf 8855419057754612645974) (lf 7852499033) (lf 7852499033)) (node (lf 811091) (lf 999907978323214348) (lf 811091) (lf 811091))) (node (node (lf 963853893275631750) (lf 981883683873701940) (lf 118760007237720) (lf 963853893275631750)) (node (lf 3825655861) (lf 9298239971626505338924) (lf 3825655861) (lf 3825655861)) (node (lf 1126021967331868874) (lf 1135032458745413732) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 208915598770268) (lf 7231799298206673846292) (lf 208915598770268) (lf 208915598770268))) (node (node (lf 15100813457) (lf 1080976069681348684) (lf 15100813457) (lf 15100813457)) (node (lf 56630687899719) (lf 9298239976024551850036) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003074085041039229124) (lf 124804636835862) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162407) (lf 792716003963699222) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1155205) (lf 3440993) (lf 999906880153747488) (lf 1155205)) (node (lf 11068532857727317475340) (lf 1080989263955099748) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1712209) (lf 9298167931624653324364) (lf 1712209) (lf 1712209)) (node (lf 8389500973) (lf 1022425980218163268) (lf 8389500973) (lf 8389500973))) (node (node (lf 5435957263) (lf 9060335621) (lf 1044939579503476792) (lf 5435957263)) (node (lf 31339638579221) (lf 918828887218683948) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104419007622332438) (lf 9371981935014948159574) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1728691) (lf 675618015605342222) (lf 1728691) (lf 1728691))) (node (node (lf 12416393367) (lf 1144013269854748677) (lf 999917877820325958) (lf 12416393367)) (node (lf 3422904347) (lf 918833285265195060) (lf 3422904347) (lf 3422904347)) (node (lf 123710025195735) (lf 1022413881831981068) (lf 123710025195735) (lf 123710025195735)) (node (lf 17114587327) (lf 738671708923527188) (lf 17114587327) (lf 17114587327))) (node (node (lf 88255274378863047984037892) (lf 126452763508814) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 1026920777310126134) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 1022408385615937568) (lf 1908841) (lf 1908841)) (node (lf 3473717) (lf 7674737329858134196246) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1253511) (lf 3211625) (lf 122058408493092) (lf 1253511)) (node (lf 11879669927) (lf 1135033558861054054) (lf 11879669927) (lf 11879669927)) (node (lf 132505178579145) (lf 9372081008709192351820) (lf 132505178579145) (lf 132505178579145)) (node (lf 7449927759) (lf 124809066020952) (lf 7449927759) (lf 7449927759))) (node (node (lf 14027202705) (lf 1008900883591462956) (lf 108864403374150) (lf 14027202705)) (node (lf 103915996881045) (lf 1135001672419491884) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061472918) (lf 9298185953719744233562) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 138554908639412) (lf 999887087736193038) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 14698111115) (lf 1026920779659116598) (lf 14698111115) (lf 14698111115)) (node (lf 21475229728) (lf 98964100202548) (lf 21475229728) (lf 21475229728)) (node (lf 1585320401323032608) (lf 1022413881966198798) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3326211) (lf 972881983049498644) (lf 3326211) (lf 3326211))) (node (node (lf 1368103) (lf 1080981565829988357) (lf 1368103) (lf 1368103)) (node (lf 14564270277) (lf 9298140897932261146678) (lf 14564270277) (lf 14564270277)) (node (lf 108807751488355205353373736) (lf 124807187562532) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3350935) (lf 720660608948895770) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1812045835) (lf 3506545) (lf 7969822198936891752496) (lf 1812045835)) (node (lf 1071961176731369614) (lf 138547525812344) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 679955) (lf 1135030259721961550) (lf 679955) (lf 679955)) (node (lf 16175194321) (lf 7674566187574735667212) (lf 16175194321) (lf 16175194321))) (node (node (lf 1220629) (lf 1144008871808172037) (lf 118759873019992) (lf 1220629)) (node (lf 105015777091763) (lf 8412724198492798189612) (lf 105015777091763) (lf 105015777091763)) (node (lf 123159866687688) (lf 9371972933313251541088) (lf 123159866687688) (lf 123159866687688)) (node (lf 16577781943) (lf 972881982646845454) (lf 16577781943) (lf 16577781943))) (node (node (lf 103364428988556) (lf 963882476215304197) (lf 103364428988556) (lf 103364428988556)) (node (lf 6778560579) (lf 8412724202890844700724) (lf 6778560579) (lf 6778560579)) (node (lf 843875) (lf 1022408384810631188) (lf 843875) (lf 843875)) (node (lf 3162383) (lf 7305604289999667413014) (lf 3162383) (lf 3162383))) (node (node (lf 3825541159) (lf 1026940570868416602) (lf 3825541159) (lf 3825541159)) (node (lf 14698504387) (lf 9298239977124063477814) (lf 14698504387) (lf 14698504387)) (node (lf 893003) (lf 1022431476434206768) (lf 893003) (lf 893003)) (node (lf 3440973) (lf 891797394789285914) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1597575) (lf 3227993) (lf 972880884343177248) (lf 1597575)) (node (lf 352291) (lf 1080987064797626464) (lf 352291) (lf 352291)) (node (lf 8707800064226900869260) (lf 9371909871923351961676) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056363) (lf 124807858847814) (lf 2056363) (lf 2056363))) (node (node (lf 13758734477) (lf 3416479) (lf 104466222612536) (lf 13758734477)) (node (lf 434227) (lf 9371756731943835041836) (lf 434227) (lf 434227)) (node (lf 7852498965) (lf 8486511197877514797142) (lf 7852498965) (lf 7852498965)) (node (lf 2023669) (lf 855765302590472206) (lf 2023669) (lf 2023669))) (node (node (lf 1677910037) (lf 1035926877187244037) (lf 127556100358236) (lf 1677910037)) (node (lf 3825639449) (lf 9372080991117006307372) (lf 3825639449) (lf 3825639449)) (node (lf 9224371956382669815962) (lf 9372026979807314968678) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980484285) (lf 6493947549655459119124) (lf 16980484285) (lf 16980484285))) (node (node (lf 2886000675) (lf 112158239719431) (lf 2886000675) (lf 2886000675)) (node (lf 56630687948871) (lf 9372080995515052818484) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892455) (lf 1022407285701640218) (lf 1892455) (lf 1892455)) (node (lf 3375405) (lf 828744800982728726) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1105927) (lf 3539297) (lf 936836689597956128) (lf 1105927)) (node (lf 103915728511141) (lf 1135032459349426276) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750412361) (lf 1026932873280389196) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175177933) (lf 124809469526084) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288604689) (lf 810742494416699397) (lf 8560172056890246201400) (lf 3288604689)) (node (lf 11363716797751741530148) (lf 8412634126500250615852) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 135804653084887) (lf 1135024762164019286) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121131109) (lf 855768601125404686) (lf 8121131109) (lf 8121131109))) (node (node (lf 14563877013) (lf 918834388467810358) (lf 999917878491414608) (lf 14563877013)) (node (lf 172626681348122) (lf 8412634130898297126964) (lf 172626681348122) (lf 172626681348122)) (node (lf 1144037465621479638) (lf 1022431474018287628) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 17114734817) (lf 7231952420594004721684) (lf 17114734817) (lf 17114734817))) (node (node (lf 125905424130211) (lf 8053702661) (lf 125905424130211) (lf 125905424130211)) (node (lf 7047028807) (lf 8043744286519220420662) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642343) (lf 124807321747488) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408183) (lf 7969930271034297679894) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1253509) (lf 3359083) (lf 999906880422182948) (lf 1253509)) (node (lf 11879637135) (lf 1144040758115811430) (lf 11879637135) (lf 11879637135)) (node (lf 132506252353737) (lf 117655797940302) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974511) (lf 14898978908) (lf 1974511) (lf 1974511))) (node (node (lf 1812111379) (lf 1026915282100977708) (lf 14899724476) (lf 1812111379)) (node (lf 9002857885867424759956) (lf 8412679162496524402732) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973401673) (lf 9298194960918998990938) (lf 5973401673) (lf 5973401673)) (node (lf 8121147479) (lf 7674593210272011567118) (lf 8121147479) (lf 8121147479))) (node (node (lf 12684894363) (lf 1080963973643681799) (lf 12684894363) (lf 12684894363)) (node (lf 4765294659) (lf 8265105214304626065460) (lf 4765294659) (lf 4765294659)) (node (lf 15101321433) (lf 1022424877082640398) (lf 15101321433) (lf 15101321433)) (node (lf 3383707) (lf 7969876226739257507860) (lf 3383707) (lf 3383707))) (node (node (lf 11342766243) (lf 117655797940229) (lf 11342766243) (lf 11342766243)) (node (lf 15638143177) (lf 1008906380142968886) (lf 15638143177) (lf 15638143177)) (node (lf 132506789404873) (lf 124805576359972) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473729) (lf 7969786158045244817434) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11476770955) (lf 3424627) (lf 972880885416919088) (lf 11476770955)) (node (lf 3288703017) (lf 139647037456504) (lf 3288703017) (lf 3288703017)) (node (lf 14430134467) (lf 1135032458745249870) (lf 14430134467) (lf 14430134467)) (node (lf 16175177905) (lf 747674510131773452) (lf 16175177905) (lf 16175177905))) (node (node (lf 12147925139) (lf 819754097153851444) (lf 127555966140508) (lf 12147925139)) (node (lf 101717107859607) (lf 9298167914032467279916) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008925627905540248) (lf 9371981940512506298464) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 13872496543863466164312) (lf 882783598464761870) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214780943) (lf 981896877879017548) (lf 2214780943) (lf 2214780943)) (node (lf 97926681079912863791333380) (lf 9298167918430513791028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892579) (lf 1022424877485293588) (lf 1892579) (lf 1892579)) (node (lf 3293461) (lf 846764700942467094) (lf 3293461) (lf 3293461))) (node (node (lf 7046766629) (lf 119854821228549) (lf 7046766629) (lf 7046766629)) (node (lf 44535388921869) (lf 9372080996614564446262) (lf 44535388921869) (lf 44535388921869)) (node (lf 909355) (lf 1044959919931719728) (lf 909355) (lf 909355)) (node (lf 3457359) (lf 122056126201882) (lf 3457359) (lf 3457359)))))))
set_option maxRecDepth 524288 in
private def p40367 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24ac36391f50bfa17ec32886550cb22e5431f863b168a2e1c1be840d0b16164420980bd079207fc0d7808f0baa216442e88871062201c3b4875508a2014427584a108ea11dc00751f5913622ac3e591f524e31a5419c51f591521d648fa47cd913622ac454875924322e72200c759173a18943e6847d16c61b942008b9b0a662d1431f8b950ca24874936c89b23e722ac454872488031d645ce86250c8618f4324864b170e2e545a28a9b0aea194410e82830e4e22a445888ab10ea1e7c43282350802181a3e6c759173a183c30685170a3a05248f9853716c62d5c37286590e4a22b444f87cd24da2e6c32587e3153549b6307860d0a3a05243ac917b173947ce5be91f3172a18fc31e8b450a622e6a8f9c60d0c1e14740a48759173a199c32887430c962a6c10e872b115a227c3e6833c8eb31d645cd873d0c9249dc8f98b7c8eb349c45b892850a722df4297927116e24a1429c8b7d16ae49b43ac8716a50b49c45b8860d0c124a14598834d22954a1e41a8554a50b1894307860d05461b1c389889b1156146c3e5814906754a0e8d4889aa50319b413e8272a4ff1aac39c5271a4e249dc5cd8717113649f645587cb104646de0a89159067618148db47178c4a1c5a93dc4790a0949e60a88508a4ef1cf439d86490c961c7c5be8b95168a2a6c224828321e2420493ac0d708da49ce0378298a4e349c45be85250a462e6c3248b44a4e3189439e8b9b0a562d14326921d1536226c10e926f91561f2c8ac475f9046064c3af88330aad1fd63fa9241913e20d23acc89d0eb220d4920526d888610e45ca863f168947fe2bb91fea497492c395526b83da09d2934c6190d66147217ac10b05e9499e1cf85a4a44320ec9105265819202b2931c5e924c3085419a525f86fa104a92ec4cb0625496e1ec80708ecf1d9c02847c990621f2292cc75f0f3d495e4328606a4ab197c13952538dca1ca2928c7591139493e21d866ea49b226c389524b8cb22d5a924c70f0e8948de91b8818a48b193492252478fb20d5a922c09f04a1490e4558822a443142428385fd244149060c98556a47f1964395523d913a227c3ed523b82163eba8dcc6e70e5120ee45488ad0ebe1d6444d882523711d6e3ad883aa47303ac08d44fb89ba12ca27bc4f700da13ea26bc1df04f5134626b86ab09a148de44788aea46b480c919c6e30caa1c9a2d5c5770b551c6e363871aa46315f4311485f8ebe217c303482b8eb620aa8cac89b0ebe208c454919488d30fac32c868b0d1a1c942348504a45f227c412522d87f20fdc016522b87ea0fc401652298e4a11a6234882486df022c1b780f30059489e141866ca44b16e42d35223a40222ba910c6930e49487e2c08583005948763248b9b24371b1c38952198dca1c9290bc8750ff1485644e889f10dd484e8aa886ca41f0f9c907521188e6149c282520f915a1d6441288a90ebe226c29587110d1a1412906c6510e4d482e141866ea413191431152078afa1b443218598a40b027c1275203a3d622a2900c88f10a10cbe1978606a3ff0e7c2d5481b90a621d440d51fd813e094a8fdc2a3067147e609c8114a3ef11c425851f58e4a2e728f9c52d168947c641188ab0fe547be0a28334a3db208c8f5c8ab113547a60718102a3cf01443e3876790d61d9a8f2c2b10d7203bc18651e386ca0eba172c03b040e068c0e842db85b61a9c17240e988fa1462073c0e901ce1ae28f0c1150df2045a8efc2a90619453e37b914ea3bb0f3c23344bf897212fc35c51db807204f403851d98346073c0e686d505bd475e0d181cea3a3013c8e851d58c461c340ac51d38412081c12651d186d60eb28e7d14d07660f341e7841aa387088c8e151cd809a082c03851cb8cca0d3a8e4c2230c9a471e1f98622a38b0f3c23551c38cc609d28e0c04f07a601c28dfc243053146f60ad815f05c51e3e44c878e800b081c002400b82820662002c04d034607ba000c00b000a000402883a10ec21fbe44b87eea377115403851b98a0e142434685f78bee1c628dbc69b0a151cb6373872ca36b0f7403851b38d8e1b9423891b1a35a1c648d7c89b0ebe1f2c43d83390c061a728d6c5f50bf21a7419c91ab90fe223c3e748678ff6181c3ad8866a35322ac3e551a785461b9c1a091a5a2fe1c9a8d1c8ab106511a63ac88ac88c7118c0348468a34310e42ab51778aea1b343199176a33f0c5c1aa519d89ba154a2cbc57d0b2d466e37c86b8a33306b413e8232a32f1c341f9851ca32b19641f587250d2614128c9c7090c920fcc39086a50a391f8e10e833c8ebb1d743f1519182a20d028c7d1551065463638b918b8bf20ce28c4c3830059461e36491858c6e1c4a8bdd17b0ebe226c8b787cd0eb2460e45691818e521cac34585f30e2545be19d868f22dd45fe456917d913e1f328bdc7cb115245e619d86950e5145de0d98590a2eb064c1908354a2e715243a551718872154a8b7c33d22db17e4389516b91361d7c4548728a2d31af438a516787b217ba8b2c823104a1d7c3ac889b115a458e38885f30e49218630388ad065f227c430432d865e01ac19651618d7a457e31a8712a2bb1b0c1908702a2b711cc2948504a2b3054419e51578fb2455645588a8a2a718dc38b51518a5a12828a7c57f0cc607b42da514d86d60ed28a5c6f30e7117a6032806b0531179e2f3806f0bd1) (ReplayFast.packedGroup 6 0x12c2455c3650761227e2dd86fe9133041c08488978e9e1d5a447c4e10dfd22361f39210910f00bc95448658e1a2192442c57d1e51206e2bb881a91073f5c49748818076476243dc6e924cd21d602791ce90e715dc96c486b842a4a423fcc0330ff1216e32691fc89af08a426b484d819e46fa2d4c5770b51162e2ba858a81fb00c407e45a58aee16920dbc033036d06e601981b8836b00cc0da437f806a0dfa048c02f0121024e0178092812b00bc04a410d80860432054c0410151076e02281da83b301140ec41dd808a07721d1c04707450e9602383a48743011c1d045a78aee169a3d0c89f0f41203644f880c9087227c421476b91561daa41ec8ab1099205645588148f7b22ac3de478791561e1a3a9c86b0ea51e4e43587928ee721ac3b947eb90d6216a3f2c8870fd51f0e3f287c28f771f943dd47a98fca1ea23c5c7e50f150d8e41e8362903b20f440e4813907a204a3fdc83d0ff51e2641e878890d321d492b485d90ea21ca422c88f11191ed644787b4901f223c40747ed911e21123ebc7d70fd920263eb8808906320c442e47af90621eba3cdc8310f351e5641887948ea322643a847e991321fa23a7c8970e9d1e5e44b87968d3b221434e486391061a723f3c8810d391dae43d869c8c0f21a4303476990c6181a1b1c7e706c501463b580508ec71da402847618ec601423abc76100a1003e3ab800e8ea71d4c00747558eaa003a3a8c751001d4ba61be86310d96104c046825325cf06b42c852258c9e15dc91252e582a20cec34d833d0c0a1a542ff8727104b22b444f88250a1916362ba858c8b1f15d42c745918aea164296ac04f25a94b4e02492d2a3f3012c8fc526580924992952c57f25494b1631f92c4a347013c8d15277844649da8f0c04b23c147a601c91e8a3c7013c8f15239809648e2971c659243103a638680e8a3af081c8eb41ef809a07ba1d8c04f07610ed602783b4875f013c1d743ad809e0eb21d9c04f07654536027914c8e731c2c39c514b8e16452a0e7c03b039d146e386851a8a331c3428c451f8e1a147a28bc70d0a2d1476386851c8357160c0d543718b020dc22dac57f0b69045e02581168237012c08d411980960462056c0490159028601b80a0820700e40814115809604522ccc57d0b3116ce2bf85b28b6315fc2d845af8afe16ba2d6c57f0b59073601d81cc83ab00ec0ea41d1807607420e9c03b03a50e2601e8388870f00f41c3438d807a0e321c5c03d07150e3e01e838e8b3715f42cd459d8afa1672390c7090e414b5e02492d6a56f00ec95b52b18c824ac2934c70d24d11d3e3a7800e810f021c31152e180a203f43bd8762a5bf0c745f9436d876216041b686b8a5bb11fc240802c87f700a401083faa5b705e40b9807d01414b6632a85a6a5af032c96952d586d60eba969c08701594b4612c825706154b3e024804d04e94b3631981b304653cae02784d09e53160c30d81d1049d3a767958e9d08563ca295bc059003a074292ccf691d4610ac7b25027a04e3b3421590289faf012c02683129f0f3f5c7c381811da91f563ea87e5256d49068aa8840913b490444e47cba4b21f2a965c6c5259318bc38952c78f6e1e9643a87a4a58b00dc01e845908494b0e1f5915aa58315840cc51eba2ae0d5211dc23b0c4511d638991eb08e94afe95f90e08fff21d43ff52bf8b12435295ec0130022144c0ac52bb807200dc0bc5235a46a1c4a95cc29f057d4ade45a9232a56b0afc423c84710ea1eda959c21d23f54ac601b803b051e088c12752af853a0c5c17752ad878e4a7a8d5d1ab0d394aae0f98deea53f4a7c02852a980a24a7c04a52a78c2e093a952c65b0b5d4a8e8d487d8a3e314b48ce4851a3e210323fec851111e1ff2944c875108d1d96443876500a11146228928900a14a2e028928b03694a86422888f11411e0644b8780a5230504948487d913e21f434e477b91321dea94fc76f0ec54a762998c20a5374a6c2908527186d4a6e666852d18554a662308070a52f0a7c1518b32a52b0bc445787c1911e1f0243fc88f10fe1a723d9c89f0f65207e443881e8eef225c3bb481b8dd212c440d85a4a52720143b7c8990edd4a460698070a51f026c12849f786e612824fac9f713ea01c2946c051036e4a2e3c78762a5131d9444388068f23221c3c85285a2ae0d4a93fc14500e149de147926f8cbe09da90ec123026212ca907d15b0d8e17da8fac33d104614328d1c47d06da0eb2497c313061603ac09b811691531c3428d85190c2a49fa432d2690a3a188c2428483044e2166112802c90a703540cc806d08d5208e3ea87e5105920662ab8801a346208a17ac6ed05e91fe610e821f03691f362f4875981a606623a1c88f10311c5e41e88008a571f943ea44778e4a22a4455924c880321d4429408f811e2dc42008b950c7e190431e8b4515362e6c10e852b0e2e49bc44d44018eb22e74328872b0c4a22a4455889b080248745a24401916221d44328759173a19440478b710c4a0f9c9078b9b0c86192c5c38a9b0aea0874303408f811e18f45ca86430c921c7c2008b87168a0df449690e7071e0f54878843b16ad023e2008759173a183c3068b9b0e2e023c54d8641172a1d0c32887cd16c611f429b851688eb22a43e581afa4e21c9a047c759173a087420087171142223c40788a310ea1fe44238625125e)) (q (ReplayFast.packedGroup 6 0x2fd427484730a42155441a922f02a2141a9cdc6050a194e660a0833297730c848674749822a3f1a15bcbf703420adc3a486a50a32052428b862107c6183c9be8bad0a661b1c31a8711113646a4451921725124d5c3f1829f155e2cbc36a834325d22f9a15bcbf70e921d3415b8bf903422ee42998bad07e6146c5e2c14922f52ee60d082b717f22ee45e286c70e2a480c9294bb98d8e11f49be8bb9175a18d4299871125e3226c4afd155247d0ade0d08bf5056e14cc5d683f326fa146c23e81492472055c5e284e112be116c056856912b6397e7e2817f1e19257e1f9939926e6226c55791a90fc5256e2b7856920890ade36387151142226c8d488450e86203c5fa81a112b6257c7308e5f273641240c8818f273a2f1423886df09c212cc15b84a3094212c4381810901fa0ee419192f0a73b1c3423e80e90de21ae40a4829b06754e6e0d08e6117ea1c342b6914509c22f1423e80e90de21ae426980f1271304d408a53498cca1ce2994c47126914bc63bd876097df072c323859c90af0194280474997ee1d245e947e98c6a4bec44647498a521b1c38a889b24864ca20d0c74903424bc45fa8537178a14e45fc8bb925c622bc42287430dca257427084710d821c0c37f84b1062a0c842db8391073e2cbc5f786d3068e1c8430486430c964e242d886ad23ae0b720d0cbf725e21d245fa8537178a14e45fc8bb925c622b492888af108a1d0c40788b10ffe1b9432c81a117de215c3f492cb17cd4e6636391850e2a2abc2998bad27170fcc9b947498e961d245ee92f10e6e14f45e28bf509ca4e2c369871d165e0cb427b9397864242929c5cbf717ba14bc9c553938c964e361a487208e932f743a48bf727264e329cac8450f9d4e4e2968bad0c921c841a48347155e2cbc0c9821d053e0ce48d487d906aa0c845fa538f88e212829c6d38d17f21d245fb8bdd25e2064c9c98bc508fa4e3c5dc923f11661d6c2ab8439175a19248cb815f0e414e4e37284dd27231ca48c78554a71f064c1a7902ca71b2f74978872f0e6614f45dc8bf5178a13940c98555106e1d0c42293898dbe1b0423886ff096216dc1c8839f0b5a2fba3a4d2f10e1e1d245ee853d0a5e2f149c48bdca7172f145ee8bf509ca13dc88b538983264e1e36384dd270b1c5444e8554a6534aa45dc42b7901e211443f84a3056e1c0a978cbd325e24ca4990cbf926422ee2997c08d08254ca639e853b0e5e1ccc5fa8bf7178a2ee499783eb26522fba9c1c62f0d8a1c429c0c1c104994da69b4888ca6ff1b6c8b2c47322c94df61f98516a6f71b1c37284dd26f34dbc2aa537786d20e1a9bac08d046d4dce326809f08414da641588b30e51459636385292636459428288ad26d14dc62728554a46f48dc259536f906a20cc9b6d25122aa458a9b5d1550a0a4da62fe8724a6cf0df431886cb08e21284408880b251220542c584b126c316dc9afc3910b59215e35d8bc525c622bc42287430dca1a7c2388bf509c21bfc9b084b08fd3161435e859f12b6257c27084710dfe1c0c25884b30b6e0efc90e820507220e6408485d110ae20c43bd87e90ec602949af86ab26ce2eb41f2843d08614d9e2c2896112ba0ff41f9864506fe14742cb8599094a0e0c07e918702ae055455781c300594d9638893639136455439553618b6e0e449afc6630b594d760d381cca6b7204c452535986ca0eb297bc531260210e497b88a4a6af1c4c941833aa6ab22943ad92eaa6a718c426e86cb08e214b41be84a1081a485c4085345903a218a994c6bd0dbe4ca4270915b0722209c9a285aca6a3198437785b50b5a08342f853218cb22fd436d93210e4902ae11580ab04ed4bc65ee85430a824bc45fa534f914a1c428f0c0eb23c14d363639300a6971f5c028534989c212c20d0c39f0dd2256c4af84e108e206842588bd30e8614e445792e317f14d1e43d86ff107b20f44445345908a16dc37f53438c8a0e142cb5341853e1c9c43e88aca67f0c5416e533d9056218a98ac64326294cee1be9266a67349444455337826e045299ac1450a014cce35f85bb0e014cc610c85eea50f4c6c943532f92b6257c0d0485587d611e44278855245e1c5c40e850d086a060425b41a1873e195c1f584790dd215dc363915b1052209c3ff84010e8621fc21a842f10f616ac25880a5079207e40d084e3265b1d8c3cd81d8a65709dc13c822903dd4ca623c84e122b612c43a18826a64f46949725003a006168c82353258b76473e31891cea4cf149c933888ca647072c16e5321915a48bc989531f8c6e1c6298ec20503ee21ca98dd22f24a2483a8a8c37d09ba11c43659150a63304343c08756a62f14bc97553158da2165a978c1930a7a2f4c2748521260e4bc2989c3eb08e64c460a8850ca61f020c932530d810602b2985c15f208949ee29183e724f54c2629192f2a60f20042aa53058b164c0e250881310914c0629892ff8c6a1c4297ed1ed0e294bee8f68710a5f313a42908552a5ef1d6c2a9519d8a5e467297ac21700e14bce1f38504a5e314f45dc92a917a54bbe95492eda48620cc975c1930aa94b6610b85eaa55311cc948c3eb0a09499e250880f104d495e0758114a4231b0427486fe8a130f9c28451fd8a6e476623e8516a39f0df42c551bf89ca1bfa11cc57d0b2e166c35086d5041e188c11c81cc9e53085c2f7492f8e86) (q (ReplayFast.packedGroup 6 0x35ca6ccce491cb612bc6cc554f81ca01f490f554d905a14ac19d554b81ae11aaaa4c3492a8f1b44390554582ae05540165543a5664a8c1ab55418ca254fe36d8726a76f1b549db553d8c12184413b44cd86ca0e2a264c4c9099a1ae2a9dc77b01f954e610581eea3d304cc8f4553783460732a22c479288954d62ce82130b2d54ce32283830b3954c63268252a9671afca59552f8c7e117406684208eff20c43bf552d87e6146a9d7d1b9063a4ebc457552b8432050419a55298a4a13a4943552791121c0aa92c57710f5548e09a8116aa431c448f69290aa3f200497c5339a6721bfa2e0c1ff0b81547629e8738aa3753d4335551982163e229a3c6530aee16fc9a3551789b6134aa8ac47d099d544e9288712aa230f94217550f8b8e1bfaa86c3730b15542e45788450dfd54268aa9232aa0f14dc07454b58c660c840d994b4aa0b52c42c655038b72193c91355018a6e4df23d5c20301760244144876f0f5553fea5886fea9fb1bfc41e85a4a9f71c9ca7cc5ff067153de3da884510fe0b042468702a9eb211443854f3850608caa78c321257153be37a85aca44f18b491354ed8c060cdc43e54eb8dfa1282a74d4250e4d539ea29829d175953969bb838706ca133aa71d289105153863fd8848a9bf084c0ea54dd87b20e3aa6dc29d0ed5416e82e849920b553661cf910ea9af1944a2f54d5873e4b8c45887ff085d534e0a89408a9a310dc33954cf863a4acca66d2a306a5532e38586f329930aa435c54c7835a1672a62c7fb10ed530e1418352a983087419c54a18ca21b6c2e394a10e4d4cfe45888af251221142c68701035a4cfaa5fc6ad05b9529ea5388b0a97b14dc26754bb8396191c12654b9835a19b42c68843908621baa23d447115d52de2e394b58b1a52c438054b38b8e162aa58c84311154fce94493f2a95f050ca56c0d5033152ae15680ff05bd52a62dc858aa94f217433654a5820a477aa51d2130e494b9e1b992e6a76f191c9db54a1a42619aaa4fc52f0e3552768b98cf8a937526c290852f15e5526e574852915fd526607780ed0d71525e11481e9084b198c139441d884a183c20e54958c22188421054938daa1672a48c6610e71523e3b187af051117060228033033617040ed87970f1a1d5c2e481b6a907050c0cc539f82864e7ca41548d8c121854210548b8bd20662a44c4e909ba2b8aa43c64d27c152160368198a907050c27f5481a3521f641aa45c1806617042dc928ca8ff01bc033846aa8fb0efc3b2547ba33e48f4a3cc62928ef1b2438954758dee198c0f685aea8e7183c310824c8833192c20ac6d30e410c4620a84190c450c2618886ad06114fc610c93f0a89b04ac06e84af02190316062944ca8e303c435c546f8426009c07382d928db164c0e8546b8b2a0e2aa34c623010a02b2a33c7970f19519603d80c5015906be8aa91a9035d518e3ed87d922fa45540d754618d6a1aa4187545fa8ba21a43e888b1035d5176348869928b71c9ca2cd17f0671515e10781d0a8ab08440e75453853a0c5c15f53b58a4a4ed2a28c6c70a5e1c52a27c0d30015496e01e925a88a30f1c2a880c108a1513603d80a0a89714bc2948cc6a89311f42695447908a1c02a22c6df09ca12c2a21c6e10dbe2f22a20c76b111150fe15191b0a87b4a842c5543b827a0b3419a543983ea0772a1bc3c71ca950d609e82e29c8b39146f585a31cb950ce17d81188baf1d8c41885d6a863341c2dd8cf6a85f019c0328334a85b18dc90d542ba016426c2a89096a8531b043678b9ca84f4b742695425908a22baa11c19b0369508612081cea83f0e2c20d48ab8b2e4d0c455541d807a00dc20f541ba5d233c2a0cc193282f1caca0ad18f0aad504e376810b031210ac25b541188e2128a9ffc13502313b360c08ecc89f713749ff84faa81f11c49e1540d89ba1552a05c63127b5502614f833aa80f0f9c20954058db61ca29fdc10b0dda4feaa01c1ed062550060758116a7ff155440a8832a7fb1a4c2fe8504a7f70c5c14e82f0a7f31c8c2a153f79166229439587290be61a2c38853f582a245ba8bcc82d105614ac4599178a7e706b42c653f187be17c29f7c1b30d9a16329f6c15127a54fae3638714a7d31b7443f53e7844609429f2c22304ed4f8e36a86b8a7c3088c31153df83660afa9eec62f0c6e2c129edc37d0b214f660e582e2a7af2d0c21c8b54a7ab0c7438153d388e6141a991c6d526454f468b58710a79f1bd435c53cd8daa165a9e5c6010a094f2603d802ca78f1b9c3708d28a78b196439653c382164f0627084b2a77f138425053bd8dda1b8465c53bb82160e7c25b53b9826604529dbc1cb0b311bae2bb86eb10fd4ed641d8728a76716dc2d753b18d921c529d7c8450e054eb60bd8faaa75701bc0358500a753075c17a5345a68a12ca27dc47109f54e8e35e9300a73b0a8c19d5321827204625d6c7bb0d390ade2db859883430adc0d08bad0e7a2fd45fc86db0e5222b48be932117a64ea49d182b7175a1cf45fa81a1068e4e729d4c60f0c96146c55793a782921f8a990c2b7175a1cf499053a5915a45f497253a38e421b4c9cecb2f065a0c841a790b4975b2f740d0939d175a064c2968bf509d2451482493a1828614049cfc06903314e7615b864917ba06845fa84e903264e745e983f30a36145c352847d0e4213dc985539d8326) (ReplayFast.packedGroup 6 0x16dc94056718e26226c8d486e723f617fc23b5655913617fcb2a566f84461904311566d82a21cac39485ff0bfa1a4c8fa566ba29e579ca3a550188fa5402a2bc64d2a62515c128529988be4a62b34c29f2981598618c86e10e0122660218898abaf15dcaeb56278c3a5982040c13d01014ebe36d93aea50f148494354b58d9a52d2228c12f08a14e1e2979386a7871bb49e1436d809e0db28d2c6e7234954ce1a19532a71f1b1c9c7560d8c52589aae7c6db2c19535627095cea8bb1964a6a48ab8c8a22aaa07c5fb28b94cee376940ea4cf11cc93348858d964cea440c60b1109081e1038880ac97194439655c98de2592aadac1292b914f8e2be93e2a66704f4ada49858c1626124adc56312b54c6e294931a8af31b7499943638af20d8a43dc65710f555263229548ac8f033cb2355ef842657ba20ac347082951b6109946cabbb04ccaee55d38aba574aa11c1f3284552ce31394b2aa4b195ca925421841e5082a19c13728654c76371931ca7bb18a49ee48738dc621ca426c215109913361e684ccaccf0f5cab454918dde52425f7c6d517dd59961e792d4a3c70f348f151d78076475a8d2d1a523f5598e2ec874a90c315dc4309232acc351c40458158acbf1f0c3ae82f106b259760bf8eecac5b0ab4b16565b8fa620ac2855659863a1c02a78c6c329e1105ea438417049d216604f857d07e62194211862302aa055c1c18858acaf0a3c9f35655a3520ce29a1c5e3268554ce36a81cb10b654cc1138225005a0ab407f82e2aca70d24aa35651abca16b2a2dc5f30bf2516ab27c6f70b6959361ef8500ac971984a4884cb0b6949768a781ed24b949fe10a927eac93198c2d85647841e090414c5645841e0732b21c87d0f7e0bbab20c3872bf60e2ab1fc3c701861d5ab1ec6490e4157be1ec95eeac771bd42d95639808604943b253cd839a4f340e7426d845609b40435637809a00b40f58114ac6b032c98656338c821a22b18c6090c2e09328dac217236958be04580890c4558b6155802cac5707ac2d7538f8a664e3ab14c3e50819589e1419185242a19ba13cc3cf075d09c613c861704e11a463488606ac4b15dc327885eac472ff48a78d22ac433464aa3c6432a8d587e45a872aac3b22b4b0dd17d2739586628d851d08fa1512b0bcf0d095e3c12b0ad2890b2152a631394a8ac27031c9865611ab7e500428e560f88fa14f428b53478dd213849a3560d8d7a11dab05cf0d227e10ac89b481b8b76206ab04c4cb022d581e09b82fb022920863b3882109e158163b795e0ac0718ec2cc45d3aace174aa38c0f328e1580620495fd80ea57f2affc06b00ce0662afec0b1012557ee3228598abf30f4403855f78aca0662afac3fd012557ce111824cabe300840564255819602b2125c24b0c220952af7c5950bd957b60a28332abd70f641c555e9818e02b2af3c3d307594f8e15493e2abcb0d941e68386abc702f42028092abc301dc04955dfa932045aaeec0e3022d0bde17e82f70d71576e10c8334a8fb011ca3e42c785a60b1c35c55d980ca01a428055d790fa213c2d555d5843217b2040c10305920b5435c407f80fe020431155d387b604e426084f8a8d70f64a355537840e54daae8c3db0ad211b2ae7c6df08e21b043818889102a12d2ae6c6bd0e25572e10e81aea53b1b9c18b92850e4d10661a28418a5370da41c6426784ce4a6c297929c84cf14a494d425b84b6099c31155c981be0aec07e55c78272130408b55c5808a4cb2ae1c06b00de0e2c0148102ab8301a4033838b00560742adfc4c701de045aadec0eb23f156ee0f9819b037156e610c82110b3156de23584650c7e108a9acc3cd26b156d616a8334a36b035c8da4d818da61b440e84d779aee168c6c04e03895e366a6f8cdf106a2380aad9c083243d5636ac68e02ab6302cc6b155af8cd23712ad6c7790fde0e8a9c6c64b0d464e32ad5c05b00ae1402ad4ca332466291aad3c2631abd56960a295a387b61402ad0c85d105156762bf959d06fa3134acfc5b9188d56762e385bb06fa3112ac4c0f5243d4aaeac48e41078239526e8cdd12556378aacdc6830bcd566609781271b09565e17f81eeab2b00ec01b8252ab2701dc04855918afa160ca2b558f827e1402ac6cd7d0576375aa1ac32d286a0cca6e8c1ff03f23742ac5c03500663762ac4c3c9078a38e2945c19b2515561e01880351afd561672a85511cb937be334948e9bcb37946ff81f51bdd379610181f91bc930261be8c08ab0736042578d6eab0301b40378334a943189ca50557f970a16ec5c6557d87761d82abdc31d165155e62be857f043217b40368334aaef55dc67785c719f155de2dd85bf19e155d68d487b09b47368c6cf82bb1ae155ce2c48dc0aae31aa4359857f0b020ebc26a556f8e6e1d2aaaed56d1b9255746e3556daada15442a78e56aadb39442a68e4eaad715f42c1821303a14c16318837d260955a62be85810715559e4188762aacb45f419c5563862a0d4aab0c3d50711557e1758d8caabb152c6e2554f8072553aaadc3d507155566456917d067526162be857f00c6018401b85eb1309287e70c83511bfd286e6ea85891c11285e6e48e1306a237ea4c2c6190afa15fc01e8a1b142e287c21185b9130a398c6a3840b1c81555e2be8581092a0e2c714555581a21192aa9c21103a155466dd8db50576)))) (q (q (ReplayFast.packedGroup 6 0x4cf2431c8631856335cb4e8bd690c71b0423997810a4e5c742848beb105a20ac15186e10a56218cbb6c60323214cbe6938c531a2e33a4bb6852707ce14241be932f296d5e2601d803704955e1e29c866504464b3c1a1969b2d52070413b946504955a76360837d2d3a58aea5894b2a21714e4b4a977f06862fac4b5962b06fa5aa488594910bcd5e16332834d2efe09dc2b3808328ca5e0e0ac80e502f15e06620973317615dfe332834d22955cce2ba82a32e65596e23981510a4e0f9cb2d9158aefb075c2d743ff87fe19babbdc5392a595dbea49976f0b315dde04f92452eee05d2bbcc3430a72146cb4d81c128e54cbe0d688290496485c99757778ade5252bbacbef276e4f8c1b4976ea7831b7c9e0577385ba058c170577197de4edcbb7c3d9070d5db63158627188158ae2db85c70b7e290451f8beb1a1a551437986612c555da62e39226aecf0d4cbb387db15e645f43f1576786a61f6c8be97690a4e5d9abb5c02902b15da6917917d0a125d9e3f18ac6aecb4dcc2b79748a7b31b549ec576386fa5cbabb0c6e10dba2ffcbafd4751a495d560f49754aebb126c209575ba18a101474551c78c7e471ab98d7310e055d6607b82c12dda1ec2babc41304620d4aba8c5b70bb25d42baac6f52549402e70094e69dcb402c772817f1f2d5d4e16d82df041e1b540e757518e021b74692574f9a36196c2dd8d24ae9b18e4434560781d6581a7f1d6e70932127485d4f219e423f8aba5cc53063a2ec2779cfa702fe3bca7a0d65d20313cfe79f84951e815976b2e8fa0ae93027c0bc500fa01e15b48528499214d5d1e5cb8b9b16ca2d64b618b90ae8b157c859849921615d0e674831d17ad5d0623983eb0a19493e329924eae7f2c5c58d8af32e3a2c22b9ec06700ca0ccab9dc5bf0cd95b3eb678b9b062e2feab67c31d2d9d5ce658d831d15653ce679c907ea3131b548c457379a4e5cd668985bb1a395cae2e38d209eaf12747ab54b78d960df4b958508a19b189ca5b4f45a19a3d147a094dd092a3cfa866c49d09324334a6e90baae671b84a20969cae630bc43de8888ae5f189c2e3972d29653cf679e90a6ae3b149cb8e572d908619b2b95d4e30b215ca61b38622ae4f182430a841aae4b0d9c1c65723842a0cca79ecf3d093a126485090a507ae0e2ab8ec6cb0c4e171c239837d07ce5c742c557218eba2252b8fccd90a4e310ab8ed4e30a155c6e3d982c0ae3305e406792da9f4b3bc4810817f1f494626322859723121662b8bc1c500593ce624c8f38ae2b5afcb6d8386ae270d9c1c3571180a22024226570f98aa0c845a4570d96ea0c846754f3ba1163cec24c9088ae171b7cb84c4e10e055c1e2db81ad0b31174e1e485d2ae0b5b045ce831717f95c0e3258720ae0304fc08156eb8b8e5baab7fc04f075600b2b7ec4710dbe138438196fbadda2222b7cc5bf2d795b168eb827304f6083cb6256f79a2e5b0c65756f58c4e16e4a81884327dd5bce21b841cade304e408b442583da1092b77c2170531500e37b9402ad175a2c28b56ed9c221daab75c5bf1a1d5ba6045807d08415b9e8648f43093642f2b60c321063a2cd27f2c0d705313c867f284991e4141d6b608b6715ce307c6318321050610ec83a56c18c9e16fc27096c30dfe5b0456c56e584e6499413d56e3804a02b2b70c1e32a6e5b7e2f78598adbb02b41385535870e54d42f78596adb75afc03783d9039a166241ec6dd0c9e16fc2d3883d0e015b663168234adaf04dc19a48839106075cb6b8ce51a4e322465d86dd2dab195cb6a56d78c9e5b5c36085bf0dba169c900840110e2224491386ff09c22b92b6bcce9191a32fc37496d5873e21542d54487804a121ab69c47310f95b46b2c87012d9f0c8459956cd8b32459c2ce4f2987b23ca2b65c64f17f62acc5e486c10b7e18b4270866d2d9353d437f56c786660b82b62c0c905315b0e3609346ad8353d49135189838a4622b5fc59d2a6a0732b5ed22710be21b2b5dc5c70c4e4a243d2885d296608d42028672a7e7171c35f8627294e550413e88b127e60932b5cc6630dea16bc2da96b784325ad61e985f0a97f1a7ca5f53818c821a242b1969b044a4e02b59c2a903825a8ab58c1ed2cd60c4c18580292d5f04dc08b56ad83da1bdca3a830b2d5716dc18a8700ad5314e4b4356a78b6e06b4b4f56a58dce45548d487270bfe47eab51c22903ce06aa8d1d475229e0f4c8d191d10a395a86965889b23524554362862f26ae0cf434a85ff0e4d5a7e31786c50b195a762e39658a45b1adc156922d0a3d5a1eb4d8225055607040d5834d04ba077ca3996870a2e1a94a1a569bad2a551428c851b090a5a661fc802cad2f07ac0d5569589060fdc28b569387e6027c3268422acb31b84b2c56918076018401c805f06660b6ab47d43505b95a360e081aaad171acc31152e78e060d5426d818d0ae146ee22c809f292a1074973885a88b7116c8dd568987ee0fe4aa2802d01fe05cab43d6870d6e145ab43c51b0a2e1a9424182dd03825512b3ad6750e255a162e39447a88e5502b41d09f21c25a06ac0967f843217c2a53c6510c4e55042e394a6acfb06ccb34967baaea53c23e5c6272ce61f2cb3456798ca20a0c94e5677862e427ab3ad28323f559ce0d9821d29e54896111864f0b7248942c6866d03ae06b413e963104e54a06331947503da) (q (ReplayFast.packedGroup 6 0x88c53b8a731fc6345c5fd81c1054633a40a8812a9fc754cc7ee412b868629c453a8a7314ee152436586270256314c04f92df10b6323422d81ad2e82107441483732c2907061a186650a725aa4b4d87390556070434f968c82570df431386cb0aea11cc29383e70a1620a44139289242e203c43f858b081a128425386ed0b960f24225812b10411ab6356849e9a2714e4b4d46ad86861cfc39e870b0d5a0d3437982a92efe3f5c2b3855f0a764aecb5890ad2b363f8c65d8d1d1a261384870c5bb223542b6a9997749fc7566c7f185c721c11ab685681490d5942b61a182230cca1cfc39e870b22164ea485688a914d6299cb54510b8686193404f885b2b2a05d40bb81cb038215bc07f9373083a0fc4915805b071542b61a186c1044619943858fdd275214e4454851908de5a44b54896d2e662902356c6c105161cfc39e86ad14d6299c0d082a3063a1b8485692df2a66322422d8d1326e615d41f98ce508e64cf4ba050ad94ce29ac1a182230cca1c2c6278fdd2752344c29c81572d2a5a6cb54837d0e7258b41c681c10d3e50d485646ad84460a2c332827d0e161ab4326910b0a720fccb45510b813e0d0c111864d2b2a4b7cb65885b0382072c0d6866522160564b7280e5000a5d242b39490a5bf0d0c0ca81012e91442e3988737013e0d0c360873d2d960564014801b01d6039422d9749083a15b41b984cd2bd6509c2d694431fc65cbc866864f25bd3f8e68696f718fd1ab61a182230516199439f873d0e163f749d4853902ae5a541c6910b1fc6524439c869f0d5a5b94002968da86a52fa7f1c1550a720d0c1318fe300be015cb544fe3ae4604547a0856d02b63cfe7f18f3f2dcd442e385866504463f7429c9695071a0c74ba5896d221554c63268617291a54c4aca968cad97193400c80892dd254c4b46c1c708b53e5e112968c915314e445444178446105c7ee449f893e3e5aaa1c2832a85105e32682230afa2fbc0e58416a753218c7eec57d0c8e2fbcb9497709f2f1cfc39e8f972d96349c58d828327522fec1a6977f1fba14e40a88ce8a7531cfc39e8d27050608743168a7314ee0a8c95987d10f9e1f4c3d287c1105608cc0d6977919d214e4b4d9507055608a40d593a9197d5de639e977782a25cfab65c73f0e7a5b2c1a686f305525dfc2af853b0a725ac4bbb9779162e3394644821d08e65e060a883eb23e95de61419772aeef3f74844815109c2326abb9cae515ae5b0c58856cb8e7e1cf4b65977b1b622acc5eb9767843a05448ac87d3105648ea6d8d77b0d820a8c3708db1162e3394959847302a21f3c3e9887f105618042864db1a65e1b84151977b0d822bccb98847302a214ec56b97411b624cf2b65c6652e122fdc559896d12d62ec410e82832cb62f5c29c95070a365a6ca2196cb0c422fcc5de81e9087609d496b9098ae131b0418e86e12e862c5cbb392b30f9e541c422970919755d0e97395072e624cbe14194cea5cf4b9ca678af302a25e12973c283158e2bcc0a8978c9f2f199439f873d04460d0c96797772f1252ecbbc8f9710c633a40a8932e90c74b9c5fb8bd702a2218a973c6c105461b849738ce5189e344c23981510a4e14242ba933ca5cf218c0a88c2b2d3a335a7cbc665069a5dfc9f285671f2351940ba4d8f85060d5a303d4812739127e0a4873f0e7a5e0430392e70a7254049be96952efe48e423786b72e72349c58d8cbf17f61f8c141810b0dda0a8c2958f971b1e3e4434e8163093e3c4ab9cc1490d82510cb9887e30fa21f3c3d288452e7232ec0d084e127a95ce610e94430c5a0a0ca67896d12d65b2c119954517e606b411481e903555cc6a2186c115ca2accb9c84e102160a8cb9852e7af02052439e92e7163633a43f187d310565cfeba08c8ca5cf5e040a4873f0e7a4b9c58b8ce50fc61f4c415974119114b9e303978102921cf444187e305061f4cbc794cf10562f5c91dd7411779220e360873f0e7a2bcc239923b15660d3437982a92efe14ecb588883162148ee332870b05ce5ccc584857d0daa1914b13872f0de21cc491c923b15c9181ebc081490e7e1cf4b9f853902ae5a54bbf92e714ee29cc6938b1b17f65514b16862d043a1f8c14182a304521f443e7852b0f4a1f0411981ad0356075c0f482f51a4232fc2bb864f2c1e0f8c30352e78a725dfcb4a81490cca1b044798a6b14ce2c5c0d095450fc60a8c18e86e104521f3c8d487c1108a1f6417782f125ce075c085827519764b5cb0748f382ae052441e862d043a1f8c14187d12352533c3d287d912da2ec44b5823306a65aecb1681ad062a2fac36a9772907b1b040ab88f511e62b1c55997392a8a58b4b4e8229161207140d581d703d220f4588573faf021cf4b9f8b1b18a65e44674573f8e7a1cfcbc097672e7e5d0abb3cb17189e5e446725743af02052439e978f2f0a5d0cbb35785af0a2acc5d89791843a596abc7c73f0e7a0d3437982a92efe157c29d90892d62220c2708cb4af0b11cc36082a3299e1b84563976d8a4e1424413882d10fe14acbb6573f82921c2c1418ac715e65cfc2be86d52f1a5e14559578d8a4e1424bc5c82d0a564e72b13d62728e2188c1158158af0b1bccbbf93e328e214ec243c48702b15e060a4873f0e7a0d0c111924529765e24bc39785265e1b044318c4f1a2633940d085270a1215d423982a30dc2) (ReplayFast.packedGroup 6 0x42fe21d866aa157194c2e3862706fa10eca598843908619aa70bc2232489256e1548bef276e5dd499195b90dee459a2e0c12b1c2e170455a828312b65b0459a904da99a59a24adc6670e8a0d1c55a828312b658f4aa386d317da5b041968b350366171c85594df2099256e10e8bb30c5a551c5f685c706fa52cc42587ed0f5221c4b6c8673081243fca6e90e68b83385c095831d12b64cbc54f8883107a05243e791fb0b8211cc2388af52a0e2b9a805c0c502e1256e70b812b0cce1d143698347201518064ad87cf0a16180443f500bac7a4cbcaa38ac92d3a2c2a70bc12b0cce1d1495d96c11c2e0d24111832d271a192c38486672ca62fb42e390ab0bce198c311900b10b60fd4172834f2dc9402e5f68bb329ba0df48504e178256199c3a2834925760cb409596c10cce1d1411182a30c96594c80581ad10b6093484f828b2ca6088c370938d0c961c2433386c104ba09943118f972e4a5bac2f396591c2e434485f888b091e21f2805c6e10d8243345c594f12016429c3dd8489112a1c0a95dc12b2477199c20c87449f430544bb64f978c96594c390869f0b5e5ad42da4f298dd221fa790cb890f9d2fde3e785c123f52e5e5f793b71e52105a534c09f25be54c2479c5770dba5b4a431c2ab1f2d1f0e33086ef0b5d127e27084a2825704ac39e849f0e7e1f0c6938b9b16360874141966923521f641a988632d9d1f0e39e849f06961f0c14f88f32cd250240a8848d15e62acc29c977e91e70c84360873f0e7a1f3c8d487b50fb20b041a988f32efe0d342af90dd0932436a479c321065a38045c486e115660a0c5fb47c38e7a127c1a5873f172e2a7414194cf16661f0c0a4815114d11f0e39f873d172e2a74141821d0c5a1f8c3e891a90f4a1f6411a8357011a06341a68fe920f605e42f4850981ca040a24fc73d0f8629dc539849f0292054467485391a26541c0138cbf2efe0cb4b67850917f5127e5cd829f28121f3c3e9852b23521ed441587d90446127cbbf8539191a5d04674449f97361b3c5398a77065a5b3c5fd82c1057e0d4c1aa80f7035a09f4b9f8ce90a72344c013849f1a2e15d4479860f07e65c941278f3f23f25194b2e48f38a2e583c2378cbf0dda1a7241ecdb106a60a1c14f86c1107917066d88353050e220c370829f0d82180ca76869d29ce1efc44587bb0b81220e14f86c11b624e741a987cf050e20f63da87c1108a53c42e0c2c101f617023e1c73f0e7a088c479827d110605240a88a6906420a7c24683530f861f7c3ed834d2efe21748be88a90a760ce4672883d0bf217fc940488391e609f444188f3051a088c332873f0e7a2e5c790834d2efe157c29d8b652e8e13840f68ff1261a09ea790c933126a09f4360832d2d9e4a5c59986e11e4229a45b981570a725a6c7d0889524ca597a7d0cb330dc2199436087032da213842db85bf16ca2e4437881e90b5d3c86239895b2e822d624adc827105a21fc2958603068123ce111873f0e7a23cc0a4815114d20c8424687c3069a5dfc21288a90a7620f467247c382921cfc39e832d17ee2f5c29c80e92ef62f245d884e1177a32ec21d895b218d123614f83210d821b846d8835502f60bc43df87c322fa1ecc44a91fb05821c0c24694ec9b631b8414f83210fba1f6c5c4917d0c0647ea65dc149031a05f40bd8eed1f4251948f4817097131b04a7b4a6996e614e407485192efe2d94242832d2d9e142459948f38446199496786c10e7e1cf44798321053e50243e887cf0fa646a494487b50f82211441587d929e20b041a9835501ee063405f8a69069a5dfc13b974528ca50bc986817094d307ec07d803306421b04116832d171229a40d0948f0dc259641e58702971303ec19086c1045a17044b5923b17ae14e4b4d849f17d6171ca598b4789361c1a2e0c6e12cb2170495748f3844619949678b9711e60d34bbf84250a765d1a479c9330d820cb4b678b3311e62dcc29c969b093e2e24b4e9733168e11bc9be48f396b25e2cba0488386425334a0446ad83da59ac01296e48a13046c0858fa0893f009c32381c3049e09340b6816502d6519479091f91e810bd6293850882571cfc39e849f02561ab46938b1b043a218c17a8bfa90c75dfc29d8539191a32fc4418ce885eb0874316827d05464acc3e887cf0fa61e943e0882b046606b417a977719d10bd65398a770cca14e468982ab045206ac0eb825d05ea1ce43788cbe8d5b1cfc13e873d0d5a5dfc29d853910c62c5c6448cbb19ca0874441c3eb08e205448fa486385520d34379977f0a765ac429c97730c5a087441e847302a245648fa87d10bfa0fac42e866d0b7e321241ecc6f19365b0c66f46ad84fa1cfc39e86ad162e533c0d046ad8e7e09f439e86ad107a2accbb38bd70a725deca80937d2d2a1adcb9c483d8e7e1cf4a678db12e62540444146ad84fa20f4559896d12d62ec410e86ad2cb605245eb88a90a72097412c969b055606ac5de81c50ca65d8c5f546ad84fa20f44b5896d2f0a1ab45eb85392d2a5a6c47982ab04520714454885584ba06aa41ed4cf2e124b9c41e85392d291ab643185392d2a23ccba18ab317622fac10e87e32d761f42095c49f0e7e1cf414586ad1a4e29cc53b82230cca1c2c7f18d1702560d3437982a92efe14ec29c8c8d197e5ac467486531a421ba42dc839f10aa5492095c70b0cca))) (q (ReplayFast.packedGroup 6 0x1fcc92f4b47973e1d045cc45c185461b8418e874509925964445888922fa1ef41a082f10292541c0858cc289930d0c5438a830b6e4edcba7938081f33a3c2e0812b01f239fc33387450c923f6c2648321053e2d1c368906706a63d443ed85f92ac9419e2db96150b3218b40d68f8e968f0a7c190904d2d1a1b04585862715b2194c336972f10e21ed44228b470581132633387451fb6132454f821d258e419a998c02b07065afa963c85d244e194c5ad523ba4c656e419a9331084a04dc1158229280643ee158802ca0cf1f444488f2316ce54048ac8b749e471b0479150258c5a4a243d2885d296608d43398373011a5bca7edc6670d820d24b2982232d1a216c0d68fdb06420a7c87d90249fb72e2c5ad86270b1a194cb964f8f843a08cc96394f09d175b249134e7f81f23a3c2e0812b1d1639fa7a8c3530fbe1f6c42e917d29f219b2745c3210cce1d147c793bf20ce531c7ed8f8f20ce4efc19086670d823d44368904d11fa23e491d8e8a9ea34efc190904d1ea1531e38f864320494efe14f832120ce43ee89887dd06a5419e190904d2c293f6e8268ac89f1f0a7c19086670692594cb4690251f2a44c462188710c5619b43298c809cff03e474785c10256199c3a28e7f153e08747c78fdb16b540160a8971c9fb72d2431584c90ca642ac1f296bd0cda2e2c2bb886f0da22e4c3d0914f04665794a634f8f969218ac264871f0c862e2cbb1837d1e8a193c42587ed17261ea44389475046a19cca6e840921cd39fe5a4965321f523ee37b85b28bbb51d467044c98b6e16fca3a8b928883189c2ba865307d619ac285844110521d8c94488690f2a1fe42c641b78d825c2a07cc12b0cce1d14264864907fa0a1c142828304fa3a3c2e086c12b862a7cb0a832101f21b44aa381b70bba222c40687b311e653c457a81ad2a021674573837311ef11c49df45dd91ee23ec17386c10e0e1c0427684ef0dba1d5c4438b130f2e51d40f685dd03ba419c73f83352a56059409b90051fb605ec7c748f3a45e45f48db41b78b0a0a7c19082832c2a0ff414286c10a9223cc57a85352a0220bc573879108e21b7c380888b0f6621f4a78857b036d44c6360913091e70a7c19082832c2a1b0447987070e02126416087b123520544a7b48f3911645f4a694897814610d20a9c6c111e503e614f83212c2a199c3a286491616597456c8f95204a03e457a83f30836108c2b181652a5903e6b0a829f16163e5432986270aea23dc47d86c108e60fac07c82c10f6e1ec43dc928910d2490c40994b3043e088428584a306f60ddc0a984ef112d03e6b2e8b0b2c2a23dc47d866701ee03ec07c962b112215e4a6f96b7162558ae3138575251221a4a59821f04420dec9f8c377112d3e563608f950582126424e962b0e0d3e563608f94a1d7126424e90e521d64fc485055c38c920d24b29809f248a092c310822508465d94ae181d0a9db194c85f51318f6a21147efc2c109321c1a7cac7b70f764a2444a94b3092a1c1a7a2c37d296513261418e8f0b8204ac33387450e121b047a28a9f15925854190829f1f2a2bd423985271fbe1c7438f8f510afa48ecb7e8ae70df241d436e8b13229e07b41d59715055e13241875075adf61c027a8d6150cce2c2cb2e837d217a3d448984f9585062a7c14f83210cce1d14b0a8ac90d823e5458586d10c8648ec83a81ad057e1ec43dd91a9112a1c1c38084e129ee2b9c95bc1492a0d41d6333874505062b247ca8b0b0c861b4413e86c10b321674af283d9229e0e1c58996950dba158c29b9074a4772a7c14f88f911fa5604a1795b923b601c40ca8f1f035a073415f80230f621eec05091a9112a05c4380814929ed3c7e2cc859d1e3e4cc27a2c12b0cce1d1474785c10692594cb468f45204a2d2487dcb8b21562d6a812c321214e43fc7a8d6b70bcd3d1609586670e8a192c13e83490446094404d80971d1e594c12682e5035a1c8435386a50d3e1704b4697891ea20c3c8f490fb015a09d48e186150bce147428b815d0abe40947a250fb8d825c7c313858d10961eeca788b490a4e2dd27a8d2b72b0208448ed85f100e205147a8849921f53a3e09586670e8a597c74751678716107287ac1ed06153a3e09585c129da48ec3338745068e3a3a78fd5e5229d3a2e83c90d11d1617a48b391b50b2a3c7a862c6f703da0c3a747c2a90da6551c74782dd035a5a3439086252a8e1b04862821d25ce08cc62187a910f219cc21d8c80a10b171c9734e8faa8e1b4c333831506525a34b5b85e721fe199c2f390c5210a0a6406b80cf21ea3a3c2048c432d6a312ab5bd4752d6e453ab5ad50329ea15e2b46c5b728ea5baaa76c12b0cce1d14a76965f8c921052b2ec37316161334a59914f25122c4c4488578ac2b16dc2df9531a8ea2c4aa7bc695067553b6141812b2476199c3a283471fbd3d9e2028f66a9cf44f42028e98a9bf1b0485e870709363d0aa66d49305c2510e1b980f7094d40961a89024a18b58f47efd54715922c2c7cad0ab15b13c8e36f888e9e3f431420290bc9e2705947ca84991e463c4c0bd8f1e9f2b3e54804817b1fbd3a2674484031d0d459e2cc859d042e57948a79166a75301b499ec06b0be13a2e745907921a2033cb7752e78c5a163442587ed0f5221c411985ff0cd94b7e31681b30b8e43342c6869525694aee31385c70cd5) (q (ReplayFast.packedGroup 6 0x2a141fe833d0fa21f3c94487a5080221147918bad1e3a3c8468d85d92ea2349419285770dba1bfc43f84ed054a1d5c3b187610f2e1e543b781d90372169c2d485f30cae08dc00080929e4318cc2c54f1d8d820dcc24a849d083a1c1c0b2816d02d60d4478e4bad8f9e211415485b70c7e2a1c54186c1175a346c36a9751062a0b74a5581c50b2a48ac20d4bad8f9e21143e8928905521b04319858b0b1a0dcc24a81ad08361c1cb51922b062a03fc16d4a6da5664e54b2c486b84fa11643d547bd87d632423d5c343013e525492244c9851e1322249c17b05e1105ea70925e81f704ac07c80fb082e1d042498b470d2e2fe4190829f18a21b043d583492ca634541be86312c2a54ac2c5884b25121eec4488fde8f570c843d4d04d1631124e3a0841916320874a678bf90552314420c8b190c7229b453786c1068e551c68a837d2c2a54ac2c5852710964a2467387a9112208cc79181ad197a5a8c29b969a882f04ac07c8417168e0c8407d874509920a3c24944c9a09a2c7a249c12b092633b438680f901f6105c5a3869717fe1d14190865f18ae2a1c54186c10c821ef468d857d2cde0fdc26487f68d2f0c846d88352892704ac07c8417168e0c8462b8745150e2a0c2938493051e0a44149834b214e56044358f42892704ac62b852701f2105c5a3832101f61d14840907906960cb43208f210f7a346a20bc0fb0256315c20b874509262c7c10e86390f56346c31d86d50d2e1a0ca3a85991a4a06b42bb82330f3e32441f294068d2f04ac20b87ab1a361d1432f8a871506596c67694f9192216dc2ec83e51a4a15dc32b88690b831f447a844c986a65c84ba8449381f604ac62b84170e8a0a3c264441782562ffca678b1f0e8a1b041a1828f082e33b4293908081f704ac07c85c1168e03ec3a0849318a20a7c190827d0d824f1c58c821d0c72539468a86d10c86322c1f286970b6e59a43e887cf242e1ed4422913129e20b0438382312eb91a5e14f83210d8251d45d68d1f0d261a5c83a561b835a53c25d6c29f28ea166468f81ad0aee1b745d694f0a9cb18e436081b306fa53c44238590a78f1b0432583492ca634541be863104465854126858b035a212c3dd94f089270a7c1908bf9065a4f1c9df87cf2566124c58c53bf8d821ed44228b8905821c0c24c8e1089272fe41a4834f2ced03ee07d812b18ae1d1407c85c1168e0a7c19086c109262c7c10e86390f56346c64883e5277e1764ba88d251122537e2bb94c78cae21a29dfd76128ea34942bb90758cae2e243b44f43a3b64b6a3d5d3bf29be33b2249c0fb0256315c3a28a87150603e42e08b47053e0c8413e86c10c82197c11187bd1a3615f47908ced0e1a59bc64883f70fee16dc2ec85e32ea234941c38891111615dc36e84010f6621f4a9294f10582124c2488cc3035a1eac8734f2182561d1414f83210d823c842ec97511a4a054c4454f2188e604ac3a2865f0c820a7c19086c12ec251d4b198d250ad2158c22f857702a61a7444587bb036e53c466181ad0df253942cd47bd84460c84360837d0c621fec9df858b19da212c94487bb112253c40db81ad198609343d5c24f02ca541a07dc12b01f217045a380fb17fe1b84196829f06422c7c1a592b31c023c8207dc12b0e8a03e42e08b47065a197c5ff83211b620d5405f86e118ae2a1c5418a81150a0a7c13e86c1045a190411187ab1a3615f407d8ced0e1a188c1fb87f72ea2222c44487bd05e205ecb0d47f78c8258cc2b1845f2d360e1c0e1859a81f71b0423985272dda41d4bac888904063d0c38180fb09da523a3d5c6e1053e0c84360857506fa18c45c487cf0fee47ec9ce822102921eac6769507198611c4a2081b68f571b04239852724be1eac83a4207840e0b6a2e0c12b01f21b042e082a9298e1c243a086d308320d1c6288b192a8e1c8431c8d150c160df4a95852719ce58542c5928911223c8c65e86f92c5711f435c56158b6e16eca3a8d1eaa57345487395e529ba453c87f85bb1a3d531e2e0827d02561b045418a870e8a315c32f84c9163e087431c94c719da537c68d8c9107ca53e42db85d91a4a15dc36e8657065e213c44595250b4a1bfc661839109b61be429b9514a9f31b5431d85990d1207142b1969aa9bf1b041be87fb0b16210494491a91ea1531e095827d0e8a1324bc88b1ea80f195c42f53bf8a4e1b041be87fb0b164b1e93e88408ff716dc2dd975e89932a1c54182a90d8219041a196b3044639fc128824d1a3602340d6837d0c62164442492890ff6224492f8ced09925a6c79185371985497e2939406a0cf0cac0808fdb822213d40a34f5191220cf479181492a0e330a73fc3430daa2fbc9db81cb27b24c8cadc83d90496026c8ed45c1825603e436085c10e8210641a38bf91632551c9e3831d05464acc68a87cf0a5615d43e088450d3a0bbc0db87030af212240eb8cbd1a3e5ae485345c184fa04ac360874518ae2ffc18e86e1054639fc6768417163e4acc3e791a90f8221143ec82f1036e1c0c1aa81051986136c0c6853708fa134c26885710a2e1bd4b3244178e1a1d1432f86410686088c26485c1082e0934b2c85f91a3606b4a824e7f85461b8418e827d0d8211cc29383e7235a39fc58f92b30f9e1f4c8d487c110561f64178850b1d1f05ec1aa4e7f8c820d0c1118e25297609443b58d1b011a) (ReplayFast.packedGroup 6 0x46a445088451146217420087a50e1641cc4a4894d929a2a8449f894117560874141969b067208cc11481e9053606b40d5494d87e654b40a4833d0fc6086c55586452d15252629986c70c521c4c44d91a91142211445192890b8e52cc79184950dfe1a549ab833902920874bbd9507157106e636386290e26570c453875d113646a445187a5251225244a68aa7043a0a0c3f18f432db259a419c83570466053c191832501720a9404987710f221d940dc837b2965218e39a873700021b1c314871311464a24ab295c31772218c2998f4507fa226c8d4870b0446070419696150c1e228c42e921712b2576c47f89011656194c21d969b0cd658a40e185b729555856b45851b0c8e0524a048b2aabb7256459141c184461c2caed8fdd0516255c4aa81c090c71b1c314871311461cdc453875d10ba218c1968959164223fc480845492b3229c3ae889b23525852431c7350e621cdc1a18ba10ca6576c13e825d04c60d5c33688631de616dc2df804b0b5e2564b4d55db86865e24bc34ba1928a250c22a8ba097731b1c31487132b86229c3ae889b2352228c944870b044658844a78bcf1e8a576a4a7c94f12963f8c1968bb9164d588636386290e26570c453875d113646a445192890a66576e5d282232bb60cb459396158642502465d8354abb7253c4a583431fc6216c5e781ad0b8e5a7aae1c8a70eba226c8d488a10f82124e18e86e105464e742498354aacb0004ab1c6c70c5254ae38994e19136533e8d492430a5246daa1fc6e1287d52e66888b952a663132a55c3730b354bf697e92a8a8d70c8418e8b2ea78f2dbc64b9343864206da94fc6c7230a1c542948aeea5271b8494947e98a521b1c3f45293853a2e221f7c2830c0a17f41f796d9244e19bc04983c9253d497ebbf8b30a47b5dfc55851f5a52611328d5c1a3061d42fe32785bf20f31b742d35075a5123d12839c64f0b7e1b742d292270dfe3c8c1c884db1ea25dfc552500f974a2a9c5da8283249d3f7e32785bf244e3c8c56d4f978c9e16fc913977f154d3d4637895149e87461491e94c29e73191c2cd4f2982fe3b9a692d1410ade412268fc3512059345606f80fc99db00c401a84a699cf06441ac4bef8b7e1b743804a83865a433a095c57d2ee22fbc323866504465ca207cd24311190006095800101f21d04695445587e61c34326809f2d264dcc2b1845526fa5a6cb4a838b0d6e08940e18859049e09840d5484b90564c4a3d4c21d22b103ee2bb8f2881f304ac00080fb1a5203e469587a919ce212c58e821d0c5a2e7432496690f961f4468c87a510ba1b4411981ad0b3216dc676866c909750a43249549013e0d241118d19191e094c3138a830ca652e23d4c27d0506570c58e40fb8256000469480f92cbe34aa07cc12b000203ec07c8b9d053e315431594291096339c3d48d192ca62c74647821d0ca610ec337956510dd1ea654187a919db194c6474ce7825600045ce829f28525c141968bfd06a641343ee87db163a1ed48be834905824e7407b900f029206340b9484b8256000414f862b04fa0a0c58e864b2ca60d24111824d1a3206b41be85911082212c3f691a90f7621c4a298bfd15060ce464785ff217d330e3cd8754997b06b4645c2af2d452ffe0a88bf985ea2d1e4119408963f08ac114802c963310ecb144a858dda21fa3d4c6cb0c565cb48e740fb81f604ac00080f90da60d1cb1084190e422c7430786cb0aea31543d491fd198211c45408bfd05522a0c8e792e7109606b43ae956305b92a0e2db85b928ea348a540c2a325661bb48d547a9843a3154b2d8cea89930aa416e40fb8506000409580f908322c7207cc12b0e89000607d80010c921d0409580f9082a2d1c1908a810d2e2fe426487a90c9210543a095492b86027c111834928ae179c14581e70cc63e5a264c3210c921324a3a9549013e088c1a48d1f1a2a094c2bc81ad11161ecca784a818c9210543a0827d2b862c6426485b70d820a7c19096690f9e1f4c4229131105606dc3808cbd0d26540467392911915132658c967d2cd234543e786d10f6a586c2cc4001825603e40008b4715020c843a2865f01f6116454384c90c7e1a24455834b210241ccac0942f2bb608648ed81451e712a0609580f900022d1c07d874508b218fc32f827d0d121b044558b1f064259f4b348d1b0f9e2114ba848ab813e4dcca4a841d049e0fc4a3547fb85be1ef607b84a28b831b549a14001825600043a28a85051e2c7ca678bff043a03ec22c86c10f7a346c3fd8a6d0b822a0467647bd82561d14542868300020a3c58f94cf17fe51d4692865f01f618fc5438a830afa1b542cc81c50f7a33b438695012d36471c66188ab1922157c12c8f1d89c22eb61cf910c950b04ac3a2865f000203ec31f84590f561a2458f85b7043a533c5ff8a8519da0fcca8085c10836330c648840126b254948a78d24950b04ac07d874508b21eac58f87bd843a054423987bd23e92a063e8915894db18cc94487a51e4208d41b9886b811a10722d4c2d702e1000607d812b0e8a21ac58f86c108b218fc13e865f0d1216dc5368bff00020fcca80841b198632449ac8f23229e224469284012a4909fe24d9042800333b410e800102a211cc19e87d310561ef4285400199da11cc22c81510d8218fc13e865f0d1216dc5368bff04fe0a0410e82b51502))))) (q (q (q (ReplayFast.packedGroup 6 0x3e5e2b1937281f711c407d46998c061a6419c4f43ad4606b40e293db161534969599669166932ee9ce940916692ee62388bb8992b0d5415f818f25191db63a7876c98e306b462cc27d049d2f46a678c70977f43f42b39020975712dc2d5810503ae0c4a5d0c645083d2e5e2c4837e965b00dc01c8170950b14a49e94a83835a4f6c66c49598b6e0dcc2cb492fa7b62e2a225c1ad049d06e6000870f0e8a00040dc844a88ab5dfc5e9444b8d8e24bc22a85390896338a22ac92f0d8e115438a889b2352533c671977f17ea4e740a482a32a0e14649de846f236111565328a630d8e14cc2948c4d19c654b422a8149162a1f8c4a4d283230924be4a487370abe1cbc29d853912b214a44648c6b192e2f4c23886df09c2436c7178a8305520d0cb58929f19b622841cf892e9507325c36f84710d8e2dbc9e38965853e51024acc6c70e2a445c44d84e1248646a48db8c9692935dfc4a4494f83023c3a4a4c6c712921c54ae181a092930684464c8c92b8617e4ae648c98d8e0c7437082a323f6570c3e795cd108a46b4244870291531b1c225c52907df538438a41b9800206e436386290e26228c42e8401113622841f782e708961cdc29d8539299e280c4ff8c9918da11c432988a915e2088c9408cdd01f6549414f85b70b722dc49db8cd4915318a438988a70eba226c8d488a310ba1e9410e82831e865b64b3482332c1a489c1ab81fd025a02f44a446eba3ce0c9a225d77f07df1b1c3148713113646a492188a107de14ec29c844b299e2f52225c6c7054647ec301860522b632642388a8487df1b1c3148713113646a4450844b07de4474a4887b50d8e14cc5d582a325664e748fd8149043622a466e8af1129e1baa1f7d4910d8e18a438988a310ba226c453875d1142203c20087a525121c2c294847319da23244b28bf10cca193c39c86d923620a7c92f8959156208741418f432db208ccb06962506ae07f409680bd07ce0fba4accbf1172e0d0c9128be891930a8c8d886d92691112e36386290e26228c42e889b23521e94ab18ba10896258c4b38bd517565a6c1148a8305562564558821d050608cc46481ad10a92a0e92f832d053e0ce42ff8bbb087619bc86783511a4925661a196a88897558c39a87310d8e18a4389889b23521c2c959939d23f605242ff895908962bc24acc2a30c521c4c451885d11421464a83846f23621bac3768b2d18be32cc4f189e10876344c33581e92765112e36386290e26226c8d491fb04364e740a489590d8e18a4389889b235247ec9ce92b31146485c944844b056a0c5c541444b940a2804302821b16e23f8c66a91cf06fa172c209840d0b221fe422587910ee2564a5dcc6ed23612e8636386290e26226c8d4853317422eae4b1896717aa2ebca96845502921f8c5584ba18a661b1c3148713113646a415192b3273a47ec0a4821b0c062e84578977b15892e860a485330d8e18a438988a10f6a253c43f86ed165a25666148959221651ec18b832d19752cb6bbd950718352566614910b16e1253e23784910a3230a48858b71062e0b024a4c3270792479a356c6ff091652ca0e0c5b728e906e60dc86f31292000436386290e26226c8d488a1108a1d0c451885d299e0704332977f0abe158c29d85391fbe1ab4b5881ed2cd60a6c012833904365b92356cc9518d22bb423886df09c212c4329821d1c5e444421388688383000436386290e26226ca6788a32352229c3ae81b90de625242a488a10f822114249878710ba100433282232efe159c2af85630a7614e44a781c10d5a25620e0c8450c9e16fc5f781c11a3e19b24accc9509c206dc86d832106862db24a7c533222e444c270843b18b125360a4940892930d340dc48c9850642723cec04d009e16d23a4c621049d070642285770c9e16fc36e8bef217e1694336866b0dfe0c5419181d7077a0a1c1a8848910fe0a6c152830f03b204143ce8809089a10ac0c441b980021d240e081b890c7193cb9d41b98d8e18a438988a10f82226c8d488a70eba124c451885d2ac6218c29c900f07fa06e2431c6c70c521c4c45087c1113646a4453875d0926228c42e949110c63e5c5e84863a9221b1c314871311421f04422889b2352229c3ae84931146217420088a902921f8c8398aac83831d2400086c70c521c4c45088452aca570c0e0855f0a7614e45df84e1036e436c1908343164d070633294910d8e18a438995c31142211439c86ab0de20704431937d17422eacb618ba290c72f444318bbe83831b1c314871311422114451889b2352570ca4887390de2088c944870b07fa14cc7a28949115207040a49409119125264a78bce91932c9459688638b7e3c8a3a4c0010e6e1cc439a88630d8e18a438995632b861d240dc86c70c521c4c44d91a911422114451885d08021e943859073129a171c79188c9043a0a0c3f190250292541c5d148c99542540455247498d8e18a438988a325123d14ab189492b86229c3ae889b23522284422885d08021e943a490731192087414187e32db20d5c0a4808d031a05eca8381712bba3f1a464c8c711922ab4b4d81e90b5e16dca768aa28e9318a438988a70eba226c8d488a30f4a2a9c5e7821d05061f8c7a1966906720d5c1198315164e0a6c0bd81ad0daa0b8407f81010e91252636386290e26570c29981b90a661b1c31487131136) (q (ReplayFast.packedGroup 6 0x348c1f294de81f718d436385330e22228c44d91a90cbe228453d8a7f0c82323c1f285dd2a0e219466083f708e248945fe966b1a4645342bb839f0cae03ec7fb833710d117761118a7b14fe05240aa8157273a487c8ea8bfd07ee5024aa296b3173908e60fd81b90e7e000411c87f70bba116431f83f30842106c96295010e1a1b1c04c865f11f2228444d8845235229148cb92690d6e1aac2418485238e08a4016804b009a25c44f5830f062a06da522c14902aa1c343f1833d11fa086c90f91c691f3197c3869185259623f4585857d0706471c1149545005a21ee24291968fef11649c545dd8d8e127e46495c30e290dd6238849e847300040fd81b90e7e1b1c11c95070fee0c7443d85dd11421d0c1ba8c1f181e2ecc23884e10dbe468c5418c4a86eb000436381b90e7e21ec2ee889b235222844228743101e228c3fb8239000218d42999289064a0c7419081fb2a0e06e439f86c70d3223e48d18ae708e2138436f8f2319da53ac9c784a3236216dc1b98375054a0a9c07e87791796146cb4a85190c1e0fe435284850b2e3d0c522814f0e9d2f2e2b3855f0966410c0bd8ffa95cf2b9c6318cb7043a0f94a6348f997960d3c27091170abe447243dc7f70372197c0fd82392a0e000439f92b104460a3c47c92cf1142211443d970f183e0d0c79185b7270121ee00081b90e7e1fdc47c88a10e8608e443d4b6783865a8a43dc1fb03720c84a83873f10f65c145ad8b67234611c427086df17262a0e1cf84b090f7000429981b9051e0d0c8408351177d1fde0fd82392a0e00040dc873f0d8e1fdc2ee88a31142570c42281b715ce307c6318bcb043a18dc1f291a329be32da3fbc1b90cbe07ec11c950724d20004386873f2562088c147966f259e0fdc54191612b9a4b2c60f8c0f0bea310c0db87f7112216dc2ec840110f6312a541c1fb0e1a08e493481b90cbe59bc1fb8223051e4b3c95895070e7e000436388a12b8621140db8bcb234632dc36e85790e0232c42db87f6925f11c49e048f9863a0c548b092cb2e1e2ecc62182a9201d08e600081fb03721cfc363814902aa055c5e8831d125e177445188a111364a24407884523522f64670823907ee3d0a11cc00103721cfc0fd8a830a660c7467083210d8e47f464a847109c23c8ca75938f0b6e0dcc0dc865f03f61cfc00087e31e8623e447e8a9f161600ac11c94f8950714cc363860f0c7647f464a847129d61f8c585492f8642197c38686c70c824ac4111828f259e487cb3783f7005a2a0c5368715069e228c0f396b3055e4a240d5970f035a070c31a892e97a3055c0aa81490d8e2f442ee88a31142226cae19289108a46a40db8bd9192a14dcb4a8ce11e8718d436387e328120cec47c88fd153e0a6c7a1802c99c31f8c55a4c958fc62b9a5ecc7e315912f4632f815702aa052438686c70c824ac4111828f259e487cb3783f72a8a2a0c38a889b235229b41a781e729ee09d496b93c694db088c9f296e528ca29b2541c2230a6623245d981e72d660abc0d58b49035a59eca044a6d8346093a509c459142318fc507c3f3084117768c29161159107ee0dc873f192a07ec22c80010d8e17745ba87ab15ea4614455c89b10d746a4b3447ab8cbe18fc14788ab0d1117760fd81b90e7e32545098a0f19d618fc22c80010d8e284445188a111361e9440788452352570c32f8bd905521eac57a821d0c6e17745e8833d0672053c0a5869b0d2a0a949e386ff062a0c9419184ed14da336436a886b150529b69448a6d0b160a049f845dd8cbe16dc2ee8cd90daa46625e8c4590f562bd431b821d0d8e2844ae18bd90cbe226c8d488a1108a228c3d292891426283c31f8699067a0ce40a7814b0d2a0a949e3832320e6336436a91990bb216dc6708bd12217100432b88690b4e0fa4661ccc303b141ce2ee86ff092a162a3d5c28f0f5528465088a15230a4b2c57a953319b13256454800090d753340d6859510d608da616c113090203d2541c63f23321664a4681ad26e90de604f9495221507ee00081b90e7e1b1c91687151146228444d88a72512485c3da91a90eba55946758c2d0c6a2a0cb868b7529e2570c5ec95db2c1a07ecb348af483f72dd40d68a13141e08b4111828f049e023414f833920e60d541a9821f082606440fd8379192953ae8e7837d29d52a0e00081b90e7e559461686351426283c67586c7245a1c5444d91a911464a2432f8a8315ea4acc5ec82a92bb6583466c86d5043a0ad431a86c70e2a226c8d488a1108a203c45187a5242e1f8c19c814f02961a6c34a82a52c2a16dc38086ff062a0c9419184ed299a06b4119823701761d843bd875101fa0dd42535615843a18d48cc8597086e0dccb148bd0ac1b473c2eec5b70b761772aedc67b0c7651d466c932519c12a0e320834304460a3ca5d8a830499559600086c703721cfc91683eeaac71764a3a53e98aee4fa28ccc63b0d1246642cc54ab89c23c8ca3dc9590941510e2dd8c4aa7b3072ca49944327b14f1e453875d114221141a9928d0e014ef63dd88a6a7670f8c8ad5323826e498273fd3b70d0639fa94fd5e50b2d4a362db827d0d11497e8f69382a45b14cc2948c2ca44b0a8c37691ad235e1c4a8f3d09d236f186435c4bb985461b1c5dc509d855648b2839c60507ce0ce414f8b74a01f0d0c9914fdfac5a1ae207dc6c701f5) (ReplayFast.packedGroup 6 0x33ba4bfc74d091e1bcc32484150e16171c4bf829f06423e544c1871d0cca0d340a88e332c4e3fca2cec59d2b0203ecb3f91469307429cb4090fe92ff171c32484150d82261c4c1834912fd261e4149313169d260e31385c7251216340d6888312ff2a4c141821d20491a5e19092de891f1d343248415065a25fc27488f9091e2f3c59385c7053e0c847ca859c891f192420a86c1265e07ec44587b3091e2dac575869728a60d2404f827d035a092a247c6c103f62244944831d0b8e5ccca59848f0b3b16748644981863a38441b3497f865a22144c0932f054625fc2398cc516d22ba42e383491f2a429a4c0c885065a1b045948bdb053e171c7ca92df214e0d24554497f8d824cbcb99883d16ed220e111885a8b3b4344b2683df26790f6644482398dc2536a095c001047204ac61988f9184d0d9e15186e1288207ea095c74d0e161b0409584e911f2260c3688643110625fc59d829f064219944c0870711161ecc15f81ad0b3a1664af283d9229e54d46128367181e177455d49818b6e16fca3a8c2492ff1b0409584e911061bcc4bf89810e160aa48568abb181e3094bbf834d03da453c92e940306160e446088105062a5352441c8831749260e3a6812b11f21b0461185c713062e944c38b3b06424b7c55d834d06925a0a4c3c4e90d821b4c1a38665069a1c8436982a90c22192cb628abb05ba303cb5b8c24930713a4360932f0dc20c740fd8abb219a22543258349035a1d74111824d04fa2f2a47cc4e9099123ce29092a890af0aa4080832b05bd20fe33085ac8f470a8c37081fb1c5e5102264c52109924baa2eec64b271a4f82264c8f3106911060d680f705c504ae610847302561bcc22086d10c865dfc1a69653157a18b410e84c91862177442b44c9843a0a0c3169475229e16dcaf2859d035a3e3ca798b3d0f460aa4422925d1e46304a220c4730256260c4c3870b0d8230bc2e386270cca13242778c0302a2194c9898829105a4a2442e852b296619b4a048495050a0a1c22044c9985e171c360883f157a0a0c9738c0f035a06cc6188b3d2d6e1b4c1a384c8907f189c2e384730d82192c9c683490446188c1f1883f0a0a20a44139289101e21142c684a30e0e06b407b831506420b6c59e483f8b8e106459e829f06423e522eec3eb180504ae3608ba7265e0c74b99883d157a30bc0958b3c847300043a6870b0bba20fc29688f917f21bccbbf834d192a190c368857d09d2064c2aa883704720c5419091e516de0d1c8ef95c721b532563a6883f11f22fe41a6852d09d2334c1be8c9515de53945b7834721aa436c658c3d7071d32561a686650e9a1c2c325938d0446188cb92910697f313a43608bd311070c744fb81fa90cf219cb14483f8e9a332441f979115f520fe1f385270c960d24111815117f20bd45bd882902564a2490b941a8bbb00042ee888309d214b42248c95050620fa64ac8f912b6112429684e90e9a1c2c3608aeb0da2190c64a86f30aa620dc4078239062a0c84548834705524f8c16f846f0f7932563a688f912b62bac32186d10a5a13a4553831d10c920fe0c9855b06ae1d7441f48838bba18ac000888315d20a0c997821d179a0d342318c650ca610ec1f28c94981f193c2df86dd1d15220e2ee80010e9a220c379834d111a20a49448f452f2219943858af70afa1b44321962708c62b3c0a88cb097fb190c2ce488397fa5e4455448578aee193cb7c45dd80021d34325938d0692220c274852d089223e442b895b0bba1b442a9862b0e1620e490b885d0cca088c31183e3081a10441b9808d0b2e09442db827d0ce517762248c0f10721772607c62b0e16485c42e86650446188c1f18411011a094413e866f0ce6193c2db8ae7a8ea33424adc52d09d21b047a285c715ce4a2434988910dfd215e47c874d0692256c095885706420c74593495b889214b427485dd0d8220e441b9289108a3d140fd8bce910700043a68349271a192c3858c0f11061bcc65b8cc50da2256c5b483210cca0d34111862312b627ccb13909f2b7250bcac091db00164b4c78f816f2c8e4f9265bd0ab18c9220e1168bcd063a5a74662812b16d212362468882981f00043a68349271a192c3858c0f196e1b444ad86f30e1605445fc8665069a589c2318cb1169d32de379938d0c961c2c0a88bf92e3a2ddc3698665069a589c2318c73196310ec7f74c959c56217c436924e897f12fc27b4c0faca6303a631c2a317ef1b840a88c62907b20f45fb4c6388e65db2607cbfd200a2f6a5fec4730d820a8c3708fa097b313a429092ed27a52f4601e803b0b392f2e0c98358948b5c5cbb7485788921d3432186d109d2215cb9e95b9066601b40a28a4491f314b427488f897671bc42674ae78d820df49818f44948b11b4877412b8e1604aa4fbc8950eba25c60c9835491f34bac400c8011119215e85290a32ba20f6c42b4885864255ea432c239106e4baa2eec1930ab503e607c884084731b0440788450e0e1c0c2db869313ee165a0fdc6e127a906e6239888481f7560499a400180021b1c0dc873f03f608e407d9501198211c422c863f07e6108404695011982106c04f8b1d0c6e461445187a50802197c6479359244a0874b118235251a549207dc23903f606e439f800118aa1b1c31a85330e22226c8d488a301f62c7410e92b317fa4e9ca8391a3191e))) (q (ReplayFast.packedGroup 6 0x3e169873b12fe003ca4d47d7930206da007c6c1230a226c8d492b3043a14a45e6834d05521b048c288a70eba226c8d488a1108a228c31b89f113da0ad41fe87e30d320ce40a5814f0d361a5415296ad18ca512c32b885f07d2003c3a987510fae1df44c184ef09da261c1a9870104060a043b0498786461bf48854983908a203c36087030dfe0c942dd85c301fa0dfc252497f85a625fc57491532b862f341a682a9113646a44508845101e228c20092890c6e08744f889ed056a0ff436087e30d320ce40a5814f0d361a5415296ad198e319432b885f07d2003c3a987d70efa260c27784ed01fa129c1bf85bb0b1a169c0f9910a9307211440786c109461c0c19280fc93030c54a5284b292ff1b041f748958e762bfc10e815122b2208e41193d2907b1cec294949b043a20f2432c391073e453c67e483d88e612febc08c7688ff0b4c39d870b0d82099c41e8ccd15d2219445188a111364a24407884523524acc5e686f3043a5dfc1a690dd0552308436083391c661a6c34a96ad198e2254662863b0daa4f8c25f911709c2324c263847f23be0b2cbb748958d8253ac2bc483d8e761b0441e94e110cb46143888635157920f661b979115fd1bee77c8fad02fe40b2169c3430b3a0b4a300c4f721b516761478e1688ab04142ce42d38686190432e873b0e161b0413382d309c211544f789f3199a308464986350de21c4445192890c022f348568cc506fa473c87386fd0df61a5c9e346018d82308431a871111422114378831d2cb216dc9db8cc506fa15e4663883f2bca439a22ac73b04ce0d0c320870b0d821154379977507de180234bc3d5071d180661b8cf507ce054417a88292512485c11192e888ab099c360845507de2f8222ac4730d82054422a42d38e76099c1a1870b0d820b4c4f789f3199a308431a8711114221140fd8bcd0de642b4662837d21ee32c487342d38686190439d870b051e088c128824d0136180437982a92efe0d3487b8e2709ee12fc26082d323bd18061a18601290643da300c47306861b04712836717c22e9c38a88a11136203c92184a305ea03dc0a481728bef15d467a450b88e648bc92882f50a1617dc61b45db8a9e42522cec31523bd123e290930711e5115637082a30c024e721ecd39d272a07ea1adc521260e4f4a11ccabd15525a7457b412b80021d34385812b0c9210541ad82390da2552499883d905ce1bcc2ce84e9091e0c842ed898708a9176e19084e910c91676379857d0e1633245bd83210cca0d3441e898287b31b04196946b0b3a13a424783d917a62bbc0fd939525650f6627486c108e6148470883d903411676a35832d16f62f7457d86e1053a4acc248d3bf0f9d08e63248415092213a411c848f0992176a247c4e90b3908e624782388b3b13245b744918472192420a8b7b19e2123cb3e8afa891f192420a86f306921c84353834d12fd08e63248415065a51ac11c848f053e12441a4859d0bb7334cb3e8aee8b3b13a419686c108e614844c081a0892313a436090a71c0214845e981fb07b2222c248971a891f13a43608b6f165e07ec445922f11e62d5211cd46b0d8233245bd8cf117ba11cc2ba86e1053a0f6411c84e111123284b2c85790de216dc67c86610b5e075cb21435b8e9a192420a86c1091e1b44aa493310b3a1a5c2748ae70c5a0a0c10e85db06420a7c7c781ad0b3216dc3838891111622543d2917d0f661d74b6c833f05820d6c046814901ee2e960c681708bb71b04274933115ce303c5d28315069a23e42ed8b6c974b1bcc998870b2efe261e1a6883d130d2b9e27486f30e162b9c190977f069a2e9241ed5b9107a015c19a4ba58992235441e898695cf13a42648a9090cb148443246978e9a192420a848f0da25524aa3859d26621a5c1908bf90de615f43858ae911ae19941a6883d1305261e858857d09ee12fc26084bd055e0c248a796db2dc120f65e895b92b0248ec19a8599026e54dc0e682af06251a5e2ce86c116d22a4c34b8315107a1bf44c3885d169e194c913483d95264cc46078b79069a176ea3a81ed229e176c18495c907591a5e5b4859d0de615f4385869709b620f4332834d1307589c0a88fe0907b2a4c14195b924c650ec1a68f3a8d2f2a4c141859d0de61c2c3608c0f16f2198434b834d03da453c1848391020a5724a6a8b5e8d2f15f4adc80fb24c60cd4a1d909b026e0504789962702e116762ce8697064223e45fc8321154e36c44b843d987b207ea34bc8f9164e4cbc548459d910a167434b8bcd265e2ba234bc47317f220f4554459d96524cbc549448f8e9a192420a86c1091e1a5c274898311f22dac190829f15ce1674383913111161f7443887b3057e0b040d68ba506922bac31682830ce6153c1ad4ba595ce1b048758883099a2bac8a78c0f19a12b9e2db85bf15cd2dde221951f11e5260e3a6848f0d2e13a432484150b8e23e44c18321053e3e542ce49838b8e1bcc32484150d820d344c1834915220a0c10e8c0f204a2db444896b703da3c8c18495c916b9260e32484150e421a9c4bf8a91181e2db4b5b90f492ff088c441924505ca0a2c18596d706251a5e3a68649082a1b044bf8cc516d2171c1908697053e2ba47ca8349130525fe247874d0c9210544bf8b7706422e945e5834915ee2fe6141904c97970d345bb83212d052e962db85bf28ea) (q (ReplayFast.packedGroup 6 0x1b04133848908fe333c1f78d0888ff11fc4bf800f0d821eac5f08c37199a4a5c5fb497f88fe0d2c3a6800f04ce32ec5bf8ccd0e9a19041a6897f02ca05447f94cbb8d821c54450889b069a088c1478425299e2da46638321053e15dc36e8b8889131d1c007826708fe12241968885214d12260078267069a437223fc74d001e11fa146c8af2371003e65d90050db60a346d88885065a003c36084889977003c1468be30dc236c45c0829d1c4a2214196874b277e1f3c65d92b302922c049348fe089134ebc39488af069e38148598489204b0a8c43f500f851e1d2a802cdb1051a3c745944fef8cb21c9a78fc87f245e4f2a573c2a328b659c248cc62d24151ece1c8914e8b330a7c19086df09c211c436081b711161ecc43e94f10aea15dc71081ad19ee33fc3a5871d0bb2166241ed17d15cd12fe934883d0a39112e37b92a4851b0a342258db11fee1b6c25f8729115e22b4422917d1e463c742db947516f216fc5bd8f1f07e63c7448d89190c921c2432f88950bba3fba225cdb1051a003c2254ff79e3a2d7a225c6c1194e112c5c04f3b994a461456e4e8b82a245ea708c3f32c31340e2e394b3092a1bfa15fc6dd0cae3842146ce2508fa1be400786c1232e052415f86db0e5222b48be8d030cce0a34745965f1e750a361f9864d2d26027c9b982d307aa11ac02a828d0446093c92283432b820e0c0e195449a071b0400786f91c4a11f415f86db232e340cb2f8ff71e3a2dea7fbce2508fa1b0400786f9057e1b6c8cb8729115a45f47fb8ffb869216727fbd65f1fdf052479dcf1d1e75340e39488ad24a245f40a483f31d165a4c9b983d52ad23f848b78d029fc31c3432f91c89d171ca4456917d0fc645ec57f42bf8e961c348cb81491fc22e04190829f28121f3c3da82bf035a0b0407b91a90fb214ac453863f1456055c0aa8a2d243e0d541a9818d04fa3fbc6848e8b16020d24ba44e8b970259f467b865f0da23a2c35c4fef945628b4386918525962c0467b809f254e21627f0d65f27c6342467b92cb113646a43f1898316013896712800f1f43199c3a54f8f85360ce2712cdb11c4a3c7c25f4f1d8db63c727a1c7cf1f1d3c7e36d86c11e3e11cc7a1829f1f2b180c34e887f0a563e3e45794fa9e871c245bd865f02a21ca48bc850d115a0f8c8be85dd1e771f8c5494f1f8db62da478ec321053e3c4c5c486038c06503a789c8af280938966d8800f199e003c7128b809d172e045158a2d0c921c2435386b5055e0ac4390922b0692188c580822b2cfa00b49988cf69c5f59a45804e2582a250243e9882b2e8231e2708c5bb0b4d36c6b2f84be99f31b6c328932699e305448bc931299c31944ae74cb78c6e11da64ac65f2cdd2f2e1eb850093e315dc1f59406897f1d1c007c00f179627c464a8cb70e9a13dc25f8cc917a64e345ee4cc9910a0cb4360847109c21b7c0db8e0d11160d9c43e829f165127c625f83f3179632dc007874d2c1e332425f800f07e62f2c65b874d0c920b4c38586650bba0d3436f84e108e2583c27b86f30d8238c4717862312a2086c14189f121121f3c931887f05364b42664c70b16be0c8433285dd17f22b7265bcbcb001e2dec1908c95194232dc44581b6996f003c64a8ca10dbe11c45e58b7b0d822be264ac4bf19270fccb074bdd8e1619948e44bd397824cbc56e4bcd8906532a5e5c00f2cbe1d3258fc52925f64b0a25fc723001e04aa225c321163d003e39d86c1001e112c5bf8321097e0fccb078ca5163f11c436f81b711162be68be829f15cf1a6443e44bf88961cec666800f16fe18fc25f8aff013e25fe1478223049e06b4a7887b12352534a25fc73b08963334239821d097e33324b2c5d90d1125463608add1526261c23886df12c9112e225800f12fe2542541cb5f169e2de44f7c47109c21b7c541495187e6583c31f865d0e161b044f78885144e4b2c38a88c91552254c4a8885917b5289e45095c3108a06dc5e049ef87e6583c31f865d0e161bcc1a682d313de222c8be92512b9a17e44f8c33d0672052414d8fd7112927be27b83f3130e47249b98e3108ae555c719498795ba4d0c549444b88961eae36087ab0e2a14a44648bcc8f57226cae194cf1799112e1a6897f001e1cec32e870b0d82112c31f92cb0e2a14a4a4d87ab198a49dc11192d72461112e31f88a111361ed492194cf130e2ba4a78809f051e088c225497f801e1cec3609185113646a44bf83f32c1e08b41a592b32cd227b41a68b2893db13dcb3490db09c22d7a4c3cb6925862d3a4bfc00f0d82461444d91a9043a4564b348b68801f003c4bf873b130e260c57f4987801e0fccb07873b194a13845148a270c7e197438586c1112a261c0a483d917c1261e37986df08e218fc32e870b112a0d340a487e30fae1f3a4c0c4e121b51f5e422874309c21f5a4bfc3f32c1e1b044bf898113062b7455484712449260e1a1859c93030fccb0784f70c7e197438586f305520d347eb96b105a621d444a815702aa487ca438add159e3c7457c497f8d82461444d91a90c7e1974385897f2b8625443609185113646a410e95c3067a254c0a4889492ff0fcc31f865d0e161bcc154834d1fae0b4c44a814902ae055490f862304360cf244ac3f3232e49a441ec483090a2c7c31142d380c600f401b805d2b6e5072007c73b05a6003c666883d1129) (ReplayFast.packedGroup 6 0x30e45158b81043a18e4190829f29ca33dc321874b0cbe558c67f85770dba2e243e7833f029212fc1f187690cae31e23fdd2830fc51e8e32c8cb68bef0afc3a343d9843a18e45e942bf857e0f640a98207001e22142fb86c10f462aa456e86e105464cec238883d102d1e8e27b82070696332439d88648bef0d2c196870d08fa1bc429e80e92c1e1cecb4a815502c6188430a86190e3a1ae415981a90bee4b4c13a85e905320454037850109a517de0348065070e140479f43d9857e081c1a383d9001e1b0455e8aff0ff62aa21ecc207057e254410383470f46003c36089850d8211c45f084e102a6003cb4a83d90292146428d86a5090a183c1fc8a4513022a0c46485f715012a0e5418ba6948b2f445224be1945248944a947a389ee003c360898508e2138439b87a2950714cc5f047a3801e1b043d18ba717c214cc88b4985843a304c6528bc10c7259d24a8c34702a614f44a883d9029203a24c0c00f0d8226044c2857506fa0d9c2508be1101e228497f43d9801e1b041ec87e3174e2f842958533114e4bfa4a8c1530a7a11f428b874d0de2199426d8f5112a2134a4c2ccf5287e2f6a4c0cc37287e2e9a4a8c04f0c4203a40aa811500da017c03292d52d364b4cbaa81e90d0609d215fc20718c60afc1a5898115ba13840078abd09ee1cec4a88afb08c62b3c21d8e4c93035dfc0a98207057e0d2c379870d0cca0d3438f89810d6e14442878fd7097e017402f81991659260663182bf02a6081c1a5873b10ca26143e7871d069a1bcc4c0821d1f1d261636f84e108e21d0c4c287b3096126163a18845036e0c8454149818e1a3f5c35c85810b0649a44c2954490cb2d7c650832117f10afe6318207001e1b041a382bf157a2bfc56e853325fe11c427088a1101e21142508f2306e60df42db8af70daa165c31d874c903745f434c832e857f0afcbbf47d793021ce215fc207068e318c0a982a90de61c34332834d2d621d347eb87d7057e18ec9f186d517a2144428784be857f1b0440d853325fe228c45084010e86211415f8315036e32ec64f42bf861a0c2c08281d7125e316c64f82bf1939206e6528c7719fa33d423884e110ca195c40d47d7801e1b0461b8c13230a11c436f87d71141318e0a98a278a7a5dfa34ec47d0a7a147a285c34f213d081e1038f1d144e1c8c28587bb1525142e103821d144e1a7431c8bd31e3a2d3c103850b144d308601d803905c52f4e32c83e528bd289e10382398e461d1a103c207144e3084007873b17a62becaa3823897a71cec360800f18c6054c66384f717a611c427090db1c421cdc54095472d2a2f6c1c6837d21c92f4e5e98ca0998f551cb078cc708c65c94369832d110a428485384032145331e390860f2c1d318e55e8ba7265e1cec6194a27840e289c610cb0118421eec5c04c21801e30e4a72954719ed2dfe36994ca944f054c0078665069a261c39d8463184227b627b90db21b21384650843b18b512a63328986840f081c63186c1095234245f187fb8a66570c97f44a98cca12a419688851c021fec57f8b7f17c259a494987ce8ff71b0429992ff2b86226c594886b155112a64f686c1198e13dc39b873109522bfc6528be108e213847108a8089531b0429992ff2b86289c25488a117820c54352846f0d6e203c27087fa998f054c36086f108fa14f42548aff17c20874370831d054647ec3e787c1108a0bc40fd81052a2d12a60a9870d0d8214cc31a92ff2b86228c450889b114e2aa4944921723521d7410e87e30672052414d851f07c6186435c86d517b60df4254975727b527b60a986c1130e13dc86d84e11782570c79d49878de254724c0c65d0e9912a618a837d0d821fb440793db239e06b437e82db01ee12a2103cc6302a61b044c0853325fe228444d88452352081c6638987069a38ba4c3c1530e8e5dfc29e89ed130d331e5c08a932efe0d3429e89ec840f1b046318153130214cc97f889b235222844228207036e331c380869521ba0d34a608b00998f1c342db947521ba0d346538cff08fa1be49f19430997715e464e420782a60c54103834d0e8d081e15487470de65dfc18591df0a7a577410349819a125dfc1a6853d09ee26046524c63801e1b0461c8c37157a461444d91a925662e9c610c153001e5dfc1a6853d09ee26046094bf7a52622825b4c65b18411eee369848885eb48a4446415382a63c7417a87bb17ee318c5b44bf797ee0d1c17a4c65aa8249047a24bf782a60bd45fb87bb18c7149c239847e98431764b28859697ef3c742858b6892ff0a9c152874f0f1a06d23ddcf1d001e2cf41a3869c8f570a0ca53469d801e3c7459e850b8da61c8c244c74b0c7a1c8223fc15107df45e428342f582a6003c13386c10db60bd41f786c1001e1b6c39481510a1622b21f7cccd0c6a11dc32c8c6485eb003c36d8c3722ca30820a9c00f07de11fc61c8ccf02a60d1c5ff8b8082a7333c0078c390d82054c6318be282a7333c17a8b8102a62c043a5800f1872149c384828f0cbe1774a3981ad29e249f43d84153853e0c843a5863d08e6003c61c86c129ca33dc368956319fe15dc36e81530d3a222c3dd87012e0e53c217ac74b0c7a333c0078c390d821b4c154848916020544239852705ea209c40793d919ee0df431894b7088311042534489801e5e4461c447f87de1cec09543ef801e)))) (q (q (ReplayFast.packedGroup 6 0x88c127841d2bde58ca97dc631249d4ba637a8b68a5cf14cc5dc446587b6119241fc6ef107d4b7e21b8420999318dc66452bb8a724df2954c5f528ed4a9e0858fc4a46301b4918529f8886444294bc5bf0b762e1225ac047008612d25fbc80f108a2fda949c64317a1493e1be924e8d335e243868698a51b13342d6527d80ca1192936c5bb186252c4908486787ca219a927c4392c5148ee313922d8b8e4134a7a922ca463019423351db8c9e16fc8ed522d8ca6110c3355229a05605fc77b520b813e092a8edd51b24214756a3d9210a36318ac927516383261562898d1632262003a8ccc65308864aea8b1cf45000144c618e89f721a1442e9508710a1ff0a3cb194ccf8a6e11f46678720a1f70d941c450eb851e1a22868c4e90d8207ea866c4370d1142c6221866ea15b194433550ab8c562b1a619c65918654296386857f0cc647224b2c65b12c94286344841b0b6e543284ad36f0aa54226445936d1111256621b8552881f19ac4ac840ea1031b0cb305073843a18b4434504d8d7e543a602c44308923012802c449166d31e632d8c789fef4b948bf966c85e30c741784fdd8446197c14782729f1f197c13a4f518b7e54927a2d6a505461b8418e8f430f820bc43ec835502f64e7479dc52b116a501278fc1490a313936274800e9c5f030c3b04e25844609d2710c6f50cc616ba168c2d102f13806336866b2c7e1bfa6d8c0e52e01349632d85b08753177c37a865b075216b2684c09907ea10821c1c64524560e0c0164d038dea134a1c1c38308352fde3608bf6948b18ec36a8a4499eb516c23b4ca18afe3282677c66329dd333e34f84d2999b1b0468140ed81da046a664d2b325061c62663c10300d60742601cc030bea17ec936871099771b041be8c3690b3185413a428da6761d0c14646998d32216265bc6610dde5df243dc11b247221ea653c65b09193296b7f85b486eb1b041ba438188ae0e0420d4c798c76176463c4b5f96be5502650c47d279d327e1f9963d0d4a145a356c6ad2a81327610e91a498f34a7c2d84c7787ca19ac9b0842e96d318f43688b6898c7526408d4c5ba8ca58d421044918292465a169c6ef0cc21e7438683f30c9a5a4c9c582d310b2124261cc21d285a4a0c19c4c378b8e53fca594c3387ca5d32618c6c12649300e43e887f115a22848b14bf98e4a22bc78f88ac97ef11c4a554847908e0b0a5f1c65b17c31bdc2464bc189c211c4360880f108a12944ac8f22974f05742104b8990fe209c28246ad8b8e15d436d86c1116222bc94488450d5a21fa5bfc62104ed2de68d4884096bf22b48be966895ff197c386863f11292b763fd91528b2f18ec2cb4a838c82093a540c38306e127b6b4a96990a2d23268aa91a929f522060ab83f90a3d21ce0f396e48faf16ec43947698aee501a34cc617248916ae32a85aa8b331234450450b8b8e33ba24fc65d10b112461ea935926a1123636f84e108e21d0c42284b126c23c8a136c38d07c1081e0b9817900fa05620f1c1cd2db65b7a0a9c7691679003e28584f7093e003c0a984911992329a0a9c00f0a1613dc10381530c96078c78e8599194d078e24f8b8116be1b6c23884e1169e4b8c457874309620e441cf914f16f1054e3a3800f8a1613dc24f8153110a33245e08207001e304c24f8b5f03c608b439d848d1941078e3608ca504da457c34c8bf682a7142c0f1820702a61c340078665069a177439d83f72cd61f5c0078463040e0d244f647d78d82304c6198c03268e30c20f1c49f040e078c0a9426d8d821f3c2958845114e06dc8af8ca483c71bcc38682230cca5dfc1a6874d24ee1904958828f00925194139824f03c6079c440966f04da0fdc28992d325ae00b4063963328de05c2285c20715021f5c464849f110a0cb41a4850a95031d1c464c153093e1f5c442832d040e1c34007866511921cec2ee8a810692118c8519547214e5c9420190a09503127c4428207045a003c5d38b3d091a30ca464c2070446054c29e86650de2127c3eb847d0e1a003c3a6864125620a3c96788c90a2e1864074969b1502059436b824f034e1ae2540c0e92d3605940e1824e91930a3c32082230cca0944126946504ea00140d182e516d251b441f9633079e55523ebcc630df2054c23e87d7040e0d244644981855e43ea464c153040e127c40bc74b0c961c34111865f051e1774967824d04a2205c172946504e9205e9c6864b0e1a1b440e186b90562205a3ebcc630e8d127e24f8419040d127e3a388c90fae127c3a6865d040e190446483431502054c386800f04460a3c7ee883d13012a0627b800f0d822a0c2998ca508e2138471083668faf054c10386f10a7a1f5c3a68735145714f41a18223051e4ac49679686893f003c3608ba7093e30da464c20708321d1c1038419119126161be9034930313dc87b90e709c20df464e495189c24392464c20706861d34320834d04460a3c93b946504a121969c68b7e907b53741c783d50d11205e31083f707f25654016476996f610ec5a745f78de21ae215fd5cb0f3d081e10385f7068e0afc41e8816892313dc6648ff6857f081c2fb83470ed2221419682bf16022f8c5c08d2505461b8424847698ed2205c10385f7068e20f60078f1d043a2cf431c8bd3169d205e10385f7068e3c745494769840e17dc1a38153057e1c340078b01145a) (q (ReplayFast.packedGroup 6 0x4b2c453875d03260d5418a88a50eb614bca0688a3242e226c3178bb90d4a060c0a491971836493c62f41838f0e46a4353869f273a1f8c5e38ae3069a0c340c1927694572a1416c44178e7e2ee21d9c37d0c6214b420b42d98da60b646958bb9076633a4515873f1a0928ae0a884730a42141c416878b0a561ce45fd834d03261f8c0c38b1b014649da39cc4730a420544bc5850687671b4c16c8d2b17721a7c1d9873f1a0a1a949be8c530a5a29a4bbf8bfb0cba1ce42ba86bb294a32fc5fd865d14562c6c64692b323421d6c3e943b38da60b646958a690aea1aec353869f0a7214f46828c8d197e13dc23884dd224e2fec1a696b11a42064c1cf902b221a0ecc850c0692909219e23891f2892311cc1be8527094d0e0695f905285b31b4c64682d917720e0422c8d0510ce22b4248922f11e633a2248c867115a45f45dc82d90da61a943518fe109221f8c58d48678da648fc64643818d4a1b4c16c8a69177218fc6468cf119d212443518fe1163618cc32f91c704520fcc5398a770d761a9c57f954508420e0404e816102ca1f8c3e8852b251222d485093c505225d4c5fd832b00e10b6636982d914d2314c4338c8ca3e7137425048678c6215d432c83e510be21a442088b1239e4f1439385b717f61b8ca3a8d20882f10e443342d98da60b6410e8b1a85b30d0c5dc86d3051e190416c8ce90bf2086c534824d04a206b40468417248a314a20bc37d082e4cd216cc5ff0bf21b4c5dc8a690d461a8410e8b1b1fc232541478c5305b22fec37394cd28e606b499f91f310815336369821d06862c6a16cc6d3043a2c6c1a186d31772087458d86a314e629dc3508c9507ee0fe4b59802d14d23f846298c8d051e17e43539473035a0b6499f884122aa4b8c65f95451859531e4af886ca977137465f54b78ca24d8aa59c6510dca11da5dccbb90e461b4c3a248518c4e14841be83e7111a112442854b18dca4592a52c47109ba449a9a2c5b92a49497e221949f113a4672893c2a302161bb49a2510b8b72449a5dcc6d329552a165348bb902a22a1268dc5332216473a620c4730a4254825dcc52924bd29a668d86d5294a34645dc8be9188229a444d88a524861d6c0008cf30a5e064ca068cad144e31f49618cd4a94b1b5468d94a5115a494453454a5a47e31f2534c6d51a36310435d86a3285a1c545348b069773346c62086d50d762ee468c8ae78dce2b9a5dcc6d51a36310435d8949160e1b4c3518723294a226c3328a69177232b4a678cd5095228aca55c0010e9929a651e852f0a6614a46798c3f14d23352a52c6d51a36310435d86a522be514438a8c3f19e614a495d8cd4a8f7197c8e35311a6861f6c4b84d1b98824c4468d800ea817226c8aa9404a6234c4436d916b18824c4436d91650e52573445685f322fa502aa37c3d3042617c2a35c15127eb4f4c416882b0a5622949fa54478c52527aa1fc52f270b064c9c250f58d4e1a7c87a47fb8ff650b2a18c6d326d9507602380450b554c469889374a8173104a16915f0db61b5435d86a508ee45bc3148149283a502c611898f13162afc28c851d2d660d0c2b39688a83b465c575898319a529a61a18a68a8371c9c901d20328a14f9631f8641157d4a1e0c99286a62f130427b53119882346e68d88a50eb613a498b4d1b988214bc35d871498831b543698d172622003ca0e8d1b09d21a94351869f0e9a1974a0d873922622fac0c993e50aaa1564290852d086e335c620853d232e471c27b949502ba40aa9f2c6d50da6345c988800f283a346c32e941b03261a7c39c84e9106e4f940a88cd70a7a32bc23886df08a94f964198787106a45f43f181871612028c14793e4a8370d34a0d541d8da64c4411c44558d761a7c3a18845096611543814e01a17e16fc0ec87971c014c4600086d30daa507466b93111a2d507636a86d31a2e1b6c39488ad22fa22bc4228743147e29048988beb283a32bc29b80e92d360524b5987e31611507636a86d31a2e1a9c34f847109c224bc25881b7020a507418a830ea83b07b4686839f18fd506e8988beaa62311cc36d8c7f0cb20fac39288ad245e4c42a07c14922dd4fbe45888af251221149f7540ba2622ea2a03c6db288d500e3338744a7e31c8c00044138b7e16e468b422f845e104a2ead5670ba94fbe36d8ccca723064c9c853e3911a538c99a53e18a424baa0c1c0a3020a060a9bcc52f0d8e13a436d937894d329a48e451a1832646829dac321269d4a3e320928ea69f47aca02522181a60a6241dc83b24424ed4395882b0d1617cc9a753db86421b0c38053d989ca45729eac283236147c621c91f08e23110c3148553113a1c429e7c72b27974c6c45653c78ca21caa9e0c3f30d394a2e344863d0e8d07ce0f9928aa77f1b0c3da884528a65c1c84053958c7e1a2422c8746a703473c1be8416a6eb0004007536f8b6e166a9b6c0010e8d25264a492b2a6c3088c147834329754d46a32824ea68f481ca9b85ae83f71af40fd888b268745f4928916d23f50e061f88380a67f1b2c9ed4b97878a2e5a99eca272cd5472638691c8a663191499851c78e1a471a4b2c63b12c932863868ca0a66b1b2ca0545ab8dc616aa8afc6c722bd177638485dca39f1b2c8e7532f855e5a5a992c63327dd4c1e35f933ea607019c2f852b58c664fbc0d992b4a5ff18fc32f809f051e) (ReplayFast.packedGroup 6 0x1b4c35286a30d4227949c78a27141231bc66f935f0dba16ec32b926d242230ac4488893032610043ad85a70aaa15640eb843706160c4c9b582cf05aa0b1c089815902e6322c915952f00154d7e6378cdf26be33929c7cb110d4e1a7c92e9490a6d71524133863f1a114d7e36e923aa6b723e40c1520b8686482a994c34d16214b962dd9524a5a31b84151831d1d1e0bc295fc3eb02a24afc9ab52058c9a4812941c7e325064b2a4b8d2b3254625c295fc69b0a194a3636f839f0cae1e32938c0c3291d493e39b9048a37f1b7c8df524587a60eba91ec6412cad449e893887681f303e48e751f3a39e4a2444884e90a5a48443499304a24f1d6c8b150718fda228496550698c5e50f42064f13801e380672684c8998718fc22c8cc29a5739349f04cc387e6106a653c18314d24b2c726800f0a5e4d523aac755239d0e661cc8898989f188420d4bf38306064c0074bb5821200025d5c6df26512c46084943094b30424a1889a38212060c9ba89a313cb14bc0c184e914d2269e9aa899a9347060c369913117620d340c186d3021200040078e4d1346132461549a38da6060c34f91311762198435389872d610e6e1cd923292ff3d145da47d786fa457c9ad938e8f1b16eca7e4755a542457a119c237017608ca2e7cf451779163e5f98ca71791122e921936a87374904618433d83da3f720eec6db1a5504260c186db14d234ac0c18f451756003c3918a690daa1b4c34f8f130fda2114084834f1fee2f5c0ee8bc909c23c8c68d85bb0342329c5f941ddaa0214dc5d8837d239e30c43a291090b6e2fcc32d928c82130e6c0c186db0da63c4c3a18109229e0e4499487ed14d251d42db86d5099a07b42cf88451e8a0ad435d86a7280a1c0437f88ad062a0c8c917917d218a25fc265833d0916163c790906903ba519ca11448b8b3e15d401a8377092a122c43f82a7054a3fdc505814f0eaa1e6c0ee9070867b0cf419d85f90c0a1a6c2c5850d006a0ddc505878c8737060c36d86a50da62eac0078f130e8604248a7839126521fb453494750b6e473c0f688451e8a1aec35394050e021bfc456831506460c94276917d218a0e6c60e90a5232e4e9c572439b8e46540408884cb280626944d389a3009e167c62785e12532470405787630eca1e6c40381dd08a641b2084c10903061b4c5d5800f1e26211435d86db14d216ec37f84ef09b648043eb857903ee19542d28f230fda30c4a0e8729115a45f4458885d0b9e1f5c2bc81f70caa16ec36d85a5283a3d1415a92e5140e31bc1cd878d0296053c4f28339054a330a4f2d41d0caa3d1436d85f9043a087c70091268f1b0cf43f1878d067525fe9728c9a8b9f0e4453481830b761b4c15a86bb0d4a173c60e89e5232e0524630833d0fc60cec1cd878d8bf208844bf858c8b9f1a9434f94bc8213060c3698bab001e3c4c3a187ed14d20ad42e781091891173e36981830db61ca4456917d25ca337c3528bab001e3c4c4228a690daa1a8ca809197196a05242708f230fc6346cb9a8fe11621042636d8729115a45f49728cdf14b6295452c8a570c62473c99a85cf035a322cb4d8c850a6e2f4c65a8221043e1fe4270892f08e212c4084878d07321d3a893c149264e33946158af308b20de2886c65b26bd34ae8b592ca9a371b6caa0942520992eae0c18bab237222bc42290d097572eac4569251245e22bc42281830a921b6c3918a6909d2266c908904d0b7634ac68d90cd8a424fb278fd475179134ae331865f2939346e0c18a69108a1b6c90885bb0b6e1aec2748703209a1b4c34f8d1b0f3a12342d693910a5a51d40d0896b17922f5c5d883ab15fe5d54aa24d1b862a060c27485490db61c8c36986a70d461a7ca4e8bf319be4e442968c49238e4b449ca4baba80a060a542d2cb1457226c16cd1a922aa11fa0c1c2d90a92060c3698746933718bca4f441789ba5042117d21707ca08bc619440d8a524e0a16cc18314d20b6431786bb081a105ca958cea88ff1cac39485ff24e1105e16c8a692596105c44d91550a5210fa20bc2d914d24b2c44d91a922aa18bc35d84170bfe1caa21fd23f18d9105e23a83390cb21a6c23f8c6c881b0b640c18a690c5e1aec352840d1a0e59c491a96a117be33ec0a494750b6e346c8cb8c34881b0b6453486a500025a8496581491136455428c853724a648fc62f41838d3e29a416c8417030628ac66586bb0d4e4b2c45188a108021d0c206853d18ea328c238922517be0d34b588cfb0cae0e7c3748baa881b105c0c182d914d24b2c44d91a91456332c352977f17be3c7c9ce418385b229a496588a3242e28ac317852f03061034614924f18d9103616c8a691456060c4ff8a031772197415a86bb0c7e31b496588a70eba064c1aa8357040209f429788a50eb6226c8d488a32512155c9c28437087e111427586890ec21d9c2db878f0f8e5a7c19387f923f5060e16c8a692596229c3ae819306ae09f4297889b2352228c90b8bb90cba0ad435d86a30d42060c29e8987133605249ce833d0fc6086c91e91c70c82188c206834d175d266e96588a70eba064c1aa8357040209f429788a50eb6228c90b92890cba18bc9e0869d0c1e10344cd899f1816155c9c28437087e111427586890ec21d9c2db878f0f8e5a7c3fc9675064d10361f1860f0c5e0df468d840d0b6e43320c1c2d914d2))) (q (ReplayFast.packedGroup 6 0x436487187372d2a0e32449c72317a6086c27d88b125124cfc0d6900f0499224623886e51f291e9eb3487d10a56217445a84fb1a0e1cec3d38d0090ef49a438685190a3a0fdc1fc854513021bcc35c42cf8c6e1bb41674865acd245fc971484998ea212c08447fd8132108a3ebc343020e04244158a25144658f4a998d0519e618bc36287d719964afc63a47d7ad260dcc08383432c7a34145118a252a6633cc3628a23144a54cc67984191a0a0d0c3178883035a41c42c847b98afe15f42f646d58daa1f44295885d116a13ec683873b1a02597c61a87a7a7aa31d236ad2b317be041c36987e3029249a4a65965f068e10542418c352a8e183c1c68cf30a360df439b90d48da7041c350c347091111d68af92a126690cfe38787468583087423a82c10d1e5162160c7270d1611d2084c2c11a0a22940848d01066f18a490d42c1858204243a542c1858230d419f8b7d0fa659a4a048afd029205441a4919319950b063e9833f16fa0b045ef834d021234043158665066e21dcb34940906722bf40a8821b0bfe17741a48ccb2502289c67d914d18ea328c1cf90d685831f4c19f8b7d0cca4acc57e85dd05ce0cb418b83370f720d2436782c101ee2ffc66583f72ca63cf219fc3370fa61064a608afc866f1a3c0848d01114a0cfc68385a71a0a0cdc350862d0c4e18ac57e8cf32a9230d219bc2a317be0a7c5be8a251446087419b8afd0cca0d3443283450bba5acc1b78fe88d4322940848d010d1e169c682829f16fa1a8420c8afc8d4322940848d010d1e169c682829f16fa041c14d87e10f4e0a0ca798353035a0c541a382dc8b4f18a4389433f8d2a042468088b32419042619f8d0502120d2432088b30fa62124111828f1ff6093461a81ad266a33cc39d93611a0e2df42d3829f29f50cfe08487d3114a289451186a1259633cc9b08b7d053e1b24a3b833f0e2a18d40a48c3515fe14a466546a1821222943508b7d26c24b2c67946a18bf22294a3b410995fa22cc45281091a0e1ceca168d0482130424393865918e90dae2da85af06d6579a348ceef203605fc7d1468d8cae47fa15bc71f056e19b22d3c6d90dc62da467d44fba47e31d222ac07d00590eae386962a821304243718cfb0dce2f7c63a86590cc651d42bf8723043a1a543a3874b2cc61c2431e94c119e6188c295863307c61a42084c6e319f615fc3738bdf0dca328c39186d90d2a1a2c5128a230c3e185ca3a914f03da08a411585b707564b7465289810d72044c08490c516fa0c54b3192b519e50dee3fe843486ef1a6c349868d05a7516c67a96550e250b3e151876b24990b1e083803b00720b820c1c10700c200ec01c805f2d8d05368eb85b528de16ba083cbb9056a1aec5348183058e0b3c588873f001e0b4c29084e108e21b7c9758193106e0d6c27d880f0e8621140a681070942128ca2286ff06ee0dec07e85bb2b590b4e29084e125dd0b3e1698455059e060c16384e10dbe29a436986bb0b4e1a8431787d7180e16ec37f951311151a866428c0d0b7653fc61845a783060b1c27086df162229a4369869f0cc2268c65d87d719121cfc007852d26cd0b3e0c182c709c22c4453486d30d4a1a7c95d800f059e19843508193091a1f3c41b85a68d43198495d86a0859f060c58886a52576003c16384e114d20b3c163818316221a9495d800f0da629a427086df190a16ec0c992111116224c8be875b0b4f465c2ac8149086e1f8c9c58ad688ab0b4c3698c6f0d3e2c4422a866103060b1c53486bb0c5e12342d346a1801e16662cc899a88ab0b4c3698c6918de060c16386df0d76138453485bb0dfe222c92892c885a7060c16384e108e21b7c5888a690d761a941698455001e4a343eb86a10e86211425886ff209a0e442db883f0daa1cfc66d46d58e7e4aec62246a185a61aec534862f0b4f2284389445589c20b3a169c183058e138458886d305a6169c00784551121163e7a5849d21c911561638183001e1aec53484e1251a1b4c352869f08aa163c41b91f10d420fcc5f986d50a2d163e23884ab0e864f0c2c746d59622060c00782c7095613dc39b84e113ca40aa22ac183001e064c4d382c70306003c25584f70d7629a4270928d08e21b7c58886d50d4a296439b8455106e47c42ac86a1086e18fc1f9851d0836316c2668ed3085640e252ccb11058e060c00784e108e21b7c4f28837069a11524f2c2c70d7629a40c184e1251a1a948f885590d4210dc31f83f3174e465a4d3d77f1621224625584f70a82064c822977f09562f5c9ff92a68b4f2c4439f82d3830604249ba86bb14d2060c16384e1251a12ac36f8b110da61a9434f8549247633942d38661091a1f3c41b91f10d42465c16981490fc62c5a350c6d314b231222d3cd1d251a32221d9c57507651326726943e865f44c40d042c78212000465382c7162204240c18a690da61a94000800f1c9a0b5419784c903262f5c29e8bbd0b4e155441c921725f64df45d845a78a5a583c1f98bb0865f44c40c142d5a2622f22163c183058e2ed400742c78a921b4c3a6818309d229a416382cf8a5e269a163cb110cca4d6c99482c7030613a453485750da61aec35386a30d3e326c0c996b118c232d436e85bb0cae49b43c69211183a222c44991c9238e1d6c572821b0ab218cc213832e858f1a7c3538fd7030613a42a48b1114d2) (q (ReplayFast.packedGroup 6 0x162471e4ca38c3215f4305858107aa3226210838c990f03acad94c758576415262dd5d907b611aa626c3dd0f7130d65ce8b8b0b762e4a619d233244616aa603c00f02112ffe31b95cc97eb47b4a2841eb805607ac1d74bf391b628ec51886c1181d2f7e36d85210d823934245952697a739343814bcd9302466a5e4c69f0d4a27925dcd1411e1e10ac89c4bb5a4a2457a5d3d13320da168c2f79142972b1bc423e89e496d3016c02b84f8913f1b7444f4b178cb254fa58ac6610dde1e72588c05700b613f257ec17f207629a6215903e94cb10ac75b4a638c52338252cd3bd0585289636e926c93cb012c02784d8937726f44dd802c934f1be415786b89347038c9dc484f809e57e238bc84f22e61c5a449c52d25f5213e4d187170a921d344498149109e338c3868a6514c60fcc324851b0e6612fa4d1c9a319721c5c2a48c4d134e1cdc6438463032610e4814939f09ba44424d3cc4d134632e438b854909ee137464385490872118c89f49a3912605244278ce3112f14f40744893909e338c38b85491126225c29e8737197213dc26e8ff0912f213c67187170a92321c4d183f3112d268e4278ce30e2e152434e8cb909ee13747fe4897989a118c21c8ff891271c5c4278ce3112614f465c84dd0a9213dc39b819321b6057c8154893aefe2fd46438717109e338c2a488931972324c6268463087214b48a048938a9212ac08584dd247213dc7e24865826e5002430d0e71e9a126c87b414d8dee0532427c84f189a223492188330e2e1484430484f909e597c5ca84730e2e14846438151168e4a42430c7172342321a427c7171a4e2126292946a8f4f064c8cf47178f4e042438b8ff719c51e9e69493f102111c6632a821d0c72218238bc7171a4e4fc469487a7190e196429b8cb90dca1c9c4588719172a0a7c4328b1527261aec44847198832597c58a8c4d043a180c6194717a7e234a43d38c870a6e32e437287190a66313432c87270e2e22b238cd3f11a521e9c6438537197219643728727115a49443638a6514c646cc38c9153053e18bc31a94b91629207699785930b5d1e9e40e814927e234a44278cb92a0231343d388ad22fa4944424915f1a4d213e69486e50e5222b48be874510931f8ca048b1508322e5240ed3f11a52146ca8385192a5a183c65c86a5189a321c3728fef115a49448af8d270e420d2458a834710ca2e523ebc17d1df51e9e91f8c868e2f1b1c928916d24a21c5ca168b148e2f49448be8717172a1da614f83388e2f2994531953325963442346c2c3093f1ed47a14441879e0ec219fc68f0e250b3e374868c82132124665870d144a288c11a8d05067e110408486250c5e18dc3148cf315fa127c68041099092332c22082351a0a04248cb8149059e1fec57e42cf944628944248ccb088204248cb815702aa487c11a8d0517ba0cfa084c71719f615dc11a8d05067e2124665844108de1acc08482cf17ba2bf2167c8491996110411a8d050d8e0cfc1f9960f19460b3c3d34109846a34144248ccb0d8e1aac35b846f08820cfc1f9960f19461ba4084881d0e6e31d432b839f096e04140858bdf0626075c8ff95d7109e0a7c9288b7d285a1f5c57e4717846a341419f88491996110438b8b7d0fae2bf410e876909061b1cb3a933d17bd1da611a8d05067e110438b8b7d0fae2bf410e81070afe532c5ef86c72ce91c5e11a8d051092332c2209477113646a4852966915f9110611a8d05186a18d42208b7d28ee226c8d486c9053e0cfc4248ccb02121c5c63a83e50ed2289c1a68ca32cd24d5c19c8afd029217fc8d1874d19f649dc1cf88968ed308d46828c350c6a11045be9477113646a45ef88a70eba22843da86c9053e0cfc4248ccb2cea4acc9ab821b15fa05243b48ca30a7a1a74307874d065a467ca298317051e05f40d693511dd91da611a8d05186a18d42208b7d28ee22843e093fa888308d46828c350c6a11040a4876917be0a8c36393568ed3288c5128849199605540ab921f020e08d4682833f29961444bbf4441820e30d411a8d05067e21246658a25144613ec651876917be11042c08bcc8ed308d49738d048883288c5128849199608d4682833f09f6328c61a844125ce2f7a220c2351a0a0cfc220834315fa288c5128849199613ec61a863522be226c10e8c7507ca1da4b358cfa888308d4682833f186a110439b853321b9204e083870d0c320fe47ef4441944628944248ccb046a341419f84fb1946110435587310dde147c67d83f718ea0ed4a6c4441944628944248ccb213a30d408382351a0a042440986d508de120c3638533112633cc23a837d0881224e61a82351a0a457c44d91a9067e5dc457e92b30f4f5dfc5ef46d58e1a46dc28f44fb820e1c3423e853d0de2479c34e42359092332c11a8b7d08321b5457e42358f4e30d415a8849199608d457e83492ca65a4c9c5809f07aa0e2c015822328ad08d644987a7186a59a43e8852b0f4a217445a84fb1a0e1cec68082352ce633ca11ac21d1092332c1f98649050653cc11a81ad011a481c21085b729a1224e4d18afd2cd218b444949a38bf21e9c61a829f1092332c1a49653232633cc0a486270682224e680852b0e7622d427d8d068f4f1e9c31c863115fa594c67947a78f4e2bf44248ccb2ca633cc1be83490c960ff463a88931a0e1cec68084630876) (ReplayFast.packedGroup 6 0x1e643cb878f0f8a33fc193909d214a1d5c2e68e4086370374970400381a6427418d8002a1c7429472086fd21ab15b471d50a58afa15fcacd40039c7207dc02283270f8a1f1c3cb81d90006066c3b38dd925560eec01d820f238238da18dc0d303ee0114175831b21ae3644009801b01b6038c6bf958701fa1df43b383b725ea4aaa84ed09d1be643146af80b1016e34f471c90d52149435e17382eb27123642852d0a51b8202bc2b78687291543561218e1ca18b098c71450a58166569c714509d817e02ec838cdc11a7a41b60b58e1c842f085c34185ea9fcb0d446f94f4b86da38da79ec0b3017e355a769c5bb0b721c5a6edcddb1c3305ec0be8d4a9af719b490a85a69af335ec1a88d7899f71a0c67d42098afe160c10481ee9c0f050c3ac4dd79bae36ea068c00101a21d1a6f1d1311739376e6c681811a9d32e601c85830b02020c072802c81a3378c1a38cb901a2376c7034cfb99f65bba068c0d12e0937fe2bf8583041a07ba6f1ce1b1bb703441a74dd7aabe36da6eac34f04f535de6bb8d889a5f15f42c0965f0719348e6918dc29a5334a41e583c91c9d34a6a1b8e5c9a4736dc2d18dce9a230ff41c64d0f9a1e361424e8e569a1f126c24a8d869a0f38ec24c8e3c9a0b0f141e58e3a99ff3764add8de6997332e49b64cf78afe160ca9c4ce38afe16041d74cb981a2182c20a832c989b377424d8d74989734f46a0849b1a5d310e30586a30e4130d62b4850096f308547f24a5f9a3a373a50bd32516f259a2068cd0526da30d43a080d11886285c521c3df2c9a01ac3dc4a1781a230d46218d050d024db49c6857d0b0257ac6828c350e82301c06886190c161a8c3908415083655b4a149579142e057c9348a4314be38f2521ca431c7212547274a43a852152c52f8e3a942f285c5218dc49887184c3058d050d124db43a08c07188639747268a7f14f6398c672852119d5310e1ed8501028a050c50f4c3581a24db49c68d050c3215f430584570e821a0c3438c0718862c7458586bf23e613a461a8ac89887378c2be8c4b188634640d98b9c9887301c2be8c43171613a41908e5d01f63862621c1b31885312e305841498871afc30c860b23e613a45a48c359cba599c20d445d87be1172589c6cb23e5297e2bf8a5f06fa31545648c4b16921b74a5a4a5f8ae615f42bf8d0f1a3233645c586dd08e60a7ca20921094871aa435a854b1b8e37341ef87b900d6083427f84c1061d27c610c8c4c88bb085c3dc40d1a6da4e3406884571a0a15f4305857f0d46117468087410d0e1c8420a816502da30d44f895511437064c60349f1806e1acc35a85830b024984ac0813700ae051407a802d180e55a404c956d13e237146e084031b9111760688d050d0e15f42c0845d14360e324f8c57d0afe27c250dc6190c16108222ec6190afa182c2bf841f08ba27c679e8c4288bb4db46828741271a034422b857d08ba290c5238cf719ca33642918d431ca2101471e445d9bb6329222bc57d0b0632e2068d36d1a0a15fc3a080d108ba115c50d857f1a464db49c68b130c6634a452f86190afa182c2c1841519ca30d40e98ceb0d9a06cc10e8ddf0a463cf42118c8f06e627c44208590943703442bf936d0c164e34589857d0d461c841a3967d1869117608485bb19fd115e305936d0d46341406887210afe4e3458987410afa160c0b58347186a074c0d98dd31bbe36d41a8854d1baa03ec6ee40d181a2115c2be936d1a0a182c3a08cf70d461c840b5845d19c6372222ec57d148e290c672852119b103462be936d1a0a1d04068938d0b06073c0e9806b042206641a38cca88af15f49b68d050b6e182c309874119ee1a2430c845d084615f4309860b0b6e3414344936d0e8233dc22e84572ad111762be85811886558422e8d351bb2102c6ef445da71a15f45858a47148611746a185231a0d11761188df3081637ea068d36d271a3414309857d0c1615fc2c1806900ce073c2f68d111bfe1a24068846108ba035450d8b0b19ee064c7fd4a1b8afa160403483890b064e3403381cf0afe2c4c68e8f4b06a2286ca178ed3068e375a769c5891da5376e80785890806376a807cd3d081238e26ffc2931a093446034857f0afa019c2f6936d271a34146ff900f1616344406980d71b9e1d048368cf69a23184c3058d109bff01a42bf857d00ce17b49b6938d1a0a184c3058b1d20e234463448d111bfd41c6034857f0afa019c2f6936d1a0a034c06b8dcf0e8241b4084500f80d215fc2be80670bda4db4682900f01a6035c6e78741001e41b6034857f0afa019c2f695d92b09403e35f80690afe15f403385ed26da4e3468286130c161a246ff846108ba344456491f3160134462be858300ce03440e78d109947328cab44ffb9a6636e41188db49fbf0f7c3dc4fd78ad652ba7a5cdd30b1237ca261c57f0b02130c1d84a5f94be16ec53d4f3da8863152769c2311a792c4e58e85bb1625351e1ea95689a5329842dd8a7e9a4f1aa435a830d04ba518268ed5731b6934466f182311a8d341e6728cd88ffb186430587fc99cb160c2c08ce49a0b00043a54d018c161a8c0b5872099f715f42bf806900ce17aa679c57f0b024912672d54524d1338e0c98cf6943f287c6e74ce18d521ad4131825f0615332e6f88dbc997715f42c1823f1973083c0e74ca79b9e56bc6dc4ca59bbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3604a8e090afa160c15a82bb1bb2387412481d28013000c6c880dd0086035c71c80951c1204a407b80310afa160c05e800701fa0ad415d8dd921ca55ac0e98df31c824aac004400781ba010c71c80951c1204a4018857f0b021de43be87810ece0edc95583bb1c6e0ec4255810d05ce0bac6ff8de68007035c71c80951c1204a4018804b024e04dc3be8003000e357c02087610ede00346ec82bb2b6a03f46d480db03b601f62c18581006e1152006c0d71c72000c0188127012a382409480071abe01043b0876f026e1df402585830b0200ec00682b501fa036c06f802d1b5201f40edcd3d072e57f2006c09501ee43946f980411c1204a4018857d0b0655ac0e98e41001308b46f7400781ae38e400181370efa049c02580951c1204a4018857d0b06085c6f980071bb200ec6438da901be03f415a82e52ad6074c70e8de71c8208b412480091a7a1dbc0ed4007826e1df410b8df301ae38e4001812700960254704812900620aecada80fd1b52001c0068c870ec200dc3c78d3d046206d210bc04b012a382409480f721ca376415d95b501fa36a406d8c8700be338408a4003812a382406180b71be6357c0018216826f035c0f98136842f097c6f3413781ae38e409380951c1204a401886130c161d9c0238045008238dc6f38d5f026e0f441e98e3b1c82097c37e8df30d1219a438b41378062035c71c8127012a38240948767008e338c71b4127876e0f1c1dd84c31c75035e04a8e09025203dc01886b50d46049c06b8da901be04dc15a82e101fa43943be8df305da357c02080b50ece0d446e080d50ade06640a18135042d0bb604a80f70d6a1a8c09b82e121ca37cc16f8e090afa160c06583511b8215bc0cc834300d6073a09bc0951c1204dc6e08fe5218a357c09b8dc101ae05f46d44137812a382406a81370006379c1048d27026a0ba62b78198826f0ba46ec80d71b52037c04a8e09025204dc07e877d0ee637cc8368d3d0462076a174c0d71b52037c04a8e09025204dc07e877d0ee603dc2be858321ca074c6f9822d03b634f41248e1c83b701dc05d8090826f035c6d480951c12049c09480f7006215f42bf85830b020aec6ec8e1d21ca0744ab581d3049237cc0378e41045a34f405d95930ee251f417440d79c3a035c04a8e0906a238a46f9825d0006379a093c57d0afe07c410282011c8237cc34283dd0bd5025609380951c7a1264ad28e3a824f02542b48d0681af057c6e040d3a8ca035a04ac031026e379c02281f301a637cc0fa80951b82049c71c82ed03b6523c116836d1c3a34f430c860b083605940628da901af05f46af409581a637cc06b81f30ede186430580951a7a05746808e3d083649a424c90d504cd0256046836d072e02521b6c57d0b0608b411894551bb1034e1de80d306da3702069d0c51abe38a4069817d1b22581c6d443bda18a357c70e81651b5205ac0be8dc0872f403c71e436d9c3a34f406b81f30ede057c6d48e3d201e57820f9ce39017a030483841db876e076a06bc0d7026f33dc17c8e2881af035c69e80371bce04dc6c8811f03e600c4022836d0ec203dc35986b51c52034c6f980bf016a37046af804900f60574ac4436d8afe16041db81db13e239041df82e9875e38da10bc3b70d521ad4357857f0d460ba471d40d79bce04dc6c8811f03e6011401886a90d6a1abc2bf86a3042e035c0368145028238ec6e080b90ec20ba61de95711e95085e03480af0ec2076c06580d5042d076e2be857f06d9035e6f381371b22047c0f980450062076c6f980d71c7d076e09b8d9101a638a209bc13705d237ca09bc13703b6379c02280310c26186c2bf858104fa07d413a811500420e5c2288069018e032c1d78dc11c7238dc093957c88a304dc0ed861b0c2609f413a95f102290e5e05780ac86db575495542ed8afa15fc33386690bce3902174c1372e46076e0ed82fb1c5108be26583b483e707d40fc8df3214a39020edc2e71bce01143cc878300621aa435a86af0afe1a8c6c88313023e037408684ab01a637cc0fa8e3f03e6035c03480af06da1d8471b83972871035e0ed80d7042f357c0bf8dc083e7047c06e810d09561aa435a86af0afe1a8c036814506da38eca268e3683b7035c6e0817b261a36a206bc1990ac2159471d8e39078e38ba069d5a702fe370471f814101a6159c0cc4009808a07e43b040038006047409681311b8238ec2b687588007427400180d703ee01142be858303b6115ca10822d1a7a00bc3b087570ede1e5c0ec80090121076e0228dd92b16066c996400380060b9c17589a31b21035e2be857f076e085c1db8e412556341406b86870ad211aa001c0031b820c5487287c505d6364417682e91afe376415d819b0d6a1a8c17081292b0e07dc0eb80450ae6427418e85bd0ec21d943ab81f30f1e201c3cb822d19fe076c67d86331c82168c2dc85871c6e1e4c1e783d11c7238ec2a8845116fa208422984710002126411787e68f2715fc2c083b1099638fa2dec57d0afe0edc2de82171c8116f61db8d05077e130e2618e3680070c5487287c505d636446bf8dd90576066c094958703ee075c02280d321ae004c00d80db026a066487180fd0ef21df43cb879303b633fc84e80030ece46d42de8e40a1cb1ad43518cbb05be56423e2cd7f0252561c0fb81d7008a37640cd82bb03b2) (q (ReplayFast.packedGroup 6 0x2f9209bc0b300f6574c6b540db809a082493f8d2680f701ec932807481af15fc2c0827880f30f7403c409586be0e8203acf3d28ca01d2028c57d0afe0252001c0032cce0142069c57d0b063794a108dd081a358143b040938afa15fc2e385bf146501f602580d680a3000c2be85812bd6000c6a3805080eb02fc05c8d3680a301d4001956d1a52130c22084f108aa16f403e8d651aa2034c097803303fe01444048d63098603442be85812ad201a41e6838d07fa114c22686670532161a03ec075000600f42be860b0b06160403e812f2b3204846ca80e3009600b4684838c80fb16f403a818d0ae615c400184c3088213c40688455012634a401e86a90d66036c03e8dd103fe080c0268cf71ba63394ab482ff00d20f3414c84d5042d01f600184c3088204dc0208075031a15c43b0876f02fe01f46d38d8b0e6e0bec1a7407d85c601f4b038d3b1c5a580471942e38006130c22086b50d46364c6cb96011a6205940b082e32b0255a209bc033077a04dc0b08d9e8b7b01d427880931ada036c6d9817f1b36581c71a45878cd2355c2158df48ae701d4ab68c06808b011c0228de8845f08bc72344f1800618642be860b0b020e34a32842081534fc43a240938006130c22080930151130e0379568888318642be85830b02073c9b9838c815302a403a8455098634a4ab68003088235b46b28d591aa2081437e803301a613c46ad81631a99034e02380d31ac113c641084ab2bba3862220c0a9000618642be860b0b02036c2208da502da3222220c0a9000618642be860b0b021102261c12f025a383a220c161191104de019802f1a69036e0be8074815301d469480030c3215f430585830152566421093732ad2016c03781cf098601040be84f101b636bc09b8d7081b70ef430580030152342401e921f01b61864210807508aa0594220953b1af913c6ac681651b45130e6b28d670932352222ac0c12b6111063b08dd11c3609746f843bd806200cc6ba40938126000a176ce5d1c06392a10bc73f0a8d08466fb83511c1501d6001809300e9082e2b786870e99066e03d808302ed01d60cd80750006359c1058d49042e15b424c8d648417351c220419b80ea000c2be85811a9e57ac6a38dcf042236d40ff8033009200f42bf85831b8a0f241de96671b8e066c6dc8ca705da030c22a87912c723634071921f00f63fec261820b2b2d130e6db9423056a47a222ac0c3100e3724b338dc70afa16042a58d1108a5066e6e2819b017a34cc03d9264833708446da825f1b6e066c1de96671b8e00246e78dc5079207fc0198049007a160c2c084551a6601ec01680e31b1a0494ae282e705d636ec09e972288ab36dc0228d9d1b9e37141e48db503fe00cc2be858100ee11543b0876f2bea0e3222ad6671b8e04c40928dbb1b1a47a41668dbc88a3098c6df43bdacce37246b984991b8d0bb66dd8dcf0dfa0bb2108cdcf042236ec1028d471b8a0f242be85830b02599c6e381310dfa0bb4a1084571a6608b41c684cd017a0ff46e18047110d0bb6309860b194e1a2438b42119a8e15f42c18211039e034630c93730151024ea328ca280eb000c2bf807523c6024cab483d501a2159c10b8002812715fc8f18dc308560bb203ac0030afa01d404984cd1b85024e0018d470006034c049816b1c3d01d6001807505da351c1de844182ce024a1decd471b06599c72784991ca10ede09a819880f315f42bf807885db351c6e240798d0a4b6203ac0751b9201d403c8002845f395c2578d9680f310dc03c8092842f4284ab4407982d6389a03ac4370776000c03c8075012605740b38d712ad204de1eb84991b59024e30c857d0c16160464440759b3a04dc05b84370c3215f43058581084234cc1c480750812024c1eb87751b8e20242a5844c826f05946de407980f214bc03c854b0d6618640a4851d0afa160c09b8c6718de4e346978acd169a074c0d996671bb904de2908078815315f42c0838c80f315f42c08d11077602dc03c844d10061ddc05441278c5e1b1491a40d38afa1332068ce530856392203ec04b01d601f2001c003026e157c71f4003800604dc2b18e3e800738ec10b8dc11c7a04dc2a480031afe15fc2c08e390ae20f1c06080d11b5200240b08d5f1a7a403cafe87751012113421581271c6e08bc6c840d1842e37040698149026e085c2b88dc11c72030471d83c7025e38f42a480031afe34f40ba900f00ee024c09387710eea36447148791103e202409980e323d2577408a83070e6e114c15a82d7095633fc06893c727de13c210bc1370ace38fa0edc151185504de0018d7f026e038c09981db05da0e5c01c8e3d19ca085a1cbc6a90d660db6025804f09a90bb60ed8e3f098204de6c881371c7a000c6bf86190d66056c28e800d8c32182c351800c842f00e4305921f02061ff420a826683e7512c67e852119bd037e06f810883b7000c6bf95dd1b22076c934815b026d076e0018d7f1c7a186430586a303b63704006c16702d200320edc0031afe57740938d90826f049c6e0400d88460032094c0492791049e0018d7f02f605fc6d480091abd037e2be857f2aed035e071921e812b1a042f3400d8e42099a004c0491971001e2bf85810881000e00180951c1203dc10081fd1be643946ec400381ae025470481290006364406e80091a7a003407e81f3000d) (ReplayFast.packedGroup 6 0x14e495e84fd0762003c72695b7083a107c4bc8973175a264a20fc037007a107a265c6f12891130eadb9131083a24fc20fc52d29ce44a200ac01500f7000451189c100f6017c02e80630a921404235807b0e2e110c2a4805f00ba107c39b81990326410220fc039007a440c888849b1ea901ee958873b0e7e23b45398a230c6e50b436388a112921d0c4b1807b14a227046208a01144e278437484dd07bb0e7c8fb40158d820054958873b0e7e003c72683dd0aca14bc89888c722a622943ad841f127e46844a1441f8c7e14bc01b803d118e250c8a98637114a31043ad894b07e6256420f43dd8e7e3934007805f00c6140439d92b1007600f4030834d00f6130c31f83dd14ae132ca498a3f0bda4382265c05f00c2132a261ce4d001e017c0318501007600f403084c314ae269436e926d147e18eca4984cb866a0d2c9cb89328987003c360852f09864e8c98f88ca8987003c2978e4d114a1d6c2aa818d16590f7602e834d0e7e39349588665002200ec01e863f0986166c05683dc898714bc01b803d0986527c452875b2de6154a1eec63f006e00f4340868316fe107a03dc34d00ba0044a3a81ed0d065b7200ac6c100be017401b803d00c2018c03d913112ba5dfc1a686f3000214040078e4d09960b8c5338015132e0f74322914f17a24714353841f24ba474200ac0130022005400b92f71375132e898895d00c2018c2f88a3528ea4384525407ba6ea017401b8017007a0184031854900f6209c4509447099617bc2f8858505c616f48a7933d238a2824239888d0a4214144d283e31741132e03d88a1288e21c402f80630a9214042748039007a132c2e38f6d225a12748a34565a26225aa265c54900ba00dc01d803d00c616f4a3a84cb0c4a18ac2cd898b08d61072265c4e9006e00ec26582e314622fcc2df864f0446192c62c866c899701840318a57147e1b748ed83dd0892269203dc05f00c615242808845099601ec2b285c70b0e16f6898895505c625aa2c3c5490ae71c3c3a6456589d215243a6854900be0174030806305c617c40cc8193208d132e36e85bf242101ee27486c100f6132c2db85c728ea28c41718a5689970d34bbf806100c646fc3838315099617bc88d44cb80c2018ca3a914f03da17c418482e30996279a03dc06100c60d34bbf84e90d8218a4297949f00f622943ad8553089215948df8707062a26dca3a914f03da43d42f8830917a2132c32289788acb018403185b70b8e51d451883dd132513c615482c6898718bc31b88da88ab25bc8988a7a88a31afc3c6444d8aea217c3cf92cc8883149c365930487bb00ec01e86450bde166a1e7c9d3139e26b41fe803d08ce17ac4ec843b22150f3637c810705520eaa1d0c37d22ed0b8e368929284f70d1c10442178faa59a210ac349026d082e14f8cf48413041c1548c20826f088c32595948253013402586b70d560c4a06dc04d0092188430a827a817757f421591f4815f0f3487d407b8a5e1c4203cd12508564482003c0750006001c03c8d8d02ce365c24e8d6e80f3001c03c807502ce05b46de4079800e01d4001807902ba35cc24e8dc880f3001c03a86b30d6a03d403d80bb0d661ad407a8137000e00dc05786191a02147410480b7016a04a42b583db041601e406d8215030236ba10ac00306e615fc0f982670ffa487c0278d77093a000a105c1811b410826001807b1a9212746b341379a1e000a094c1811b5502ee6ed8d9c80f700dc2c185810251001e03d80bb026e001c6fc8003092a37ea003c21700f602c403a80af000e002c2288d4e800f0b8c03c8137042a001c10b80751a4e08241e7820b088236ea105cd27041201e43518215000e182c1ee83a1041605a439044418afe371c6e78d230dfa2fc21eec457271a082a1e7cd270412375c1e78758842b1aa4359821509a90f3e693820900f201b409d957121ca001c1d083cf0006365424d8d6e879f0f3c001857d189a126c7268d892b06162465643cf9c1e0bac6f543a1800615f42bf8c4d074239141e78e5c8743000c24d8e4d2b062f1a171c2e3026f0e8403d80bd00ea37140a18217026d0f3e2c48be4874302bc10b948307b6085c03d80bb00ea02bc6dc868708d5085e03d8075042e0e842b5855d1b990e8605e80750ada371210bc07b017a01d435486b3042e135426980d70ace371210bc07b017602c403a8003042e0b8c1e783dd074212546cb43dd800615fc6e38d651bf2159403c825f1b32395c722840b182d0f3e0018373077b18643058422874302ec0588075000615f42bf856f1a9e36e46e1807904be12bc6918c1706fa32a2171c07b017a393c00184951ca1085e2bf8581076908561e7957080f701ec00180751a660dcc6a28217042a1584625421780060dcc0a18c4a842b01d46998137815e066203dcd4500ea34cc09d80af0006350c24a92c11a8101d603d80b900ea02cc69682631a7501ee060807b00ea11541318e2c80f701d4059807b026e09746ae4137816601ec09b80d71ac2000c03a80791ada160c2be94211aa216246a985a3042e08542c1857d2842184c30d86b50d461a1c4268b79286a4e3413d834d0e89085e6b28d6d0afa15fc6ac86fd1a1504de059807b01ae3584001807500f235b42c1857d284235442c48037015e15fc1ed81371a96036c6a985a3146649fc6938d5905d6))) (q (ReplayFast.packedGroup 6 0x85642287c10dc20c6484082ef0b6e32da104c34d067906e61f28653085d060eb348321290104de1258251034a074203cc00f08b64dca031d0131d9210ac8084061804a0fd4684955b0845017e36693de80a701e4780403d8c66113201dc409211d00e626d915c802f4a1439540158ca219b2008c651244d003e00b800f0022005401bc6bd2816461200bc011002a003c5318037001e004400a86bd0db600ec01e88e7002e00e446d859b292616dc2ec88c111c60c843809509111100e6007801103ba005200bc03711ce004400a863b0c7e005c46587550b6e16ec47194752262231a01bc00f00221c3c39192b10e89005e3af88da802b003c00886c7002a23b48c2889b12be270200ac0110d8e4ac438b86290e264ac438b94b7001d004e8aa93c68023004c00b8015002e0044009803900a60b8c007803700762474460890304464ac4326824f124e09f4a534039802e0b8c0098011001e08241a288cb11b63d140dc88c7062a13c200bc017001d004e007801314e600e401b85651e3a24cca0282a9115a22d4163917d0eba0c543f1835502922e9200bc011134a1c8c3a392c50e89004e0088063002e018402f8013056a0cd40d98039007600f41908780802f004c4ce80171402087414f83390f961f4c38b92c5105608d447989c08027004c4ce965f1259005e3248037007a005a009c6bf001e1b6c09b89031e8a24fc1548729058e22bc18a88450e0215e400941378c6615d410e8137001e192436d8037007a1ca421188b107c621a432c8906826f003c10a8183058e0c5409b42159e8a0a6c15483390a5622d458b89428373003c7a286bf0db604dc0c1829b0d5a3d0c4ae88450e822f4a09bc6bf001e1b6c3949685115e211438087030af216dc7269475258a292a031c2e30022262c031965f1239018e1718a3b00a73c74007401787e6108a009c5b728ea264a008c01100260b8c00b85bd1475005e009800f006e00ec00b896300a623b411192b10e2e04dc325824f068a194413e929d1259014e00b801306fa018402f8333007600f40298685125a06cc8274053807200ec02940178026003c00b913118ca257200bc37d00c2017c0098333007a018c9588017118e0c743a085011c9a42ea00bc06100be004c19980390076005c029c34705b5005e1be806100be0ccc01b803b007a018c00b88ff063a413c74387410462301c2808e4d083d005e01d803d036617b4827401385c6003c009827b00a6085400b888d104e203c414928908e61b0400786db0aea0df431893e31862162c248887f0b6e0ae40dc42159e3a244a0dcd4751241014e1718a3b125a28049f181b3002b0854476401385c6003c02f803d00c6085413d8013180e140429680151c9a44a41be80179e3a247200ac03b007a28ec476892d06fa06cc82e401384f6085402f806305c6004c00b80150a6e045c27e966b03721d04029405d861a0974187405387fa0174031846700a506e603182e300be13f41fe805d0e82119c0dc806100c6017417a878d093613841e742f5947623b449687cb0e2d06e601c8037007a39bc7b38f6080a700e401b80530372102c24a8e6c8373018c00b83ad00ba00e401e80611ebe3d7478b84af079d014e01b803d093a1264749840922450056171801500be018419a8053007200ec01e90651ede44bc867837d05762472029c037007a014c24e8e95225610243c74053807200dc01e8f63081639c200ac039007a0052008c039007a29cc2b0801109c2279c17a8015802a125424c8f62802b00e401e8f6f093644ba008c7830ee629cc36083fd001e014c0098011002e00545048473111a149c0dc8827105628fc40788b3094655045338a452ac624cc52b82b927d100562b084c1007a005420584090f1e44ac2b191228f1f15a42af9124802b158402f80630f0629cc360878f0f1a13f400a82f50c3243f41e6834a8f1f003c36d803b007a4ac453395411a3622bc51f88450c8e4dbc37f478d806e00f48a291290ac6539a2b0c00f14e61b6c6038e4d0a5a158220fc52d083e1a1c84d4561a722003a260c00f0e461d1c5398039006e00f426084e113ce0bd4738849b1d290bd60078a730db614dc4e28a090cb20bd2260c05f00c629cc3608037007a13047498e9524ce13f429b8a088983017c0318039006e1304293849d141239b4738853709f9130602f805d006e00440318e9b1d3213f42b0855d097a13044e280ad1ce62bf473447838aca29ca3c0cf33209e1274828477380be018c3c087730a021e0a3b9c03b007a1dcc3c1c03900761e0c2058f370936418a3c1c039007600f482d8f348f0300e401b803b007a39ac73d849d1cf91dde02193188eeb45c48c78b168ee71dcc82e9065080a15748304773807600f4205840920be157482c475fa56228d2388c1811f11082610496908d0b17b4496831712c517b618e832111fd17ae7e88ecd1f01161e0c990268987553428344558ebe23ca1d8c62924bd09fe81a827f1e5d003e000800f08aa017c03185010e8e29ec02f8039007a018413d8939066a01ee1908f3e802b017c03184fd23fa1402007c01500be018c03d83b100021404726800f007200f47b5912b093a4512007c0130022056402e8037007a018c29c92bd001e393426143b1802600440ac805f00ba00dc00b803d00c65dfc1a68a27267a) (q (ReplayFast.packedGroup 6 0x72e2398cec80fb01f44708637005e00cca1688a30f4a087411b407d806600c40e5891f0d920a7c52c807c839722e45178343039522e631792cb254225e20e5c8b9006624e40e589910a66415203ec6c9006a000c38a87130b4e18d452489911fc201f24bcc033006a1b142c8407d8a5227e2007c00f00f925ce0078ce489f7003c27d496f801e344a409c00f1025213e007884e92d7003c5e64877801e21da1c1c00f0705258e007898092bb003c4f644bf801e12fa4acc00f15fd2256007889492ab003cb7f494b801e46224a4c00f2e31250e0078fe29283003cb4d493f801e4a6249cc00f2a6524ce0079636925b003cb164927801e5512490c00f284d247600792dc9227003c96d436f801e0dba483c00f24552416007921e9207003c8e6402d801e00b2038c00f00e100ee481803b212e1014848403b881600ea481ce851d06100c74045f78e1617da47fc2cf11ef488c97148ed8d661aac35886a518c523a62fc85ff26c9239e241847d0769238e9b185a691b7068c1209421279a18ecb2348cb8a922f7a095c72302550d160a08344918f04ec3ac48c18d8a41a2370c6bf25190bc637082f0910f1b1c58f41b9887606e21b5c61506d5217e2c189a690af1b0447b484d8c624e023c0c6bf0f0120a608391bc8bdb047c2f6409587720252265c53d0995209e31d93e4903f0ac46164809820e215a401c10729950b7608382dc85bf041c16f46d7820e1b5a3fdc53d17291f9e083946c8fab041c98347c5804629b234cc6450d311e4e31d8e7e8f231afc842478f8d7e30da3c6c62d29e51e0e68f908a8f031b6cb424773ab3a000a3afc52f26f51a163158b188bdb037407e45bda4a245f414f918b28ed165637282d281df0c4c18580ef2d5d119e0c98182883f05f475b43f58dea1e72198c5210a5e283218cc05500320d2405040398072272451680570092016c53f83f5150e14042978e4d06621dcc18c8f0a87eb00e44e48a2d07ea29bc2218331083e14b44d5441f883e0fcc23386490b290fd601c841f0c7a0fd44d583f308ce1656507961902ca551a1fac039139216f45164039980e0fd401c841f003e016c2ca84430bda0fcc23396190ebe1e043c186850716106c297863f14d51a1602486848f07301c1fa8595083e00e422185ed08ce0fcc00f805b0a9e48fc45692510f0618fca0f478394d64e0c51b47818ee6153c356475f829205749c58a0f0c7e29ac51b928311d11ab6027804900963a942158f828bdb301c1fa85950bda1ab43af8773809e01240258a651f751d7e221875f13311ab62f68c0707ea165422189990d5a1d7e2a7875f0a5e26a23afc05700aa013c02480590c7a10540cc8335120a268419080628d5b015c02a8049063206640c98ed48d0b0c6476a459580b600e400f86ad07120fd43428c07066248fc459875b0b2a12548b1459580ae01540258fb102fe1652356c68507ea0cc401c841f003e012c02d83f32c321ab424e838b083a3ec40ae817f20611ab620f83f32c32007c02d9167009e0124025816102ba3c640bf8e9c8d0b00e400f804900b61a141c58efc8d0b107c02483f51e12151423e833106e61a148cb841d02c2127475046858092301c1fa8f090a8a17b432c841f247e22c445987ff0eb610c430283e32c321a140a491a68d0b013c23e804b12821be426a84db22c517b660383f50b7b10e429683308b2b066481845658d3e1a9426a43318092012c19843f58072301c00f805b136a0fd44e3846712ea0e24296805700aa16540cc85648b2b0df44da45658092012c81a8eff02fe3eca2b0ce79207e101481a4467883e007c02d83f30c92507a1fac3f5115a49444cd43f5809e46e491989b9229e2512198cfc11e0e0c6602b8055009e0fd201cc039063218d4603853106610fd60cc8afc866328ac38d43198072107c18c897507e658649c581490ff6233218ccc07007214bc02b80550332013c0248193207629a476a42ef80ae01541fa4039980e00e4248857d083e271c02b8055009e01240cc819308b6409c2a283cd069d00e601c89c314ee24c4368923f115a45f4b34939311e100e6603841f009e012c01c89092b56092427289af08fa135437c8f451289092636d82d91112457201ccc07162e22bc42287c10db6107c02b804f0096016412489350d86119c23e803909aa1be437a896d0662296c18c9081053a1c0c17785a32182152c861446780ae013c024805b0a8a27a427f84e52c1509266038249083d0fd61fa84670332116a124cb17115e211436d82490b6e4842124d5470c861b4400e801f00b2016c98a9641070e07341248a0e89e3481cb2981cc8923190c20a443d825e04b438140a587ca10f40528430883f01240258543083e12444f989b30946116c91f88ad245e13c475c817b2e8113c6027804b02fe13067de842b1f85128e02b80550331119e024804b08cd124602b8055033212444d8819308b512460c985212091119e2a78f0902fe3f0a22dc04f0092410476b842b207911362a59040883f150c5168a15139214841fac04f00922ee21e7c3050d710b8608382e0868b50bc0cc433d818e002a068c02f01a10bd609f8bca85c7064ca0a93c6849f5254a46841d049e1654b1942c78db61b8c66e42b98172578213dc6270dbe139491642518dbe139482642358ca621743ff843b18ed) (ReplayFast.packedGroup 6 0x10ec56a40878456021c13a40b5816a3b42524c5ef162a01c251fc3470e9928ee0bf8f789473171c2dc8b0e946b08c40a64a3182fe3f2a517c17f1e3528ae0bf8f148113022413a4a2392fe31b250ac7370e8d0f3e1e7811494130c1c08a42c38dca0b0a465c47311950fbe23983ee94031c5c2248443181527fe7658fcf03023dfa2f5cf751fa205fc75f44bb8bd605f40bd8eae879f12ec1e7471193f21c440bd8eb893f33f643888ed6904714844114971863a25c24f8c351214517ee2fd8bf8867f087431b833f067120860a8924323524e6c8ac43cb8796081437e882093db06940e649e78106022413b43ad818e5b8c1d649e1a4f205445a34595853e1b242ca49df88e61e46360879093b35174334859093a748741aa8121025e12ca388c17d0e21273e75d8fcd02fe3dc24e2c4710dda4eea4e0c1051f0e05ec0bf8ec4937f40c42058e76935b10e456948df8892237a4cdc04b009a0c224cbc8330aa90ece32983b29047054441191909327069c0e9498b8d961b3c5c548f98d96163246fc43b159d23767be817f1d8d1eee2c483c50bad1e6613592d70c450b8e3648ae6829b23e4585814d15ee1e6458293c7115a48bc3dd8adf11ba2c2417190cd15d5237647c8b0b029a2bdc3cc8b0511b34f1c4569251288d1e6658388f91616053457b899b115a1e644cb8b088f3318f447c8b0b029a2bdc4cd88b50eba064c1aa8321082a2a5223dc6db27b505360a68a9511f22c2c78e8b06829b11ec0a687411611053623d814d11f20d3c58382a90cbe041c58588df1fee2bac3868799157e209c1f98bc5097d1e6635e88f9161618d48b0923511362c0c8aa8ca124a62b7a23dcb0508f622bc3cc8adf160e211447c8b0b1e8a2aac58289931e451e66582847b115e211447c8b0b0f32136c58386db1e8a1b0455589930dfd1e6647c8b0b160e3d1455586f9160a11ec45887ff0f322bac29b95012a2a2afc1c881b915a11e66582847b115a48bc0a8974115a111ee47c93c716150aee829909f05763d1a0a6c14d1612262c47c8b0b0f321b1c58386db08f51e660a68b090f3214a4575479991f22c2c0a68b090f32237c8bd81492a0e2b7c92988ad24a21b1c2998713157e25649ee483b82a220ea3ccc14d11f21d1a23dc68d06ee1954601908916060a6cb56414d93160b9c47c8b0b11b223740a68347152a0a7c7fb8aeb135a2b7c3728f430e521d0c90088b1115a1ffc8be9409067205240a7814b0bfe181410f91a315a22c0c167839f2a4a07e40ec84350f3206043a8847b096d26b647c8b0b029a26b47fb8aeb0e12262c46f853708fa250438e885e935b23e4585814d068e2a5457b819305b21f644d6414d91f22c2c0a68abf160e597c78e8a94829b23e45858b070db6053457588f926d22c2a0a6c9bf1316310c58388f916161d045828f1d2a822a5445782a9082a0f34422860915be06dc79183150b7e0b740a68b02937f2c1c47c8b0b15ee3934296877515a126de15581ce91f323e49f88af6935b0d541908b06934f20d48d0499d908a25e247ccb07133a23e4bbf499da2622aaa47ccb07134e064c47c8aeb0a7a2b7c5689371133a20d458292510e7645a458448f991f22c1a4d3cb070a5e2c2439d8b050a422bac4ce8ad0934b5204a04499d8886064c39787330a7a2b7c2728559107220dc2008f51091a2c0a4c5c98b1555266ea028b06932f4944a2847bb83261eec3af8b088f771eec4cb834715291eee2a48723132e1eec54a49978dca1ca4457884527b22c1a409c3f71025264e2db85bf28ea2c0a44ec557113a1c6a4c5d131160d0b8e4c582e308fa14b455f91972cbe052454a899191ee4f1a4c5c44315a12606b0e964a92f31b045e947ed8d7e1fb4422858d0e0206b418a82dc86b739341ad480190024be249ccf4f0576415a495c62b089219ca421ced3108652a21ffc651043a0a0cae582bf28be21b41ff491f8d9e0a7c448479d8f3a294a47bd17f2811238636586cf170d0da61b4838a917347ac8dc45fb8bfa17ec5c441a3809a068c4a048478f6e1ca4395882b27f91f3e15482dc8f6f22cc3e9872b0bfe1ca434a919086771a6c19d42bf843a194414182bf2db102be057929b1962133a07bc0f7062a0b7a3c8c4e923a9112e08082e080ff01fc05041e583ca178422546cda46215c2346c727115a45f492887150d1e4632019c0330d1a23ac31b807d0d8e48d453c80330e1e1cfca55468d80fa00cc00086e30d1a45944ff468d8caa1b8c45c8727147222b48be92510b7a45bc4958149276e541c2db89bf0b22277a019c07d14e21a34475873d14f21954019821d0e821c5cae5879f0f191a3639e8a790dc61cf453c841912561b3c0198031053e1a322c8c8f72a490b0e08592370e590af60739700846f00cc01888bf11b21b3414f88470b2101f603e8a55006608dc52e82bd123e105420c863d11c2292410e878d0ca20afa15ec23714ba3c745274237846e247c16182bc846f01f452a82372a8e28bc01984190e7623845248a4f05061e4215ec07d14aa08dcaa38a2f006600c414f82bd0f6e4a242c886270f9d08de03e8a55006600c41a38349123e238414f821d046e297416182bd0f6e1e943c687cf8e762922161c321149d08de10e829f005e00cc01896690fa21f3c3d287b5046e0b0c345945a8b2300cc01a86cd0b21)))) (q (q (ReplayFast.packedGroup 6 0x316c8154ca38c1e18543444c8981aa002a643cefb1fea06047d74a658a5e14b44d448dd8c7e237211ec23d14ca3df230bc6110c2e1a2211ec17b1f5d033e0be817b1d5901fe067823d00fd31de0dd81aa98e74eb47f84c5b9fe205f477b48619df63ebc0bf902e8b1f163c4304afba1fa43e424c8f4e91bf2af446f8afa8b1f163c24a84991e9131667ab9104989f400c81c4c41a19e452437e91448bb71b1c620454b8bb650ac803854b201130de0349302980730dc601854b0a9a40a2626c1072991210e157830e8c9f193c4214c4b82fe3baa621c6a52e05310636d84e9212930ee27486c1094917ae31b85ea986f300c888854f205530b60f4827481b3026c06c4c258d7e2fc2610c6c317e130166298f451761300e88b91130aa240b25fac61104e92fc636d94e90e0111362268bf097cb2f945fa47758a5a13a43ba42c18c6e0b025fec22928f52fe68be9251067d2fd687b90210aa243c25f8cbf120912fce036927c97cb2f942a6854f21dd1eee0ff87ba97e345042a89144889b2fc4226904497e315342a7913e97cb407c2a5901c94b319dc52c4bdf8006102c2018d3e97a714842968c2897a3000c1b9809f077917ee29084730bf5253e7e3894f1ffd296633e8622856729a415980eb14b12eb61ef83db0d11077e138865f03d2077c9954b4780060f141dc8e4a95bb16f43ed919e952b0c741908b22931328641be898894bf195423b4a3f8a56587a50fc1930e690a46148829300e10a5614a829700e127e60c982d9248d06a614f81a8913b18d429884391139264e0c9852f0aaa1d6c9fb48e3984a0df466848dda91a1a2245ccbf511e511a623491950e291f5e21c94168e6b0c5c45c46af891620ca2f5c62f029917a62978adc84b7158457f40898bd6022433383490bd1032606492d304b5142e28584208c371f5c7fa45f78486402a2f5c6670e9917a62f495d924e61402285c3f122cd099612c82650c45130e8248fc702fe3c3a1d2c7ef07490c0e1818ecf1f0606047e9430386063b040bf8f76860705f40bd8eb0857b1c4446e89f8835305442614089abb20224333857f0afa179ca4181a918b60c0c2858e3483530224359857d0d52199c51f86a30d5e1d341a4899301f65764a41874b00060dcc2bf85e70e6e27940d4816514be142c50f41a9abb2000c1b9866703520f6c23685010ffa04e409f86b4835315fc333857d0bce2d1a044c667057a1c3423e8a3f0e961bc4b0787fb095214f4aec861501d24b4c5d681550bee06a404442bda742199c3a582bd0de21c2c5d6874d0e3e17ac333874d0e3e1d2c4719348879f258c18642bd8cce1d2c378870b147e1cdc39a8bad0e9a03ec15e871f2c4e05c41e794650c350f3e378870b02720f3a471d5d90e164c5c3998a9509750f3ea4c83ce81331944471406181320182077c6b701dd02ee1dd80ba88a31b742284bcd9de6408a5d0c27d17410fbe29083ee8e230524388483b8a4a20ea1ffc62b07fd2e9e37496d4816b02fc05a4a8187e22a0209ac1350eb113ee3fd84fa8c8f167c5d3440f8c56103a15bc6d1056d093e323824e81a302e406840bb817a02ea105c6c9041512fe38684be912b1c3444a49f3808e01047814331866228a429489f297970f441d74bad8e3a1d325bfcb7f097d2e968988ab49743185431092ce968f394c6fe86691ccd2bfe57f8b46937f483490980148ac326fc2b044099d12102420590b8972b18243088272961754dc9ae830a937f2c2c4df4b89a106440433490f29707100c2048e9096fb528c3374b798c4e18b40a64b1f963e41225a3d59f187d273e4e7904a947328e40a644c388e6130a596d00d1e523e62585c409080639d2243c511090d28eeaee84ba8483090479c49c193822c2c0be8a3a96173b0c0bd8eb294af2c2c0b849c19f0a3b440c08fd4883f295c4e0841f1f0d2c7e7ff817b1f8d28c63248420939f28c4788461b939e27e2044c08904ea08a44a0408984ea022430d94708a3f4b4c28f49b78c16186420d490585be26dc16d46b58d6a1acc4824b19925a0b7a1ebc3d72e252c2ea3284ba961301a403284fc960f4fc427b4a5793823dea3c1d695056509163c190b28477091411d424794ae407211ec23d048e188a582cc0518e6301421d8c2e93e327c480e4b03a85e200cb9e4aff8b8e16fc61d438987ae0e22383c31717751c16382868b0e0d2bde31386bf2a0a4132575c66504e91d26307874895bf199c94b85c717052806500810895a340a48438351215d090e0b8824302e52afe314862d2155104e209972b1a1929a60118a6895574c541ef8a5c8a17064c2854a95a5a651a253dc17f1de929ce333815308864012537d08d06a242da536c53d02b10c0e333857f0bce329a159c0252ed506a60d483030565297e52f8ffb02992216442810894d3009c0ac4a678c22313a482c0f51209295e52b90a294bb17bc2f3821317f9273e52e89ce94cb05ec7fa4a5d86a23d0205ac0c301692966b17802c9327264c0e985830d71295e1a8907c94ab0d341844a518892110c4ba408981120562285c50b021117ae3329626897712ec2f54a4f85d60c9a517cf31145e3a8a4e7c711139d142e2df850a8bb7293c2ed909a949f15442a69096945728ac74f4673832a065c03846718ce617cc338461d8c521af46bd460d8c1a18742104a4b958a) (q (ReplayFast.packedGroup 6 0x365c06e82050eee0b9c17581ef1bd9003e004800306e6182c3518045180e01441de800f0a5e148469e954f24d2035c0b6872081af15f42bf8ce903e616ec66b400f80060dcc02883bd1cae126c6c3954f0ffa003c69a4051801201146038051012714b4001857d0afe1484049897303e1024e4b98bd280a300242be8045180e557400186a90d66182c72b80d700a2024c26e849b1c9a0df46c38cad04221352049c0090afa395c0018e4d06fa345c3f4897319a90146004857f0afa301caae8dc91cae035c7238047025e01d400180350d521acc57f8cb10936393426a8d870f7647a46ef82d71c4d011602280031a9a398a022c0510012557460340098d521acc004820d008a15741e94045800615f4117809308b20114299837d0e822902049c22f1a5e013c02680030d52184c1768d4f01261254722879c845f0e5c697804f009a012c2bf8e631bda391c1178d30841b002435486b3041a157c1e9c9e516210f062be857f134226542dd898e841b000c1b989b7009e012c1cb8d37045e0834022c04f1a5e0e5c69b804d0afe26844ca84e11c89002600183730afa182c2bf86a300121c843a085e7008a158c2b48e611a9e34f41e08d3f00e50f0669e8003092a102c0b68d40842310548f4404580121a8c3a0860b0e4201142af80e30422000c1b989b700e6100c5ef849d02da360a108c57f0afa179c7334045800600242bf857d0d461d042f3860b0e4201146a6800306e626dc039820d892a17da022c00306e626dc2bf857d0bce39447318d4500e610140b68d42801301142b48008808b00242bf858117960024022855f1b9901ce2bf857d15fe30f47698c44808b01cc1e98003008a100c729404580e6011472941f191c616ec611404580060dcc4db83d3008a01cc733860b0c261864359851708261a243338075255615246ad88070fca15f42c181f11976115ca10923c83e33924001835f172e3782039c55f00110116004855f1b9a33cc00483df0f7208340f8806b0afe15f42f3845d0abe575433383d30a9201141e086b31a76000c35484fd09b2332c24e8d7902da003c5ef80730422000c01a8453100e20143b2876f025a578c69c43d38012038e2af8e608013002407185630006125472d40e3801202a400186130c1615c46a88ce307a61a2469e80e31ab2000c24a8d5681c7338c03680e29aaf36540bf8e3104c635926a9cd9b02fe35b26a8c00306e602a439f80090ae2354c6ab83e10c16184c3448d5102660a426adc40308a5355e001857d0afe566c6ab8d59892a371a6abc003092a37e41a88e231a96383a6a9cd3d001117de2018e4e801300242b18e608013372400180a906e6184c30589b70ae2354c671806900da0f4c34485f70012365c071c0e32c1117de6e485f7261a359c0bf8d9701d658226a9c5711b92000c054873f06e6184c3058d451aa204cc6a9868907c20a426a9c57d0afe566c6fd83511c26352c7134d5192e61aa435984d50a8d17de6e48daf0bee05f46b344138afa15fc20987730a6614a46114d4f8006353624a8e5c801305ec0bf8daf0012359a6a2c0031a8a395a176c3971a5e013c025857d0afe277451b8a4d1da60bb26a5c219287526261cb804f0096000c2be8d37131229941174d49800612746be4d4782ce351624d8d869a7b34f400143c180060ee41e08e429a7f05b41de4d3d892a12746c24d3b80ea37140618db89a6f000c2be897d06fa2742109c21305b934d66e48daf02f6365a699c6130c1643aa236c05b00aa11b2698c5a313a928660848a190b762872697c05b00b21ee25d2cba5163934b637c8c4d098e477a694c6f323bd32e626e8cb885fb0bf41a74d279ee605fc75e4d1f9dde3e8c0c08fe8980b301462b408981122c1a4f6c6f9061d07564f6920903a9341e36d94e90e052486268804f12412a56998802d037e57ea383cd07152a1c1a682cd0516e1344e54d913115112156b2388548e5b1b9c94a872c9a1b089448e41539a1a054a688d0f9095e3e9a687cb25063a2d8a686c54914e64f5a685d57f0e2d341e54a8b56826f193409b47d7862e0c845e346e98cb21f5a1eec6e907b9181e18b8606932f122c4cb4d05a2622c9a5f7cbef164e0c745b843958dca0e5267fc6bd0d922d8a5f7c32117dd0e563738394985b171c0a64bef96e20c5c5ea4af9958a3d145504af7835a171c57b466b8dca4b8c57c88ac8c3b535c337808d07c64b7a16ac2d5197d173e1148c2c8b4b0aa4170441388265cda223d1311745109e35e86fe872b1b6c5e341fb8d7a07ea14ecb331e8a2e6a10fc5cf191907ee151829d03f507d62bb86290d7a16fc36e85a70c3a228c450840110ba211485f85a50cd62fbc37f81f5072a111c21381310ec621a43cd821f22620762256c66303d216d214ed225268612b43df82f0842b0a7410a40db87f20fdc06d802c99fb198c11ac62b04692be62388af899f74b2c3898637029923e60d688f899ef1af499c916895f31b3c57c40b7816e5c4267ac6ed20493396aac872a927324e48544ce18d8e11da1c0c38120f508f611e902e997313a462f43cf93360f3a631c107189a318a243c4e9297503ce0798486996f14b4658c4dd09d2306a653cef91f5a06047f94c7389d213745b14a3598e640aa2f2cff11f56060477b43818702414c51a8e8c8bc717942f1807098b7) (ReplayFast.packedGroup 6 0x12d2223c1f50dca48344578845116221740fe801108323c8c56241fd83ea111c2498b430d162d12068c6510c5a087415f82830fc61e341a9866f06ae07f41e4812d01a11a2e372920d115e21147a28b211e4616dc2df94751681124e22384930e822cf2249c44703ea2d14a0288af0e8613947a28b2117c62d041ee8b36888f247c0fac1f5183a111c2498c1f0e8230643288c1b2a8222c442e868b167210642488ab92ed23052345c1f5183a111c60d87411832124c60f9541115e21143da86db0d860c849ed87810b6e305490381ad2571124e22381f50e7a30720facc1b0d5207d43458c1f088e5734450889b114e1f048d4875d09262e8c108977f08de14e44108c108d5307d431786290c6e305460c9361157107d660d86a9183230043298b39053e1a2c60f844712f625f44bb81f528f2305c450889b0f6a46a4a789409042a0ce40d681511746086c997896f18211aa63458c1f0e7e111a345c6a918321acc34580988d671aa460c86510c523382354c6a912fa197c7fb8c110e1a45ec0a48c01234648fc32c8c17115a0b0409385bd1572305459c822312851aa65d186c715cd186e16c85bd1136460a223cc130d52111c60f819318361b4c9bc8c1c888f1aa43598c1d068e186c1a6844718351ace3548c130d662ae410e8193183625c45ff8ba31136229c108834d23521d748ac835518220c542428d29196213dca91852f20851ace332870b12fa0d0c111861b12860d3460a8ba30c5e1b14151934326ae1efc3ed92d118351aa660986a9167230740c985bd0fb60d541908c1a8a9f1944141862d043a572ca31886d1b1e153c33746a99672304c60d86a9183e1acc1a4846715711ace30d834d088d1aa66098c1b19620922351d3c722ae1862311c473132d186e60d8723160e436c0008e4c8c33064c6c74613843a0a7c411460b8db65014a1292108bef196c2ec934681cf039c07a45cfa2622cba2c1cb3f07fe2e2a2c0c6c30aff0c8468342b78f1a06b415b457d8d4e0c2a2aecbd7226233a22a6c1072d1d135631a862f1845117e88c910909363d6a22ec2f725ae49da22bc88d105622cc9e34413a50a5502208d4c50821102e68890ec83cb11f422f86f92a2a134c1d7811103c90eae13783aa8007000c69641d58006075203fc00300fd10160018c628807000c5fe43d3800651ea1e6c00314b10f0e0018c4c8567000c1594265800609921e0c0032bbd08ee001823a877b000c58140878006021a1d5c0030f310e9600183cc873b000c4b5439780060eaa1bfc0031fc10d6e001962e86b3000c5ee43118006471a17bc00319290bb6001947085d7000c17b40818006020216bc003293108be00194868423000c401420d80060c42073c00301cd080e00191e483ff000c31141f780061ae20f2c1e5127d07ce334835883e3044c490413f8236046401080650159048e690839f197d048632f90fe823b5cf4af8933681df03ac8f09515022d038e36e83230b8a1c0206fc2e7021648e47c440dd873a1d3a064c0030191035e72f904481a70c7438b40bd939e2cb43349114812b18541fc89330b5d024e1838e2480ef1b6c38040758c3640ba039c7d71a1d001e091800680a31aac07740458cc6173a01ac52113bd003ea9e8b7e801b15241ad40098da22aaa003c1f7149d000e006805b00ae0024280800d000e182c351822f00061c840b48d3c800700341178009000e000c1b9898906620ef40ae9268801b001c00183730c32182c3518009001e00d400687211a0205a4211807501250036003800d02860024ad18973001e00240018373136e099a01ac007001a050c004964c801b003c69e8973001e0024003800306e60032007c009001e00d400381430c26182c2808759175900d65218e6301be001c0a1800306e615f428083db136e39440398773089210e463d400f800e35140b48e268013001c2b68009000e000c24a8d3d02d2388a004c0e30a92001c0018e5707860024003860b0d4635140b487210151002600486671ca200d46a18405017a114c402876f001d00d60018e571a8e001a007c49b2bc6361c03b815b1b5d00262b7800780060dcc2be857f0b0600240078059009a013c69780071b92348c6e78a1d146634740e7938d14b614c45e88994800f003c697805700b2016c004800306e615f4305857f0b0600d450c80070a9a01145e893cd0a0234bc027804d000615f42bf8ddd1c8a16245194045800e003c2bf80090afa00d450c852d0781001e0078009045e001c2558b68806b003c697804b0092354a003cd2f009e2d1c0258007009a00fc00180351b2e37b47238e63024207e41af85a3074a1d5a007c00900060dcc0078051136e0f6cac7805100060dcc3fe800f136e0f6c1de80450012140409c86b502ca3522049c49d1b110146022800900a201d60498c0680a3011400780092bb24eac7ef8dcf00a2119472a40518a9e301a022cdc900ea003c004800306e613dcaec93ab09563f7c603804500e2213c1ed8e471ca23984023835f262e365c0908095136e014204ac0470006398c1e2803506e610e420280951a861fbc3ab820303fe034c6fd88db1bbd01460018e631b9201d41b9860b0b0601cc0288d332799014600183c5006a0dcc6528ddf06fe07fc9a5404580063f7c73183c5006a15fc2c1811d027e051409c8d871c26))) (q (ReplayFast.packedGroup 6 0x116c205835110ee0a0c40188f090ef1c5c401c6c11a0d102e02780491006424a0f9c05500b20a64024804b137a23341418b2c816315242b8818d009e012c2688049016227744f589af13c61b6ca0284c1115e22d4422875d03e6528478489d10302551c0af8ff883e710ec0fa965f121e0c840f993da816302c4024804f0036006400e801f13761c5c05dc4e12c1502c60c680b11392270c05d8347269e0c8448440bb809e012c20540b180aa013c026803f0092012c02c805b1772582c2608125095e3c148359133087602ecaa385f1227619a40fc909301620a6474b9649013e2bfa05dc04f009205ac0b484990175213e027804d0cb6593a181c04f0092012c18148238092012c25d8a150579208632c82c0902f194c858480582ea36c40bc48039dce10ac84c47fd8bb21f0a18bc31d062e023a3fac347011d1fce0b284228fdf514460347e58ed247ec19346e9820e24b40fb464d8c9a07fc1138d0c8d331974188461d88725062287c53123422ed441a44318ca60f9421d843087df4bc498043d58e1a0fcc32682651c2d04de51d817281ab4e2cb4983d5013e51fcaa58699026d023e06a808f16e214841f744698fa222c423f40d5811e2dc406a83ef88d2042206ac0d517360fbc5ce81930e761c5c0478b7102a24f4c92188330aae110c5ab43ef811e2dc40a883ee81ab023c5b880d51092042206ac08f16e23fdc000408f81aa0424000808f1736143c5a2863501aa04245ab86590c3a2d8c3728ce08c3b2f14a83450f81aa042430e800081ab023c06a8b451736457c452875b0a6246845ab40d58a92023c5cd87470326324c9c38b62811f023c3a0873b173a143c54d939316ae1a9491f915501a9143e047873b173a1d04084850f168a24c44ac81490fc614ac45a924a8a1f064c29686e916ad023e38b808f02121cf45ce861d168a18ac1ff8a9b2ca64e4c5c388e10d3e2d5c1be843b0c9e48fc5c78cfd1161023e38b85490e96023c5a28c93160e064c287956f16ae110c6398685a056214c888450f993e54b4639930a811f15240c9868527262a6c6c787db22fa199404789310fc64acc0a48b31097e289cbbf850f10ed1a163688b8716ae0df429691a10fea1a1230ec7230fca1d1430e846915362dc417a834918851f9622c8741173611a45b8938b153618dca808b6324a622b4928921a8c3b023c38b84cd8ca218b4141821d2b960afc436861c88d313345cd8b570a5211a400044cd96ae1cf46788b9c85eb0fcc7cb937c81ab2d5c44d81090fde2d148cb8149247e22b48be80d522de2e6a06acb57247e22cc3c4872326fa15148cb8149011e1c743f2871d0da20fcc5078423099a03540bc82f523d2159206ac18d01aa0614a4181050ac91fbe35d889b0fe64c045cd86d111262e1a3f2d1930292027c54d87d78fc645fc91f47bfa06e3c040bf8fb48f7740a453d8fa88c070804102866c807b180c68c8ba5007a2e72301c7251162180c8398a9b096a2ac23dcd241247d1e7639b90288f3305cc0bb878d819a0662043c087015913160c993b485af0b5c262932081a3194406892268eef03ac9c44131878e04c43b140b1816200bc95696008ee7149c2998cd68983130475c476f98963e7a3acc55121950f2e09883ca8e9f378c59a4721886e467235cc6b9183607f43728c5324061ca235cc7230a921ae439088ad175e45f437c874f074a11f45a296690b7a2b146298349102d1d3e61493a50d711c868dc88ad22fa4acc56287230a921c8450f8b448e4310643a346b9a47e302a05dcf651ce23da405d8ea28d6b0a0c51c42d785ae47e2359d0011db205fc7c5443d887a0c941aa46a9836e5094a0245ff8bfe1b6c3548321053e1b0c46482d30f621f6457994f106a6193404f822318e11aa65b986bd0db6298c5b78a91013e2d3432c84770c5e2daca0d8c0708b20a3c12745ff8c9217fcb29809f06923c745b586a90b3a2dba354d3f3294210dca4a45ff9e3a2a421edc3db186914e60258f2a89270b5c08d40d187fe034219dd1a902a20cec410403d843a0a0c01e44478c5a0a0c15bc7a510ba0ada212c62b29d90dee2ec92a52a6e580a139c28304e62a848988ac484e70a0c2238ac9069a199c13984a9059f04ac56242738506111c564827315160b3c108977f069a07d402881d703da2b0455b839f174e2aec28888e71fd90b3e1a6977f0cce054455d84a90a7207d45838abd156e118c26e929e84e70a0c2238ac9069a199413e849328121da40a8821b0bfe181455d842504ee09cc2548ac10146075c0fa8ab7073e0dec16744938506111c564852b2352229c3ec9479158e1cf456291751579111e1418651088e07d42498a8b053e1aa40a48ce48d533fdc55d9507157a064c9da8ac4896b0a7c32883172d4a260439687d91d1d124e141844703ea124c1d28ff71575124e1418af8888f0a0c37284ab0ca207f45638abf19c107f60fe834703ea1b9422384930832105424886250c7a1ca4561821d187a22bc456917d06720a6c3f68716892707f424984b50d1718f420a44b59fee309a249c1fd0832105424886090c1e18f456181f50dca30f439488af115a45f43f181490a3a1aac38b8ed3091a3112223c44703fa07d423884190922124c6168ac489271b9490688b50eba22b48be88af0e8622c442e87a5050603441a9899f0dfa) (q (ReplayFast.packedGroup 6 0x18c177c04f009a012402586b302fe168c77440b18b3e007402c874112520c842bc80b1146d078e00b8053002a000491988af108a22c442e84010dc6157c0f185bf05de0c0c1b6859127b624221b6c04f00964f6c48780110aca4e4c46243038b7e48cc457884511621004026804b138e24d47a886c3210227a4a03896d062a27b437c86b706d90bbe91988ad245e0bbc4e396c313d214dc9898a0c85df199c105c055009a012402c8419082a0a643048bf483c7270c53b81e30832124447895031479078e333859f003a016404781e3147a02c632180b083c7013c02593452dea278c4788565272502de20a801d00b202c636881e2802f000438787232806014c00a8001246622b400d8019003a007c00b80b1137626bc29b931b041502c600a8001246622b4928915f002e00540009233115a494405889c312ea4e2c5ff88cc816312ac02980010e46151a00bc00100a6005400b93cb2465005e91988ad24a2159c00b80b1016e082c29b8bff119e4e2c8af897c841702dc91988ad24a21954371805700aa016402d8bff11aa077410589f526c2245a05bca050a6e278a058d233115a49448be839f281e0c0a00bd233115e1d0c38b89fd0a6e27bc4ee4015802e00540008741009e01344dc884f1a4a16dc4e189c7128a1af48dc94252cb1005600b89b9162a272405889c30036006400e801f13761b6c027804d2a8222bc4228015138e1924b2f890927b616dc2e388fb0b6626d44a2869f277d0056aa088b110ba007402c89c712ea18ac00a85b70b8e26d424884f0802b01340248015002209f48e188cc81632c54924401780a602c400b93f114a6298458b88b1115a4a24928840b05de109c3a28a5b0d7a461447280b712464edc1a18a330c5e457c8dd8994816f2c5c45788450db602dc8ae4427803a01643a08a4d0b8e28cc32186d10922078eb2981e285df2c5c45788451162217436d93db12460bbc52d87412cbe105452689950c4a53b2177cb17115e211436d82ee88172c5c45788450db6016402d85b70bde1d0452d82ef816e109a00bcb1505de102c2db80170e82213c2ec84a300021af432c8b1717e222b418e92512596255a251ca8712da290432c831d1849005e177840b0b6e2c5402a804f009a016402d87450be21244b2982990cc6593c2da86d9259e086c251893d1202200c32c831d002d128e9ed888b08b745f43b4440b809e0134b2442ef962a013c0268a7f0cb20bbc53b87410e2e102c47d85b30b62259c34f8609272610544789679011d102e38b805900b616dc2f8965311e20fd6ae5886d00210bbe58a870f0e8a213c32d896707ea042c4f140b180a6157c027804d01621d0439f840b109e349432d85b70bb20fd42da86d905de000432c8725116222bc45692890e862114928845b14ee28f431786c50b1612549c1445b88b60c74b2c868f0e59116e497894688170bbc5308a53016e296a05dc057009e01240258059056a0c8419a8f9d1f3610ac75540b78db613848b289d50a6e27ea058c0530162102c2af804f009a016402d87450176278c529963b016e17c2205cb150a76275205dc0bb0abe000436d8b17116222bc94488450816116c2488f1d121d116e025805900b627442f88ccd0b8e3f22205cb17115a48bc457884511624a2436d804f009a016402d8537016e17c4b1d89fb146611cc6669290816f0164027804b0aca4e4c00e8643092202dc0f140bb93ba293405bc66307e902c6029855f05de02c4270871681634fc4027804d00b2016c05d8a7f14a64b8c37288af0e8611c425b8745016e0154024804b00b223c414c828301610bbe027804900963efc75a842b1f7102ee00092e3115e1d0c49740b7a726594c34f85f10b6502c67c9842b1d51014e02993f100a6102c251804b00920af44d980570036006402d81590ff626bcbbf89450216037c7e1855109fe035a029c0b100a602ec05b804f009214a45dc40bb816e013c024804b150e130423982ef08b602ec4f4445b8092013c02584c107d614e42b68a7708b62c5c0bd882485df0bbc51440bb87d6013c024804b25c611e4456922f0a1a1c440c0856d2c2d014e0588053017628321ddc39f14b502ee05b83bb13d2015c027804900b629dc27e80ba8777013c025847d14ee136489886f912d9014e05880b7009e0124029852f1771014e60380b1016e014c024804f00960eec2b684d12c16272c2708a0487770124025801b0032056415e40538002012402580530ada2f1415e4053809e01245dc801f00b615c4b0584950932014c92c838b070e059c3228a0e816f01240278057007e016c4e489c7116e13a44d984f91362191c4d789c309fa13843549145227e3c3489b8323064a14cc1dd80b68c8f012402585392a0215b44ba8533098513e64e4937f138513a64e389c90a92015c024804b00b613a427c89af0ebe137472f44e98a92015c02d85010a7102c605884e90c8e21de39d80388c8f102c4e489b3009e270c4de8b15137216fc02b805500b2016c524804d0c8e2944b2f8909066a0c8486944e9816213a2401c8c5050624a2274c72308161d2c4d98057009e013402d850113861b6c27486c120de44dc9d78945109e26e491985a32a15102e1778c0683e7393426e89e28163015c02a805900b61d0439e80b109b615b427e8bc927260a6400081f30cb2) (ReplayFast.packedGroup 6 0xcc6a0288b30f12109c0a88184841f088c9f38253041e07440138a6902ea0cc40bb436daca610641a4809f06da29a4a2b44279e3a2dba205c275180d101e3a08c06878301541e143838a4214b459d43018552041caee83c106020b7a024c049203109d61c1841906920a3c32f85dd28e648f4111946504ea594c17243f5a342323a0e3c329038e1f3a00ec6db003a50121edc43725150f0e37c83c287ab07f46284383869245cc1c185490e2e393489881a1069a289c30043bba1b255bc879439da7420d148644383a2e604ac38b436f80de51fc285436d813e55241a4945702ea05dc0138331832a040a18cd263068a4022124c6bd063106c632883f4825f0d1c3f640bf8d7e1b6c14f8321276a0924b3e88c9066204bc3ec888903620d4c9ed80bf0b9a523a199c19306aa16f43ed4331853e127c95c4319863a4c42117c04f045d0c0e27b844c802b005437442ef802a193206ac01501a9079600a81e485d3005454a42b3802a178a14ac01505650a4600a829084e3005414a400f802a003a11cc0151631083600a867280f3005403c420b802a204a0fdc015073907ce00a838283c70054522419f802a258a094c01512b9049600a84be817700544ac40b7802a1e4a058c015112901ee00a894a80e300544a04063802a24fa02dc0151259016600a892680af005492d4055802a2472029c01506dd013e00a8906805b0054016404d802a01c2025c20d089901263ac90c6803f19740ff40198ca22df200bc6af0aa5005600c80150ac6005c024804b00c60af200dc6490999006600b8057002a52b4024804b057a0064026801700ae0054a5693f900321c8c02b801b003e040c0b981711c220c62026c2390031007e03d8014803b26744574017809e005402a805b002e11ac111828f0cbe4b3a00bc04f002e014c0a4801f024a14ac45a80192466007402c81cd0e46005402686811246294c47292072cfa56a200fc04f002a007c029807bacbe105433e846c80a700640a4807b009e45ec51488f50fc6153c2958a6b116a48cc52d884f14ee3d144b6401f833e013c03d8419145200643918015003e016c53283312d260e2c9db86810e95013e00c8015009e012c058856909a2014c36d86e513c5014e00a80b100a61d04105856f009e012c2b484d10092035c00c8729115a45f44a6890f09c2023a029c0b100a6005405b85690a7102de0a480b70031014e00c86e50162052400a80490096014c0cf89c71fde22b48be94090fc624d447a8343017621847eb81288177006437289c71fde22c43ff86590e46005421b804f069e0f548a789a9017654420cfcbc5003104a6027804b221e3ebc2579118824b50243f188c481770eec4e340b7a2f627a205ad6cf0a522fba03dc07b002a015c02a95f702920064391804f0092012c37d834f229e02d405b8019002a10dca0c86590caa26e205bc019143a45ec9198a29115a45f4a0487e31236106446b40b580f602c62b1801480f7012402584c300c7005402b805505d100660008019002a018c530874b009b013c02686811a49018e00c8a7f145a005402680490e8e1d2c34386770d02389400e801f00b2016c47e8063148e481c98a81cd2cbe0e1a031c6dd0b762c4ca5a89ab2cbe24f200cc001002e1cfc00a868700ae01540268049009601ec6038199003209c439b81f301ad006602b80550e7e066439d801b00321fec031407b80ae0f6a031c1591045014e00d801902b100e62979134802f005402a805b08d5005600a80170e1e1d1c00b801500a600e402b8055033214f439787370e16016c03184ff1336300c08489cd03f6254a01cc053002a1cdc01c406380ae0164199833502520f0a01cc05700aa066400d80190092012c0ac84ba802f0054029801700721d1c39b8a2900ae015402780490332161c4e34039802a21dc01c403f8db64e4201cc01500a6018c03d803f0e6e301c528803880f700543a54063802a1d2c3248015162a56ac05b805900aa007c02d850b0716027c20d82991742301c02b80550332152a01fc05700aa006c00f805900b628843a58b1514922934280803f0c92597c05b83351252040c1c5807a807f266400f805b070e289498a8a36802f005c02980150e961cdc08487170072110c4e1403980ae0154024804b03321eea00bca770e7600e400ac01703c6005438b874114ed005600b81e300c602c400a8001246622bc3a1801d00b200fc18a831d016a1d041a38419092225840e787ce816b0134025896d055227b44f789e880c7271c3a089bc807f00540009233115e2114371803f0d821c0201fc01500a6159c02b805900c60ccc2db801500a6000491988b50eba159c2af8049017600fc05a8ce68177013c026804b031e313c09286ad1f0900fe00082e70a92014c2af8567002a005c0f180bb0b8a170c031923311621ffc32a803f0eca1d8c403879b033e0bbc0bf934e85df0bbc219843507ca114a177c107009a012402d85a31db63b7c6aa8ee31dc2125422982eb1dba0ff49bb419f809a0124025819f0b463e342158ea6833f100432a8577009e012402585ab1f6e3ac47dd84530852101c0ec819f10d1018e027804d0092012c03186b305de168c7cd40bb917a1d0445d40b183c6005c0298015000248cc45788450dc6159c02b804f0092016405889c7126a0cd419093db0176))))) (q (q (q (ReplayFast.packedGroup 6 0x9b2185d2291f5507c601080270df207c2002c30b000a52fa1d3c6f7221a12c21c0ce4d091d0dc6a02843e86df120c1b8436d8dce1e8a0f0c70d03c109864c1826086931afc44f42ef8d620bba069c22501a50cc6125838085d301ec174400f8e1a003a197c69f0af90c7664583c08627016c170419b833657a2187d5dd13460f0c8f4430d8a4e14cc66f430b8dea13f217ac4e522210bce10281f905e50bc6242802c85cb1b0c1909406836700040d94261813e3f7417281d3851e088c54141b383a605440d941d38a42301a0d9c5030a8611cc2c2898b27a6490c17a82610032301c53481d320ca0c2c0d98b1d1c9a0bc2185cbd9173909869e9882b114a09849c18c9107d6278217ac5030a863ffa178c3210f62202c44494f10942162438242a38ed622244bc428b8fb2186213ac001160109862068b9e84a700645784247947e59a2116c31d09ca1bb408581930ab220dc3e0884505e21a3c381420f8e7604aa082c5230209078623e8881002907467c8841e82ef1af427292f6820b4bb493d40f589ca264a06ac525241d034e0f08c768033106400c40bf95be023a03fc52d22250186bc1817480bb13dc64c84dd227900661a480190e7a301c02e965300c201fc05f8e4d0642034c2e389f70e09034e3338463160a064c80e93a121dd02fe3338a0108c60eea03fc3492ca6006439e805d0cce192c04f80d51c2e220c1b781d114d205d4463817680c30d24b2980190e7a02fc02e86670c9601fc03080d5110634141118665069a0b94b72407f8e7a0d240478e4d2ca6301c02e86670256118c539807f167e2cdc893919880ff023c726852d227a13dc29e90f280330064000807e817f594c05f854900fe017405f80f516ee034c082822d16a1041606986650bba0f8c07a80bf0a923934239805d0b8e04141908705111648bc282410581ea02fc2a48e4d00ba2ddc107866706922cdc08288830dba2bda082c223166e2d4c04f888328ae1bbc25682e528de0412107c0f5017e006402e820f12b62ddc640420f80ba03d42818667025503d60698019011e03d4b29822d1a3103d602e86270c960d2400c80bf01a603d4365808f041e06b4963858c841f088c02e83490c96216c129824d011a09f41078c55045b19942ee83e313c1083e1f38449082224aa07ac5b70b72083c0d6885101e9083e2dc85b70c4e16142a4866727c603d4172810515fe385c13e8c8311e6568440b41058f861d2a07ac08f0446216c1268c55188e199437794750b5e0cb45d7825d2ced034e29080bf80320004603407f9f42017200cc01900ba1c8c7d0401986925c0c35d869f2ca6192c00c807f00ba02fc04f820e817f3fdc66a8c2906fa31b43138ff70cce10ec234864f19fa337203fc01900ba1944391866727261a9435d86d1011e1d2c17a807f18fa0a7c3358ce5256e32b203fc08f00fe025ea8381491322023a03fc29f0aea07f403f8097239e1ee462f407f853e15d42db85b900fe025c25a9475178d025e372847110fe22bc906407f990619ac6594019812e01fc9c986d10d4a1c8c02e86670e960bd400c8f1d167d006603f93930da2025c1a4805d0cce1c8c3a580bf0d3e1b6c328862b087603d41f285670ac614dcaa08019116222bc13e87ff10ba211421790ad072216dc2df80d3048e58c418a832d05ca06dc47d8ca881eb017403f93930da2025c05f86a50d3e145c30a80d3887618ac36d86511e3a1c9c458885d046a2b7c85640bf9e3a2d4204bc07f00ba31949c986a500ba199c391874b05ea0d2432581fd23fa18849f9407f80ba594c03f8cf900b901fe116807f1e3a31942ff8b3a80ff3c745b5405d881609d420383490e2e0004a0288b30f1222bc3a1841900ba01fcb8186a505ea1aec353869f2ca6192c04b831501a604148f4892f017e14dc8fe950700e202bc31086150292062c0c280a3031a05e407a911d02b3442424e8f5a81eb215404940d3861e0c34172822304ba093205fc32116c1025ea0288af108a1b6c38181b709b6025c4ed89d716c202fc65540978a6e333c05791e91e7e0bec22f407f865e1c5a02ec34904ea101c20597032ca6000402e81a10d76106438b91b9115e1f043a188452cb216dc03f834908165c0c35d8275080e1c5c02e81a100021cf48dc88ad08321b6c0d080d3065a0d3c1518e052da501fe06987170db62dbc669933b255e15e464b81d71c42336a02ec34908165c0c353869f2ca61064325870904460db4107809700ba056453480eb00fe093417283a680ff1a9c34f807f084e0c4a03fc26107f601fa02ec64b0692102c20c9653041e026c111836d04ea101c38b80010db65c0c35386a50d3e1cf43848429066200a41c6805d01ea207c0b9810f07aa15bc2b3856d0516360419a804d049a109c87a830b0bce075c1f0839118664da466d442787f60992145c2230e2e0a2c12687e72aa63104293842680bb088c353869f0692192c8f4805d0516474c12683a7aaa60c3a02ec2230d4e1a7c3258d812666017412643318852083c04b82230d4e1a7c0168331049a0a2c1d38173266647a402e43a78d4e1a7c2b3856d041a0654ac083a7022e01721d3c6a50d3e0e9c26743318e2e1a9c34f82e52aa6331c1878207020a063419844298d4e1a7c0f38c8b037610a40b9933323d20c3a214c717031a0834ac0830f020a) (q (ReplayFast.packedGroup 6 0x2e22098c0110e821c5c00c81fd2a8e4fc41ff8651029a2b8c1be921908ae44244588af1251201c499a8cbd069d02be5628ad5298e46c2008c741015e00640ce9547002204c40ce954700220534083963d2a82529c458907504e506761a38215033a00448988f1d00322a220cec019002204c400886db2a8222bc3da8845033a4f6c2db961b240d06767fb8a91151a06742db85bf28ea2a5a0cec8af108a22c442e8425151654047918a8e826305345bc86bf0b8e08dcaa094a72942346c3c088b1115a0a1c1428321251245f4461858d02621e543fc81b5033a0ce20c1ce2119de07a44aa4011802244c410e82530ca20a0caa094a71162060c101954684a744c400887410341004600882158e8202ba097c32118410046008954705061944aa088b1043a080a008c62d0db6085415482530b8e0044097887084a718b432883ff2a8222c445688b50f4a21748be875d123210dc15f821d1036034404683e31462263210ac28327e21eac10a83210825085600d8582840718b415b41e1abba05c20acc15904fe40cc24c8f2683bf06ec129801906422ba40c993b506aa2bd43ee88450af22bb410a8aa72efe1cec10141bb99aa06ec662846703bd06ee66a93f10e82336466982e516be00640dd41df803205320ddcaef185a2bc20bdc2192bd900261d2800882530e9400240f18d6e0abc078812882b309fc24a849d1e590016002853708fa4fc42b7856923fa541cb4a827901d604a496b817b0d0e0d3c0ef40058a6e00140ac85712b7a03a20acc5370eee03a2002c005017b4fc41a7408b818e584c28f4005800a541c29b815f21bd001629b80052e7a47f49698860800b14dc2b884f509e654048fe95072d2a12a43108615011602f40aa936d02b2058cb8081e1000a5b920acc3d701161854310969502b2016c17081a32dc905660dd815927d6226c8aa923f0e0e42ca0ddd6cf216902f600480010e820684004871723fa183c26d84150b9e1b3c9d740098a6e540433383992a0e47f403881570c1e188430a83fb080e15c427984f507ae4fc4a018019082a0d3c284832d00124c3c4a4871d09ae5b940d181e92d9a29744e78f410f760f5457f4009873214dc8fe860f2a02541c1fd84070ae213d49f89403082a14241a780190cce0024aa38913100a30dca3280bc801314dc1fd84070ae2541c8fe860f2a0201c427993f128061054196834f07ae1c740b29497069e199c52e800904b629bc5688aff1706091206cc24d01b206ec026425b8cce179c12d904a880f0e648fe860f2a0e199c0af856d0996333c3a243fb8732199c29b950107f6065c2b591dd09a10fee29b83992d2a15a413cc53708fa340c26882790ae10f5621d87068733199c0bdc5372a02541c3bb95bd0d9a495a057d3f10e8a000405784191fee05ec577965f184e0f64635417ba7e21d14057841527e244c40d080af074a1d1400084190db61824324864302f62b0c570814d07361ca45868be1115d05ee9f887450e3e190c324860f2262068405783a500020f541ec817b0292147428d8c5d18f6302494d855f12a105ee79d87e2815f000478e93f10e8a000489881a102f61a7c368871d015e3fdc5b740af970a44c40d08b55247e22c445784010e860e645b095010a6e2d0c057837d21d10e669728bab0f662e320bdc6c10db61c2400c8a991fee2dbc0bd88911f2a2d8423791fd2a0e217c1fb805882f73fdc5b789250db60a6c152839716c21aa43948323115e22b445a8743108a45f43ae8bab125e3c8c3f183bf02f6053c1ab828107322d521cbc6f9072d0fbe35e91ad235e57321f3d0a90e6e427a1f0c6f12d2a078209bcf91026d0dfebbf923885bf3bb40be9018858b041c16281f681cb393429086c10db617ec23988cb0536122c18a82df10161ef2040c0e501010c061d28300865f11244d6418387c22f9c04c8beb080e0f845f383e717b602645f5863d082a2fa42628b2a81330fec5e7809917b60cbc1fd8bcf01322f6c1f78bc317d21af40c9837f029a33ec0c1889b165646a49d384fa86ff0f845f383fb179e02645ed819306fe2ea444e8bb687f70f845f3815107f62fb439f8bdb0a4a4fd21fdc3e117ce0f9c41d8bda81330f845f3873f01322fb2197c32f17d90fbe1f7819307de0fec9c38bea87f70f845f383fb080f1cec5f643fb97d20f845f3863d0d520c8420a8b2a87df2f6c1f08be707ce1cfc5f643e187de2f6c1f0800087df0fbc5f58be907f605340c9854908ce186459587e12cbe1d6c5d48e4d089214b42ad43fb87f60fbe2a486670ae50f861f783e10032597c0a683ff17510fbe1f788b50eba22b49288b2b28f22fac00c8be9029a0c84a6143e187c22faa1f7d40517d10f9e5f483e707dd0fee00c8bea87df2edc5e786db0cb24c9a1f3c0990e822faa1f0c62901322f3c4438bb681332f141978bdb0d8e541c5db8bc30cb21b941f08477013218d45f387f717510f862f58476865f0f845d486c7065d0f862a4872310762f3c5e28e10865f0fbc5db42038dde1c2c1a6914f03da51d4b5b8a55065e4ea41019608865319d433d81fe85bb0b7410c854c823f047c01842138432084a18dc32906560132018c04300620c6a1e1c071004608a443981e70c2a47f402885168777198c93543b598ea429a054c0a90e9902fe05f8d0a803f1c2c00f426d876a) (ReplayFast.packedGroup 6 0x2a048a7842d08562e2c2288b9280df001c0848193033a023c0048e1107e6192400c806f163a29f46478a79033e21ac38b8841080601c402c85450a22054c1b78a8106e645dc68c415386ca12f4211815d02c20562037c0070212064c0ce808f001238440ab81550c9200640378ad50e6a13341238bbb0e2e19542018c8300e2453c4aa854480df001c0ce808f001238440a488f7247d002600c819d001201bc39d80070022042403f819302a614b4435883303424684a0683f518be02bc12386551905068600880070212054c03f852d108220cc1d091a118f9054e58e8ac515aa1964296861c80ff1ae462a406f80121cec004819d011e006403f806f153e2a343ba8a8a80df023c0c9800700de2d2430582d913f239342db883304fa197c1ed855880df023c003806f16b61b6c096ce4d0a5a4e42037c639043a023c0c9800708720f641f2874f1c9a156441c921729be224c5c98b8b0dee01ba03fc0190259002600480070e9500260a9800708c600640ce80090e2e00445bd8a99032625c40d0977f144e0d343ce8b61273e0bd2004c153033a001c03f821d050618b40d8810900222d3c59e865323620f9400441b18c5a0a0c0c980b90c32550c14f87df011e217443188170ce22d4c0e08b2280ff054c0038463003206740d8807f00222b1429691410e6e444a03fca8b1a260d3403f41b1800e04240088a9282a706740038153002228020cec0070d1606c436984150c1e145c23e851b0c2201c415580072cbe118c00c8c07033a57fc41496132442068c57541b1800e06c436941b591be0cbc55b8443158506c634580070e6e06c4aff8019244210543998611036a04040cc80c704ed06d60038491068e0064aff890502824e643cc8511042106c639b8007068e286c80d419f843a194c2218283123218b4437887922fa1e8440d875d0fc60ce4b6c83e507d20fb41ab82a7054a1db415c419d800e0c0a06dc6210c2a0fe41fb8873033e036c24281f6831f004458e412d800e04240088b4f17022cf41ec8a92812f192400380970a8103ee29e83e081e31b2498088a70eba22943ad91a10f4e2eea00dc01b01a3199c054405f8892064c02f401b800e1a8c1ff801b185d02e6a6092a30c3102be37a85f68113001c6034011800e0044603403d85ae03c4b78401183260c8400380111c9a02ba008c03d00220ad40038089274203ec80d8737203102be00c803d0cce0ad41aa87dd0fc221143ad8705015e19a42ac40af800e0c6480a87cd20ed017e2918819261100f60038e4d002200f415a8007068a03ec1968193069a40aa01ec0110e76064c19086c3056a001c00c8e4d00be14b4290846715de2b0c64984f715c20a7c70686df0079025e4298a0e80bf001c1ce9016802300640c9805f0642001c2338355174a1f74726884522ba1c1436e8010812305444d2406f800e1b441bd874a80bf0c84003801c807b11c4151402f807a00bc50b85b700de017ca3a809119ba085c675405f853e2fbc5ea805f2aea4aca048c5b70e7651d47698cdc80df00f4b3e802e807b001c0ef402f83762daa009c4092eb642f2008c5b72a61002640d886e800f0004004871d00321d0400887170ca200bc01e8013000e4694558806f241a22b48be87690fe9001e0098741002200640038717001200bc01e871f0e12086c3028ad501220fcca8081ff15c6198c4ec8b0e812300443a08717001200bc01e8019000e1c7c56a82210c0a0a14143871d0ca22b14525923f08d222d490b87ff10ba1d740dc8425081e23ac04884910ee2023ca3e818f063e0d52009c7410022006438b8009005e00f47fb8af0800f1d040088717001200bc01e8019012e001c0098695067214ac45a923f15a9004e90688ad22fa12443b4808e800f0ff447788eb0b0a19442a485f900261f64436835706a619b4337812d0c060f2406085d30ec65c4437192330f9222bc3a18ff715e25404571839f11fe247c2388007096d025e3a080110e2e0024017803d003202ba01ec71f0ca20874ae583ff099a111ca31879f10da267c3e880d0805f002438f874100221c5c328803d012e087415f81b12b960ffc64e84cd28c600bc3cf899f187e0d5c1a992cd0b92172c09680b90dd5025e01e8ff700321d04008871716f2002438f865115e2025c55886e72d4a26044df886d029228e433786630162292a04bc01900223fdc578803d0e821c5c5bc80090e3a01bc04b89be807b3fdc004871f0e3a00643a080110e2e0a0c0a68af1007a01bc90688b102620a0c571840115aa4d145878663229e07b437b91a3046a4d641b587f304e504c6a83853701e303c41cb406f8dc61b945878ae31942541c29b80f0807b006400887410e2e0a0c004865127e22ac437391a50c0a0d1c01e4009803201bc00480112cbe023c48f8ff715c6540457840978b6e51d451c406f8e82004438b801b00131d04aa380110e2e19440378009012e30fc10e87cb234a023c7fb8baf074a30a204bc74100221c5c1ff800980de00643a080110e2e2b1422b8af10012025a037c019002204c403785630ace1d040fe954727e205342ba8717278e22c442e87ff16f2194456a8a4b015e0f94218842504fa1ad44f888690146198c11a821b05fa09da098c74100221c5c1ff81fc80df00443a087170032551c09894dd0d2e0e3c034806f0532))) (q (ReplayFast.packedGroup 6 0x5e003800502621b5c8fe86210c1e14dc038802701d204a4a8084f509e65c042b68569002e05e4a3280191292328c2c98c8a803309c406c4017800e0d2c0b281c304e21d22008c00701510026829907b04623a32003c01b002e006400480072cbe301c008808f15e22b541f5852113c1004600c8009000e00447008a908037007400d8017003200bc39d8ac2805f006c0038c070e76007400b80190012001c5778717036a200200ec01d0022005c00c800901122bc456a85210886115200ec01d002e0064004800715222a4c239802f00be2a2a017c019002e00740038a9300122a440188b7715190076333965f005e001c603847300be0072017c01b002e0064004812b15e1007600d801700320024167401b800e301c00d801d002e00643db882b0eb623cc56a80071a55007600d8017003200240038ae915e2004436d8a912cbe04b455d401b802e006400d818f153d006e004801915ea001c580852108e6597c56492f3248620cc6958b1c802f0074b2f802f011e006c00b402f800e301c00b80071c01005e0038c07003a005c004965f006a00bc0088b75007e2dac0048011000e3934682804700ba19645a6405d801200445b686db2b9622240e09210808f0d2432a95cb111100fe00b801d2cbe001c6038035005e00240088b750db62d7448a89110d82393400c874b043a02bc5b686552466572ca318d07115a202c444843d064645f490883390b6e170c34d82a7262a0dcc61d80fd0efa27e41408766805f006400480071932023c675802f0e96085c0578cdc806b597c3918035008e023a01ac73b0022597c0048b6f122a24440cf8b4c803b001c603801d002e00d4248803e80971954634403f80961cec004821d041e30a466a8717076631b201ac009006a023c1c1803f041e2dd201fc08f000e393401f4035801200440178c990012004401a92e919ba085c39d8cea806b0a7c00880348097041c00386a0803b5e4400d801d000e301c1a3804b0e46039403f404b800e301c02e8c550e76012c38b405d800e3c4a00ec007180e3804047401b800e184c60340178112005c00d801d0a4206a200ec01d011e022400b801b0a4213741a390f70956001c27b401d803a0d1c083800700ba122200ec017003a002404b820f1691025e044801709ca041400d401d8112005c00d8649003a1b4401884e50a422fdc41b93e080970cec145401dacbe022400b801d171600c4025873b1709012e27286df0cce012c4388845012e02fc36086fe812f1984377848c809700640a6828316f2205c5a8401dacbe022400b801b08f2006400e80310dbe139435f825104f61e3c4458889101a2054a2284b307720d7c02583a30fe21dec2f68521082d012e35f8c0f15190076b2f808f2cbe022400b801b036612ac23c857509ca1afc39d965f0c92001c5aa86e1171a00741b38b2e803b1bbca3a914f03da30dc9ac91c506d6106a00dc00900360074b2f804b16d62dd401880970e762dba04bc27b1699012eb2f8096803b006c004801d0036012c00c8009017233545788c290e2e11248a89353102217f442e89188173001c3a5805d8012083a025c009000e1cec3698b74803b0ad4017401b80360074023c00919d6006414f80090e762bc401ac0b90e2d007600d801d0063597c047401d8956006c00c8009000e13745788ceb011e30a427b8bd30e760d1c38b84490506017493a907e803700241078011001212445ba40178dca1ca4456917d002e006c255801c802f006c00b86d10c86022437280190012001c0089405115e203c3a18845175624bc01a89791e462f045488323064a0efc018828113f1006e2488017802e001c08387230d41005e00b80890032023c27280471a36006a023c017011e022402384e500321b9402593af00122dbc5488b6b164e087439488af115a1d0c422917d237e0d2419c85b716da1a6c1d3404b8d1e1afc0a6821d28b21ca2023c089002e023c27286e50a424e4200bc0890dca1c8c2558009000e1c2426e84710d9e011c0fe810d0a42188c00b848b031a10dc405886706e6299c20e97270a7e13dc025410d856a025e004802e808f0ad4372800926d200ba021c047008612da037d01b213e0d4483d401b8036053200ec08f123e59a400c8ae28013001c603801d0e76002400e8c93000e13dc004801d033a01bc0478c93021a054c2728193024a327c8c987372056057404b415392162d845a5890d033d0496004801d033a01bc04784e50326324c1f9864902a60d348e5812502be1cdc8224153a05644640b58096821b002400e819d00de023c0c98c930032001c5468a8f09ca1cec54c8443160e08b4342834d151101be00e873b0022002400e801900de2b540c98c9307e61924003871708862c1c3328125291205243428607069a2ac2037c011053e02e439d8716803b00240038e11029200640ce806f002200745a78a930fae2e0200ec06f000e1d2c0ac819d0022006400480071c2205240c98a8d02a650144598789030e029c89888bf030a010c456917d07a6100c10d807100b20d042a2835d054e0a9425587530f0a0074192810c82b3054ca0288ad22fa002400393a71c21054e0c980110012001c708814907e6192400c819d153e24ec5ad893712e2067c3f18b3517321f4c3ad87890806061c03880590a8a144472681530ab2) (q (ReplayFast.packedGroup 6 0x5cc0ba80ff013a0acc03d40fb832e159c2b6820d056607c417440298b821b6c07d8169041a072401440fba0ce03ec2d4828281f702740b682b3103e01ea076c0451d160a6444d924325862b6206fc04501be2c047458ae881bf01140c9823101be234c468824711b24fdc4c9945109d6139c3ad88a70aae1d741aa8357040249c206fc285115a064ca2895291136490c8ad85fd0e562c72022d3f10089022e0618285106a155c1e3808b0f161b1ca2887e911722284227880f100e072c3b28041ac7201040c44045808a301c0c980df2a522b5206fc8b90089035645388b52301022e41688a701a9014e15c93b0808b0abc016c02d144e0adc363852f29124e12016c2b7005e09240168193008a014c06f9519204640bc07688ed02a61cc408386d4808b03ec12482b7032600b40a99022805b092415b8549057e11f43788881011603a40aa87770f0600b4a2484d907a2381c02283ae857f063401782b7270e014a124c02f056e14f412481530e6e0afc0c993ff1f46042c56e8a8e849309240c6802f056e4e1c29e8053056d092615b8249032614bc92742498e5e041c29e870b092614f401782b703263e0408580538492014a15fc19320350ae6453875d0f4d0ade9f88c06855f4fc45788e4d0d7a2ba41189384852f0a5c94742a38e1a2024180429d8902013c177425584aa01ba14cc52927d503de27081b708e203dc252428b86ea03dc0db4287a30e023a0dac1b5050e014c66082c100a6330432c8c5e850f06d4143808f05161c5ca3c889b22aa46a4029847f19810a2e0298cc1036a023c67f828b150a32b2145c053198206d41718bc7053e0b4c371956319650a1e57180110c820d0c0da822326c20a3c2ce8cad049a07d40d6847480a70a1c0a481b500a62b8c9f885e90211014e9f881b50516004414c8bc7050e1c2c14e808f04225acc02982f6853b25341434299a7e20a1c0a481b5273a0a2e29588a70fdd0a1e9f88109036a0a1c4248c98850f4fc4084801118be064c0da889d017607d2142d22f24a2035210cc219273104c6098800483e734240f94283820e1af48be925125960cfc67d9161104e580c55d86811a12183418e4029820e1694b559602804300a40108113079d09fe16582d0802b1c34178801484fb12ec13dc1650d2100d63868035059a0b142888170816b1b1c67d4007800e02d213cc007061909de0038772843f001c10f4273800e1572091c0070245099e0038c0484b7001c16a4257800e121a12ac0071429076e00381da84a7001c78f4251800e4e52123c00726d908de00396ce846b001c1334231800e526a116c00714e108860038a74842f001c3a34215800e282a107c007140d080e003896883ff001c5eb41fd800e31820f4c00716b1077e0038d168383001c58d41bb800e314a0dcc007191906d60038cbe8367001c67441b1800e326a0d4c00719bd06860038bbc833f001c690419d800e2fea0c7c007190905de0038cb482d7001c62b4159800e31ba0a9c007069505360038b64825b001c5b9412b800e2a72092c007172104360038c0c820b001c61540f5800e2ec2079c007189103960038af281b3001c57240d3800e2b5a068c00719ad02fe0038c7e8173001c65740af800e1b5a054c0a9015e441c24c8f52815f126c24a8f588153316488b4099a8ca2f3204bc70d07a60bdc0504089855e46aa040c2af01a501fe96b825508c601fc115870d079901fe96b825508c6150c115867d003d017e14f88af115a21fc92892a8807f001c047803f180e44c4599805d8a5e39343609384807f023c02e93f1007d0176003808f0db61b047a2829d00ba45946828005165214bc9e885db0c6a18dc21b8b212716344a02ec007011e0a747a28b2514c6173c07a8c07296234149298037115a344c928915f0fee2c8201fd131166900e61da8f4c806b05d40bc80f3010100c633c867f06b500be0178aa90002001c01a8aa5006200bc5548039155e2ac42708ab30a662a842948aa719860dcc23886c724a61aa445783210646203c3a18845094a24bc5d58f230bda0efc3be81dd0fd62a8c1ee85d08073001c55986c7006a2a9431494b3005e00045544035800e2acc018802f155200142948aa6806300c455a80350cb22a8a01ac00700622ad401a8aa50dca1a345594035805e2aa40028aa7000e00c455a93cf156500c601793f1155100be0038aa3006200bc5598193006a2a9c649889d154100d60038ab30a924c6c41a8d2b156100c6003803515662ad430d8a89020e00e45538549154648fc45788ad101e21148be9251270600c40a68aaf0c761b1c9a688e9154238440a483410d361a543c88ab08073001c55a8ab30072226c98d949f115a17cc3954039800e2acc2929155108d00be5528039005e2aba01cc03f154e00e4558403f954a2ac40038ab309ca4a1a01cc007154a13945598039154214c49aa93a280732a8c01c80070cba2a9455986ef007e166404c403f800e1bbc34c865d154a2acc2ec87fd04ae123430b88370e4100e60038aa515662ac40bb8aa10c7e13942a48aad10ea0e7c27b8038806b001c2978ab28063001ca238ab2805f001c55983b11545007600380d080371c2c15e807511da1cc4202401983ce210a00bc0050a6e03a4b4a847d0df254043868011002e133c26981e52bca0c3c2b8815f0b1d) (ReplayFast.packedGroup 6 0x301c39b853d007a08c400a85e5026a003a00ac18d04ae026465c400b803614f401e8737180e005403a81411912002c06683bd2b7e0c346538cb70bc9005600d80350e6e014419e80bb00fe1bcc29e803d04621c2c01680c9002a02b49698025003e0ca499e81eb050e2e5413680dd12060c6c020401584620a4c05583bd285e120c00a40518a7a021413480ad00a20ef201ac01b180e0cb4b9e800b00ea519429e872f0069010609e804080eb006c29e803d046201d462d82571972064c04cc89d196207c405840758e6e006a024c23b02a5006ebbf82310132028403a8c07007a1c2c00d84fb0d3a001c196860f1fce01241d582de803708c404c80a100ea54b4603803d01ae0af4a19811917e6012400d800681af02640508c07007a146c96b844c80eb261c8a5823d027e01d2050c099007a146428d952d01d212141fc9523180e57a44a78cb71ffa3f140c08f0c813300f404c80a121be301c0af844d2c6a218204cc07104520264aff80d7289e4e6419e82f915d5035e04c80a102ae057c038815b2d2a08e406b87310112001c1f340d792725dfc01f409981420264603803d0e16113414283ab01ae130c08ac52f04ad02861bf8099807a132c04c80652efe495a04cc099007a132c0758231130e11f45d9834d022a01b48ec83f903064b5204cc03d09960edc6038289089900f627b95d9007a0f7cb268139028614f404c869d25a60af204cc53d08fa1bc426c870b0132145c0b2820b25aa01c415781d303ed0266141853d0462261c04c801f04d62f3204cd2d3179900f627b847d0a7a08c437895d90e1605bc16293a1060a0c5c19c83f904160f5c2328309100a05540b080a104820264057803c8673583c27b431789ee4764aec816509ee11f410583d708ca054c1848071047e074c79c81f7815e07da182c89709ed05be27b853d08fa188428b404182a601040b7429f82a6244a04cc09902f1074e0d381d302a508de5158f248357223c0ef405987ee0fcc310817902e6244ca3281550a2601640328bcd21be56f45048305035504261a780f1860e004206dc045015d01860a9806080e7144c160402d8de60d340e5802c80bf12e427b40318062279a016c2230e1a0b0412482f503e60c3c08e94650f8a036c3f3831e800f00b438382370d8e001c97e8bee805b0c5c02f8237007e0c8414f8c3927e200b4442852f01e20d645d7405f80be0c8401f405f86725c1411b870700be48fc901810880bf023c11b800500e60e54238805f25c50ce65f797051d1608da008cf8f00210a5e14b8010806300c40084097812e0042090c12100210ca61948010803f007c008432f9426004218fca8300210986130801083a7074c008431d8fee004218ccbe300210c4692a801083cb0794008430f88ba0042186ca1100210ace15980108613328c008430391ba0042180c61700210bf6201801085ef0f4c00842f5a4de0042148c291002109c61388010849f093c008420984120042178d60300210bbe1d4801085d3165c00842e5a47a0042171ccc300210946128801085b34d8400842d792ca004216acc7900210b4e97f801085a33f7400841e383c60042167c83d002102ee05d8010816f02dc00842cdaac60042165c98300210b16188801085830bdc008406380c6004215fd63300210ae693b8010855f176400842a78bc2004214cc5df00210a4e1498010851f1a0c00842898d020042143c67f00210a1633e8010850719ec00842758cf2004212fc6750021092632f80108463197400842018cb600420f9c641002107c631f801083d718ec00841cb851e00420e4c687002106be22c801082eb1184008411d8d12004207fcbff050d017e364805e819308a407f407f8ac601fa010c6f90041024e049834e810f032404340ff804621ca07ec645038a07ca07dc8af115a21fc92885f50e2503d6100876304021ebc3e487e5043a0a22045c52f0d8e1c54452875b032615542758557114e1d741ab83550402022a020d465008103be36d86e5036903b607a816b058607d2070c15302e9037617f811c819f1bdc2d640c384be0c2205ac62110b102565ff802880f7478c1eb80ee80571884013802b265e164c04a40458c2a188437c84d909a613cc96a81eb103901064ff80cf1a4d00a6014802d0082514413a8029008251448af86c7008a169c03d8ac303ea1b949298471158a22bc14684e10e8600bc2588be315820e7c55b407b978a010401494510d8e01142d3807b01762b8203dc029232e11bc3528041016a1b1c38985f3230222d43ae88af0e8622b42fa86250b4e4b2c37289d310fa02ec422874315a61c5c35484e11e460c8c5e08bab0afe0f7407080fd07261dfc2e84045802e301a020c029005a01042a4821680830104014802d04e9010644d9155005248fc9298041159e005c5654041914e1d74452875b11361e1c8aa88a1101e1b1c0c9852f13264f1c022835506ae13ac273872901860804349828919da1eb4020948e808b064c29785568053011407682470052226c8aa923f159900a602280ed048e1b1c573802f06ee234446980df22be02d419b871315762bbc2fc86250be611640d78af11a12222436d8f1d07de1c9c54882a7054a22bc45681070e8645f48b78149029e00a456d8bab125e2f8c5e085ed15da03743bc40298b82041c014880901f6)))) (q (q (ReplayFast.packedGroup 6 0x473c0cf82cd0355009e3b388990f8e15ec19382a110fd008e00280010a6e008401181f50056001429b81fd01de1ca44589289115e0b9c01382a907b203641a180b7017230c431887ed02ee16dc1294027800a14dc0134023800a000429b80ef00421ca445788450e8622c43ff87a525124fc4146847109c21aa44978bab1e46010c8ae8323064a0efc2db8023021a06840f48319020e0aa40c78c31017e07ac05b82f11782034c0d6811f0c7208741194023908a3c8c3a18bab077e24bc2708471051a1b04407865907ba00b418c80ed0406008a016c07d01e6008e052811f0ec61294418837d0ba1008600080050a6e03bc2b18729115e22b44229251004202548b081f51e4616dc0904021803e001429b81b5000203bc39488ad24a24b2c29986c7285a11c46058c3f0e2600a407d86590bea0a6c05b9341011d007e00080050a6e03bc39488ad24a24fac00280010a6e03bc39488af0e861f0445887ff2512157c2b385630042008c0028729115e21143a1880f0a6e096c146801f0cb20682015c0050a6e096a011c0ef037606d40dc8221033a08b4238865902160b0c4e293fb014a138c26f819f011e041c01182f30ba9008e0dd91cf03be0b5c15782d504ba447a010c005000214dc07787291162100494485670ac600840dd81b50372008c8e7952503be0b340cf40238b6e51d4077872911621ffc0dc8659014a06d423883e5045a08844578743033e048ca2e88ff07ba12dc21a83c703f2138c57e817f0bae4d644c24021800a000429b80ef0e5222bc4228743101e157c2b38563004207f418c8bab1e46007c2d0818e804300140008537004607d400285670a6e1c3401383d900420362013cf1d0299008e0008659000a14dc0778729115e21143a1880f0abe159c2b1801e80430d0c03982a303a1007e270885706ea24bc79181b7208644f42c083c50646030408f40198ac60482002c70d003e01c40cb81952d2a008c013802d00320014094847d0df207ec8fe80e902060084057860f02be00ac159807b0b3606fc10684f30b1d006600c802d803e0cbc0ae952c8033007c2b7856d00e2009ca9193f1004657a4b4a801903c600b40d181a5037a08341248dd52cd60044147826c805b0aac4148c8719160d3a00cc01f0ada01c4013952327e2008caf4819502062bec0af81530a32321c355834f0032020419a4021826247f4038847d01b6001200fc01f23fa1884098969500e24fc4a8080050df211f409480af008a04448f480210ae213cc016804d23de00c40e1827101360c7a018c62102a605e44a4805928ca0424585402d80ce020414f4021800a15a40f2401f80e2008c00f802d004202b403480cb09fa15c2010c01f00e221840108c8b01790086010801f00e2069c0d182bd098621840169695017a2f340b18153145e2d9c040823f016a01e41c680348043007c15e886100e208a4011870d020e00c401080bd19160bac13f85151612025a010c01f2d2a00c415e84c310c201c49f8834f191602240e286ab26fa0e243df849d004228ba018c071003e2184016857127e20d3c64581bd00c500b6038802300da01940568861005a00c401e814727e20c6c1a7403dad2a01c4011805b00ca02b451784c300da051417081c5071600d624e87be806301c40118065015a4fc44308229069e079c5e680110396054a016c2bd0043058c5e6401f80e208a4013811b003e008c08b8065015a5bc42b883070392004200fc071004e0f0c08d400da7e2000e005801f180e064c010800d03fe06cc1088e4d005a0524108870b069a5dfc2a0805f098e000c815833d0bc900b60d98e4d04621c2c1a6977f0192150402f805500623fc2006c021180e064c00f8151005a08442378151032614840068507105a1e2c29581870f520d3405182b9038100b6006819c8043301c00f800b1092008402e8bd48043064c108846f003a1b1c3f7852f1142226c45288a7101e46a43ad875d19da0d541ab84c90a5e21240c98c6d14064e142ab84eb09ce111407a401f980e002c00f8021032600b4047838103d100b60c9809129a60c843e9884b037100860c982310e1605640ff812d03660d34233832101ca0d540f981cb04120b4418787df023a06a40eb84010b6e195c83c401f832608c4005870b109200d4379834d2efe150401e83150042007c01683210b7a2f4c63689a7185100b65a6889d1675007ebbf854104620d3406486f30e1607c4016804f003e037c0a9822b203657a453695ff1a3e073408881350f1a002201ec0c91092064c1998355169a1f6c44e8bf9167600b406f40359092001c1998b26805b072c111830f04c208bc14e92050242164c17682b10226039a012c5330a4e09ca00dc2a70532013200ac2c102a5003e06280e080174fc400d800b001e057c29e803d0e6e301c86e811521b5003e005801b0a7a1444007870b0e5e1cdc00a9401080a01940a9930d0571005600d8737180e002c01e800f1806058cb1a82370616126437d400f980e00f400d853d00162f9439b963503921a4443282548017006c29e803d0e6e301c005807528ca02ec00781e11469003e12b8cb90a1e32c2005c01b0e6e14f4005870b2bfe003ca3280c72bd24b4c05d82c103320094011808500da04ec194801f070e0eb40f58287172a20fc0e781ef0b4a054c198400f8036) (q (ReplayFast.packedGroup 6 0x15bc0274041809e158c0278005035e008c15a832d002607240068533048900d67ed804e805f014c0278035005e005c30d8066806b16dc01a403da2aa50140294035806a014a017c03d0b6e00bc02981fd0cb204bc0da402f809e00f42db81b5064200bc000403d807a0074027801f00261654029403d809e097c01e805300261b94162821b0e52116c456403d8c36014a01ac035280900ee0a9909e806b509423d402f8d7a01dc5f8888b0be6544a010c6db002600248b580fe8027014c004804500a63c7403380528013004c01a803d0042039402982730fc61f442959289116a002491981a88043004c029803503661b6c1a1802104e60aa40e38809016e03440218727116222bc944880f108a0a2c0d8802f009a0bbc0d48c31007500f601a801303661b0402986db029209cc154803d0686071c05b880900c603441bc8023073618c41be81a900b6010c393403d8026014c01a81b304e60b9c36086db042a083c15a854901ca087402084ed09de053c0a580430e4e572ca3188b1115a21044058889080245f4a60869b054a00240d480e3007a1d943b387610eae20bc3be87510f2e34540ec85ab06be0d8425387190a690026166947501a216dc31988f90011010e0218052808300d40098053036609cc0728107056a0104021c65902b1010610e80530d821b6c10a820f0e4e572ca318d07115a202c4448323064a45f437f94c10b6e1a6ca3a81a9008e170c02182e906e6129468a877d0ece00f60c8828106ad00d67fb8052805f0d0c01a82968037107c2b3894e8027014c745803d00a6006c0098bd5005e00a4363836d18d900be010804a8027014c00d803d0552202400981c7016e018c66a812700ba3372009c01300371af400d802f0051006e01e804110121af402981f30596071c0e582d90446008c26a8063049a0a5c09081ad003611d491a8cd0808300f4020804b801a4372020c021005200dc029403d80a63a2c1a1802900261af4017d18511464a24029802f0d7a1b6c31b84771042012c166897e805f014c35e86db0c6e11dc410804b12fe319ca3a96a700bd004e0298af1104231b2004c0090b0a00bc009805f062a1b2c02985b7007a22bc4568845245e01dc020403d80a6501491f81b880270a3c144825f050616940348169007a008c1678012805f002402f85b705521f3c18a86cb00a600bc033cff7036500be36d8bf1280a17cc3ea400980be0a3c2db806700e20b74156802f00120864164820680130b6c0378167001a0022037c00d00dd01c62db828f00be019c139802f00e201cc0bd807480e701cc6a5800d015101ce2c285b700e603e4011407588e616142db84db00e201cc220802280e70a24141841b1a1200f41f8816d062501c636580530b6e0dcc790884112be087a033c3432416092c1398023011a213202fc0531d16019c02f8a23104200a2033c5b70eaa008c362862f0b0a0a240338071007b00f420e83f12bd501c604e80690656006c16384770097196402540698f9e05b42d240678b6e1d54011828905061034460889b06e6490c9d9841a80bf0a3c14183432be501662a4804e804b519413d4021809e00841a1803b004a2024010803b004a0aa402c82790686071c031805d8242088c14b801a80b708041a188af0faa203c42285b701ee0afc0d882ef04e10166010803b0a66000405b82770a4e0e6c0d94021809e0c7400e801e8007000c010405580060942029c003048d0146001854680230be4008404f8006085a006c003069d002e261815f129d000e00582b7001a4fc400182e70e7209ca006d3f1180e002c006804f115231b2006d3f100ba0032027c6bd27e21322006c00b0a5e4fc4363800d0326014c664889d011e037c01dc2cb0045004e009856106a200ea022cff70259010e7fb80d0808306e498981b2805f00bc89881c080470104011816b0086000c005810503b64e743e9882b046a4f4a021c04100464fc40b540418082008c12340418d8e00749f8800b046a1c544508845180e0034868808b1851008e0118e8b0046186c02080d50a5611fc456925117f24b2c0148043003e2cec16c8c2280870cdc011c02300831c8c10b40238046007c02040238376010c0fa9541115e1d0c391810d00462eaa021c017008304140a891792626043201ec1f1084100d630f8227044a0f02018c55f000900b617b801e80570c3400f4027829a0e7c0924023872207d4133839f229e03ca010c2490396024c15c401f8002001429b80ef003e008439488af0e86008c0dd81b5037211c432c802723ee0b0c1c88123229e0672013c1b90cb2001429b81b508e20f940778729115e1d0c45887ff092a126424b8027005610d40bf84b68057001429b81b508e206e4077872911661e2445787c111624a242b3856327e20e4409184af040200b40c581490062067406785b7055e00aa018c1b9000a14dc0da82e727f6023c1a7813707b20d0c0e0402d800a14dc0dc8123072206d4215914f033a0d3c7158cf4804f001429b81b509be138c0dc80ef0e5222cc3c485670ac6009c1c884af030a06240a480a308563a74aee89c0804f001429b80ef0e5222c43ff81b90cb202940da847107ca22d43ae88b30f1222bc3a18401251210bc21a84b706c6504c053802706a900ae8e781de804f0674238822d044221140138205263a) (ReplayFast.packedGroup 5 0x23c006802100510036027800d004606bc0f8806d013e142c0e5824e801b000c007808f0db61b1c26d800d0c6a4584299889b19ee45542db86db28ea2c5c0018a5f16a5003e001800f011e004400a802322c200f444d40158006013c007808f002206bc00581f1001a019402980210052027ca4694950c1a0b4c0e581ed010e0eea005c04f035e4e2c0054011809e0074001800f011e014c36d8013000a007c0f4856327163fbc09588ad22fa4e9c05d400f809e00340ca81010656051c08782a9089620240368009003a013c00f832f05c606bc07e816506d2465a006c04f032a00340808009003a013c00b801f065e02f443d802514ad0036001803e8017000401b80288007013c0058003005e06bc0904003809e003c0028013001a000a007c04f001600bc00c400b809e007401782b50016001400f8567065e092401680bb05fa015412c815302c20094b22800f0575002e0278013001600a2006c5330045002e45591868007013c005800d00060bec00885632239004600880030016003417f82fb005e0c04188400380160ad48f480150016006c02782b502a6000cb1a94650ade05c200dc00b0036000ca3282e48037013c00a8175035e15bc4894015802200540178301056a0484188953702a600e200ac02f00220c04005801501e2003200ac01b002a066a00dc01528ca05e200ac02f056a054c13782be80230ad40e58153009e00ec15a80150022072c0a98ef11fd605f48104011803a013c008801b002a002c00782b503920a1c13a802b00d604cc019870d003e0fcc024937303aa00e2019c00b001e004400a801b050e09d40158133001a00d4028402b80b2013c00580eb001a00bc08b96090956005c4f980cf052a38546b48e591b96399405986fd00660f2a00dc04f039215c200ad30f03960ad40a98f908023013c0058139002213cc1484011801604e4a0095dd056a090c0a98172801f0ad4991400b809e003c008800b056a49840ca801a8023013c0088563009e0044007856f09850046006800b001e00bc180801105e9003e00582b5285e4c34027802f00560ad4090815300760742005c00b001a00ac00a800e8057013c2b1856f2c6a2c7a007c02b001600bca328303009e002c01782b50242054c007803b831a2efa015c04f003a002c01780832bd2519401581210016020c15a8060802b098c061400b8016005415a801b8396054c7d2400b809e005415a856700360014005815b0072072c5349644802b013c00a8567001643f200ac4c3009e00ec772802f056a0d447d285631b960c2400a403b8ede405a006c00d00820ad4003832d005e048401d40418082))) (q (ReplayFast.packedGroup 2 0x5c029814d03d2501435488af000e1d0c18c8027175500060088001004614cc31a80531d161c6c44d915506e100060278003035e00440068009011e00040108029013e107474581dd001e2daa008c013009d003e1c28271049d0036027800d0026013c018800e801b013c0078031009e00240298003009e) (q (ReplayFast.packedGroup 1 0x51942b3827d009e0cbc04e82e307e607c4386800d017a09941548249017601540b2821300ad000e00e804f0006000400f808f0016013c0018001011e) (ReplayFast.packedGroup 0 0xe804f0002000c0068017000a007c1f99611065e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40367 : (runProg 6 (evenMask 217) (s40367,get4 s40367 0) p40367).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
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
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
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
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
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
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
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
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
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
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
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
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h29 h30 h32 h42 h47 h64 h78 h87 h93 h96 h103 h106 h110 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u31 := (R u32 (R u29 (R u15 Z1556 15) 29) 32)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u29 Z3123 29) 53) 57)
  have good : Claims4 f s40367 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3686,Z7412,(R u1 Z4 1)⟩,⟨(R u4 Z987 4),(R Z4638 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1933,(R Z5654 u103 103),Z1933,Z1933⟩,⟨(R u53 Z2731 53),(R Z6493 u30 30),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3839,(R (R Z7648 u30 30) u110 110),(R u65 Z208 65)⟩,⟨(R u32 Z1196 32),Z4729,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u121 Z2125 121),(R Z5742 u103 103),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u128 Z2902 128),Z6821,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u78 Z478 78),Z4256,(R (R Z7766 u30 30) u47 47),(R u78 Z478 78)⟩,⟨Z1377,Z5177,Z1377,Z1377⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z5847 u124 124),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R Z3074 u64 64),(R Z7013 u47 47),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z716 15),Z4484,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1739,Z5402,Z1739,Z1739⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6142,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3422,(R Z7193 u31 31),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3729,(R (R Z7449 u30 30) u110 110),(R u65 Z28 65)⟩,⟨(R u53 (R u29 Z1043 29) 53),Z4660,(R u53 (R u29 Z1043 29) 53),(R u53 (R u29 Z1043 29) 53)⟩,⟨(R Z1974 u110 110),Z5680,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2751 117),(R Z6549 u30 30),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z277,Z3876,(R Z7689 u30 30),Z277⟩,⟨(R u57 Z1244 57),Z5090,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u42 Z2157 42),Z5798,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u121 Z2931 121),Z6895,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4294,(R Z7800 u47 47),(R u4 Z551 4)⟩,⟨(R u32 Z1407 32),Z5315,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u42 Z2349 42),(R Z5866 u124 124),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R Z3209 u110 110),Z7057,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4504 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1787,(R Z5443 u103 103),Z1787,Z1787⟩,⟨Z2619,Z6246,Z2619,Z2619⟩,⟨Z3528,(R Z7245 u47 47),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3775,(R Z7476 u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1114,Z4688,Z1114,Z1114⟩,⟨Z2036,Z5696,Z2036,Z2036⟩,⟨(R u117 Z2783 117),Z6622,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4126,Z7712,(R u4 Z352 4)⟩,⟨(R Z1311 u30 30),Z5133,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2222,(R Z5815 u124 124),Z2222,Z2222⟩,⟨(R u57 (R u42 Z2949 42) 57),Z6925,(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4324,(R (R Z7837 u47 47) u110 110),(R u68 Z589 68)⟩,⟨(R (R (R u29 Z1473 29) u31 31) u61 61),Z5358,(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R (R u29 Z1473 29) u31 31) u61 61)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6010,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R u128 Z3304 128),Z7123,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨Z895,(R (R Z4542 u103 103) u124 124),Z895,Z895⟩,⟨(R u4 Z1831 4),Z5474,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2672,Z6318,Z2672,Z2672⟩,⟨Z3575,(R Z7279 u110 110),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3803,(R Z7553 u110 110),(R u68 Z166 68)⟩,⟨(R u87 Z1162 87),Z4708,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2076,(R Z5723 u103 103),Z2076,Z2076⟩,⟨(R u117 Z2843 117),(R (R Z6690 u47 47) u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z395 1),Z4169,(R (R Z7739 u30 30) u31 31),(R u1 Z395 1)⟩,⟨Z1338,Z5161,Z1338,Z1338⟩,⟨(R u42 Z2245 42),Z5831,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u57 Z3003 57),Z6966,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4356,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u1 Z1672 1),Z5386,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2487,Z6074,Z2487,Z2487⟩,⟨Z3351,(R Z7148 u110 110),Z3351,Z3351⟩⟩,⟨⟨Z945,(R Z4610 u124 124),Z945,Z945⟩,⟨Z1865,Z5492,Z1865,Z1865⟩,⟨Z2699,(R Z6390 u47 47),Z2699,Z2699⟩,⟨Z3618,(R Z7344 u31 31),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3696,Z7429,(R u1 Z13 1)⟩,⟨(R u68 Z1002 68),Z4642,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1939,(R Z5659 u103 103),Z1939,Z1939⟩,⟨(R u117 Z2737 117),Z6502,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3858,(R Z7655 u31 31),(R u65 Z218 65)⟩,⟨(R Z1205 u23 23),Z5073,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u42 Z2137 42),(R Z5748 u103 103),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z2908,Z6833,Z2908,Z2908⟩⟩,⟨⟨(R u15 Z506 15),(R Z4272 u103 103),(R (R Z7773 u31 31) u47 47),(R u15 Z506 15)⟩,⟨Z1388,Z5181,Z1388,Z1388⟩,⟨(R (R Z2319 u47 47) u61 61),Z5852,(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7024 u47 47),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),Z4488,(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨Z1761,Z5406,Z1761,Z1761⟩,⟨Z2576,Z6162,Z2576,Z2576⟩,⟨Z3465,(R Z7199 u47 47),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3738,(R Z7455 u31 31),(R u65 Z32 65)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z4668,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1981,(R Z5684 u124 124),Z1981,Z1981⟩,⟨(R u53 Z2755 53),(R Z6570 u31 31),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z304 u23 23),Z3880,(R (R Z7694 u30 30) u47 47),(R Z304 u23 23)⟩,⟨(R u121 Z1265 121),Z5095,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u42 Z2162 42),Z5802,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u121 Z2936 121),Z6905,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4300,(R Z7808 u110 110),(R u4 Z560 4)⟩,⟨Z1422,Z5320,Z1422,Z1422⟩,⟨(R u42 Z2354 42),(R Z5870 u124 124),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),Z7075,(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4508,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1799,Z5448,Z1799,Z1799⟩,⟨Z2637,Z6262,Z2637,Z2637⟩,⟨Z3534,(R Z7259 u31 31),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3782,(R (R Z7483 u47 47) u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1119,Z4693,Z1119,Z1119⟩,⟨Z2044,Z5700,Z2044,Z2044⟩,⟨(R u117 Z2787 117),(R Z6642 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4132,(R Z7723 u110 110),(R u68 Z366 68)⟩,⟨Z1317,Z5137,Z1317,Z1317⟩,⟨Z2230,Z5819,Z2230,Z2230⟩,⟨(R u57 Z2953 57),Z6935,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z599,Z4337,(R (R Z7849 u47 47) u110 110),Z599⟩,⟨(R u78 Z1546 78),Z5362,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2454,Z6030,Z2454,Z2454⟩,⟨(R u128 (R Z3314 u96 96) 128),(R Z7129 u30 30),(R u128 (R Z3314 u96 96) 128),(R u128 (R Z3314 u96 96) 128)⟩⟩,⟨⟨Z905,(R Z4552 u103 103),Z905,Z905⟩,⟨(R u4 Z1837 4),Z5479,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2678,(R Z6334 u110 110),Z2678,Z2678⟩,⟨Z3586,(R Z7288 u110 110),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3809,(R Z7609 u47 47),(R u68 Z170 68)⟩,⟨(R u87 Z1167 87),Z4715,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R Z2080 u103 103),(R Z5727 u103 103),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2878,(R Z6727 u110 110),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z422 65),Z4176,(R (R Z7745 u30 30) u47 47),(R u65 Z422 65)⟩,⟨Z1343,Z5165,Z1343,Z1343⟩,⟨(R u42 Z2254 42),(R Z5835 u124 124),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u57 Z3013 57),Z6985,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4361,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u65 Z1694 65),Z5390,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u128 Z2497 128),(R Z6088 u110 110),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3357,(R Z7160 u47 47),Z3357,Z3357⟩⟩,⟨⟨(R u87 Z956 87),Z4616,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u53 Z1883 53),(R Z5496 u124 124),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R Z2714 u124 124),Z6422,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3633,(R (R Z7353 u30 30) u31 31),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3712,Z7437,(R u65 Z20 65)⟩,⟨(R u68 Z1010 68),Z4646,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1948,Z5672,Z1948,Z1948⟩,⟨(R u117 Z2741 117),(R Z6517 u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3862,(R Z7663 u110 110),(R Z249 u14 14)⟩,⟨(R u87 Z1215 87),Z5080,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u42 Z2143 42),(R Z5752 u103 103),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u57 Z2920 57),(R Z6848 u31 31),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z529,Z4281,(R Z7782 u31 31),Z529⟩,⟨Z1392,Z5185,Z1392,Z1392⟩,⟨Z2334,(R Z5857 u124 124),Z2334,Z2334⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7034 u47 47),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4493,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1765,Z5410,Z1765,Z1765⟩,⟨Z2585,Z6202,Z2585,Z2585⟩,⟨Z3491,(R Z7228 u30 30),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3756,Z7462,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1088,Z4674,Z1088,Z1088⟩,⟨(R Z2001 u47 47),Z5688,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2759 53),(R Z6582 u31 31),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3884,(R Z7700 u31 31),(R u4 Z335 4)⟩,⟨(R u121 Z1277 121),(R Z5099 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2210 u47 47),Z5806,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2940 121),Z6910,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4304 u124 124),(R Z7813 u110 110),(R u4 Z566 4)⟩,⟨(R Z1444 u124 124),(R Z5324 u124 124),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2362,Z5962,Z2362,Z2362⟩,⟨(R u128 Z3244 128),(R Z7079 u47 47),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z879,(R Z4524 u103 103),Z879,Z879⟩,⟨Z1815,Z5452,Z1815,Z1815⟩,⟨Z2662,(R Z6281 u47 47),Z2662,Z2662⟩,⟨Z3563,Z7266,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3787,(R Z7518 u110 110),(R u4 Z158 4)⟩,⟨Z1126,(R Z4698 u124 124),Z1126,Z1126⟩,⟨Z2055,Z5704,Z2055,Z2055⟩,⟨(R u53 Z2808 53),(R Z6658 u110 110),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4157,(R Z7728 u110 110),(R u68 Z373 68)⟩,⟨Z1328,(R Z5142 u103 103),Z1328,Z1328⟩,⟨Z2237,Z5823,Z2237,Z2237⟩,⟨(R u121 Z2977 121),Z6940,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u29 (R u15 Z615 15) 29),Z4342,(R u29 (R u15 Z615 15) 29),(R u29 (R u15 Z615 15) 29)⟩,⟨(R u32 Z1623 32),(R Z5367 u103 103),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2472,Z6046,Z2472,Z2472⟩,⟨Z3319,(R Z7135 u30 30),Z3319,Z3319⟩⟩,⟨⟨Z914,Z4600,Z914,Z914⟩,⟨(R u68 Z1853 68),Z5483,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2689,Z6350,Z2689,Z2689⟩,⟨Z3594,(R Z7298 u31 31),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3828,(R (R Z7627 u47 47) u110 110),(R u68 Z174 68)⟩,⟨(R u87 Z1176 87),(R Z4721 u124 124),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z5731 u103 103),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R Z2884 u64 64),(R Z6745 u47 47),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4180 u124 124),(R (R Z7755 u30 30) u110 110),(R u65 Z430 65)⟩,⟨(R Z1364 u31 31),(R Z5169 u124 124),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2267,Z5839,Z2267,Z2267⟩,⟨(R u121 Z3037 121),(R (R Z6997 u30 30) u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4368,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1706,(R Z5394 u124 124),Z1706,Z1706⟩,⟨(R Z2502 u110 110),Z6106,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3375,Z7176,Z3375,Z3375⟩⟩,⟨⟨Z970,Z4623,Z970,Z970⟩,⟨(R u117 Z1903 117),(R Z5500 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2718 u124 124),(R Z6454 u30 30),(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3644,(R Z7365 u31 31),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R Z7441 u47 47),(R u65 Z24 65)⟩,⟨(R u68 Z1016 68),Z4652,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1966,Z5676,Z1966,Z1966⟩,⟨(R u117 Z2747 117),Z6526,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3868,(R Z7675 u47 47),(R u78 Z263 78)⟩,⟨(R Z1234 u96 96),Z5084,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u42 Z2149 42),(R Z5793 u124 124),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u57 Z2927 57),(R Z6874 u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z544 u79 79),Z4286,(R (R Z7788 u31 31) u47 47),(R Z544 u79 79)⟩,⟨Z1398,Z5189,Z1398,Z1398⟩,⟨(R Z2344 u110 110),(R Z5861 u124 124),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R (R Z3183 u30 30) u61 61),Z7047,(R (R Z3183 u30 30) u61 61),(R (R Z3183 u30 30) u61 61)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4500,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1776,Z5414,Z1776,Z1776⟩,⟨Z2608,(R Z6222 u47 47),Z2608,Z2608⟩,⟨Z3500,(R Z7235 u47 47),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3761,Z7469,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1103,(R Z4681 u124 124),Z1103,Z1103⟩,⟨Z2032,Z5692,Z2032,Z2032⟩,⟨(R u53 Z2763 53),Z6606,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3954,Z7706,(R u4 Z345 4)⟩,⟨Z1296,Z5129,Z1296,Z1296⟩,⟨Z2216,(R Z5811 u124 124),Z2216,Z2216⟩,⟨(R u121 Z2945 121),(R Z6914 u47 47),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4310,(R (R Z7827 u47 47) u110 110),(R u68 Z581 68)⟩,⟨(R (R (R (R u29 Z1469 29) u30 30) u31 31) u61 61),Z5354,(R (R (R (R u29 Z1469 29) u30 30) u31 31) u61 61),(R (R (R (R u29 Z1469 29) u30 30) u31 31) u61 61)⟩,⟨Z2430,Z5986,Z2430,Z2430⟩,⟨Z3263,(R Z7108 u30 30),Z3263,Z3263⟩⟩,⟨⟨Z888,(R Z4536 u103 103),Z888,Z888⟩,⟨(R u4 Z1822 4),(R Z5460 u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2667,Z6302,Z2667,Z2667⟩,⟨Z3569,Z7273,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3795,Z7540,(R u68 Z162 68)⟩,⟨(R u87 Z1157 87),Z4703,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2070,(R Z5717 u103 103),Z2070,Z2070⟩,⟨(R u53 Z2820 53),(R Z6676 u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z384,Z4165,(R (R Z7735 u30 30) u31 31),Z384⟩,⟨Z1334,(R Z5147 u103 103),Z1334,Z1334⟩,⟨Z2241,Z5827,Z2241,Z2241⟩,⟨Z2999,Z6960,Z2999,Z2999⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4350,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z5371 u103 103),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6058,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3331,(R (R Z7141 u31 31) u110 110),Z3331,Z3331⟩⟩,⟨⟨(R Z938 u23 23),Z4606,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u68 Z1860 68),Z5487,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2693,Z6370,Z2693,Z2693⟩,⟨Z3614,(R Z7304 u47 47),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3832,(R Z7639 u110 110),(R u1 Z186 1)⟩,⟨(R u87 Z1180 87),(R Z4725 u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u57 Z2095 57),(R Z5737 u103 103),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 Z2894 128),(R Z6789 u110 110),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u42 Z450 42),Z4186,(R (R Z7760 u30 30) u47 47),(R u42 Z450 42)⟩,⟨Z1372,Z5173,Z1372,Z1372⟩,⟨(R Z2290 u106 106),Z5843,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3041 121),(R (R Z7005 u31 31) u110 110),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4478,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u42 Z1723 42),Z5398,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6122,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3412,Z7182,Z3412,Z3412⟩⟩,⟨⟨(R u4 Z980 4),Z4629,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1917 117),Z5505,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2725 53),Z6474,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3675,(R Z7385 u47 47),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,Z7418,(R u1 Z6 1)⟩,⟨(R u4 Z989 4),(R Z4639 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1935,(R Z5656 u103 103),Z1935,Z1935⟩,⟨(R u53 Z2732 53),(R Z6494 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3840,(R (R Z7649 u30 30) u47 47),(R u65 Z212 65)⟩,⟨(R u32 Z1197 32),Z4730,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 Z2126 121),(R (R Z5744 u103 103) u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 Z2903 128),Z6823,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R Z490 u106 106),Z4266,(R Z7770 u31 31),(R Z490 u106 106)⟩,⟨Z1378,Z5178,Z1378,Z1378⟩,⟨Z2295,Z5848,Z2295,Z2295⟩,⟨(R Z3075 u64 64),(R Z7018 u110 110),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R u15 Z727 15) u47 47),Z4485,(R (R u15 Z727 15) u47 47),(R (R u15 Z727 15) u47 47)⟩,⟨Z1744,Z5403,Z1744,Z1744⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6146,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3424,Z7195,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,(R (R Z7450 u30 30) u47 47),(R u65 Z29 65)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z4662 u124 124),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R Z1975 u110 110),Z5681,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2752 117),(R Z6550 u30 30),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z281,Z3877,(R Z7691 u30 30),Z281⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z5091 u103 103),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R u42 Z2159 42),(R Z5799 u124 124),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u121 Z2932 121),(R Z6898 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4296,Z7803,(R u4 Z554 4)⟩,⟨(R u32 Z1412 32),(R Z5316 u103 103),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2350,(R Z5867 u124 124),Z2350,Z2350⟩,⟨Z3211,Z7070,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z840 65),Z4505,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,Z5445,Z1788,Z1788⟩,⟨Z2623,Z6250,Z2623,Z2623⟩,⟨Z3530,(R (R Z7248 u30 30) u31 31),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3776,(R Z7479 u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1116,Z4690,Z1116,Z1116⟩,⟨Z2038,Z5697,Z2038,Z2038⟩,⟨(R u117 Z2784 117),Z6630,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4127,(R Z7714 u110 110),(R u4 Z353 4)⟩,⟨(R Z1313 u30 30),Z5134,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2224,Z5816,Z2224,Z2224⟩,⟨(R u57 Z2950 57),Z6926,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4326 u103 103),(R Z7840 u47 47),(R u68 Z590 68)⟩,⟨(R u78 Z1543 78),Z5359,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z6014 u110 110),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R u128 (R Z3311 u124 124) 128),(R Z7124 u110 110),(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨Z897,(R (R Z4544 u103 103) u124 124),Z897,Z897⟩,⟨(R u4 Z1833 4),Z5475,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2674,Z6322,Z2674,Z2674⟩,⟨Z3579,(R Z7280 u47 47),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3805,(R Z7557 u110 110),(R u68 Z167 68)⟩,⟨(R u87 Z1163 87),(R Z4710 u124 124),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R Z2077 u103 103),(R Z5724 u103 103),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z6694 u110 110),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4170,(R Z7742 u30 30),(R u65 Z415 65)⟩,⟨Z1339,(R Z5162 u124 124),Z1339,Z1339⟩,⟨(R u42 Z2246 42),(R Z5832 u124 124),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u57 Z3010 57),(R Z6967 u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4358 u124 124),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1680,(R Z5387 u124 124),Z1680,Z1680⟩,⟨(R u128 Z2488 128),Z6078,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3352,(R Z7149 u47 47),Z3352,Z3352⟩⟩,⟨⟨(R u87 Z948 87),(R Z4612 u124 124),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1871,Z5493,Z1871,Z1871⟩,⟨Z2704,Z6394,Z2704,Z2704⟩,⟨Z3619,Z7348,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3707,(R Z7430 u110 110),(R u1 Z14 1)⟩,⟨(R u68 Z1004 68),Z4643,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1942,(R (R Z5660 u103 103) u124 124),Z1942,Z1942⟩,⟨(R u117 Z2738 117),Z6510,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3859,(R (R Z7656 u31 31) u110 110),(R u65 Z219 65)⟩,⟨(R u87 Z1209 87),Z5076,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R u42 Z2138 42),(R Z5749 u103 103),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u57 Z2914 57),(R Z6835 u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4277,(R Z7774 u31 31),(R u15 Z512 15)⟩,⟨Z1389,Z5182,Z1389,Z1389⟩,⟨(R Z2320 u61 61),(R Z5854 u124 124),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7027 u110 110),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),Z4490,(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨(R Z1762 u106 106),Z5407,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2581,Z6170,Z2581,Z2581⟩,⟨Z3467,Z7216,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3739,(R Z7456 u31 31),(R u65 Z33 65)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4670,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1984,Z5685,Z1984,Z1984⟩,⟨(R u53 Z2756 53),(R Z6577 u31 31),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u87 Z310 87),Z3881,(R Z7695 u30 30),(R u87 Z310 87)⟩,⟨(R u121 Z1270 121),Z5096,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,Z5803,Z2189,Z2189⟩,⟨(R u121 Z2937 121),Z6906,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4301 u124 124),(R Z7809 u47 47),(R u4 Z561 4)⟩,⟨Z1423,Z5321,Z1423,Z1423⟩,⟨Z2356,(R Z5872 u124 124),Z2356,Z2356⟩,⟨(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),Z7076,(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z859,Z4512,Z859,Z859⟩,⟨Z1805,Z5449,Z1805,Z1805⟩,⟨Z2639,Z6270,Z2639,Z2639⟩,⟨Z3546,(R Z7260 u31 31),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3783,(R Z7486 u47 47),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1123,Z4694,Z1123,Z1123⟩,⟨Z2046,Z5701,Z2046,Z2046⟩,⟨(R u117 Z2788 117),Z6646,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4142,(R Z7724 u47 47),(R u68 Z367 68)⟩,⟨Z1325,(R Z5139 u103 103),Z1325,Z1325⟩,⟨Z2233,(R Z5820 u124 124),Z2233,Z2233⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z6936 u30 30),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u29 (R u15 Z611 15) 29),Z4338,(R u29 (R u15 Z611 15) 29),(R u29 (R u15 Z611 15) 29)⟩,⟨(R (R Z1548 u93 93) u96 96),(R Z5364 u103 103),(R (R Z1548 u93 93) u96 96),(R (R Z1548 u93 93) u96 96)⟩,⟨Z2465,Z6034,Z2465,Z2465⟩,⟨(R u128 (R (R Z3315 u96 96) u124 124) 128),(R Z7132 u30 30),(R u128 (R (R Z3315 u96 96) u124 124) 128),(R u128 (R (R Z3315 u96 96) u124 124) 128)⟩⟩,⟨⟨Z908,Z4592,Z908,Z908⟩,⟨(R u4 Z1838 4),Z5480,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2679,(R Z6336 u110 110),Z2679,Z2679⟩,⟨Z3589,(R Z7290 u47 47),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3823,(R Z7615 u47 47),(R u68 Z171 68)⟩,⟨(R u87 Z1169 87),Z4716,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R Z2081 u103 103),(R Z5728 u103 103),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R Z2880 u64 64),Z6734,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4177 u124 124),(R Z7746 u30 30),(R u65 Z424 65)⟩,⟨Z1349,Z5166,Z1349,Z1349⟩,⟨(R u42 Z2255 42),(R Z5836 u124 124),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u57 Z3014 57),(R Z6988 u110 110),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4362,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u65 Z1698 65),Z5391,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2498,(R Z6090 u47 47),Z2498,Z2498⟩,⟨Z3359,(R Z7164 u47 47),Z3359,Z3359⟩⟩,⟨⟨Z958,Z4620,Z958,Z958⟩,⟨(R u53 Z1885 53),Z5497,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2715,Z6430,Z2715,Z2715⟩,⟨Z3635,(R (R Z7358 u30 30) u110 110),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,Z7438,(R u65 Z21 65)⟩,⟨(R u68 Z1012 68),Z4647,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1949,Z5673,Z1949,Z1949⟩,⟨(R u117 Z2742 117),(R Z6518 u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3863,(R Z7670 u47 47),(R Z250 u14 14)⟩,⟨(R u87 Z1218 87),Z5081,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R u42 Z2145 42),Z5789,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u57 Z2921 57),Z6858,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z535,Z4282,(R (R Z7783 u31 31) u110 110),Z535⟩,⟨Z1393,Z5186,Z1393,Z1393⟩,⟨Z2336,Z5858,Z2336,Z2336⟩,⟨(R (R (R Z3180 u30 30) u61 61) u64 64),Z7041,(R (R (R Z3180 u30 30) u61 61) u64 64),(R (R (R Z3180 u30 30) u61 61) u64 64)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4494,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1770,Z5411,Z1770,Z1770⟩,⟨Z2601,Z6210,Z2601,Z2601⟩,⟨Z3493,Z7232,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3758,Z7463,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1098 u30 30),Z4676,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2002 u47 47),Z5689,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2760 53),(R (R Z6586 u31 31) u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3885,(R (R Z7701 u31 31) u110 110),(R u4 Z339 4)⟩,⟨(R Z1282 u93 93),Z5100,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2212 u47 47),(R Z5808 u124 124),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2942 121),Z6911,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4306,(R Z7820 u47 47),(R u68 Z574 68)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5325,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u42 Z2365 42),Z5970,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u128 Z3245 128),Z7084,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z882,(R Z4528 u103 103),Z882,Z882⟩,⟨(R Z1816 u103 103),Z5453,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2663,Z6286,Z2663,Z2663⟩,⟨Z3564,(R Z7268 u110 110),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3789,(R (R Z7522 u30 30) u31 31),(R u68 Z159 68)⟩,⟨Z1127,(R Z4700 u124 124),Z1127,Z1127⟩,⟨Z2056,(R Z5705 u124 124),Z2056,Z2056⟩,⟨(R u53 Z2809 53),(R Z6662 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4159,(R Z7730 u47 47),(R u68 Z377 68)⟩,⟨Z1329,(R Z5144 u103 103),Z1329,Z1329⟩,⟨Z2238,Z5824,Z2238,Z2238⟩,⟨(R u121 Z2979 121),Z6941,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u29 Z618 29),Z4344,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R Z5368 u103 103),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6050,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3323,(R Z7137 u31 31),Z3323,Z3323⟩⟩,⟨⟨Z915,Z4602,Z915,Z915⟩,⟨(R u68 Z1854 68),Z5484,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2690,Z6354,Z2690,Z2690⟩,⟨Z3595,Z7300,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z175,Z3829,(R Z7633 u30 30),Z175⟩,⟨(R u87 Z1177 87),(R Z4722 u124 124),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z5732 u103 103),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R Z2885 u64 64),(R Z6760 u110 110),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4182,(R (R Z7756 u30 30) u47 47),(R u65 Z431 65)⟩,⟨(R Z1366 u31 31),Z5170,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2273,(R Z5840 u124 124),Z2273,Z2273⟩,⟨(R u121 Z3038 121),(R (R Z6998 u30 30) u47 47),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4470 u103 103),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1712,Z5395,Z1712,Z1712⟩,⟨Z2507,Z6110,Z2507,Z2507⟩,⟨Z3376,(R Z7178 u30 30),Z3376,Z3376⟩⟩,⟨⟨(R u4 Z973 4),Z4624,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1905 117),Z5501,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2721 53),Z6462,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3671,(R (R Z7366 u31 31) u110 110),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3721,(R (R Z7444 u30 30) u31 31),(R u65 Z25 65)⟩,⟨Z1023,Z4654,Z1023,Z1023⟩,⟨(R Z1971 u110 110),(R Z5677 u124 124),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2748 117),(R (R Z6534 u30 30) u31 31),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3873,(R Z7678 u110 110),(R u78 Z268 78)⟩,⟨Z1235,(R Z5085 u124 124),Z1235,Z1235⟩,⟨(R u42 Z2151 42),Z5794,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z2928 57),(R (R Z6878 u47 47) u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z545 u79 79),Z4288,(R Z7789 u31 31),(R Z545 u79 79)⟩,⟨(R u32 Z1400 32),(R Z5190 u124 124),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2345 u110 110),Z5862,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7050 u47 47),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4501 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1777,(R Z5415 u124 124),Z1777,Z1777⟩,⟨Z2609,Z6226,Z2609,Z2609⟩,⟨Z3505,Z7241,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3762,(R Z7470 u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1104,(R Z4682 u124 124),Z1104,Z1104⟩,⟨Z2033,Z5693,Z2033,Z2033⟩,⟨(R u117 Z2780 117),Z6610,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3958,Z7707,(R u4 Z346 4)⟩,⟨Z1302,Z5130,Z1302,Z1302⟩,⟨Z2219,Z5812,Z2219,Z2219⟩,⟨Z2946,Z6920,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z583 68),Z4311,(R Z7830 u47 47),(R u68 Z583 68)⟩,⟨(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61),Z5355,(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61),(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61)⟩,⟨Z2433,(R Z5994 u31 31),Z2433,Z2433⟩,⟨(R u128 Z3292 128),(R Z7109 u31 31),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨Z891,(R Z4538 u103 103),Z891,Z891⟩,⟨(R u4 Z1825 4),(R (R Z5461 u103 103) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2668,Z6306,Z2668,Z2668⟩,⟨Z3570,(R Z7274 u110 110),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3797,Z7541,(R u68 Z163 68)⟩,⟨(R u87 Z1158 87),Z4704,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2071,(R Z5718 u103 103),Z2071,Z2071⟩,⟨(R u117 Z2833 117),(R Z6678 u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z387,Z4166,(R (R Z7736 u30 30) u31 31),Z387⟩,⟨Z1335,Z5157,Z1335,Z1335⟩,⟨Z2242,Z5828,Z2242,Z2242⟩,⟨(R u57 Z3000 57),(R Z6962 u31 31),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4353,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5372 u103 103),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R Z2480 u64 64),(R Z6062 u30 30),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3337,(R (R Z7142 u31 31) u47 47),Z3337,Z3337⟩⟩,⟨⟨(R Z940 u23 23),Z4607,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u68 Z1862 68),Z5488,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2695,Z6378,Z2695,Z2695⟩,⟨Z3615,(R Z7328 u110 110),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3833,(R (R Z7643 u30 30) u31 31),(R u65 Z202 65)⟩,⟨(R u87 Z1181 87),(R Z4726 u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u57 Z2097 57),(R Z5739 u103 103),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u128 Z2896 128),Z6798,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u42 Z456 42),Z4187,(R Z7761 u30 30),(R u42 Z456 42)⟩,⟨Z1373,Z5174,Z1373,Z1373⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z5844 u124 124),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3060,(R (R Z7006 u31 31) u47 47),Z3060,Z3060⟩⟩,⟨⟨(R u15 Z706 15),Z4479,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u42 Z1726 42),Z5399,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6126,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3413,(R Z7184 u110 110),Z3413,Z3413⟩⟩,⟨⟨(R u4 Z982 4),Z4632,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1919 u103 103),(R Z5506 u124 124),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2726 53),(R Z6478 u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3677,(R Z7388 u110 110),Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3690,(R Z7419 u110 110),(R u1 Z8 1)⟩,⟨(R u4 Z990 4),(R Z4640 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1937,(R Z5657 u103 103),Z1937,Z1937⟩,⟨(R u53 Z2735 53),(R Z6497 u31 31),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3841,(R Z7650 u30 30),(R u65 Z213 65)⟩,⟨(R u32 Z1200 32),Z4731,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2128 121),(R Z5745 u103 103),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2904,(R Z6825 u110 110),Z2904,Z2904⟩⟩,⟨⟨Z493,Z4268,(R Z7771 u31 31),Z493⟩,⟨Z1379,Z5179,Z1379,Z1379⟩,⟨(R (R Z2316 u47 47) u61 61),(R Z5850 u124 124),(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨(R Z3077 u64 64),(R Z7019 u47 47),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),Z4486,(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨Z1750,Z5404,Z1750,Z1750⟩,⟨Z2560,Z6150,Z2560,Z2560⟩,⟨Z3427,Z7196,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R Z7451 u30 30),(R u65 Z30 65)⟩,⟨(R u117 Z1056 117),(R Z4664 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1976 u110 110),Z5682,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2753,(R (R Z6553 u30 30) u110 110),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z290 15),Z3878,(R Z7692 u30 30),(R u15 Z290 15)⟩,⟨(R u57 (R u29 Z1253 29) 57),Z5093,(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨(R u42 Z2160 42),Z5800,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u121 Z2933 121),Z6902,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4297,(R Z7805 u47 47),(R u4 Z555 4)⟩,⟨(R u32 Z1413 32),Z5318,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2351,Z5868,Z2351,Z2351⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7073 u31 31),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4506,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1789,Z5446,Z1789,Z1789⟩,⟨Z2634,(R Z6254 u30 30),Z2634,Z2634⟩,⟨Z3531,(R (R Z7253 u30 30) u110 110),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3778,(R Z7480 u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1117,Z4691,Z1117,Z1117⟩,⟨Z2039,Z5698,Z2039,Z2039⟩,⟨(R u117 Z2785 117),Z6634,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4128,(R Z7719 u110 110),(R u68 Z361 68)⟩,⟨Z1315,(R Z5135 u124 124),Z1315,Z1315⟩,⟨Z2225,Z5817,Z2225,Z2225⟩,⟨(R u57 Z2951 57),(R Z6928 u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4328 u103 103),(R (R Z7843 u47 47) u110 110),(R u68 Z592 68)⟩,⟨Z1544,(R Z5360 u124 124),Z1544,Z1544⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z6018 u47 47),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R u128 (R (R Z3312 u96 96) u124 124) 128),Z7126,(R u128 (R (R Z3312 u96 96) u124 124) 128),(R u128 (R (R Z3312 u96 96) u124 124) 128)⟩⟩,⟨⟨Z899,(R Z4546 u103 103),Z899,Z899⟩,⟨(R u4 Z1834 4),Z5477,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2675,Z6326,Z2675,Z2675⟩,⟨Z3581,(R Z7284 u47 47),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3806,(R (R Z7561 u47 47) u110 110),(R u68 Z168 68)⟩,⟨(R u87 Z1164 87),(R Z4712 u124 124),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R Z2078 u103 103),(R Z5725 u103 103),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z6696 u110 110),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4172,(R Z7743 u30 30),(R u65 Z418 65)⟩,⟨Z1340,Z5163,Z1340,Z1340⟩,⟨Z2248,Z5833,Z2248,Z2248⟩,⟨(R u57 Z3011 57),(R Z6978 u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4359 u124 124),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u65 Z1689 65),Z5388,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2489,Z6082,Z2489,Z2489⟩,⟨Z3353,(R Z7155 u47 47),Z3353,Z3353⟩⟩,⟨⟨Z952,Z4613,Z952,Z952⟩,⟨(R u53 Z1874 53),Z5494,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2705,Z6402,Z2705,Z2705⟩,⟨Z3620,(R Z7349 u110 110),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3708,(R Z7431 u47 47),(R u1 Z15 1)⟩,⟨(R u68 Z1006 68),Z4644,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1945,(R Z5661 u103 103),Z1945,Z1945⟩,⟨(R u117 Z2739 117),Z6513,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z228,Z3860,(R Z7658 u31 31),Z228⟩,⟨(R u87 Z1211 87),(R Z5077 u103 103),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R u42 Z2140 42),(R (R Z5750 u103 103) u124 124),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u57 Z2917 57),(R (R Z6839 u30 30) u31 31),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z517,Z4279,(R Z7777 u31 31),Z517⟩,⟨Z1390,Z5183,Z1390,Z1390⟩,⟨(R (R Z2321 u47 47) u61 61),Z5855,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7028 u47 47),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z758,Z4491,Z758,Z758⟩,⟨(R Z1763 u106 106),Z5408,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2582,Z6174,Z2582,Z2582⟩,⟨Z3488,Z7221,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,(R (R Z7457 u31 31) u110 110),(R u65 Z34 65)⟩,⟨Z1076,Z4672,Z1076,Z1076⟩,⟨Z1987,Z5686,Z1987,Z1987⟩,⟨(R u53 Z2757 53),(R Z6578 u31 31),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3882,(R Z7697 u31 31),(R (R Z329 u79 79) u103 103)⟩,⟨(R u121 Z1271 121),Z5097,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2193,(R Z5804 u124 124),Z2193,Z2193⟩,⟨(R u121 Z2938 121),(R Z6907 u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4302 u124 124),Z7810,(R u4 Z563 4)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5322,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u42 Z2359 42),Z5954,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R (R (R Z3237 u31 31) u47 47) u61 61),Z7077,(R (R (R Z3237 u31 31) u47 47) u61 61),(R (R (R Z3237 u31 31) u47 47) u61 61)⟩⟩,⟨⟨Z864,(R Z4518 u103 103),Z864,Z864⟩,⟨(R Z1813 u103 103),Z5450,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2660,Z6274,Z2660,Z2660⟩,⟨Z3547,(R (R Z7261 u31 31) u110 110),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3784,(R Z7512 u30 30),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1124,Z4696,Z1124,Z1124⟩,⟨Z2052,(R Z5702 u124 124),Z2052,Z2052⟩,⟨(R u117 Z2789 117),Z6653,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4148 u103 103),Z7725,(R u68 Z371 68)⟩,⟨Z1326,(R Z5140 u103 103),Z1326,Z1326⟩,⟨Z2235,Z5821,Z2235,Z2235⟩,⟨(R u57 Z2955 57),(R Z6937 u31 31),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z612 15),Z4339,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u87 Z1597 87),(R Z5365 u103 103),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2467,Z6038,Z2467,Z2467⟩,⟨(R u128 (R (R Z3316 u96 96) u124 124) 128),(R (R Z7133 u30 30) u110 110),(R u128 (R (R Z3316 u96 96) u124 124) 128),(R u128 (R (R Z3316 u96 96) u124 124) 128)⟩⟩,⟨⟨Z911,Z4596,Z911,Z911⟩,⟨(R u68 Z1848 68),Z5481,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2680,(R Z6338 u47 47),Z2680,Z2680⟩,⟨Z3591,Z7295,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3826,(R Z7620 u47 47),(R u68 Z172 68)⟩,⟨(R u87 Z1174 87),Z4718,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2082,(R (R Z5729 u103 103) u124 124),Z2082,Z2082⟩,⟨(R Z2881 u64 64),Z6743,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4178 u124 124),(R (R Z7751 u30 30) u47 47),(R u65 Z427 65)⟩,⟨Z1350,Z5167,Z1350,Z1350⟩,⟨(R u42 Z2256 42),Z5837,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u57 Z3015 57),(R Z6989 u47 47),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4364,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u65 Z1700 65),Z5392,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u128 Z2499 128),Z6094,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3372,Z7165,Z3372,Z3372⟩⟩,⟨⟨(R u87 Z961 87),Z4621,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u53 Z1887 53),Z5498,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R Z2716 u124 124),(R Z6434 u110 110),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3641,(R Z7363 u31 31),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,Z7439,(R u65 Z22 65)⟩,⟨(R u68 Z1013 68),Z4648,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1954,Z5674,Z1954,Z1954⟩,⟨(R u117 Z2744 117),(R Z6520 u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3864,Z7673,(R Z254 u14 14)⟩,⟨Z1221,Z5082,Z1221,Z1221⟩,⟨(R u42 Z2147 42),Z5791,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u57 Z2922 57),(R Z6860 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z540 u79 79),Z4283,(R (R Z7784 u31 31) u47 47),(R Z540 u79 79)⟩,⟨Z1394,(R Z5187 u124 124),Z1394,Z1394⟩,⟨Z2339,Z5859,Z2339,Z2339⟩,⟨(R (R (R Z3181 u30 30) u61 61) u64 64),(R Z7044 u31 31),(R (R (R Z3181 u30 30) u61 61) u64 64),(R (R (R Z3181 u30 30) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z797 78),Z4496,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1771,(R Z5412 u124 124),Z1771,Z1771⟩,⟨Z2602,Z6214,Z2602,Z2602⟩,⟨Z3495,Z7233,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3759,(R Z7464 u110 110),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1100 u30 30),Z4678,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2003 u47 47),(R Z5690 u124 124),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2761 53),(R Z6594 u31 31),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3886,(R (R Z7702 u31 31) u47 47),(R u4 Z340 4)⟩,⟨Z1288,Z5101,Z1288,Z1288⟩,⟨Z2213,Z5809,Z2213,Z2213⟩,⟨(R u121 Z2943 121),Z6912,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4308,(R Z7823 u110 110),(R u68 Z577 68)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5326,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2372 u14 14),Z5974,(R Z2372 u14 14),(R Z2372 u14 14)⟩,⟨(R u128 Z3246 128),Z7087,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z885,(R Z4532 u103 103),Z885,Z885⟩,⟨(R Z1817 u103 103),(R Z5456 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2665,Z6294,Z2665,Z2665⟩,⟨Z3566,(R Z7269 u47 47),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3791,(R (R Z7527 u30 30) u110 110),(R u68 Z160 68)⟩,⟨Z1128,Z4701,Z1128,Z1128⟩,⟨Z2067,(R Z5706 u124 124),Z2067,Z2067⟩,⟨(R u53 Z2817 53),Z6666,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4160,(R (R Z7733 u30 30) u31 31),(R u68 Z378 68)⟩,⟨Z1330,(R (R Z5145 u103 103) u124 124),Z1330,Z1330⟩,⟨Z2239,(R Z5825 u124 124),Z2239,Z2239⟩,⟨(R u121 Z2981 121),(R Z6942 u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4346,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R Z5369 u103 103),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6052,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3325,(R Z7139 u31 31),Z3325,Z3325⟩⟩,⟨⟨Z916,Z4604,Z916,Z916⟩,⟨(R u68 Z1857 68),(R Z5485 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2691,Z6358,Z2691,Z2691⟩,⟨Z3596,Z7301,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3830,Z7637,(R u1 Z176 1)⟩,⟨(R u87 Z1178 87),(R Z4723 u124 124),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u57 (R u42 Z2091 42) 57),(R (R Z5735 u103 103) u124 124),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u128 Z2890 128),Z6785,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z436,Z4184,(R Z7757 u30 30),Z436⟩,⟨(R Z1367 u31 31),Z5171,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2275,Z5841,Z2275,Z2275⟩,⟨(R u121 Z3039 121),(R Z7003 u31 31),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4472 u103 103),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u42 Z1717 42),Z5396,(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6114,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3380,(R Z7179 u31 31),Z3380,Z3380⟩⟩,⟨⟨(R u4 Z976 4),Z4626,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1907 117),(R Z5503 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2722 53),Z6466,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3672,(R (R Z7367 u31 31) u47 47),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3722,(R Z7447 u30 30),(R u65 Z26 65)⟩,⟨(R u53 (R u29 Z1032 29) 53),Z4656,(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,⟨(R Z1972 u110 110),Z5678,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2749 117),(R Z6538 u30 30),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3874,(R (R Z7682 u47 47) u110 110),(R u78 Z269 78)⟩,⟨(R u57 Z1239 57),Z5086,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u42 Z2154 42),Z5796,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R (R u57 Z2929 57) u61 61),Z6886,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z546,Z4290,(R (R (R Z7791 u31 31) u47 47) u110 110),Z546⟩,⟨(R u32 Z1401 32),(R Z5191 u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2346 u110 110),Z5864,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u128 Z3197 128),Z7053,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4502 u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1779,(R Z5416 u124 124),Z1779,Z1779⟩,⟨Z2611,Z6234,Z2611,Z2611⟩,⟨Z3506,Z7242,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3763,(R Z7471 u47 47),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1105,(R Z4684 u124 124),Z1105,Z1105⟩,⟨Z2034,Z5694,Z2034,Z2034⟩,⟨(R u117 Z2781 117),(R Z6614 u110 110),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3966,(R Z7708 u110 110),(R u4 Z347 4)⟩,⟨(R Z1309 u30 30),Z5131,(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2220,Z5813,Z2220,Z2220⟩,⟨(R u57 Z2947 57),(R Z6922 u30 30),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4312,(R Z7833 u110 110),(R u68 Z586 68)⟩,⟨(R (R (R (R u29 Z1471 29) u30 30) u31 31) u61 61),Z5356,(R (R (R (R u29 Z1471 29) u30 30) u31 31) u61 61),(R (R (R (R u29 Z1471 29) u30 30) u31 31) u61 61)⟩,⟨Z2439,Z5998,Z2439,Z2439⟩,⟨(R u128 Z3293 128),(R Z7118 u30 30),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z892,(R Z4540 u103 103),Z892,Z892⟩,⟨(R u4 Z1827 4),(R Z5462 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2669,(R Z6310 u30 30),Z2669,Z2669⟩,⟨Z3572,(R Z7275 u47 47),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3799,(R Z7542 u110 110),(R u68 Z164 68)⟩,⟨(R u87 Z1160 87),Z4705,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2072,(R Z5721 u103 103),Z2072,Z2072⟩,⟨(R u117 Z2834 117),Z6682,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4167,(R (R (R Z7737 u30 30) u31 31) u110 110),(R u1 Z389 1)⟩,⟨Z1336,Z5158,Z1336,Z1336⟩,⟨(R u42 Z2243 42),(R Z5829 u124 124),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u57 Z3001 57),Z6963,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4354,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1659,Z5382,Z1659,Z1659⟩,⟨Z2485,(R Z6066 u31 31),Z2485,Z2485⟩,⟨Z3339,Z7145,Z3339,Z3339⟩⟩,⟨⟨(R Z942 u23 23),Z4608,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u68 Z1863 68),Z5490,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2696,Z6382,Z2696,Z2696⟩,⟨Z3616,(R Z7334 u31 31),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3835,(R Z7646 u30 30),(R u65 Z206 65)⟩,⟨Z1182,(R Z4727 u124 124),Z1182,Z1182⟩,⟨(R u121 Z2121 121),(R (R Z5740 u103 103) u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u128 Z2899 128),(R Z6802 u110 110),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R Z461 u14 14),Z4188,(R (R (R Z7763 u30 30) u47 47) u110 110),(R Z461 u14 14)⟩,⟨Z1374,(R Z5175 u124 124),Z1374,Z1374⟩,⟨(R (R Z2292 u106 106) u124 124),Z5845,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3072,Z7010,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z707 15),Z4480,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u42 Z1729 42),(R Z5400 u124 124),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6130 u30 30),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3417,(R Z7185 u47 47),Z3417,Z3417⟩⟩,⟨⟨(R u4 Z984 4),Z4636,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1924,(R Z5507 u124 124),Z1924,Z1924⟩,⟨(R u53 Z2728 53),(R Z6482 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3683,(R Z7389 u47 47),Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3691,Z7428,(R u1 Z9 1)⟩,⟨(R u68 Z999 68),Z4641,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1938,(R Z5658 u103 103),Z1938,Z1938⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6498 u31 31),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u65 Z214 65),Z3854,(R Z7654 u31 31),(R u65 Z214 65)⟩,⟨(R u32 Z1202 32),Z4732,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2131 u106 106),(R (R Z5747 u103 103) u124 124),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u128 Z2905 128),Z6831,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4270 u103 103),(R (R Z7772 u31 31) u110 110),(R u15 Z500 15)⟩,⟨Z1384,(R Z5180 u124 124),Z1384,Z1384⟩,⟨(R (R Z2318 u47 47) u61 61),(R Z5851 u124 124),(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨(R Z3078 u64 64),(R Z7023 u110 110),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),Z4487,(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨(R Z1760 u106 106),(R Z5405 u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2575,(R Z6154 u110 110),Z2575,Z2575⟩,⟨Z3460,(R Z7198 u110 110),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3737,(R Z7454 u31 31),(R u65 Z31 65)⟩,⟨(R u117 Z1059 117),Z4666,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1978,Z5683,Z1978,Z1978⟩,⟨(R u53 Z2754 53),(R (R Z6554 u30 30) u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u15 Z296 15),Z3879,(R (R Z7693 u30 30) u110 110),(R u15 Z296 15)⟩,⟨(R u57 (R u29 Z1254 29) 57),Z5094,(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R u42 Z2161 42),Z5801,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u121 Z2934 121),Z6904,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4298,Z7806,(R u4 Z557 4)⟩,⟨Z1418,Z5319,Z1418,Z1418⟩,⟨(R u42 Z2353 42),(R Z5869 u124 124),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z7074,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4507,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1793,Z5447,Z1793,Z1793⟩,⟨Z2635,(R Z6258 u31 31),Z2635,Z2635⟩,⟨Z3533,(R (R Z7254 u30 30) u47 47),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3780,Z7481,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1118,Z4692,Z1118,Z1118⟩,⟨Z2040,(R Z5699 u124 124),Z2040,Z2040⟩,⟨(R u117 Z2786 117),(R Z6638 u110 110),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4130,(R Z7720 u47 47),(R u68 Z365 68)⟩,⟨Z1316,Z5136,Z1316,Z1316⟩,⟨Z2228,Z5818,Z2228,Z2228⟩,⟨(R u57 (R u42 Z2952 42) 57),(R Z6929 u47 47),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨Z595,Z4336,(R Z7844 u110 110),Z595⟩,⟨(R u78 Z1545 78),Z5361,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6022,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R u128 (R (R Z3313 u96 96) u124 124) 128),(R (R Z7128 u30 30) u31 31),(R u128 (R (R Z3313 u96 96) u124 124) 128),(R u128 (R (R Z3313 u96 96) u124 124) 128)⟩⟩,⟨⟨Z901,(R Z4548 u103 103),Z901,Z901⟩,⟨(R u4 Z1836 4),(R Z5478 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2677,Z6330,Z2677,Z2677⟩,⟨Z3585,(R (R Z7287 u47 47) u110 110),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3808,(R Z7584 u110 110),(R u68 Z169 68)⟩,⟨(R u87 Z1165 87),Z4714,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R Z2079 u103 103),(R Z5726 u103 103),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2859,(R Z6702 u47 47),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z421 65),Z4174,(R (R Z7744 u30 30) u110 110),(R u65 Z421 65)⟩,⟨Z1341,Z5164,Z1341,Z1341⟩,⟨(R u42 Z2253 42),Z5834,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u57 Z3012 57),(R Z6979 u47 47),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4360 u124 124),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1692 65),Z5389,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u128 Z2490 128),(R Z6086 u110 110),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3355,(R Z7159 u110 110),Z3355,Z3355⟩⟩,⟨⟨(R u87 Z954 87),Z4614,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u53 Z1879 53),Z5495,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2713 u124 124),Z6418,(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3629,(R Z7350 u47 47),Z3629,Z3629⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,(R Z7434 u30 30),(R u1 Z18 1)⟩,⟨(R u68 Z1008 68),Z4645,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1947,(R Z5662 u103 103),Z1947,Z1947⟩,⟨(R u117 Z2740 117),Z6514,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z238,Z3861,Z7661,Z238⟩,⟨(R u87 Z1212 87),Z5079,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u42 Z2141 42),(R (R Z5751 u103 103) u124 124),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u57 Z2918 57),(R Z6846 u30 30),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z522,Z4280,(R (R Z7779 u31 31) u47 47),Z522⟩,⟨Z1391,(R Z5184 u124 124),Z1391,Z1391⟩,⟨Z2332,Z5856,Z2332,Z2332⟩,⟨Z3158,(R (R Z7031 u47 47) u110 110),Z3158,Z3158⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4492,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R Z1764 u106 106),(R Z5409 u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2584,Z6185,Z2584,Z2584⟩,⟨Z3489,(R Z7223 u110 110),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3745,(R (R Z7458 u31 31) u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1082,Z4673,Z1082,Z1082⟩,⟨(R Z1998 u47 47),Z5687,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2758 53),(R Z6581 u31 31),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z334,Z3883,(R Z7699 u31 31),Z334⟩,⟨(R u121 Z1276 121),Z5098,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2198,Z5805,Z2198,Z2198⟩,⟨(R u121 Z2939 121),(R Z6908 u31 31),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4303 u124 124),(R (R Z7812 u47 47) u110 110),(R u4 Z564 4)⟩,⟨(R (R Z1443 u96 96) u124 124),Z5323,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u42 Z2360 42),Z5958,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u128 Z3243 128),(R Z7078 u110 110),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z871,(R Z4520 u103 103),Z871,Z871⟩,⟨(R Z1814 u103 103),(R Z5451 u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2661,(R Z6278 u110 110),Z2661,Z2661⟩,⟨Z3550,(R (R Z7262 u31 31) u47 47),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3786,Z7514,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1125,(R Z4697 u124 124),Z1125,Z1125⟩,⟨Z2053,Z5703,Z2053,Z2053⟩,⟨(R u53 Z2807 53),Z6654,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4156,(R (R Z7727 u47 47) u110 110),(R u68 Z372 68)⟩,⟨Z1327,(R Z5141 u103 103),Z1327,Z1327⟩,⟨Z2236,Z5822,Z2236,Z2236⟩,⟨(R u57 (R u42 Z2956 42) 57),Z6939,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u29 (R u15 Z613 15) 29),Z4340,(R u29 (R u15 Z613 15) 29),(R u29 (R u15 Z613 15) 29)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u96 96),(R Z5366 u103 103),(R (R (R Z1602 u79 79) u93 93) u96 96),(R (R (R Z1602 u79 79) u93 93) u96 96)⟩,⟨Z2469,Z6042,Z2469,Z2469⟩,⟨Z3317,(R (R Z7134 u30 30) u47 47),Z3317,Z3317⟩⟩,⟨⟨Z913,Z4598,Z913,Z913⟩,⟨(R u68 Z1851 68),Z5482,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2681,Z6342,Z2681,Z2681⟩,⟨Z3593,(R Z7297 u30 30),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3827,(R Z7624 u47 47),(R u68 Z173 68)⟩,⟨(R u87 Z1175 87),Z4720,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2083,(R Z5730 u103 103),Z2083,Z2083⟩,⟨(R Z2883 u64 64),(R Z6744 u110 110),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4179 u124 124),(R Z7754 u30 30),(R u65 Z428 65)⟩,⟨(R Z1363 u31 31),Z5168,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u42 Z2258 42),Z5838,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u121 Z3036 121),(R (R Z6992 u30 30) u31 31),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z699 78),Z4366,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u65 Z1703 65),Z5393,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u128 Z2500 128),Z6102,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3373,(R (R Z7167 u47 47) u110 110),Z3373,Z3373⟩⟩,⟨⟨Z967,Z4622,Z967,Z967⟩,⟨(R u53 Z1891 53),Z5499,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2717 u124 124),Z6442,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3642,(R Z7364 u31 31),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R Z7440 u110 110),(R u65 Z23 65)⟩,⟨(R u68 Z1015 68),Z4650,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1957,Z5675,Z1957,Z1957⟩,⟨(R u117 Z2745 117),Z6525,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3866,(R Z7674 u110 110),(R u78 Z262 78)⟩,⟨Z1224,Z5083,Z1224,Z1224⟩,⟨(R u42 Z2148 42),Z5792,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u57 Z2926 57),(R Z6866 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4284,(R (R Z7787 u31 31) u110 110),(R Z541 u79 79)⟩,⟨(R u32 Z1395 32),Z5188,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2342 u110 110),(R Z5860 u124 124),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R (R (R Z3182 u30 30) u61 61) u64 64),Z7045,(R (R (R Z3182 u30 30) u61 61) u64 64),(R (R (R Z3182 u30 30) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z799 78),Z4498,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1773,Z5413,Z1773,Z1773⟩,⟨Z2607,(R Z6218 u110 110),Z2607,Z2607⟩,⟨Z3498,(R Z7234 u110 110),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3760,(R Z7465 u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1101 u30 30),Z4680,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2030,Z5691,Z2030,Z2030⟩,⟨(R u53 Z2762 53),Z6602,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z3930 u103 103),(R Z7703 u31 31),(R u4 Z341 4)⟩,⟨Z1291,(R Z5127 u103 103),Z1291,Z1291⟩,⟨(R Z2215 u47 47),Z5810,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2944 121),(R Z6913 u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4309,(R Z7824 u47 47),(R u68 Z580 68)⟩,⟨(R u29 Z1464 29),(R Z5352 u103 103),(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨Z2428,Z5982,Z2428,Z2428⟩,⟨(R u128 Z3247 128),(R Z7091 u110 110),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z887,(R Z4534 u103 103),Z887,Z887⟩,⟨Z1818,(R Z5458 u103 103),Z1818,Z1818⟩,⟨Z2666,Z6298,Z2666,Z2666⟩,⟨Z3568,Z7272,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3794,(R (R Z7528 u30 30) u47 47),(R u68 Z161 68)⟩,⟨(R u87 Z1156 87),Z4702,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2068,Z5707,Z2068,Z2068⟩,⟨(R u53 Z2818 53),(R Z6674 u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4164,(R (R Z7734 u30 30) u31 31),(R u68 Z379 68)⟩,⟨Z1331,(R Z5146 u103 103),Z1331,Z1331⟩,⟨Z2240,Z5826,Z2240,Z2240⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z6943 u47 47),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u78 Z634 78),Z4348,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R Z5370 u103 103) u124 124),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨(R (R Z2478 u47 47) u64 64),Z6054,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3327,(R Z7140 u31 31),Z3327,Z3327⟩⟩,⟨⟨Z917,Z4605,Z917,Z917⟩,⟨(R u68 Z1859 68),Z5486,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2692,(R Z6362 u30 30),Z2692,Z2692⟩,⟨Z3613,(R Z7303 u110 110),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3831,Z7638,(R u1 Z180 1)⟩,⟨(R u87 Z1179 87),(R Z4724 u124 124),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u57 (R u42 Z2093 42) 57),(R Z5736 u103 103),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u128 Z2893 128),Z6787,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z440,Z4185,(R (R Z7759 u30 30) u110 110),Z440⟩,⟨Z1368,Z5172,Z1368,Z1368⟩,⟨(R (R Z2289 u106 106) u124 124),Z5842,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u121 Z3040 121),(R Z7004 u31 31),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4477,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u42 Z1720 42),Z5397,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6118,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3382,Z7181,Z3382,Z3382⟩⟩,⟨⟨(R u4 Z978 4),Z4628,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1914 117),Z5504,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2724 53),Z6470,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3674,(R Z7379 u110 110),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3727,(R Z7448 u30 30),(R u65 Z27 65)⟩,⟨(R u53 (R u29 Z1041 29) 53),Z4658,(R u53 (R u29 Z1041 29) 53),(R u53 (R u29 Z1041 29) 53)⟩,⟨Z1973,Z5679,Z1973,Z1973⟩,⟨(R u117 Z2750 117),(R Z6542 u30 30),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z274 78),Z3875,(R (R Z7688 u30 30) u31 31),(R u78 Z274 78)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z5087,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R u42 Z2155 42),Z5797,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u121 Z2930 121),(R Z6892 u31 31),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4293,(R (R Z7792 u31 31) u110 110),(R u4 Z548 4)⟩,⟨(R u32 Z1406 32),Z5192,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2347,Z5865,Z2347,Z2347⟩,⟨(R u128 Z3199 128),Z7056,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4503 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1782,Z5417,Z1782,Z1782⟩,⟨Z2613,Z6238,Z2613,Z2613⟩,⟨Z3527,(R Z7244 u110 110),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z88,Z3764,(R Z7475 u110 110),Z88⟩,⟨Z1113,Z4686,Z1113,Z1113⟩,⟨Z2035,(R Z5695 u124 124),Z2035,Z2035⟩,⟨(R u117 Z2782 117),(R Z6618 u47 47),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4125,Z7710,(R u4 Z351 4)⟩,⟨(R Z1310 u30 30),Z5132,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2221,(R Z5814 u124 124),Z2221,Z2221⟩,⟨(R u57 Z2948 57),(R Z6923 u31 31),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4322,(R Z7834 u47 47),(R u68 Z587 68)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z5357,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R Z2448 u103 103),Z6006,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨(R u128 Z3298 128),Z7120,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨Z894,(R (R Z4541 u103 103) u124 124),Z894,Z894⟩,⟨(R u4 Z1828 4),Z5473,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2671,(R Z6314 u31 31),Z2671,Z2671⟩,⟨Z3574,Z7278,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3801,(R Z7543 u47 47),(R u68 Z165 68)⟩,⟨(R u87 Z1161 87),Z4706,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2073,(R (R Z5722 u103 103) u124 124),Z2073,Z2073⟩,⟨(R u117 (R u87 Z2836 87) 117),(R (R Z6689 u47 47) u110 110),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4168,(R (R (R Z7738 u30 30) u31 31) u47 47),(R u1 Z392 1)⟩,⟨Z1337,Z5159,Z1337,Z1337⟩,⟨(R u42 Z2244 42),Z5830,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u57 Z3002 57),Z6965,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4355,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u1 Z1663 1),Z5383,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u128 Z2486 128),Z6070,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3341,Z7147,Z3341,Z3341⟩⟩,⟨⟨(R u87 Z944 87),(R Z4609 u124 124),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u68 Z1864 68),(R Z5491 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2698,(R Z6386 u110 110),Z2698,Z2698⟩,⟨Z3617,Z7338,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3837,(R Z7647 u30 30),(R u65 Z207 65)⟩,⟨(R u32 Z1193 32),(R Z4728 u124 124),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u121 Z2123 121),(R Z5741 u103 103),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u128 Z2900 128),(R Z6814 u110 110),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u78 Z472 78),Z4254,(R (R Z7764 u30 30) u110 110),(R u78 Z472 78)⟩,⟨Z1375,Z5176,Z1375,Z1375⟩,⟨(R Z2293 u124 124),Z5846,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3073 u64 64),(R Z7012 u110 110),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z710 15),Z4482,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1735,Z5401,Z1735,Z1735⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6138,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3418,(R Z7192 u30 30),Z3418,Z3418⟩⟩,⟨⟨(R u4 Z986 4),(R Z4637 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1928,Z5508,Z1928,Z1928⟩,⟨(R u53 Z2729 53),Z6486,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3684,(R (R Z7392 u47 47) u110 110),Z3684,Z3684⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40367 ok40367)
