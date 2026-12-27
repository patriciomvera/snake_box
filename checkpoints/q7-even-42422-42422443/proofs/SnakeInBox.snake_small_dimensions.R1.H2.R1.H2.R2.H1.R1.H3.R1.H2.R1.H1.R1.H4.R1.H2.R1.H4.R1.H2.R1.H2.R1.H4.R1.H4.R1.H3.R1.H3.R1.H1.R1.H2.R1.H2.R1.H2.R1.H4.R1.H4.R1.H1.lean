import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def s39552 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3522845) (lf 14765113358) (lf 155653)) (node (lf 1384489) (lf 1008908580038639674) (lf 7674701309857208188966) (lf 1384489)) (node (lf 1026930679425286276) (lf 1035930175722176566) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 134705812644037) (lf 124809334931478) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1812045835) (lf 3408207) (lf 108861583835156) (lf 1812045835)) (node (lf 91277957943850287122169870) (lf 131950321729620) (lf 118760409858116) (lf 91277957943850287122169870)) (node (lf 12249124497688531386380) (lf 9371873833230728282170) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 893027) (lf 15235219512) (lf 893027) (lf 893027))) (node (node (lf 1220629) (lf 3449251) (lf 6936696432321592819738) (lf 1220629)) (node (lf 93091568007182266614972436) (lf 1144050653250650117) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 132505178579089) (lf 1026933971449708622) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057856721) (lf 990876589812301836) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1279055281669750796) (lf 98964972666932) (lf 96767761055776) (lf 1279055281669750796)) (node (lf 846779546229620890) (lf 9150620984139798331438) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 136904298930391) (lf 9372026976508780085344) (lf 136904298930391) (lf 136904298930391)) (node (lf 2039929) (lf 5903651735997144842254) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1204363) (lf 3244331) (lf 84672327663636) (lf 1204363)) (node (lf 12416524453) (lf 1144016568994218042) (lf 104465416306736) (lf 12416524453)) (node (lf 127008023044291) (lf 1026933971449659446) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805324288199) (lf 1022407286104293408) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 13758472331) (lf 3424599) (lf 7969687076654419230742) (lf 13758472331)) (node (lf 7010555477762724118670) (lf 1035945570965700694) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898132676) (lf 8855446063959214129210) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859787) (lf 124809335324742) (lf 1859787) (lf 1859787))) (node (node (lf 118207768879251) (lf 3473791) (lf 7305703371390492999706) (lf 118207768879251)) (node (lf 9002857885867424759956) (lf 1035923578652377134) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728707) (lf 8855473096552094679118) (lf 1728707) (lf 1728707)) (node (lf 811091) (lf 96766418878476) (lf 811091) (lf 811091))) (node (node (lf 1288063580033433614) (lf 1116991671687872517) (lf 7969876233336327274528) (lf 1288063580033433614)) (node (lf 69823216705583) (lf 837768492375031860) (lf 69823216705583) (lf 69823216705583)) (node (lf 1663131) (lf 1022405085738827788) (lf 1663131) (lf 1663131)) (node (lf 1121531563521802424) (lf 7010483402019495477262) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 188423) (lf 3359031) (lf 6494001592850987663380) (lf 188423)) (node (lf 11745452195) (lf 1144026463994478599) (lf 7674737348549831868472) (lf 11745452195)) (node (lf 7047094345) (lf 1144031961552699446) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243913) (lf 1022420480512458788) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 2214731791) (lf 3391845) (lf 7674593214670058078230) (lf 2214731791)) (node (lf 11879702673) (lf 1117015860944044037) (lf 11879702673) (lf 11879702673)) (node (lf 114912858267791) (lf 8486430127586663841868) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941709) (lf 15571116136) (lf 1941709) (lf 1941709))) (node (node (lf 5973155865) (lf 927837189676056622) (lf 7305766421785276301338) (lf 5973155865)) (node (lf 1515577) (lf 8265060175009817395246) (lf 1515577) (lf 1515577)) (node (lf 12618104419557713788998) (lf 1144037459110920276) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 991349) (lf 990906276626694156) (lf 991349) (lf 991349))) (node (node (lf 12013838499) (lf 5637586949) (lf 6936723459416915230756) (lf 12013838499)) (node (lf 12819243169) (lf 9150512901047276126260) (lf 12819243169) (lf 12819243169)) (node (lf 53332287299617) (lf 1022413881966198798) (lf 53332287299617) (lf 53332287299617)) (node (lf 17114783983) (lf 990883187016384526) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1187975) (lf 3178821) (lf 7010609506107596963860) (lf 1187975)) (node (lf 15906349221) (lf 1144027563506122757) (lf 7969885257028256448574) (lf 15906349221)) (node (lf 12175202411205714526218) (lf 7600977394952135344186) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 136904835915977) (lf 1044959919260631078) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11879587985) (lf 3285391) (lf 104463671476246) (lf 11879587985)) (node (lf 12550840499) (lf 1144039658604183652) (lf 12550840499) (lf 12550840499)) (node (lf 53331750412305) (lf 9371909871923351961676) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114718439) (lf 6936642381429482881036) (lf 17114718439) (lf 17114718439))) (node (node (lf 3959644179) (lf 1116988373152940037) (lf 127553684439066) (lf 3959644179)) (node (lf 1531963) (lf 1144009971320127534) (lf 1531963) (lf 1531963)) (node (lf 14430036119) (lf 8855464093750886432854) (lf 14430036119) (lf 14430036119)) (node (lf 8121147495) (lf 990873291411587086) (lf 8121147495) (lf 8121147495))) (node (node (lf 1368103) (lf 136347495350279) (lf 8560181053094384680996) (lf 1368103)) (node (lf 14161584323) (lf 8486529193584326639668) (lf 14161584323) (lf 14161584323)) (node (lf 123709622460577) (lf 1022431474555158548) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260681) (lf 8560136005003482988558) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 286731) (lf 3473695) (lf 6789077440436839301140) (lf 286731)) (node (lf 7046766631) (lf 1026922978548154426) (lf 108862791794726) (lf 7046766631)) (node (lf 47834058006599) (lf 927853678659469366) (lf 47834058006599) (lf 47834058006599)) (node (lf 9003074085041039229124) (lf 1022407285701640218) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10403029131) (lf 3539279) (lf 118757188632596) (lf 10403029131)) (node (lf 105015240155307) (lf 136347495596039) (lf 990910678565584966) (lf 105015240155307)) (node (lf 114912724082829) (lf 1035930175722389562) (lf 114912724082829) (lf 114912724082829)) (node (lf 909387) (lf 1022435875286089788) (lf 909387) (lf 909387))) (node (node (lf 99516071190675) (lf 3219847) (lf 7969714100451206758426) (lf 99516071190675)) (node (lf 101716973740181) (lf 810743596075876398) (lf 101716973740181) (lf 101716973740181)) (node (lf 8265082710607389065360) (lf 1144027563506171982) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1085498367919587504) (lf 7010483400919983849484) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 4228128795) (lf 1008905281503756340) (lf 101165807632416) (lf 4228128795)) (node (lf 4094124085) (lf 9372062977818008420398) (lf 4094124085) (lf 4094124085)) (node (lf 136904298930329) (lf 9371981942711529554020) (lf 136904298930329) (lf 136904298930329)) (node (lf 13872496543863466033208) (lf 6936669404126758780942) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1597587) (lf 3457327) (lf 6936696429023057936404) (lf 1597587)) (node (lf 15637881001) (lf 963882479503720524) (lf 114361021104176) (lf 15637881001)) (node (lf 8486466154191170060422) (lf 117653516222518) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143297191) (lf 1022420480244023328) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3154255887) (lf 3178841) (lf 6789122477532624715798) (lf 3154255887)) (node (lf 8781505959783715618958) (lf 1080981567373705302) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854107422429315212) (lf 8855464078357723643962) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 124809335406672) (lf 1941613) (lf 1941613))) (node (node (lf 117657945956486) (lf 113258757996549) (lf 6936804518712649908250) (lf 117657945956486)) (node (lf 31339772796967) (lf 7527109347266800336942) (lf 31339772796967) (lf 31339772796967)) (node (lf 48933972254741) (lf 9372026966613175435342) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023669) (lf 101164465455116) (lf 2023669) (lf 2023669))) (node (node (lf 794657) (lf 1144013269854748677) (lf 7969885240535582031904) (lf 794657)) (node (lf 8523341879) (lf 9150422829054728552500) (lf 8523341879) (lf 8523341879)) (node (lf 1843415) (lf 1022420478901846028) (lf 1843415) (lf 1843415)) (node (lf 25502318700) (lf 990879888481452046) (lf 25502318700) (lf 25502318700)))) (node (node (node (lf 1237127) (lf 3522871) (lf 7305658332095684329492) (lf 1237127)) (node (lf 11879669925) (lf 1008919575154917454) (lf 14765457464) (lf 11879669925)) (node (lf 14564270279) (lf 1117015860944044086) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642341) (lf 1022431475628900388) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3288473613) (lf 3359079) (lf 8560081966206000955414) (lf 3288473613)) (node (lf 1450129) (lf 1144037459580928096) (lf 1450129) (lf 1450129)) (node (lf 13893197967) (lf 963882476215369804) (lf 13893197967) (lf 13893197967)) (node (lf 7584211023) (lf 6124958620587021942796) (lf 7584211023) (lf 7584211023))) (node (node (lf 14563877015) (lf 963865983540641797) (lf 8560145018799807512602) (lf 14563877015)) (node (lf 11511025036863824265240) (lf 9371864819434403758126) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12618104419007622332438) (lf 1144039658134208596) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 958565) (lf 1044956069225103372) (lf 958565) (lf 958565))) (node (node (lf 1351717) (lf 123154362794038) (lf 990888686051000356) (lf 1351717)) (node (lf 12416589985) (lf 1026919677798547508) (lf 12416589985) (lf 12416589985)) (node (lf 193520556703776) (lf 15234875406) (lf 193520556703776) (lf 193520556703776)) (node (lf 3162371) (lf 7010555459613533536270) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1187973) (lf 3162439) (lf 8560136008302017871892) (lf 1187973)) (node (lf 1062952877965000868) (lf 117656670355540) (lf 114361960628286) (lf 1062952877965000868)) (node (lf 13758980235) (lf 8412634134196832010298) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388457) (lf 1022424879364341808) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1543675923) (lf 3457393) (lf 990900779739562006) (lf 1543675923)) (node (lf 12550824083) (lf 1080990363466727526) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192721) (lf 9150593979034708475980) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718383) (lf 81373255860236) (lf 17114718383) (lf 17114718383))) (node (node (lf 102264984453258) (lf 1144009971924451374) (lf 7010501426313609642016) (lf 102264984453258)) (node (lf 11584834534455803985946) (lf 9150548926545760272430) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 53332287348821) (lf 9371981935014948159574) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800663) (lf 5903633721598635327502) (lf 8523800663) (lf 8523800663))) (node (node (lf 56628003266595) (lf 139647037456438) (lf 6789194543922755797030) (lf 56628003266595)) (node (lf 1613893) (lf 8855473082258443518004) (lf 1613893) (lf 1613893)) (node (lf 843875) (lf 9932922900) (lf 843875) (lf 843875)) (node (lf 3244301) (lf 990896381156114446) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 82473304375316) (lf 1138821)) (node (lf 3825606697) (lf 1080966174076698682) (lf 127554489745446) (lf 3825606697)) (node (lf 56630687883331) (lf 1026932871938015286) (lf 56630687883331) (lf 56630687883331)) (node (lf 9003074083391570215076) (lf 1022420479841370138) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11476787339) (lf 3162451) (lf 5903651740395191353366) (lf 11476787339)) (node (lf 105015240155279) (lf 139646433132551) (lf 118761215164496) (lf 105015240155279)) (node (lf 121510062301381) (lf 8265105217603160948794) (lf 121510062301381) (lf 121510062301381)) (node (lf 13355938164704931299370) (lf 1044959920871243838) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 98966046916740) (lf 3441021) (lf 7010501423015074758682) (lf 98966046916740)) (node (lf 134702859493557) (lf 9371756733043346669614) (lf 134702859493557) (lf 134702859493557)) (node (lf 8855446076609772716176) (lf 8412724217184495861838) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1085497268139327664) (lf 7231862344203410636812) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1812127759) (lf 1026919677798285319) (lf 990895282852429856) (lf 1812127759)) (node (lf 1548475) (lf 963869282075590708) (lf 1548475) (lf 1548475)) (node (lf 1117012018962432152) (lf 9150666050922397696102) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136905775456441) (lf 7674539167076483022862) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 172037) (lf 3244337) (lf 990879888884105236) (lf 172037)) (node (lf 3959808043) (lf 1035940071326973957) (lf 127555160834096) (lf 3959808043)) (node (lf 4899528773) (lf 131948912214070) (lf 4899528773) (lf 4899528773)) (node (lf 8781695141208057757862) (lf 1022431475360464928) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 81605370723237347941498886) (lf 3318163) (lf 7674566193072293806102) (lf 81605370723237347941498886)) (node (lf 62125695688721) (lf 1144031961552699399) (lf 62125695688721) (lf 62125695688721)) (node (lf 43435743043599) (lf 9150620990736868098106) (lf 43435743043599) (lf 43435743043599)) (node (lf 893029) (lf 124809335472216) (lf 893029) (lf 893029))) (node (node (lf 2214797335) (lf 139647037456389) (lf 101165404979226) (lf 2214797335)) (node (lf 31339772698647) (lf 8264979110216524578862) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974708232082422267924) (lf 1035945568885194836) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023651) (lf 103363488743436) (lf 2023651) (lf 2023651))) (node (node (lf 15100813457) (lf 102258474139653) (lf 990906277968871456) (lf 15100813457)) (node (lf 17114325167) (lf 7896125296833490157620) (lf 17114325167) (lf 17114325167)) (node (lf 17114603735) (lf 1022435872064864268) (lf 17114603735) (lf 17114603735)) (node (lf 208914994790460) (lf 7674584203072756809742) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 204805) (lf 3359035) (lf 990888684977258516) (lf 204805)) (node (lf 12684976269) (lf 1026933973798649934) (lf 990899682778054716) (lf 12684976269)) (node (lf 15638012101) (lf 1117018059967332406) (lf 15638012101) (lf 15638012101)) (node (lf 66527500738601) (lf 1022413883576811558) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5436219409) (lf 3506535) (lf 101165136543766) (lf 5436219409)) (node (lf 16174686353) (lf 1035953267547095140) (lf 16174686353) (lf 16174686353)) (node (lf 8781587041621250719886) (lf 1080976068271833164) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7449927727) (lf 7674485122781442850828) (lf 7449927727) (lf 7449927727))) (node (node (lf 12416458905) (lf 1026916379263352837) (lf 990900780007997466) (lf 12416458905)) (node (lf 12416622761) (lf 8412643134799017001006) (lf 12416622761) (lf 12416622761)) (node (lf 16577667287) (lf 1117024657037197396) (lf 16577667287) (lf 16577667287)) (node (lf 7852564533) (lf 5682263785514463297550) (lf 7852564533) (lf 7852564533))) (node (node (lf 10773348927599102173188) (lf 126452763508790) (lf 990893084097576996) (lf 10773348927599102173188)) (node (lf 104466222547104) (lf 8265105214304626065460) (lf 104466222547104) (lf 104466222547104)) (node (lf 15101305041) (lf 1022407285298987028) (lf 15101305041) (lf 15101305041)) (node (lf 3449251) (lf 8560081961807954444302) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1253521) (lf 3293511) (lf 990896381558767636) (lf 1253521)) (node (lf 1062952877964951692) (lf 123154362794068) (lf 1044956072580546622) (lf 1062952877964951692)) (node (lf 1663171) (lf 9371864826031473524794) (lf 1663171) (lf 1663171)) (node (lf 136905372803241) (lf 124809335144496) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 12013707411) (lf 3424627) (lf 114359276273686) (lf 12013707411)) (node (lf 31339638579221) (lf 1144040758115811430) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912858317001) (lf 9150611993433217990732) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856716849) (lf 82472767504396) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1812111373) (lf 837768495663366196) (lf 6936723457217891975200) (lf 1812111373)) (node (lf 105016045559963) (lf 8855446057362144362542) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526426882121) (lf 8486529217773582450784) (lf 66526426882121) (lf 66526426882121)) (node (lf 7986667575) (lf 6936651389728249266190) (lf 7986667575) (lf 7986667575))) (node (node (lf 88859811084653856798556166) (lf 927843786745823290) (lf 96768163708966) (lf 88859811084653856798556166)) (node (lf 55531042086981) (lf 9372026952319524274228) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859747) (lf 1022407285433204758) (lf 1859747) (lf 1859747)) (node (lf 3277077) (lf 990899679691046926) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138823) (lf 3227943) (lf 6936669407425293664276) (lf 1138823)) (node (lf 11879653543) (lf 1116994971229945914) (lf 101166881374256) (lf 11879653543)) (node (lf 98531217821735768226848774) (lf 1144026463994478646) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563847118798886) (lf 1022435873004388378) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7453250302387237781643) (lf 3473749) (lf 7010456384819777716246) (lf 7453250302387237781643)) (node (lf 105015105904783) (lf 1008923973335646294) (lf 1044956074325377112) (lf 105015105904783)) (node (lf 130306960629957) (lf 9150548933142830039098) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941675) (lf 1044959921273897028) (lf 1941675) (lf 1941675))) (node (node (lf 5838675991) (lf 3359103) (lf 7010510430214329516058) (lf 5838675991)) (node (lf 103915996881045) (lf 95663149203502) (lf 103915996881045) (lf 103915996881045)) (node (lf 12470386349580669698066) (lf 9371954909019137376334) (lf 12470386349580669698066) (lf 12470386349580669698066)) (node (lf 958515) (lf 990883186882166796) (lf 958515) (lf 958515))) (node (node (lf 1288047087359016974) (lf 1080962874132037637) (lf 990896382364074016) (lf 1288047087359016974)) (node (lf 34638576148527) (lf 1116991671687888948) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810635) (lf 1022395190134030348) (lf 1810635) (lf 1810635)) (node (lf 136905641107641) (lf 6125039686479826386958) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1220741) (lf 3391797) (lf 7010501419716539875348) (lf 1220741)) (node (lf 1433771) (lf 1080976069815566412) (lf 7674701319752812838968) (lf 1433771)) (node (lf 5436416069) (lf 1026938369496236086) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243941) (lf 15235022880) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 927837190414786694) (lf 3473761) (lf 6125057705276382412822) (lf 927837190414786694)) (node (lf 1450159) (lf 1035951066443415557) (lf 1450159) (lf 1450159)) (node (lf 12322920480632667160590) (lf 9372062984415078187066) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16175177933) (lf 127558584336488) (lf 16175177933) (lf 16175177933))) (node (node (lf 3825410069) (lf 95666571755566) (lf 7969840201240773361690) (lf 3825410069)) (node (lf 93694038668630720082395158) (lf 9371783754641110941742) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106587207) (lf 1026943867054456916) (lf 48934106587207) (lf 48934106587207)) (node (lf 1859763) (lf 104463000387596) (lf 1859763) (lf 1859763))) (node (node (lf 2885984291) (lf 112159246352438) (lf 1044956070567280672) (lf 2885984291)) (node (lf 12819341489) (lf 9371864822732938641460) (lf 12819341489) (lf 12819341489)) (node (lf 2089167) (lf 1022398488803180558) (lf 2089167) (lf 2089167)) (node (lf 1720444884563640382) (lf 7010510423617259749390) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 335889) (lf 3506491) (lf 7674674278363839266836) (lf 335889)) (node (lf 12685025421) (lf 1080977169192976462) (lf 990910677894496316) (lf 12685025421)) (node (lf 1663051) (lf 1144040757645852726) (lf 1663051) (lf 1663051)) (node (lf 136904835916005) (lf 1022424878693253158) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14026940559) (lf 3309929) (lf 7674701301061115166742) (lf 14026940559)) (node (lf 3959873587) (lf 1080989263955099748) (lf 3959873587) (lf 3959873587)) (node (lf 62127843434573) (lf 8412679180088710447180) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194343) (lf 5682263784414951669772) (lf 16175194343) (lf 16175194343))) (node (node (lf 1269787) (lf 1080959575597105157) (lf 990910675612794906) (lf 1269787)) (node (lf 136901614280857) (lf 1008901980485746734) (lf 136901614280857) (lf 136901614280857)) (node (lf 135804250415255) (lf 8486511197877514797142) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443547829) (lf 6789068429939049660430) (lf 16443547829) (lf 16443547829))) (node (node (lf 12148088997) (lf 131948911968263) (lf 103365099356196) (lf 12148088997)) (node (lf 4765294659) (lf 8486511179185817124916) (lf 4765294659) (lf 4765294659)) (node (lf 15101206689) (lf 1022420479438716948) (lf 15101206689) (lf 15101206689)) (node (lf 3383707) (lf 8560117990604973473806) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1646745) (lf 3440973) (lf 107762072190996) (lf 1646745)) (node (lf 34637904994319) (lf 125353386082388) (lf 990900782826569796) (lf 34637904994319)) (node (lf 44535388872717) (lf 8412643141396086767674) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150634525732254580904) (lf 1022421581366280248) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14161207443) (lf 3252619) (lf 127553416003606) (lf 14161207443)) (node (lf 31339638464533) (lf 1117024658043895920) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556937) (lf 9372026965513663807564) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488510795824) (lf 6936669403027247153164) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 4093911061) (lf 927840484519739397) (lf 6936768493214165762080) (lf 4093911061)) (node (lf 105015911211163) (lf 8855464071760653877294) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426865689) (lf 8855473106447699329120) (lf 66526426865689) (lf 66526426865689)) (node (lf 17114783975) (lf 7674521152677973508110) (lf 17114783975) (lf 17114783975))) (node (node (lf 8486285992611741450374) (lf 963872580610506757) (lf 8560118003799113007142) (lf 8486285992611741450374)) (node (lf 125907840311491) (lf 102260219002934) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304280612) (lf 1022420479572934678) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326231) (lf 990906276760911886) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 286725) (lf 3359007) (lf 127552879132686) (lf 286725)) (node (lf 2751782949) (lf 1008908577555300359) (lf 990896382766727206) (lf 2751782949)) (node (lf 1026932878448541828) (lf 1080966172666970166) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 134705812644005) (lf 1044959918186889238) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 2885787659) (lf 3440975) (lf 990906277163565076) (lf 2885787659)) (node (lf 91277957943850287122137102) (lf 131950455947348) (lf 14765555780) (lf 91277957943850287122137102)) (node (lf 12249124496039062568972) (lf 963872580610719802) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 893003) (lf 1022421581634715708) (lf 893003) (lf 893003))) (node (node (lf 5704458261) (lf 3473785) (lf 7010483408616565243930) (lf 5704458261)) (node (lf 93091568025196665124454420) (lf 1144050653720461432) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 132506252353737) (lf 1035941170838667342) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057660081) (lf 84671790792716) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1279055281267048460) (lf 98965106884660) (lf 7010591498306157215776) (lf 1279055281267048460)) (node (lf 855786745484361882) (lf 9371981913024715604014) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 136903762043081) (lf 9372063005305799114848) (lf 136903762043081) (lf 136903762043081)) (node (lf 66527500640313) (lf 6125012664882062114830) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1335435) (lf 3359023) (lf 6051252713483388846100) (lf 1335435)) (node (lf 15637749925) (lf 927853678659469317) (lf 107763951239216) (lf 15637749925)) (node (lf 127008023109831) (lf 1080977167783411766) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805324288167) (lf 1022408385615937568) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 13758505101) (lf 3473751) (lf 990876590483390486) (lf 13758505101)) (node (lf 8781505959783715651750) (lf 1035945571099918422) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8117504253868195217548) (lf 9150593969139103825978) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859755) (lf 1044959921408114758) (lf 1859755) (lf 1859755))) (node (node (lf 83573018345606) (lf 3506559) (lf 7674638252865355120666) (lf 83573018345606)) (node (lf 9002839869819446395028) (lf 1080959575597170734) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728659) (lf 9150621001731984375886) (lf 1728659) (lf 1728659)) (node (lf 811059) (lf 6936804511016068513804) (lf 811059) (lf 811059))) (node (node (lf 1318945) (lf 1116991672560844852) (lf 990899680899006496) (lf 1318945)) (node (lf 8523341883) (lf 8264979113515059462196) (lf 8523341883) (lf 8523341883)) (node (lf 120960373571738) (lf 1022407284762116108) (lf 120960373571738) (lf 120960373571738)) (node (lf 9187586568371679461560) (lf 7231844330904412749838) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 319495) (lf 3408183) (lf 6789149498030877360148) (lf 319495)) (node (lf 12550791339) (lf 1144026464598868044) (lf 108863999754296) (lf 12550791339)) (node (lf 7047159881) (lf 1026943867054456886) (lf 7047159881) (lf 7047159881)) (node (lf 62129454243881) (lf 1022421580024102948) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 3288473615) (lf 3424613) (lf 8560036930209727168534) (lf 3288473615)) (node (lf 16174686383) (lf 1117015861816655968) (lf 16174686383) (lf 16174686383)) (node (lf 16040730831) (lf 8855365009061525962828) (lf 16040730831) (lf 16040730831)) (node (lf 1957999) (lf 5460875833932270125068) (lf 1957999) (lf 1957999))) (node (node (lf 10268893333) (lf 95663149137925) (lf 7674701303260138422298) (lf 10268893333)) (node (lf 66524279136309) (lf 8412634127599762243630) (lf 66524279136309) (lf 66524279136309)) (node (lf 12618104419557713788950) (lf 1035953265466703956) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121131109) (lf 114358605185036) (lf 8121131109) (lf 8121131109))) (node (node (lf 11476983971) (lf 8926167094) (lf 7674593222366639472676) (lf 11476983971)) (node (lf 12685090993) (lf 9371873829932193398836) (lf 12685090993) (lf 12685090993)) (node (lf 193520556769360) (lf 1022420479036063758) (lf 193520556769360) (lf 193520556769360)) (node (lf 17114783935) (lf 8560036925811680657422) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1253511) (lf 3195205) (lf 7674692292762348781588) (lf 1253511)) (node (lf 15906152589) (lf 1144027563976278094) (lf 990900782423916606) (lf 15906152589)) (node (lf 13893214411) (lf 918836584202731578) (lf 13893214411) (lf 13893214411)) (node (lf 136904835915945) (lf 15235072038) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14027071633) (lf 3375473) (lf 990899680227917846) (lf 14027071633)) (node (lf 12148170915) (lf 1144039658738401380) (lf 12148170915) (lf 12148170915)) (node (lf 62128917192781) (lf 8412724216084984234060) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911055) (lf 7010429357724455305228) (lf 16040911055) (lf 16040911055))) (node (node (lf 3959644171) (lf 1116988374025961518) (lf 6125057710773940551712) (lf 3959644171)) (node (lf 34638710399003) (lf 8265105211006091182126) (lf 34638710399003) (lf 34638710399003)) (node (lf 16577650839) (lf 9150611998930776129622) (lf 16577650839) (lf 16577650839)) (node (lf 8121147479) (lf 8559955861018387841038) (lf 8121147479) (lf 8121147479))) (node (node (lf 30239724216359) (lf 139646432886789) (lf 118758262374436) (lf 30239724216359)) (node (lf 13624729795) (lf 8855464075059188760628) (lf 13624729795) (lf 13624729795)) (node (lf 1013430876934635680) (lf 1022435872601735188) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3293449) (lf 103363622961166) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 286739) (lf 3490079) (lf 7010438369321756573716) (lf 286739)) (node (lf 3288670245) (lf 1026922978682372154) (lf 114360350015526) (lf 3288670245)) (node (lf 56630151028807) (lf 112155823800374) (lf 56630151028807) (lf 56630151028807)) (node (lf 9003074085041039229092) (lf 1022408385213284378) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11476770955) (lf 3244369) (lf 1044956069761974292) (lf 11476770955)) (node (lf 97318524510351) (lf 136348502523988) (lf 118760544075846) (lf 97318524510351)) (node (lf 121509793849541) (lf 1080966172667183162) (lf 121509793849541) (lf 121509793849541)) (node (lf 909355) (lf 1044959920737026108) (lf 909355) (lf 909355))) (node (node (lf 810731505810817156) (lf 3375485) (lf 990879889286758426) (lf 810731505810817156)) (node (lf 103915996995733) (lf 8264952088618760306734) (lf 103915996995733) (lf 103915996995733)) (node (lf 8855378520966094717072) (lf 8265105228598277226574) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8892402629997261095088) (lf 7969714092754625363980) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2214780943) (lf 1008905281637974068) (lf 7010609512704666730528) (lf 2214780943)) (node (lf 499771) (lf 837768490630168628) (lf 499771) (lf 499771)) (node (lf 1117015867454570696) (lf 9150666049822886068324) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 113643491687329514818043960) (lf 7010456380421731205134) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1597603) (lf 3522863) (lf 7010483405318030360596) (lf 1597603)) (node (lf 8560118009301034123428) (lf 1008918475777507404) (lf 990910677089189936) (lf 8560118009301034123428)) (node (lf 8486466157489772093574) (lf 123151745450038) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 135805189808295) (lf 1022421579755667488) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5301739535) (lf 3227993) (lf 6936696430122569564182) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 1117010363385823237) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898083468) (lf 9150611983537613340730) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194661) (lf 1044959922079203408) (lf 7584194661) (lf 7584194661))) (node (node (lf 117657878806662) (lf 9060384773) (lf 7010591495007622332442) (lf 117657878806662)) (node (lf 31339772796951) (lf 7600896323561772761134) (lf 31339772796951) (lf 31339772796951)) (node (lf 12544308436063486623812) (lf 9372062995410194464846) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007267) (lf 7010609501709550452748) (lf 2007267) (lf 2007267))) (node (node (lf 6509830169) (lf 1144013270325116980) (lf 990900780410650656) (lf 6509830169)) (node (lf 8523341871) (lf 9371783757939645825076) (lf 8523341871) (lf 8523341871)) (node (lf 1843407) (lf 1022421578413490188) (lf 1843407) (lf 1843407)) (node (lf 208914994790460) (lf 87970459942926) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 1368199) (lf 3227961) (lf 6789194534027151147028) (lf 1368199)) (node (lf 11879669901) (lf 1008919575289135182) (lf 127555697705016) (lf 11879669901)) (node (lf 15638012103) (lf 1144037459110920246) (lf 15638012103) (lf 15638012103)) (node (lf 62129454227529) (lf 1022435873675477028) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5435957261) (lf 3408231) (lf 96767089967126) (lf 5435957261)) (node (lf 1974449) (lf 1144037459110920199) (lf 1974449) (lf 1974449)) (node (lf 16040714439) (lf 1008918473160163404) (lf 16040714439) (lf 16040714439)) (node (lf 7584210991) (lf 6493893502061884063756) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805780629) (lf 963865986695086126) (lf 104463939911706) (lf 10805780629)) (node (lf 94300641405253634983526424) (lf 927837186387722286) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14564384979) (lf 1080990361923141716) (lf 14564384979) (lf 14564384979)) (node (lf 958549) (lf 14765096972) (lf 958549) (lf 958549))) (node (node (lf 55528894275619) (lf 125351036895237) (lf 8560081973902582349860) (lf 55528894275619)) (node (lf 855787295642878112) (lf 1080962874132299828) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1585320401054597152) (lf 1022399588717477908) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227907) (lf 7305703364793423233038) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1253509) (lf 3211591) (lf 103364025614356) (lf 1253509)) (node (lf 1062946280492531852) (lf 117656804573268) (lf 990910678028714046) (lf 1062946280492531852)) (node (lf 13893198019) (lf 8486421110491804434490) (lf 13893198019) (lf 13893198019)) (node (lf 136904835899593) (lf 1022425978875985968) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1812111379) (lf 3482023) (lf 8560181045397803286550) (lf 1812111379)) (node (lf 837768498751226002) (lf 1117019159478976517) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 101553310987325458780586000) (lf 9371954907919625748556) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040714415) (lf 7010438364923710062604) (lf 16040714415) (lf 16040714415))) (node (node (lf 2214813717) (lf 98959670804485) (lf 7305649331493499338784) (lf 2214813717)) (node (lf 11584825526706189451290) (lf 9371909855430677545006) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 66526426882133) (lf 9150666042126304673878) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523800631) (lf 6124994650483552600078) (lf 8523800631) (lf 8523800631))) (node (node (lf 56628540137507) (lf 918836583665713157) (lf 6936768496512700645414) (lf 56628540137507)) (node (lf 46734412161093) (lf 9150620987438333214772) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876195) (lf 15234924564) (lf 1876195) (lf 1876195)) (node (lf 3162383) (lf 8560145012202737745934) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 5903651739295679725588) (lf 1204357)) (node (lf 7046832169) (lf 1080966174210916410) (lf 6936804530807277813808) (lf 7046832169)) (node (lf 56630687948871) (lf 1035940071326974006) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892455) (lf 1022421579353014298) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 3375445) (lf 6493947550754970746902) (lf 13624270987)) (node (lf 131404458762415) (lf 139647037456468) (lf 1044956073788506192) (lf 131404458762415)) (node (lf 114912724033677) (lf 8412679170193105797178) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958125) (lf 15235268670) (lf 1958125) (lf 1958125))) (node (node (lf 98966248267908) (lf 3473789) (lf 6494001596149522546714) (lf 98966248267908)) (node (lf 101716973625493) (lf 837765192095285294) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167571) (lf 8486511193479468286030) (lf 5839167571) (lf 5839167571)) (node (lf 974965) (lf 990882087370522636) (lf 974965) (lf 974965))) (node (node (lf 4228079639) (lf 1035926877187244037) (lf 103364830920736) (lf 4228079639)) (node (lf 12685107381) (lf 1008905279020384308) (lf 12685107381) (lf 12685107381)) (node (lf 9150593986187843141784) (lf 9372026979807314968678) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905775325369) (lf 7969687072256372719630) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 303109) (lf 3260721) (lf 87970862596116) (lf 303109)) (node (lf 3154468875) (lf 1035940073407561804) (lf 7010609525898806263864) (lf 3154468875)) (node (lf 5436416071) (lf 136347495596086) (lf 5436416071) (lf 5436416071)) (node (lf 9076843046387410583718) (lf 1022435873407041568) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 783705509597364358) (lf 3375457) (lf 7969714098252183502870) (lf 783705509597364358)) (node (lf 1369121227842846736) (lf 1144031962157006934) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 12322920481182758551622) (lf 9371981919621785370682) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7315693645) (lf 1044959922616074328) (lf 7315693645) (lf 7315693645))) (node (node (lf 3825410071) (lf 810743599364210734) (lf 7010609509406131847194) (lf 3825410071)) (node (lf 34638307680295) (lf 8412553062806469427246) (lf 34638307680295) (lf 34638307680295)) (node (lf 12544308434414017740820) (lf 1080981565829988436) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023635) (lf 7674701295563557027852) (lf 2023635) (lf 2023635))) (node (node (lf 123156108083344) (lf 102263507337270) (lf 114359947362336) (lf 123156108083344)) (node (lf 140200551866543) (lf 8265060178308352278580) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114603727) (lf 124809334849548) (lf 17114603727) (lf 17114603727)) (node (lf 208914994790460) (lf 8560027918612425900046) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 335877) (lf 3391803) (lf 96766955749396) (lf 335877)) (node (lf 12685025445) (lf 1035941170838618117) (lf 107764756545596) (lf 12685025445)) (node (lf 14564335817) (lf 1144039658134208566) (lf 14564335817) (lf 14564335817)) (node (lf 108807456308923179341512744) (lf 1022418281623388198) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9731956877) (lf 3539303) (lf 7010609507207108591638) (lf 9731956877)) (node (lf 1466419) (lf 1035953267681312868) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 1117004865827668044) (lf 1712209) (lf 1712209)) (node (lf 8523735119) (lf 7969633027961332547596) (lf 8523735119) (lf 8523735119))) (node (node (lf 14563942553) (lf 1026916381478387758) (lf 108861986488346) (lf 14563942553)) (node (lf 12416622745) (lf 8855364992568851546158) (lf 12416622745) (lf 12416622745)) (node (lf 14564384919) (lf 1144046255204073556) (lf 14564384919) (lf 14564384919)) (node (lf 7852433461) (lf 5903624714399380570126) (lf 7852433461) (lf 7852433461))) (node (node (lf 11342749859) (lf 126452897726518) (lf 8560118002699601379364) (lf 11342749859)) (node (lf 104465954111648) (lf 8855401024664405458996) (lf 104465954111648) (lf 104465954111648)) (node (lf 15101304993) (lf 1022408384810631188) (lf 15101304993) (lf 15101304993)) (node (lf 3482023) (lf 96766553096206) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1384593) (lf 3342663) (lf 104463537258516) (lf 1384593)) (node (lf 1433647) (lf 125351037140997) (lf 14765506622) (lf 1433647)) (node (lf 1663115) (lf 927843783457488954) (lf 1663115) (lf 1663115)) (node (lf 9150666052579048063176) (lf 1044959919931719728) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14161191059) (lf 3473779) (lf 990910675344359446) (lf 14161191059)) (node (lf 29140480991253) (lf 1144040757645852679) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178595533) (lf 9371972922318135263308) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129454063665) (lf 5903651734897633214476) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 4093861909) (lf 918833285130780677) (lf 990883188224344096) (lf 4093861909)) (node (lf 103916399648923) (lf 9150593962542034059310) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526426882073) (lf 8855464099248444571744) (lf 66526426882073) (lf 66526426882073)) (node (lf 17114800375) (lf 7010438366023221690382) (lf 17114800375) (lf 17114800375))) (node (node (lf 88859811120682653817520134) (lf 927843786880041018) (lf 6936804525309719674918) (lf 88859811120682653817520134)) (node (lf 97926090784102505085681668) (lf 9372062981116543303732) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 1022408384944848918) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 107761669537806) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 7010456383720266088468) (lf 1204359)) (node (lf 12416524455) (lf 1144016568389681157) (lf 990895283926171696) (lf 12416524455)) (node (lf 118211393167559) (lf 113255335444534) (lf 118211393167559) (lf 118211393167559)) (node (lf 108203214782563297027211302) (lf 124809334964250) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1155085) (lf 3490133) (lf 7231817313704694988822) (lf 1155085)) (node (lf 105015105872015) (lf 1026938369496236037) (lf 14765719640) (lf 105015105872015)) (node (lf 121509793800333) (lf 9371909862027747311674) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958115) (lf 15235317828) (lf 1958115) (lf 1958115))) (node (node (lf 5838659603) (lf 3383707) (lf 91269800181786) (lf 5838659603)) (node (lf 134702322458773) (lf 963865983540707374) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761491) (lf 8486529207877977800782) (lf 1761491) (lf 1761491)) (node (lf 974947) (lf 6936768482219049484300) (lf 974947) (lf 974947))) (node (node (lf 1288063580436119574) (lf 1080962875541815348) (lf 104464342564896) (lf 1288063580436119574)) (node (lf 4228341815) (lf 1144013269854765108) (lf 4228341815) (lf 4228341815)) (node (lf 1810587) (lf 1022398488668962828) (lf 1810587) (lf 1810587)) (node (lf 136904835801273) (lf 6493974567954688507918) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1351813) (lf 3424565) (lf 7231862348601457147924) (lf 1351813)) (node (lf 1400995) (lf 1117004865827602437) (lf 990896383974686776) (lf 1400995)) (node (lf 5973286981) (lf 1035945568885194806) (lf 5973286981) (lf 5973286981)) (node (lf 66527500755045) (lf 1022408385884373028) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 927837190347636870) (lf 3490145) (lf 90170020102166) (lf 927837190347636870)) (node (lf 11879702673) (lf 1035951068658057312) (lf 11879702673) (lf 11879702673)) (node (lf 14027448523) (lf 927853679062138956) (lf 14027448523) (lf 14027448523)) (node (lf 1974509) (lf 1802339) (lf 1974509) (lf 1974509))) (node (node (lf 5972893717) (lf 837765197128482862) (lf 990895282449776666) (lf 5972893717)) (node (lf 93696104730989123407855654) (lf 7600977388355065577518) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106488855) (lf 1035951066443415636) (lf 48934106488855) (lf 48934106488855)) (node (lf 1728691) (lf 990899679556829196) (lf 1728691) (lf 1728691))) (node (node (lf 3422855203) (lf 113254932594693) (lf 14765260832) (lf 3422855203)) (node (lf 12819341473) (lf 8265069185507607035956) (lf 12819341473) (lf 12819341473)) (node (lf 17114521807) (lf 1022399588314824718) (lf 17114521807) (lf 17114521807)) (node (lf 210015244697662) (lf 7231871352502177021966) (lf 210015244697662) (lf 210015244697662)))) (node (node (node (lf 598033) (lf 3522875) (lf 7969822183543728963604) (lf 598033)) (node (lf 15906349233) (lf 1080977169327194190) (lf 118759872987196) (lf 15906349233)) (node (lf 5302231115) (lf 1117024657037197366) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803303) (lf 1022425978204897318) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10805715085) (lf 3359083) (lf 7969849206241004863510) (lf 10805715085)) (node (lf 3691405347) (lf 1117018060839911524) (lf 3691405347) (lf 3691405347)) (node (lf 44535523155985) (lf 8486466156383682871372) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114734831) (lf 5903624713299868942348) (lf 17114734831) (lf 17114734831))) (node (node (lf 221203) (lf 1080959577006932014) (lf 118757591285786) (lf 221203)) (node (lf 16711622825) (lf 1026916379263664174) (lf 16711622825) (lf 16711622825)) (node (lf 14430134471) (lf 8855446079352376918102) (lf 14430134471) (lf 14430134471)) (node (lf 136355885383860) (lf 6936642382528994508814) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 15369314469) (lf 131950455947318) (lf 990896382632509476) (lf 15369314469)) (node (lf 5570601027) (lf 8855446060660679245876) (lf 5570601027) (lf 5570601027)) (node (lf 123709890961617) (lf 1022421578950361108) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178761) (lf 101164599672846) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1646761) (lf 3457357) (lf 7674737328758622568468) (lf 1646761)) (node (lf 25841409253391) (lf 126450682986501) (lf 990906280384790596) (lf 25841409253391)) (node (lf 12249124497688531386436) (lf 8486430117691059191866) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9150666052579047833768) (lf 1022431476971077688) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 12013756563) (lf 3375481) (lf 6125039693076896153626) (lf 12013756563)) (node (lf 64325255864341) (lf 1144046255204073477) (lf 64325255864341) (lf 64325255864341)) (node (lf 132505178579145) (lf 9372062994310682837068) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312604388730732592) (lf 7010456379322219577356) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 4093911053) (lf 927840488210939956) (lf 7010555469509138186272) (lf 4093911053)) (node (lf 855787295844221098) (lf 9150611976940543574062) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 103971162662587912732344344) (lf 9150621011627589025888) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114783959) (lf 7969669057857863204878) (lf 17114783959) (lf 17114783959))) (node (node (lf 1035920284480454790) (lf 963872583764852794) (lf 101166210285606) (lf 1035920284480454790)) (node (lf 125907840344261) (lf 963872580610506806) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076771388835266596) (lf 1022425977131155478) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375389) (lf 114358739402766) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 548869) (lf 3408159) (lf 5682272796012252938260) (lf 548869)) (node (lf 3288670247) (lf 1008908580172857402) (lf 104464745218086) (lf 3288670247)) (node (lf 1026932878649892996) (lf 1116994970222805046) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 128108474179749) (lf 15234940950) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1812062219) (lf 3457359) (lf 114359142055956) (lf 1812062219)) (node (lf 91277957943849737030778894) (lf 136347495596037) (lf 127556503011396) (lf 91277957943849737030778894)) (node (lf 12249124497688531337228) (lf 1008908577555513402) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 892971) (lf 1022425979681292348) (lf 892971) (lf 892971))) (node (node (lf 5704687637) (lf 3506553) (lf 7231844337501482516506) (lf 5704687637)) (node (lf 103916265447603) (lf 810743594062610478) (lf 103916265447603) (lf 103916265447603)) (node (lf 132506252353681) (lf 1080977167783460942) (lf 132506252353681) (lf 132506252353681)) (node (lf 132506789224625) (lf 6493974566855176880140) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214813719) (lf 963869282075574277) (lf 7969822190140798730272) (lf 2214813719)) (node (lf 1548349) (lf 9150666020136072118318) (lf 1548349) (lf 1548349)) (node (lf 136903762043033) (lf 8855473108646722584676) (lf 136903762043033) (lf 136903762043033)) (node (lf 13872496543863466164312) (lf 6493947546356924235790) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1597579) (lf 3408175) (lf 6493974571253223391252) (lf 1597579)) (node (lf 12416589993) (lf 112155823800325) (lf 108863462883376) (lf 12416589993)) (node (lf 7896134315035445444742) (lf 1117005965339246646) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608413863) (lf 1022413883174158368) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 918813498284261508) (lf 3490135) (lf 84672461881366) (lf 918813498284261508)) (node (lf 8781442908838841073806) (lf 1080981565829988357) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707800064226900869260) (lf 9371954898024021098554) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1663147) (lf 15235334214) (lf 1663147) (lf 1663147))) (node (node (lf 963853893275631750) (lf 3539327) (lf 990888685379911706) (lf 963853893275631750)) (node (lf 9002857884217955877012) (lf 1116988373153005614) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48933972369477) (lf 9371981930616901648462) (lf 48933972369477) (lf 48933972369477)) (node (lf 679987) (lf 7010591487311040937996) (lf 679987) (lf 679987))) (node (node (lf 270361) (lf 1116991671687872519) (lf 107762877497376) (lf 270361)) (node (lf 4228309039) (lf 8486340042399976734772) (lf 4228309039) (lf 4228309039)) (node (lf 15101305037) (lf 1022408384273760268) (lf 15101305037) (lf 15101305037)) (node (lf 1121531562716496056) (lf 7674566188674247294990) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 581639) (lf 3424567) (lf 7010510426915794632724) (lf 581639)) (node (lf 12550758563) (lf 113255335444485) (lf 114361557975096) (lf 12550758563)) (node (lf 13490512069) (lf 1035951066443415606) (lf 13490512069) (lf 13490512069)) (node (lf 66527500755017) (lf 1022424878559035428) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5435957263) (lf 3457381) (lf 91269531746326) (lf 5435957263)) (node (lf 1450153) (lf 1117015860944044039) (lf 1450153) (lf 1450153)) (node (lf 14027448463) (lf 9150512914241415659596) (lf 14027448463) (lf 14027448463)) (node (lf 7584211047) (lf 5682236762817187397644) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805780631) (lf 95666437783598) (lf 7969849208440028119066) (lf 10805780631)) (node (lf 66524279136297) (lf 8855355985369596788782) (lf 66524279136297) (lf 66524279136297)) (node (lf 103367511405016791359471638) (lf 1080989262411497556) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121131093) (lf 990910674673270796) (lf 8121131093) (lf 8121131093))) (node (node (lf 12013854883) (lf 117653515976709) (lf 6789194542823244169252) (lf 12013854883)) (node (lf 12685090977) (lf 963869282075836468) (lf 12685090977) (lf 12685090977)) (node (lf 1585320401054597152) (lf 1022431474152505358) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 17114718399) (lf 91268994875406) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1384583) (lf 3227973) (lf 7969840197942238478356) (lf 1384583)) (node (lf 15906349197) (lf 1144027564110495822) (lf 108864402407486) (lf 15906349197)) (node (lf 13758980291) (lf 7896125300132025040954) (lf 13758980291) (lf 13758980291)) (node (lf 136905372803301) (lf 1022418282294476848) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14027202705) (lf 3408241) (lf 107762206408726) (lf 14027202705)) (node (lf 12148170899) (lf 1080990361923141637) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395921) (lf 8486511192379956658252) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040911023) (lf 7231790286609372577804) (lf 16040911023) (lf 16040911023))) (node (node (lf 12550627475) (lf 1144009971319816197) (lf 6493992592248802672672) (lf 12550627475)) (node (lf 11584834534455804051498) (lf 8412679163596036030510) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 9076770979996205891734) (lf 9371972927815693402198) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147447) (lf 81373390077966) (lf 8121147447) (lf 8121147447))) (node (node (lf 56628003282983) (lf 139646903238710) (lf 14765293604) (lf 56628003282983)) (node (lf 14161600707) (lf 9150611980239078457396) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 124809334915092) (lf 1859683) (lf 1859683)) (node (lf 3326217) (lf 7674701296663068655630) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548883) (lf 3522847) (lf 7969669061156398088212) (lf 548883)) (node (lf 3825541157) (lf 1035930177802911802) (lf 118758396592166) (lf 3825541157)) (node (lf 56630687899719) (lf 963882476215304246) (lf 56630687899719) (lf 56630687899719)) (node (lf 8707908163813707907236) (lf 1022413882771505178) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 13624254603) (lf 3260753) (lf 14765162516) (lf 13624254603)) (node (lf 105015240155303) (lf 139646433132549) (lf 14765572166) (lf 105015240155303)) (node (lf 112713566560397) (lf 1116994970223018042) (lf 112713566560397) (lf 112713566560397)) (node (lf 811051) (lf 15235252284) (lf 811051) (lf 811051))) (node (node (lf 83572884127876) (lf 3391869) (lf 87971265249306) (lf 83572884127876)) (node (lf 103916265447589) (lf 8855247898978539700270) (lf 103916265447589) (lf 103916265447589)) (node (lf 8855446076609906966672) (lf 8855401038958056620110) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1085498367919390896) (lf 990879888347234316) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 4228128791) (lf 1026919677798285317) (lf 7674692299359418548256) (lf 4228128791)) (node (lf 499765) (lf 927840484519755828) (lf 499765) (lf 499765)) (node (lf 1008925627905540248) (lf 9372026978707803340900) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 13872496542763149099064) (lf 7231817309306648477710) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 7158066364012550996100) (lf 3178801) (lf 7674566191972782178324) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1026932874152804428) (lf 118759067680816) (lf 1400875)) (node (lf 8486466157489704943750) (lf 125351037141046) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266394310) (lf 1022424878290599968) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3154239499) (lf 3277145) (lf 7010483406417541988374) (lf 3154239499)) (node (lf 1450033) (lf 1117010364258517078) (lf 1450033) (lf 1450033)) (node (lf 1695823) (lf 9371972912422530613306) (lf 1695823) (lf 1695823)) (node (lf 925805) (lf 15235416144) (lf 925805) (lf 925805))) (node (node (lf 1253401) (lf 117656804573189) (lf 7674674281662374150170) (lf 1253401)) (node (lf 34638441930791) (lf 837765193840148526) (lf 34638441930791) (lf 34638441930791)) (node (lf 12544182333624451366932) (lf 1008923970718318676) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007251) (lf 7969840193544191967244) (lf 2007251) (lf 2007251))) (node (node (lf 6509830161) (lf 1144013269854748679) (lf 108862389141536) (lf 6509830161)) (node (lf 12819325103) (lf 7600977391653600460852) (lf 12819325103) (lf 12819325103)) (node (lf 2089185) (lf 1022425976460066828) (lf 2089185) (lf 2089185)) (node (lf 25502318652) (lf 6125057700878335901710) (lf 25502318652) (lf 25502318652)))) (node (node (node (lf 1630343) (lf 3277113) (lf 6936768486617095995412) (lf 1630343)) (node (lf 12684976293) (lf 1026933971449659397) (lf 7231979464182001549372) (lf 12684976293)) (node (lf 14027399365) (lf 1035953265466703926) (lf 14027399365) (lf 14027399365)) (node (lf 62129454227497) (lf 1044959919126413348) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 3288604689) (lf 3424615) (lf 6936804516513626652694) (lf 3288604689)) (node (lf 16174686353) (lf 1144037459715145824) (lf 16174686353) (lf 16174686353)) (node (lf 13893165199) (lf 1026932871938080844) (lf 13893165199) (lf 13893165199)) (node (lf 8523735143) (lf 6936615359831718608908) (lf 8523735143) (lf 8523735143))) (node (node (lf 12416393365) (lf 1008901982968873006) (lf 7674737332057157451802) (lf 12416393365)) (node (lf 11511308765289750265880) (lf 7896134300734210031662) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 119311441748167) (lf 1117019159478976596) (lf 119311441748167) (lf 119311441748167)) (node (lf 958517) (lf 127552744914956) (lf 958517) (lf 958517))) (node (node (lf 10773132748219717271556) (lf 125353251864630) (lf 96768029491236) (lf 10773132748219717271556)) (node (lf 104466222612656) (lf 1116991671688134708) (lf 104466222612656) (lf 104466222612656)) (node (lf 1585320401054597152) (lf 1022401787740766228) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326211) (lf 7674638246268285353998) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1384581) (lf 3227975) (lf 7674701299961603538964) (lf 1384581)) (node (lf 1062952877965000844) (lf 123154228576340) (lf 8560262132181328658494) (lf 1062952877965000844)) (node (lf 1695947) (lf 8855355991966666555450) (lf 1695947) (lf 1695947)) (node (lf 136904835899561) (lf 1022431476434206768) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10134659219) (lf 3359091) (lf 108861718052886) (lf 10134659219)) (node (lf 1482805) (lf 1117019160351539302) (lf 1482805) (lf 1482805)) (node (lf 101553901350691461298454544) (lf 8486529206778466173004) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9372026984762097385646) (lf 7969669056758351577100) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 2214813709) (lf 98964972421172) (lf 90170691190816) (lf 2214813709)) (node (lf 11584834533905444192282) (lf 8412724199592309817390) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66526963769431) (lf 9372026971011221946454) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798679) (lf 6493929531958414721038) (lf 7986798679) (lf 7986798679))) (node (node (lf 56628540203047) (lf 918836587491065914) (lf 990888686185218086) (lf 56628540203047)) (node (lf 55530505183301) (lf 9371981916323250487348) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892579) (lf 1022401787874983958) (lf 1892579) (lf 1892579)) (node (lf 3195157) (lf 104463134605326) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 6493947549655459119124) (lf 1335429)) (node (lf 7046897705) (lf 1116994970222804997) (lf 990893084902883376) (lf 7046897705)) (node (lf 98530627489893313900199942) (lf 1080976068271767606) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273252903) (lf 1022425977399590938) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11476885643) (lf 3391829) (lf 6789095455934860443670) (lf 11476885643)) (node (lf 131403519221903) (lf 1008923970718318597) (lf 14765654096) (lf 131403519221903)) (node (lf 121510062301325) (lf 8486466146488078221370) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941731) (lf 1022425980218163268) (lf 1941731) (lf 1941731))) (node (node (lf 1237015) (lf 3506557) (lf 6789149501329412243482) (lf 1237015)) (node (lf 134702591025317) (lf 918829986595913774) (lf 134702591025317) (lf 134702591025317)) (node (lf 5704933443) (lf 8855446074954330406990) (lf 5704933443) (lf 5704933443)) (node (lf 958563) (lf 7010510422517748121612) (lf 958563) (lf 958563))) (node (node (lf 4228079631) (lf 1035926879268028468) (lf 7674701306558673305632) (lf 4228079631)) (node (lf 1548469) (lf 1026919677798301748) (lf 1548469) (lf 1548469)) (node (lf 1117015867454455960) (lf 9372063008604333998182) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 136905641238745) (lf 990876589946519566) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 565253) (lf 3309873) (lf 6493992585651732906004) (lf 565253)) (node (lf 3959775267) (lf 1035940073541779532) (lf 990895284463042616) (lf 3959775267)) (node (lf 5973286983) (lf 139646433132598) (lf 5973286983) (lf 5973286983)) (node (lf 9076870067985174806694) (lf 124809335013408) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 927820697673220230) (lf 3408225) (lf 990879889018322966) (lf 927820697673220230)) (node (lf 11216124826914795094032) (lf 1026943869269082208) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12322920481182758551566) (lf 9150666026733141884986) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 893005) (lf 14496325720) (lf 893005) (lf 893005))) (node (node (lf 5972893719) (lf 810743599498428462) (lf 7231970438291049119770) (lf 5972893719)) (node (lf 30239992635415) (lf 8855274920576303972398) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544308436063486509076) (lf 1117010363385823316) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2023603) (lf 7969849200743446724620) (lf 2023603) (lf 2023603))) (node (node (lf 1335331) (lf 102263641554998) (lf 990910676015448096) (lf 1335331)) (node (lf 139650796044462) (lf 8855355988668131672116) (lf 139650796044462) (lf 139650796044462)) (node (lf 1761487) (lf 1044959917515800588) (lf 1761487) (lf 1761487)) (node (lf 2089087) (lf 90169483231246) (lf 2089087) (lf 2089087)))) (node (node (node (lf 598021) (lf 3440955) (lf 6936804515414115024916) (lf 598021)) (node (lf 11879620749) (lf 1035941172919189582) (lf 990906279847919676) (lf 11879620749)) (node (lf 15638077641) (lf 1080990361923141686) (lf 15638077641) (lf 15638077641)) (node (lf 108807751488355205353373736) (lf 1022420480646676518) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10805715087) (lf 3211625) (lf 990895282181341206) (lf 10805715087)) (node (lf 3691421747) (lf 1080989263820882020) (lf 3691421747) (lf 3691421747)) (node (lf 44535523156041) (lf 1144026463994544204) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523735087) (lf 990869992742436876) (lf 8523735087) (lf 8523735087))) (node (node (lf 14564139161) (lf 1035923578652311557) (lf 990906277566218266) (lf 14564139161)) (node (lf 16711622837) (lf 9371873826633658515502) (lf 16711622837) (lf 16711622837)) (node (lf 135804250415303) (lf 1144050653250650196) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712114405) (lf 6124985643284297842702) (lf 16712114405) (lf 16712114405))) (node (node (lf 12148056227) (lf 131948911968261) (lf 7010609514903689986084) (lf 12148056227)) (node (lf 103366442483872) (lf 9150548929844295155764) (lf 103366442483872) (lf 103366442483872)) (node (lf 15101272273) (lf 1022413882368851988) (lf 15101272273) (lf 15101272273)) (node (lf 3514795) (lf 7305739393590442262542) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646737) (lf 3342667) (lf 7305793440084505690132) (lf 1646737)) (node (lf 34637904994343) (lf 125353251864660) (lf 127556100358206) (lf 34637904994343)) (node (lf 1679437) (lf 7896134307331279798330) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063144) (lf 15235153968) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10403111059) (lf 3506547) (lf 118757322850326) (lf 10403111059)) (node (lf 33538930286629) (lf 1144040758250029158) (lf 33538930286629) (lf 33538930286629)) (node (lf 132506252353743) (lf 9371981929517390020684) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510992464) (lf 6493947545257412608012) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 4093861901) (lf 918833288956182580) (lf 91270202834976) (lf 4093861901)) (node (lf 103916399583387) (lf 9371954891426951331886) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526963769429) (lf 9150612004428334268512) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130791) (lf 7231799294908138962958) (lf 16712130791) (lf 16712130791))) (node (node (lf 127005338427555) (lf 102263507550266) (lf 7674674288259443916838) (lf 127005338427555)) (node (lf 97926681079912863791333380) (lf 918836583665713206) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139018789) (lf 1022413882503069718) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277079) (lf 7674737325460087685134) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335431) (lf 3326247) (lf 7674539170375017906196) (lf 1335431)) (node (lf 15637749927) (lf 1144016568860000314) (lf 103365904662576) (lf 15637749927)) (node (lf 118211393151171) (lf 963883575726948406) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407277777095) (lf 1044959918455324698) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5167521805) (lf 3359063) (lf 7305604289999667413014) (lf 5167521805)) (node (lf 131404458746023) (lf 1026938369496236039) (lf 127557845188696) (lf 131404458746023)) (node (lf 130305886822541) (lf 8412724206189379584058) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958091) (lf 1022431477910601798) (lf 1958091) (lf 1958091))) (node (node (lf 5838921751) (lf 3408255) (lf 6936768489915630878746) (lf 5838921751)) (node (lf 6936804533563976614036) (lf 1008901980485500974) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134467) (lf 9150611994532729618510) (lf 14430134467) (lf 14430134467)) (node (lf 974931) (lf 7010555458514021908492) (lf 974931) (lf 974931))) (node (node (lf 1288063580436119566) (lf 1080962874132037639) (lf 7305793446681575456800) (lf 1288063580436119566)) (node (lf 69823216705591) (lf 7527109350565335220276) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832722075) (lf 1022399588180606988) (lf 14832722075) (lf 14832722075)) (node (lf 1121531563521933528) (lf 6789122473134578204686) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1613957) (lf 3506485) (lf 990882087907393556) (lf 1613957)) (node (lf 1532075) (lf 1144026463994478597) (lf 104465953177656) (lf 1532075)) (node (lf 7047028805) (lf 1080981565829988406) (lf 7047028805) (lf 7047028805)) (node (lf 57731273498697) (lf 1022413883442593828) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1187857) (lf 3514795) (lf 6494001593950499291158) (lf 1187857)) (node (lf 16174686383) (lf 1080987064797626464) (lf 16174686383) (lf 16174686383)) (node (lf 114912858300559) (lf 7896134317226884448332) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906676941) (lf 1859804) (lf 15906676941) (lf 15906676941))) (node (node (lf 3825475609) (lf 837765197262700590) (lf 103364428267546) (lf 3825475609)) (node (lf 93696104730989123407855638) (lf 918829987132964910) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 47834326425623) (lf 1080987063388209236) (lf 47834326425623) (lf 47834326425623)) (node (lf 1108019663920054450) (lf 990900779068473356) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 11208532131) (lf 113258623778870) (lf 127554087092256) (lf 11208532131)) (node (lf 12819308721) (lf 8486430114392524308532) (lf 12819308721) (lf 12819308721)) (node (lf 139653010866382) (lf 1022401787338113038) (lf 139653010866382) (lf 139653010866382)) (node (lf 210015244632126) (lf 7305658328797149446158) (lf 210015244632126) (lf 210015244632126)))) (node (node (node (lf 79791760605869320014184452) (lf 3350935) (lf 990893083023835156) (lf 79791760605869320014184452)) (node (lf 15906250893) (lf 1117005965339246597) (lf 14765490236) (lf 15906250893)) (node (lf 5302214723) (lf 1144046255204073526) (lf 5302214723) (lf 5302214723)) (node (lf 132506789404873) (lf 1022431475763118118) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11879456909) (lf 3391851) (lf 990896381692985366) (lf 11879456909)) (node (lf 3959840803) (lf 1117018059967332359) (lf 3959840803) (lf 3959840803)) (node (lf 53331750412361) (lf 8855401037858544992332) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194319) (lf 6051198665889813790732) (lf 16175194319) (lf 16175194319))) (node (node (lf 221195) (lf 1080959575597105159) (lf 1044956070164627482) (lf 221195)) (node (lf 16711622809) (lf 1080959575597416494) (lf 16711622809) (lf 16711622809)) (node (lf 14430134423) (lf 9371954913417183887446) (lf 14430134423) (lf 14430134423)) (node (lf 2023543) (lf 7010429358823966933006) (lf 2023543) (lf 2023543))) (node (node (lf 15369412773) (lf 136347495350277) (lf 104464611000356) (lf 15369412773)) (node (lf 13356277955) (lf 9150593965840568942644) (lf 13356277955) (lf 13356277955)) (node (lf 123709890961569) (lf 1022424877485293588) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211529) (lf 7010609502809062080526) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7379454317793767374980) (lf 3490125) (lf 990900779605344276) (lf 7379454317793767374980)) (node (lf 34637770711055) (lf 126452763508820) (lf 114362363281476) (lf 34637770711055)) (node (lf 12248998395249496195084) (lf 8855364999165921312826) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9150666052578913616040) (lf 1022435875017654328) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14161240211) (lf 3408249) (lf 6493974574551758274586) (lf 14161240211)) (node (lf 33538661720085) (lf 1144046255673950320) (lf 33538661720085) (lf 33538661720085)) (node (lf 132506252353741) (lf 963883575726997582) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074449) (lf 7674539165976971395084) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 4093812749) (lf 927840488345157684) (lf 7674638256163890004000) (lf 4093812749)) (node (lf 855787295844221082) (lf 9371972905825460846638) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 103972048137830297584074776) (lf 9371981940512506298464) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16577781975) (lf 990874390923231246) (lf 16577781975) (lf 16577781975))) (node (node (lf 1035923583082487942) (lf 963872583899070522) (lf 7010609516003201613862) (lf 1035923583082487942)) (node (lf 918844288368394372) (lf 1008908577555300406) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 130307766132933) (lf 1022431474689376278) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440925) (lf 990910674807488526) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 286727) (lf 3440927) (lf 5903633724897170210836) (lf 286727)) (node (lf 3825541159) (lf 1026922976333217797) (lf 7969885243834116915238) (lf 3825541159)) (node (lf 1630279) (lf 1144016568389681206) (lf 1630279) (lf 1630279)) (node (lf 134705543946405) (lf 1022405086678351898) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 9597722763) (lf 3490127) (lf 990910675210141716) (lf 9597722763)) (node (lf 97318524510375) (lf 136348368306260) (lf 114362497499206) (lf 97318524510375)) (node (lf 121510062301387) (lf 1026922976333430842) (lf 121510062301387) (lf 121510062301387)) (node (lf 909411) (lf 1022431477239513148) (lf 909411) (lf 909411))) (node (node (lf 83418980840614172431630340) (lf 3187075) (lf 7674566195271317061658) (lf 83418980840614172431630340)) (node (lf 101716973740197) (lf 6862999539014284247086) (lf 101716973740197) (lf 101716973740197)) (node (lf 8855446076609906966728) (lf 1117005965339295822) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1085498367919587536) (lf 6936696424625011425292) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2214813711) (lf 1008905279020367877) (lf 990893083829141536) (lf 2214813711)) (node (lf 4094124085) (lf 9372026949020989390894) (lf 4094124085) (lf 4094124085)) (node (lf 136904298930377) (lf 9150621013826612281444) (lf 136904298930377) (lf 136904298930377)) (node (lf 13872496543863466164280) (lf 6789095451536813932558) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1335443) (lf 3440943) (lf 6789122476433113088020) (lf 1335443)) (node (lf 15637815465) (lf 112159112200268) (lf 990906279042613296) (lf 15637815465)) (node (lf 8486430125394151096454) (lf 1144027563506122806) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726941383) (lf 1022418281220735008) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1171471) (lf 3539287) (lf 6493974572352735019030) (lf 1171471)) (node (lf 8781505959783715651726) (lf 1080981567239487574) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898132620) (lf 8486529196882861523002) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1071986468854513834) (lf 1022435876628267088) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 963853893275631750) (lf 9060139013) (lf 96767358402586) (lf 963853893275631750)) (node (lf 9002857885867424645268) (lf 1144009971319881774) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972369429) (lf 9150666037728258162766) (lf 48933972369429) (lf 48933972369429)) (node (lf 13651122103079349665842) (lf 990893082486964236) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 270353) (lf 1116991672695062580) (lf 7674737335355692335136) (lf 270353)) (node (lf 69823216672815) (lf 8855274923874838855732) (lf 69823216672815) (lf 69823216672815)) (node (lf 15034196172) (lf 1022418279878557708) (lf 15034196172) (lf 15034196172)) (node (lf 1121530463204868280) (lf 7969714093854136991758) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1171591) (lf 3473719) (lf 7231871355800711905300) (lf 1171591)) (node (lf 12550758539) (lf 113258758045774) (lf 118759604551736) (lf 12550758539)) (node (lf 14027399367) (lf 1080987063388209206) (lf 14027399367) (lf 14027399367)) (node (lf 66527500754985) (lf 1022425978070679588) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 2214731789) (lf 3506533) (lf 7010555464011580047382) (lf 2214731789)) (node (lf 16174686377) (lf 1117015861950873696) (lf 16174686377) (lf 16174686377)) (node (lf 13893198023) (lf 9371873843126332932172) (lf 13893198023) (lf 13893198023)) (node (lf 8523751535) (lf 5903597691702104670220) (lf 8523751535) (lf 8523751535))) (node (node (lf 12416393367) (lf 95666572001326) (lf 990896381961420826) (lf 12416393367)) (node (lf 66524279136281) (lf 9150503890549486485550) (lf 66524279136281) (lf 66524279136281)) (node (lf 12618104419557713690646) (lf 1117018059967332436) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8121131061) (lf 118756651761676) (lf 8121131061) (lf 8121131061))) (node (node (lf 8338730055520019054755) (lf 117656670355510) (lf 6936768495413189017636) (lf 8338730055520019054755)) (node (lf 12685025441) (lf 1008905279020630068) (lf 12685025441) (lf 12685025441)) (node (lf 193520556769312) (lf 9530269710) (lf 193520556769312) (lf 193520556769312)) (node (lf 140204243271870) (lf 6936768483318561112078) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1646727) (lf 3293509) (lf 990895282047123476) (lf 1646727)) (node (lf 846773498378748044) (lf 117653516222469) (lf 990906279982137406) (lf 846773498378748044)) (node (lf 1679563) (lf 8265060181606887161914) (lf 1679563) (lf 1679563)) (node (lf 132506789388489) (lf 1022420481317765168) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1204243) (lf 3441009) (lf 7969885235038023893014) (lf 1204243)) (node (lf 12550824099) (lf 1080990363332509798) (lf 12550824099) (lf 12550824099)) (node (lf 62128917192777) (lf 8855446073854818779212) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718415) (lf 990873291277369356) (lf 17114718415) (lf 17114718415))) (node (node (lf 12550627467) (lf 1144009971790233646) (lf 6789140497428692369440) (lf 12550627467)) (node (lf 11584834534455804051482) (lf 8855401021365870575662) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1777753) (lf 8855473100950141190230) (lf 1777753) (lf 1777753)) (node (lf 8523800679) (lf 5682272792713718054926) (lf 8523800679) (lf 8523800679))) (node (node (lf 56628540153895) (lf 139646432886791) (lf 127554355527716) (lf 56628540153895)) (node (lf 8338874188302428700867) (lf 9371972909123995729972) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 827491) (lf 1044959918052671508) (lf 827491) (lf 827491)) (node (lf 3195149) (lf 7969849201842958352398) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 990874391325884436) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 1080966172666970117) (lf 14765309990) (lf 7046766629)) (node (lf 47834057990211) (lf 1008918473160097846) (lf 47834057990211) (lf 47834057990211)) (node (lf 9003056068993060733092) (lf 1022418280818081818) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10403045515) (lf 3342673) (lf 127553281785876) (lf 10403045515)) (node (lf 97318524477583) (lf 139646903238740) (lf 127556637229126) (lf 97318524477583)) (node (lf 121509793849485) (lf 1144016568389894202) (lf 121509793849485) (lf 121509793849485)) (node (lf 614443) (lf 1022431477373730878) (lf 614443) (lf 614443))) (node (node (lf 810731505810817156) (lf 3416479) (lf 6789140494130157486106) (lf 810731505810817156)) (node (lf 103916265447573) (lf 9150395804158429397038) (lf 103916265447573) (lf 103916265447573)) (node (lf 8855446076609906933904) (lf 9150548944137946316878) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1085498367650955440) (lf 87970325725196) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 4228128783) (lf 1026919680013271092) (lf 7969840204539308245024) (lf 4228128783)) (node (lf 12685107381) (lf 98961684086836) (lf 12685107381) (lf 12685107381)) (node (lf 1117015867454570648) (lf 9372063007504822370404) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136905775456473) (lf 7305604285601620901902) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 106501) (lf 3211569) (lf 7969714097152671875092) (lf 106501)) (node (lf 3154468899) (lf 1026932874287022156) (lf 14765391920) (lf 3154468899)) (node (lf 1646665) (lf 126450682986550) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394278) (lf 1022425977802244128) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5301985295) (lf 3293529) (lf 7231844335302459260950) (lf 5301985295)) (node (lf 62125695688745) (lf 1144031961552699397) (lf 62125695688745) (lf 62125695688745)) (node (lf 44535523106831) (lf 8855473085556978401338) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194637) (lf 120960775381080) (lf 7584194637) (lf 7584194637))) (node (node (lf 1677910037) (lf 126452897726469) (lf 990893083426488346) (lf 1677910037)) (node (lf 34638441930775) (lf 7896044228741662457902) (lf 34638441930775) (lf 34638441930775)) (node (lf 12544308436063486623764) (lf 1026938369496236116) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007219) (lf 990895281510252556) (lf 2007219) (lf 2007219))) (node (node (lf 15100813465) (lf 1144013270459334708) (lf 7969930276531855818784) (lf 15100813465)) (node (lf 17114325179) (lf 918833285667848244) (lf 17114325179) (lf 17114325179)) (node (lf 15101255887) (lf 1022431474018287628) (lf 15101255887) (lf 15101255887)) (node (lf 25502253116) (lf 7305649321597894688782) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 139269) (lf 3309881) (lf 7010555462912068419604) (lf 139269)) (node (lf 11476967565) (lf 1026933973664432206) (lf 990896384243122236) (lf 11476967565)) (node (lf 14564270277) (lf 1080989262411497526) (lf 14564270277) (lf 14564270277)) (node (lf 66527500738633) (lf 15235055652) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5436088337) (lf 3457383) (lf 7674674279463350894614) (lf 5436088337)) (node (lf 16174686377) (lf 1035953265466703877) (lf 16174686377) (lf 16174686377)) (node (lf 16040714383) (lf 1035940071327039564) (lf 16040714383) (lf 16040714383)) (node (lf 7449927759) (lf 7010402336126691033100) (lf 7449927759) (lf 7449927759))) (node (node (lf 14563877013) (lf 1008901983103090734) (lf 7969885237237047148570) (lf 14563877013)) (node (lf 11511308765289616048152) (lf 8265069182209072152622) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14564384967) (lf 1144040757645852756) (lf 14564384967) (lf 14564384967)) (node (lf 7852564565) (lf 5534689832924518449166) (lf 7852564565) (lf 7852564565))) (node (node (lf 10773348921001831055364) (lf 126450682740741) (lf 7010591500505180471332) (lf 10773348921001831055364)) (node (lf 104466222612640) (lf 1144013269855010868) (lf 104466222612640) (lf 104466222612640)) (node (lf 15101305049) (lf 1022405086275698708) (lf 15101305049) (lf 15101305049)) (node (lf 3416479) (lf 990888684574605326) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1646725) (lf 3260743) (lf 7969849205141493235732) (lf 1646725)) (node (lf 1062952877562298508) (lf 123151745449991) (lf 118760007204926) (lf 1062952877562298508)) (node (lf 13893197963) (lf 9150503897146556252218) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803273) (lf 1022435874480783408) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10403094675) (lf 3391859) (lf 990906277297782806) (lf 10403094675)) (node (lf 33538930286643) (lf 1144040757645852677) (lf 33538930286643) (lf 33538930286643)) (node (lf 101553901350691461164236816) (lf 8855464088253328293964) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1974385) (lf 990874390789013516) (lf 1974385) (lf 1974385))) (node (node (lf 4093911067) (lf 837768490630152197) (lf 6789149504627947126816) (lf 4093911067)) (node (lf 105016045559979) (lf 8486511175887282241582) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332287348761) (lf 9372062999808240975958) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986798647) (lf 6789077437138304417806) (lf 7986798647) (lf 7986798647))) (node (node (lf 88858040197222780681601030) (lf 918836587625283642) (lf 8560081975002093977638) (lf 88858040197222780681601030)) (node (lf 55531042054213) (lf 9150666023434607001652) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859779) (lf 1022405086409916438) (lf 1859779) (lf 1859779)) (node (lf 3227925) (lf 7305793436785970806798) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 6789095454835348815892) (lf 1597573)) (node (lf 11342766245) (lf 1116994971095728186) (lf 8560118009296671146032) (lf 11342766245)) (node (lf 98531217821732469624815622) (lf 1117004865827602486) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798918) (lf 1022431474957811738) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 13624369291) (lf 3424597) (lf 6936669408524805292054) (lf 13624369291)) (node (lf 105015105904807) (lf 1008923970718318599) (lf 127557308317776) (lf 105015105904807)) (node (lf 130306155323533) (lf 8855401027962940342330) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941707) (lf 1022431477776384068) (lf 1941707) (lf 1941707))) (node (node (lf 3691192343) (lf 3539325) (lf 6936723453919357091866) (lf 3691192343)) (node (lf 134702591025301) (lf 927837185984872494) (lf 134702591025301) (lf 134702591025301)) (node (lf 5704933395) (lf 9150593980134220103758) (lf 5704933395) (lf 5704933395)) (node (lf 958547) (lf 7969741114352389636108) (lf 958547) (lf 958547))) (node (node (lf 4228046863) (lf 1035926879402246196) (lf 7969849211738563002400) (lf 4228046863)) (node (lf 1564735) (lf 1080962874132054068) (lf 1564735) (lf 1564735)) (node (lf 1810643) (lf 9372063014101892137072) (lf 1810643) (lf 1810643)) (node (lf 136905641238713) (lf 84671925010446) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1155205) (lf 3375413) (lf 6789140490831622602772) (lf 1155205)) (node (lf 10994520702000933650442) (lf 1080976069681348684) (lf 103366441533496) (lf 10994520702000933650442)) (node (lf 7047028807) (lf 1008923970718318646) (lf 7047028807) (lf 7047028807)) (node (lf 1908841) (lf 1044959918857977888) (lf 1908841) (lf 1908841))) (node (node (lf 7600842263877932630150) (lf 3440993) (lf 87970996813846) (lf 7600842263877932630150)) (node (lf 1369155862660448272) (lf 1026943869403299936) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 12322920481182758518798) (lf 9372026955618059157562) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16175177957) (lf 15235481688) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214797333) (lf 95666437537838) (lf 7674692296060883664922) (lf 2214797333)) (node (lf 34638307581975) (lf 9150422825756193669166) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 1144031961552699476) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 990896381021896716) (lf 1859795) (lf 1859795))) (node (node (lf 2617548835) (lf 112159112134710) (lf 118757993938976) (lf 2617548835)) (node (lf 12819341497) (lf 9150503893848021368884) (lf 12819341497) (lf 12819341497)) (node (lf 2089175) (lf 15234859020) (lf 2089175) (lf 2089175)) (node (lf 210015244697710) (lf 6936723447322287325198) (lf 210015244697710) (lf 210015244697710)))) (node (node (node (lf 204817) (lf 3473723) (lf 7010591491709087449108) (lf 204817)) (node (lf 15906250917) (lf 1080977167783411717) (lf 114361826410556) (lf 15906250917)) (node (lf 15638143177) (lf 1117019159478976566) (lf 15638143177) (lf 15638143177)) (node (lf 132506789404901) (lf 1022421580158320678) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11879456911) (lf 3260777) (lf 103364159832086) (lf 11879456911)) (node (lf 3959857203) (lf 1080989262411497479) (lf 3959857203) (lf 3959857203)) (node (lf 53331750412365) (lf 8265105227498765598796) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449731119) (lf 78074720927756) (lf 7449731119) (lf 7449731119))) (node (node (lf 7969822190145161576596) (lf 1035923580733145134) (lf 114359544709146) (lf 7969822190145161576596)) (node (lf 136901614280873) (lf 963865983540953134) (lf 136901614280873) (lf 136901614280873)) (node (lf 119311441649815) (lf 8412724221582542372950) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712114357) (lf 6493920524759159963662) (lf 16712114357) (lf 16712114357))) (node (node (lf 15369281699) (lf 131950321729590) (lf 990895283120865316) (lf 15369281699)) (node (lf 1597507) (lf 8412724202890844700724) (lf 1597507) (lf 1597507)) (node (lf 15101272225) (lf 1022418280415428628) (lf 15101272225) (lf 15101272225)) (node (lf 3547567) (lf 990893082621181966) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384601) (lf 3375437) (lf 8560172037099036901396) (lf 1384601)) (node (lf 26941189316623) (lf 125351037140999) (lf 7674737355146901635140) (lf 26941189316623)) (node (lf 42336231399437) (lf 8265069188806141919290) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855486620552901755048) (lf 1022420481854636088) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12013723795) (lf 3539315) (lf 14765178902) (lf 12013723795)) (node (lf 33538930286613) (lf 1117024657909678192) (lf 33538930286613) (lf 33538930286613)) (node (lf 132505178595473) (lf 9150666036628746534988) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312605488510992432) (lf 6789095450437302304780) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2214764557) (lf 918833289090400308) (lf 6789194540624220913696) (lf 2214764557)) (node (lf 105015911276699) (lf 8486529190285791756334) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287332377) (lf 9371972933313251541088) (lf 53332287332377) (lf 53332287332377)) (node (lf 16712130775) (lf 7305586271203111387150) (lf 16712130775) (lf 16712130775))) (node (node (lf 783718705347707014) (lf 102263641767994) (lf 990893084231794726) (lf 783718705347707014)) (node (lf 112713432342723) (lf 927843783054671926) (lf 112713432342723) (lf 112713432342723)) (node (lf 107598678076773038304280644) (lf 1022418280549646358) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293463) (lf 108861181181966) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1597575) (lf 3162411) (lf 990876590349172756) (lf 1597575)) (node (lf 11879653541) (lf 1144016568389681159) (lf 990896383437815856) (lf 11879653541)) (node (lf 127007486173379) (lf 1008919572671742006) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407277777063) (lf 15234973722) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9887797105876965343236) (lf 3408215) (lf 7674539171474529533974) (lf 9887797105876965343236)) (node (lf 131404458745999) (lf 1035945568885194757) (lf 15571058792) (lf 131404458745999)) (node (lf 130306960629901) (lf 8486511182484352008250) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958059) (lf 1022435875957178438) (lf 1958059) (lf 1958059))) (node (node (lf 84023517546404981246148614) (lf 3441023) (lf 7010555466210603302938) (lf 84023517546404981246148614)) (node (lf 9002857885867424759972) (lf 1026916379263418414) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 9371972923417646891086) (lf 14430134419) (lf 14430134419)) (node (lf 974899) (lf 990888684440387596) (lf 974899) (lf 974899))) (node (node (lf 1288063580436086798) (lf 1080962875676033076) (lf 7674728328156437577760) (lf 1288063580436086798)) (node (lf 4228341807) (lf 7600896326860307644468) (lf 4228341807) (lf 4228341807)) (node (lf 1728667) (lf 1022401787203895308) (lf 1728667) (lf 1728667)) (node (lf 1121531563521933496) (lf 6936696425724523053070) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 122887) (lf 3522869) (lf 90169885884436) (lf 122887)) (node (lf 1400971) (lf 1144026464464650316) (lf 107764488110136) (lf 1400971)) (node (lf 5973352521) (lf 1117010363385823286) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642343) (lf 1022418281489170468) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1140973581) (lf 3375461) (lf 6936723451720333836310) (lf 1140973581)) (node (lf 11879702697) (lf 1080987064931844192) (lf 11879702697) (lf 11879702697)) (node (lf 14027448519) (lf 8412643151291691417676) (lf 14027448519) (lf 14027448519)) (node (lf 1941733) (lf 15570108515) (lf 1941733) (lf 1941733))) (node (node (lf 5972959257) (lf 918829990421299246) (lf 7231979445490303877146) (lf 5972959257)) (node (lf 93696104730988573316399126) (lf 7896125293534955274286) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426780905495) (lf 1117015860944044116) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007157) (lf 108861046964236) (lf 2007157) (lf 2007157))) (node (node (lf 11476967587) (lf 113258757996598) (lf 6789149506826970382372) (lf 11476967587)) (node (lf 12819308705) (lf 8855364995867386429492) (lf 12819308705) (lf 12819308705)) (node (lf 1843297) (lf 1022405085873045518) (lf 1843297) (lf 1843297)) (node (lf 1720444884563640382) (lf 7674593210272011567118) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1106053) (lf 3547567) (lf 101165002326036) (lf 1106053)) (node (lf 12684927117) (lf 1117005966212005966) (lf 127555966140476) (lf 12684927117)) (node (lf 5302214667) (lf 1144050653250650166) (lf 5302214667) (lf 5302214667)) (node (lf 132506789404841) (lf 1022435873809694758) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14026940557) (lf 3457387) (lf 8560145016600784257046) (lf 14026940557)) (node (lf 3959840787) (lf 1144039658134208517) (lf 3959840787) (lf 3959840787)) (node (lf 62128917192783) (lf 9150548943038434689100) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194287) (lf 6789068428839538032652) (lf 16175194287) (lf 16175194287))) (node (node (lf 483355) (lf 1080959577141149742) (lf 14765211674) (lf 483355)) (node (lf 1116994424494424216) (lf 1116988373153251374) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 16577650887) (lf 8486529212276024311894) (lf 16577650887) (lf 16577650887)) (node (lf 8523817079) (lf 7305577264003856629774) (lf 8523817079) (lf 8523817079))) (node (node (lf 8412526037914533249156) (lf 136348368306230) (lf 7674737337554715590692) (lf 8412526037914533249156)) (node (lf 13624713411) (lf 9371954894725486215220) (lf 13624713411) (lf 13624713411)) (node (lf 123709890896033) (lf 1022425976996937748) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227913) (lf 990895281644470286) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1006739467) (lf 3359055) (lf 8560181044298291658772) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 126452897726548) (lf 990910678431367236) (lf 91277957943850287122169894)) (node (lf 100344827885064449117683724) (lf 9150512904345811009594) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 909421) (lf 1044959920468590648) (lf 909421) (lf 909421))) (node (node (lf 7748434236364146507923) (lf 3424633) (lf 6789122479731647971354) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 1144046255204073479) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085556881) (lf 1008919572671791182) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507191877809) (lf 7969687071156861091852) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1279055281669750804) (lf 98961684070405) (lf 990888685782564896) (lf 1279055281669750804)) (node (lf 855787295844155546) (lf 8855473078959908634670) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 103972048137830297449857048) (lf 9150666047623862812768) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1144050661371723990) (lf 82472901722126) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1035923583015338118) (lf 1008908577555300357) (lf 990895283255083046) (lf 1035923583015338118)) (node (lf 8412634141899923931268) (lf 1026922976333217846) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307766132901) (lf 1022435872735952918) (lf 130307766132901) (lf 130307766132901)) (node (lf 3490077) (lf 118756785979406) (lf 3490077) (lf 3490077)))))))
set_option maxRecDepth 524288 in
private def p39552 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e2c3df47d5921a1f549acd3e90e921afc5f247d5a7c605940b385a126b24fb49f193750daa4fac36c880b17d61f543b389230f7d4d669f1816502ce16849ba86d527da4d6440587d512461ef29f7d07102f246629accbef27c64dd42cd815925f24fbc1bb8bd51346269c0b281672722167c3da86ad0f521cfc39e8b990efe4d643718bc0a7df2f544d38b992772047486e53ed9346269c9c89328a7d7056497c8bd50dba2f049ac8b98a7d31aa43d452f98b5216d45ee8bc103524be29f3c0af09694f96228807ca7c74dd436a89a713464e6c2cc87bd123224843ec87d3121620a49f193d10f514f8e34286ad0d622fbc5f293770dba1b645e08beb173202bc0f68284a7c3134c31b8706a7374a8c1c092a505ce4e6a9efc7e100b94a8e3528245048e4a8a425c8f91095237646e890f1101213e458884ea7bb1ae438353db8e6a0dea9ecc6c70f6d4f5e36f870c91bf237c34853d58d764f4e23693b2a7a31d2c5e653cf8f9e24329e6c7d912161eaa9e5c243075a0dfa9e4c2430d4d11be23788a0a78f091c0b38380a78b01d403c81b2a78708f41bd53c1a7762e629dfc6d30f794ef636e9328a7771dac3dd48bb8faa22ea99fc05d267e0d3a9dcc0f502554ede0f68b988b1f15a42a1458b8b1601e42c753b58daa1dac1d387b8a7671b74353446f9202247a235c46f08d600b29d8c7a926da4ebe3b386cd0f714eb62f4861aa75717b437184230efa18d29d4c46327051ece3a587b2a74f0ecc3e353a5843a085c305535b8d4201ec10e821726b54e8e2f685f103f1236e3ec88db0d214e863d8939f8d22242c48d88daa55f17ac39792af26160874305539b85d211cc9cd539d812e05949cdc47100594e66234846500594e5e174802ca72b18e430c5393a6d6247a9c8c5ef0be200b29c7c7690f6d4e36489887b91d621ea9c5c76917a94e263ec89190f714e1e37b9385921a243c47253838d824ca29c0c7490f514dfe36387b8a6fb0eb4587535b8d2e118c235935a905708f4415537ba3364de683981771e714dde2f586bf26514dd61d38b98a6e70ea45cc53718f724dbe3d6936da69a2462415c39106f520962f4885310ae1f3c3e988251196237c142861b09621a423ebc7d71055209e30c882726d7240446652b3a5661a429b4c4130c354d9e46788eb11454d963b58b98a6c71efc9a3827ea6c30b641b2535f815e137c9aec2850d1e12d29adc3fd0c194d660ac80af023a06829abc23105b20db29aac14902454d4e2898540a6a31f3c48687a8a69f24643ec890b0f514d3648d890aa6971efc9a38282a69323ac4145347905223ac4904125817602e4010807102494d160fb86e503f54d0e02581f70dca4c2a9a0c34d00ba4cfe42687e191c21f8299ec3dd084d0c9e01d8217037a077a18ec31d0e5e0c9a146c04b04320a340fb40f181e603c439e533b85c20dea99cc0390eae044a99bc5d90e194cd61e0922aa35f152c2a8873ca34f469c8d48433235d469e21a843f234d4cce01c814d00f9157e312844b0abd4cc62f686290d4d0f8e02683e308c610928cfc04b047208ec0fc519da33a10cc218919ea33b469c21c919ca65f1af435c8676a65b131c1f18424a5434a84995842b085212fc1ee84a0a657111422384a0a543131c9505329847a1a9a993c6e308c61a9a2afc04b0abd042e077810aa64b05a41bc93238b421a9a990c0ef029a042a98fc2390d824c7623386a6a63701d403980610abf07ec01584288ab7157c2ad873ca633111c25f850ea62f0134225807ca62b46f437991b2a62717b43bc873ca62303bc189810aa61f02943608268a61b0dc40b4481192122042983c04b260d4c2e10b804b037a07ea984c28d26094c1e0fd801500f94c16025821903f921a64838868a6071dcc97e44f989f201f2980c36d03424bfe429890f10094bf637483b10f8d4bee1cf92f9815e067297bc23d04de09a41c0808901ba029297ac35b06ba01f2979c76b07521efa978d2f10f62242c3ec885111da0d943468726a5e31a04342872706ca23c44808854a5df03b408852ed80e21632975c5130ad21502974c91b10a14b9e16c876b06da143696287b88a0f141c03a850ca5cb135c22d8480a5c7135c2e452e1847a0e441bf52df85c20c9296ec5690b854b6e2f58608a5b3119c2d152d586aa0c82969c44f0f394b3e95588b29a43364c9678d20a59304740cd4d219a4232bc95cc3a3256f0e2c9644d8583b201f2690d2b91b0a242c3ec89191a4136169698d850f5a1d2c6a54d85a5ae4b543a48d850d7e4ada96bc23d07014b563d486a90d624adc6c252d385c22fa4968c74d071a1eb2967cd932572364c9668caf259e1f6448583850f5a1d341c98be8a59f24646908d92a59b0e1496452cb923a1eec3de87130cfe1eaa964c15f25834b043ec890b0f5a1c4c38c87bb258f0d9c962c91d2587243c42952c190a224641b3871f0f7534863dd87bd0ed21b4c6b385b51a414afe16b8364a57b0da495dc6850f554ae61d48c54a56f08f495b838506ee0e345f4875903ba09a41de831ea56f0e141bd82e1071a2fa295ac1a90b8d4ace48788dca5630b641b552af85ce07ea956c3dd088a1d5420052ab92362462954c76b07521eea953c7d512454a962d1873b07014a8e2d185210a4600b2950c3e3085919d622d8413096519ce339807b0ce9) (ReplayFast.packedGroup 6 0x13dc386405fa8b6017a428c90b123621449fa405f807200eca2c805e908b0e841cc89e4905317a4368876f2901017e823803d288e51fc414947700be24cc4c7897113561ac43a482311089017e414947f00bd21161d0947a80bf51dc823803d288e017c4a98a0915c20b2ca2883a10daa51a431b92bf15a2215c2f4876711d6233c30c81ed1399017e3a69477208e00dc02f8015007601b4358884503ee42e47d6893b12ce255c165826b073a1b3411693f29f5b411c7d68399074e28727d6c05f00da00540fb90b9208e00dc01d8fac908b211449b47d38fa62432422d477208e21144d983a113c92116358874d28ee411c01b803b22c61b54165826b045a4fcc82389b29053411ca3f803d288e017c00a806d072e47040fb90b9108a24cc4c78971132a179c358823105b20d940f6876f0da2215c41288eb105225ea422d47f108a4702414c829119e1b7413f94750c31211602f806d002a07dc85c8397208e00f4a23884512a6282456892bf059617a40f6876f0da2215ca2888eb0c6e233c30c484585aa1d341cb9047006e00ec358884512760b2c1359483845a51827d6d163059609ac11686d50d621d349f98faca90307b430c4fada7622832422c05f00da00540fb90b9208e01a400880b30d621d341cb9463002601ac02f81230d621d341cb803b141a07b43b786d11f5a21143d8547f806e00ec1c2947d859609c2a3dc6d527e5519609c9340a383411c4b68397007a511c3a689b3139a24dc95f86b12799458e01e944728ca2b82823c03b006e51e2422c2d50bce244c48888eb1202233c422861b0c320cec20386370bea0be482351158e921ac43d550b98bda44527d6d1c121723eb41dd818b22c551e6165823d04d551de3b99074a8eb18dc1568708a3b3476483582f9246d51ce0b88e06a57f08c495f51158cb61dd4a265043a22a410c0b5916ea8e340cca37cf0f28db05c4886546b8dba13d438654698cb6519e36c8708a7e71eac9a6d34d27e5221647588849e0f3be4783817122013be60b581771df15196358874d143a259ca31c23105ae51861b293cda79a21422a6c54d0e79517e175873ca8bb08c41cc8364a8b700dc01d82bd047209aaa2cc35528af0e5418e54558d3e1c32413c6d10ede07b441382829047246c41154538406398283bc6dd09ea1c1a83ac6db0f8d411e01c803d208e41d430a9076a8a300dc01d87090d3e09aaa27c2cb0e11513636c862ea8971ddc2c0879ca8931b7c1618708a88f17aca234883919a240444154478eaa199430448c591d62312a22c6cd0c2d510e47c87df00b95066276941900b9204602e8811039951064618901122150fe0a3807ca84f50a4a1387a0a87b162403e542782a2509a477c90f11de1c9a3f6c9090fd911fe22d847ea877212c41854398b1250de282807ca86b240442254338ea223c648088f10e4d20e648788388fd7241c3f554318ece1b3426884070f7e4e4c30b542fa7ee215aa16c76d0a824d9c30b47e792121f9aa15c0c5268150a60a9942781c201f2a12c4530f39508e071807ca843068c1ea4ab5956a2adc03e541f80ba073c408c8110fb950769618842a83715fc3f0c05d0fc222b2a0cd4190fbd22ae455941991f2222aa0bc3c30e11204e47c881295c72b84571807ca82b036403e541382aa01f2a08c2c307a5503e16882cf00f9503615e86df054d502e09981410a8550269c585a30d4e148c290823f047600b2a03c2e905ce4e629d3c6e9274d50164508901100d500e3bc86e10f8d4df63b8937ca80308d40e653dba7b61f1a9acc90111411f469ac8ba90d321f429ffc8bd110d4d960aa822501ca01f242dc85f10b54d6636086bb26ca2fcc9ac8913121a23ac4878885116a2edc5f785ad0b722f742838bc109ae172422d86c9252a12d42cd818722ad4d9635f8be50e921aec5f786a90d8e4d943db89191236242c1c587aaa7fb0ae415153fb85720a9a9fcc84727ef23ac4675361873a4d829fac2d907360d929f9c91910a24fc63dc93ed8e3e0d929dbd2e9121521fe9c886a68fab0eec3e347d3921e22d23e8d3ed276e1f443ea8bf30b5a2f742dc8bc127e21aa434986bb17de1f4c5db86bd17ca1d243ecc7a90f9f24343e788b511711f4e3ea8bf30b6e2f542dc8bc10b5a2f7422d93f30fb221fc2598675080e2fac3bc87d2a7e71f545f985ad17ba22cc45cc1a90b911f4e31a862d03c218dc37a88e311ca23a43ec87cf0fa6210443f890d117212d43d485c903161c4c38c818f067e2e629f8c4df09ae2fbc35c8bb6a76f1f545f985b717aa16e45e089a70bda17bc5f5842d272f104c75247d1a7da1f545f985b717aa16e45e085ad17ba269c4d19397161e02bc9f886a70db61b845f78beb09be17a4209876d096e220c3e888cd276e186a9f8c7d517e616e45e085ad17ba269c4d184590b321684233939b176e0e1435a84d70f5e4fac25a539787661ba49cb53ed8faa2fcc2dc8bc10d861b5c3678b0f17d60ecc3bc87c6a72f1a9c2d0847308e24e5c1c153eb92164f0648d887ea6d317a49b453738fb224649b993c0a7d31d9c36687b6a7c7035c05a539785ce4e5a9c5c6a10e6e168a9bec11d067d4be620986168fab0e4497c859b0faa2e649bac3a924e51f563ea937ca5f31f549e58b0e8fab0e4497c87cf0fa94be69f1815926ea1b54402891d25f2)) (q (ReplayFast.packedGroup 6 0x1e149d7856d18ba16cc6234ebfa94e12b462a85e9164630f44ec89d5025248a486594bb02323f4c0cb80a91f9616fc2d98ebf18ba489499694309f97316c61e8593188e15b4916464398b6315461e876d16461b442f4812904ea09dc3218fcb18ba522c48c8921123623ac47d88cf0f0a14ec30b4fcba94e316c61e85b32976164c623856d1ffd186e3b686d10bd23b0491890f92976400c13b92110c3207fc464802b123610a447d928f0a761e12115c9d70456506430d91f11cea07f498581ff038601cc8e6802b0d4e3f2c9ad8463189e0ffc2fa92228c371e0461e89d913aa04a4109861b00e602f40fe920b23f6431422094a88c37084c3c0863718aa30f43b68b230da217a44ec89d5025250aca53949d18ba0eaca45892111d6233c30d8407086e52bc0ff8023016652c623684d0a95f482c86294ab81a252a608c9340a94f2c8c61e8c550856308c05c80af2947104c7fb542ba3f63a04a1581ff0386528623686a69f972c8c61e8c550856308c05c80af08263f2a3e4c7c9001d527e0688ebea93b1e942d9858ca8572c8c61e8c550856308c05c80af08263f52a0cc22b187a275c62d860923c7164462a863b189e17ac4eb94190f06483498581ff274a478c0138759021e2e5c17c9088a833491c864c56b186108ae62a89d913aa04a4104861504561e0486492192452432c9128133088210ac266942b1fa5432631b87a50ace315430a8c3d0eda2c8c13a8d6718ba522c48f89011142430e2a090bd8a2630c26b3c7a50b5a1632115cc5503c218dc4eb8c5b0c1218ec11581db189d190e7bf8e052975182633d864303fa04a403e86091ace364462d8b85217a35aa6b3c67b296d182609481fd0c12364462d8b85294635aa304c853025207f43048b230c8a47ec3c185912419191662a8645187a084c05e861504ee24343c18d67218604f408c90b6a18727644ea87df80ba1f7c47c8831056d359e06a8fff0bae164a486cfdb293e490a304c853025207f433d890d1ace2dfc378863b0c2a43447028b7921da0d0c2148b0d07ba1d643044d6783da09dc6b3811d21a23dfc1a180d517d227861ca83d4921b43148fd83430f0648342c991fb065e481408e8bd303620f541c78c3a90a704a40fe867b10a6364462d8b851ad604748614853825207f433d874113c2315461e8b230ec243e4908827704ea400ca50927501aa159c8de8785030a23f48b0890f07aa0dc44868853070a4af46014ebf886650624f0c1fd0cf652ba378c11d16cd190e0fe86f1219201c40968ebf164a315c4ee89e1294e48c4320864303fa47c49148615244a10a40128029016604ac7e980c52939529ea5582b1055e09dca5386f30c824d0492254a7a52e492c8019341016610cc0128429251d3afe0388ebf277205140958029004210a405994a72302449c0c38fd2a94f52ac98a94a50de64a1c7fd861504ee2e02864c6f103fa04a403e80bd1d7e2c9462b89dd13c2432491886410c86527690c949d219543260948ebf13c2277462b80bd29560abc13b90c90de6190492290f1293b04cc9a050c9825230fc2c894a09d7f3afca5890c89d7f52aca58924b066243e2378c1fd0de201c475f949d02a605248c090cb031606147e994a9224d3afe03894b3295652f475f93b9028a529c09554bd8c7e1bcc5908ead04ee3feca5dc0b32973024404986a69d7f01c435690f91d7e159c0a9814f237a423ca5c8b2104ee061480194a922c152e63a087610f0a23f4487890d02f21eaa75fc071297209dc13a90031d7e49d405983bb0122021c13654b9a53a43e458d94a10ada062c58e81af26291bc60fe807d0de252de2c8949c8de352cca5586f10c7e1bcc590924504ee09d43c18ffb24d24a4406a859307aa0e4461dc5ad07691bc609487410d5a1bc45908c3b04ee1d8ca5085670b2606c43c283d511fa0e14a5ac90f121a1eaa378c1290e821ab43b086f104ee400c06a80d3237a3d3475f85670f0a23f4487890d02f61eaa75fd1bd21f24a5ca50929d0b82061461b91610b36178a378c761252e1bc40948ebf0e822c6ca5a85670b261e1448188fb11d6246c467891925f22c5c9ec85b3164d52d658d90f929424a740c5856d262a06c458e54b3a95e52c40948149293a1bcc9228783252152c6a5891f124320cc486554b1a9561bcc922833121e152be908924b066243e49dc8129028a04ac03894a7a94e46f2a56d11b22ea061c7e254aba4221bcc90554a9811e02caa53c02101665296801818722c143268f7921706624322a51c1ed023a4312a50d0f9253a400c29d928f293f133421550bd823a07b485e50c383da430aa4ed231245a1e0c90c549b885217bc1f2873ca54f1cf407f92a6a9331a8c12382450e7a147e28e851f00594a9e35186a101324e42443c6cd0c311efe36984b50f7e4a9c44344bd81b212f4a4854978472036406f82a5292b4c2c13554938e561cc43ce5491812602d2a47c04700960a929a3c6d5015e4bcc9a38284a91b1d54332879ca9171b443b387bea91317c435181df04d5521e22d84d709695216166898ea9033fb413b9204a5a71d5496986088f4f417c0b591308f4b1e9439487a6a8f7147c8e0543d8b0e50f2a3ac16b02ee3c028e0c5850ac9458e032801d03bd42be7d190af03224412823d10b216a06447d44fad8dba13cc386498f8dba) (q (ReplayFast.packedGroup 6 0x18dc3d28567023618540f28547023207a42158637268e1e920f4cb2318ba0eac4ea89d9250e490c932844107824d148d6934101823fda08dc3ab055a481448790c50782062c8ba40ad964631741d58c55291624849fb80a9187a1db436885e913b6275c30c861711fe07a40f2840d0822308c056856f00fa089c76092af023515be62e85e901ae046e2369430815b30f40948b2313aa2764267856f21f24a5c80181190236031405692e68adf1e0461e81291646276c4ea89d913ae089c03e80bd268e16ac6238fcb015a4be486890f50ade4d029a3c5ab0b194d164ed89d701ae0b16162807c8153276c054520da41a1854945531187ba10a2987c5b918454c3631d8784a5f3046408d92e78f921f32969c56b0f09209636b8824a55f011ca5d52a18576525a8e0c5eb29113be62f4942c9237140ca1c490f8daa4d2a484c037261d241e1d29346920317ac96948278bd2209a47fc76d25f123e602692a091ef0e7497346758d9e19d2443c5e9110d0486090947a91eb05e477c48f38bd25112476c6bb28f923ae35d947891d31ddc8e048e18066500246fc04b255d0496024812491b30e649ab48d7829a4c42464c089261917de2f385f68c2f17a430b41cf8066073a0e6c03303990fd601a83f487e700d41f9409f805e027a08fc041023d041e0188106816300fc05841f1808607c20f9c04303e507be02181ee83a300cc0e84417808a105a20ac0450829106602284188c3317a430c4895921e2252460c90f11811f9648d87e4917b246c464489d92362272420c91b1081200e48d8802911b238446b483391c220ca437c8e1111921b6470886e8f9723e43e5486591f2219240cc8f910311fbe47c87ee90bf23e4436484990be212241fc85f107d203642f880c9003217c40048a5917a229244dc8bd113521f645e887c901722f440547ff917a1ffa461c8eb11bd22c647588e8912f240447f483b920220ea448c901112d217648088c288c32174230488f90ba223a439c85d10e521d645888d8906b22c441a481b9162206a40ac8b11029218e48488628a33241c28c4237920e08da3e4c9070f91205e48388168e4f23dc393482191ea1c9a40fc8f30e4d1f9647687268a33224428c446190ea118211bc81f046d1f8e410823680bb1f9402e47dd8fc601723edc7dd00b91f363ed805c801f1f3400747cb8f96003a9a1c6c50bd24e522fcc5e70bf117ee2f385faa67b011ca48532d8d765212990c04926a94bbe02393e2a55b17b4a264fad8d723eb2925c239281948c610b9342a45b012c9a252238bd64e92904c04d2679478e02493b8a2c71b4c9c74ebf809a4cb248cc0392641157e10e855e821700e408541f7809607da0fcc04b03f107ee02581fa83ff012c0ff4429809a10a2216c04d0859109e0268426884b0134212442b809a10aa0fec04b03f9029601b80a4838f17c40e343e78bde0f9a088c0390221043601c810c816f011c05b40bb808e02ea31ac5ed0c69243601c92ee824f0124093412b809204aa094c049025102e602380b88167011c05940b5808e02d2087c039021d048e0248122822700e4089460b8bd6182a307c5eb0c1d18ce2f686328c6317b4318462f8bda18ba316c5ed0c59077e01d81de87ff00f41ff43fd807a0ff2201c03d0805100601e8400880b00f4202460d8bd61832308c5eb0c2112f602384bc91bb00ec8b148538d6e511a322c6bb28b5182602593a2845700f495640a98252315461e8b23015208ac30486371ace316c2dc842b1846529c2098073244a07f432292088c1308ac30488530b72529a429c07310a619ec91846099d7e16e430494a6919f0ebc601469191ba1a42429c07310a508ae62a8b2318ba233448c891b12161aa435f822a8c1301cc1b7c6bf0ced08ae9c08c4e815308ac0948c55187a18241b786ed015218dc3d2858d0bae2432054cb2318ba0eac9d7892111d6233c3c0876d0da217a44ec89d50c2e221c20681e523c648648658119099e3f4c0549340a3c727544ec8781164631741d585e9275e248447588cf0eda221c0f286d10c2e103491189d704ee48a4627866d00fa02f47e5c4cf1fb652a47bf490d87aa0f4c1c883b4914317a43aa87a10ace42f4a16460998aa30f43b68b230da217a44ec89d50252316c3a0836f18ba1bb41d593af095a2464490891b11d623ec46786090c2e1e143c38887028214ec2b681e521e2527c865460998aa2c8c62e83ab275e247c48088a118b6275c304890d03fa01f48fd92050f0648b42c9920c921b316c8f18c3c8c13316c62a8637187a1db430a94b704ee24343c190c286df2c8c61e8c550dce10ac61194a7082601cc91281fd0f8a482413a92648457315411586091f9604a44ea89d9187a1e045918c5d075617a43b693af124223ac467888703ca1b4430b840d24464be461189d72452313c2f5866d00fa02f41b790e1295248f21b7c5e9076a11b4a1886a701aa0dbc1ea522d876a06c41c883d4a4531ac43a493b0a4474a5c9259231295643e27e5c5b9164630f462a842b184602bc2098ff71d4a52e405d4ebf987a3154a4e842b1846104c94748cd8756522a321c6b51829186e1c294208c1308ac62a8c3d0eda2c8c36885e913ae04a462d86090e8201cc10094a70c3619cc10e85eb1d7e190c30c90c511922334a5d891b12023f1447d891f032e) (ReplayFast.packedGroup 6 0x18dc60a83fb0c1a4f3c477890503ba22843d682ef172d359e618939518b616dc62e8c471ace31529cad395186146b68db91ad0a7642da9cad49d18aa311ca4f8c3d0b724e5462e549d98aa311ca4f8c3d0eda02a461185bd08261dcca4e8c31294715a43a585130a821ea49e7889ea93f02a462a877718621d2ca4e87a912164aac2db93e918b9527635486b1189e24063358900a92f1af41fd92daa9230d0418f5489811e02caa3ed3cf11f9104622d8410a2a703d4864c147024502a6054834118aa454ca3e8c5b0ec216a461e85ad18ba4fa448f88970e8243243c4548589a612caa3ed153015231542f485a9187a1db42d68c5d0d9a4fa4490888527ee16ac611842b082623fc9d6820913b627544ec89d706ba4bd4a3d8129017a46b4876813103160b1425b922508821f7aa3dc1b125e951161148676a2a702a4623915318ba511462a93e9123e225c3b3834118b622863a088a10f1151e63a1863b0f0d511662a93e9123a4f3c1aa8b970e9a4e84a3c8c14a2a716dc8a985b92889454e2db8c3d015231542dc8c230856104c611877313b6275c97e835d25ea2c8c09480af21da3fdc06a9439235a06148a9547986aa2e5c3a687ad0f521aa41c289db13ae0d541ae92f5172e0b14051838904da08f46014241854e0aa412081fa906b20d43ee5463829a043aa2dc24306f5513616b8366a88f0bac0118168a873023c05d542d81e2043aa10d1bd236e1e0c8c442b58fba20d415a53a58c7602b635980aca51f077418f40a9a85a16aca1680a900e201dc62a8c23274a316c33d85a9187a10ac2099243251e1e0c9458153029246b4876818b030a50829d2cc55285a02a42c480770f4a19dc3aa87a10ee6317436687350c6e4e9461e876d0bd2308c47f936b123e23343dc8b23072e0e8c601824306f60e0c1c78165035e478c0888156a85b50b4a1c94450b7250c662e8c4718aa50c462d5445987a311c62d856d18aa308c21584130b164a2aa1cd42d187a311ca1c8c5d18aa30c49cad3e9124622ec9ca54398b7250b4054807113b616f498194a6a85b3154054807700e24e9462d867b285a311c62e94319862359e9f489231176359aa16c77b0b764bf46118c55164607f405c80af1f8a3f6c80186150f063fdc2a78ffea74b1ddc03b85850f4a046c3d050bd820a2e5a321c5a50c861ea2054c0a918aa17a42d485ad0b5630f462e8c2308561b349f484131242490c9fb88ff217a316c3c18591251542f685e93a4a857023c97754219fee454ca0cc08f016950064eb89db27c60e5c1d183d31806175c0d882430f4a01f410e82a2a74b1db449093a5123d4f8e16082bf00f94e969fb935911e6150431b8fcb8ace1e92054c0a91f9616e49d253b998b6315462786730c764a729d2cc5d18aa4fa449188bb274730f46238c31272b15a495a4fcb8b6a02a215dc5f70a56226c46340a9988e02a462a939518ba16f49f4891d12464f3c45d82bb1f954e8635a87a89f973f2c9f442bb8eee30c44ed89d70e961ea43d686b1070a313c3aa87a10f3e159c33685c700fa068c15d83d4a72b308c62380a918aa4e3c61e842b08264e5462d85930ada4a2a9cad30301514e3e3bd92fc8ceb135c33a534784624e3a054d3470b5602a29c7c38b0f624d169db836881534d1c05484d31646315461180af268a31749ad85b1187a10aca51535b81b202e29abc0e303654d5645d85c2a68f02a49a38c4709a62c8c62a85b918ba0eaca458923269722ec45c5347988e2c8c2878c2301c6036405781a91f554d161d5948b1242221436880af096e104c2d48c3c882308c41c593a0815302a42db8410a61f3eac0c68f7ea5cf08449a05265844e19da162c2c9058948a61cb83af18060e24a3150c381ea048a208c0a918aa10445918c5d0756522c7e5c9231176316c61885a9188e359e2ba92b492071d142ba8784914315d4618461b8d6a4ec22b7c1a3033d10460548b2318ba0eac62a8777186210443a5856f13b6275c11382c900f915be3cf8755189e1ac49d8441198aa2c8c62e83ab291630c43bb8923117624749e7874b08221d543d085670b02311c3d6861b0b8d10465918c5d075631549148c4e86df089c08dc7550ced02b61f885f6815302a405681e518b61d040948c5516461b4408d836f0c76313c35f8c5518b618ec62793051646276c2b784110856308ca5380af01ae3fda208c1e518b630f437385b3188e164c2b6928b1d7e4c44208456f98b630f42038615082647ec61187830b66164c906436f98b630f462a90f906de104c29d8c23253a16cc2c9436f98aa30f43b6928f0c2e10ac9fb85b31206311c0f4c56d0f09046e3a0930518aa30f43b6812916461b4462e83ab2916248448f811b27ee225c0f4863b0c2a313c1b7842b09963afc98886bf082317ac30682490d4d0dbe5918c5d07564994876934507823fdc0c591ac83d31db430b87850a7643e20f2c2270cf502b605480ad03ca359c113836e83cb02b4054930518aa30f43b68129164631741d5948b1242247c9fb935903ca18dc3d285670236185486141e596461a5c349876d0da217a430b88ff080e308c9a284d0815b02a459180ad261e315436881e50c6e359a0f2cc55187a104c3b98d67044e228433b411981ae02e2056c78101524c1462a8c3d0eda04a45918c5d0756522c48f9359015a)))) (q (q (ReplayFast.packedGroup 6 0x14bca92c895113d548e043802caa431dd431a52298eaa48a2a8fc74d0e962f2aa8ec7752a0d53d61d694f4aa370e3ca8383550eea1e941e78d930c6e0eb44148b86aa330eb415c83d0aa2f1ddca8348f98e9a23e2a8ac76b0eca365aa84cbf105aa1d341c6950911e12d4e97995130daa2d4aa89c6d325e554463b99506aa1f04742b58542a9bb0b64a6e550d8ad614aaa85c7710eca35aaa84c6810f61541e3ab83550f41541608e84130a91540e0ee860aaa034e4c41453f983da20a49fc833aa9ff0b841be54fd871a2fc2a7dc39b196d091e123837ea9f3126435354f7855a53c2a7ac24310e953ce44b8788a9e302bc36b8280a9df06140c490daa9db04ac8f180f706f953ae3a0874b1aa153a63f2890aa9cf0b649be54e583da4812a71c0af0dae521aa51d4a30a85538608e87710b1f144c2c754df8e824e82a6ec2d5174d4b563ab92d4a9b71a9413654d985b20d9aa6bc1490251535606d84a4a9a70e341c58ba6a1bf047486f54d1843607f2a67c07300ee06caa66c7290e5e1f1c34f837aa99705440d9807306bd21fe0b3816506f221faa64c8bb120950eea1d82b6a98f057c1b354c585c20c82130c2610d4d502e0a281229143144c45047ed8da64efc26b940b290d1f6e3f687daa9870774a60c6bf0c2152fe1d78c22a9771bac353547b8a2614aaa05c18f0b914e8e170873ca7031f4c2e352f98d624e0262ac0910175308e11e8874982b075413440ab8eea02aa591c9150ffe06024ecc18d0f7523562b692b4919f1d2c3b485691133103c2e34875871e4cea329c3e107f913761d6945a815302a42d584dc8c870d543cf44dd815216d42dc84dd18b911be237854289bb30f43b48c310e964e8c207c8b511664f3c95582c18f5219fc3db4283880e1502119c3f10d661d3c289852b1132224c462889d0bee1504117c637080e18b2055c6591d6902a60548c23119e317405586130582311c2d4873f0c260b046238c3d22c624749e786431246202c48f889726b224849a487690e5a1ca436989d513b230c428984dd18b615ac3c287890a82150c31b8215080e103c204862d0c661a7437281e10b462c8c0ac83ab015e0a140ce8283045e08cc06692f889bb1cfc3aa947a858330c439f86d313aa27641608c5b0ebe1edc48f891d1246225c9e788bb0f521ac426e42c18e7e1cbc3ab8755172e313c35887a91216245495587ff0f7a0e5c1d183ab18062c8c121837b07060e140ac81a9020a05fa055c2c118b602a461188cf18ba1b4c3af87b71242221448f889126b2225c48e8c5501564f3c3a0947a8157316c2d48c3d184630c42f987410c2627544ec856b0a261e143c48541086e502c10a840f0ca6235443a88630fba02aca5d8c1508b6136c25a54bb8be611d41fa852a9d6b18b431986930dca488c75a81f698ab308c4678c5d0582316c0548c470da61d7c3db8923117624749e7891f112e184c3a08c5528f7313c35887a898ab27544ec85f3186213763a085750f0a171c2e18789035606b426e82150fba21d432942c1858202a43ba8c23119e31742f68c470b7a146c39e8c5501521dd4a3d8c30a93b4db43d5547b989e1d2435886d30bda51ec3d48c151216119c95587bd07460eac6018b230dca4e0a62ac7750cb21e742a7862d0c661a4c372922318a951ee35984d708b61d3c1f8847b10f221dc42e93c10bee521c2598637015e101c59186e50c5950c6082838d0a6650063d890e391362452160c0a90eea52744678c5d0b5230f43b48c230da6276c4eb8c3128621ee41cb83a30756300c59182430dca52ec6279401182a10141f894bd21c61e8497a947b0582178c06c82a6a1c716242eb81292346063487154bd8b364b82a00c775293a16a44ed89d708ce1694a0087a125ea51ec27f85e2a8030eac59186e50746300c12183970eea276c4eb85890baa4f8ca0082a70f364bd4069862d2972128aa5dc6e50eea19643168ebf26ed50c62d48c3d1862144c3a580a90eea233c62e87690bda247c48e9359279e48a462785e70d6223c4169873d0b2e167c3a589db13ae1ec41c2838b2736300a914c7750cb21e743cf856706b61504203862d0c661a4c9168eb5837a182a467c0a928063ad49148c5b0b5a311c2db8c3d0ada02a4a01858b2536166c8ad815f119d48a639f87570eaa2e5c62786b1076248a45914eb5815250c475a54b987ba1092a5bd3a109ae52ce9aa89149d6b316c3a085ad188e16dc61e856d0ec630c42c5851325363ad42cd859722b64c4c16988f1104222dc45285c7030a150aa18c5ad0b6e50c2a57c7ab276e0d9aa18c0a92862313c61e8c470e921ac461885690f5252ae48a88bb256952a635985690e9e144c1f8852b08f621ec44c549f82be4d1aa18c7790cb250c4a4f879ca94f02bc7ed54a3914a2082a4fc6e10ef2112422b862ca93b161c330879ca8631b843bc86590f3e18b4317821b084a00ac98181f6a773061487053958762500a6b3c21d03ed31560e281f6861303c4184810e91f30e343d848a18ad61502177c44908961e72054c0a90b5631541778c3d0152308c2098c3118aa16b462e93e9123a4f3c3a586430f524a3435486b511f23052177c5a901534e54a1885b9272a359c0548c231862315461e84130d9e316c623856d0e821d842f485132946162c2a08ef90d521ad49dc889f114a) (q (ReplayFast.packedGroup 6 0x159c3d056118d8e1abc27186f4ac1f18dc15686f6a447488c0de81f6ac1b0774b05c26904de0b24052560987524b22a48c921123e231444b85f90f0e0724a48560385c2580ab03c80b033558160b29603a5be0c7c0a6810cac03077435f8268abff230447255fd8c9217daafdc7410e9a2c3a947d28f0d5a57ac5af87410f514a3e94786ad2bd657dc59655f984e209b40ea823f005957de1c587aea51f1ab4af587af0f521cfc3a4874d16b62c24170838506aa4a3aafad2ab0f6d57ce3a683890f554b3e96787b6abe3072413455ef8a361cf2a81c6bf2a0557b61ce8b18abd71d2c3d44849905207b44698849067d579eaf39320abd319c402f807cabcf03dc07c95e58f2a1e3c39e55e381e22072af0c2f90399577e07c80f70e79577604380d3014a568c05995db88c61baca9f55d98a5203a408355218d261a7425244ab8cee548433e44a389561a5c25155d7893e123c353487385ce09141c0481d8296043240bc14704360d7a20cc61503e21064439881c83df205c0f7827301651bf638086fd0d4d56f622886b92b79575635b8678aba71d6430847f990e61fe2320c043006606dc32081f1102e203c3e6864b039d574603b8592a41b483494e55cf892a1442ae6c0df0a1d572e225842aab931a4c34e84a6aa7f1b04a9f541f82a6164a320c0330c8218e4a0f55c781ea4c82ae2cb53021a16543ab80f0a70f1ab49c355c3886e510aae0c11d2b0a43d2adfc6970d4a09a224bc489092e1a9aadec5fd07fd56ee3028400ab7303ec39e55b78382077aadac223004e03c418d95b38c06077aad8c21703ed56be302867cab5b03bc08655ab8f360d7aad4c08901491fce40a87f2ab4f1dec3e340b180fe02c2ad2c6010801568e04380d30169568638d87232b3f1ee4aced2c506c9566e045957b81be029210fc21f03bd4e1e9c387a888d711acabd55998e961eb29f2c03d27c900369ef805d0fea21cc08f800d0829565e3028404ab2b19fc3dc55938fca23eaac8c2d925e1563ea2085f6a2fb030c060917cab1b033c0628f9aab1700c401a80332075562621f8eaaa4573a7c72f86151d65489e40a87dca2ff45fc91585c1244d50c63a69430ab0f1ac49a35311888a4c42ac1c897123d56060db81ccaaff4b6ca4b9310aaaf00f401b84a4aa530e7c11892fb25fe0da2a8fc3a92a371daca9755098f7a52f696785c8a5ef07b448352d7875202a2914d36d25a1330e198828496a7053c0894b45847a0dfa378c1530b1a01d40d941e38b3652f40f185cf0ba616942d585a90de126769b687ae8de326741c893cb01522d4c3b5891f123a4f3c3788b452b06547c3d886810d6a33746688bb50a26555a5a2c0a902f205bc1c692d705c20ba45e9812b0222047480246f181522d4c491880b123a4f3c1d486f124524bdca8f87b10d0a1ad45a28cd119862ed4082957ea5ef0b8497b93c70f6202ec3a58f9f16ba02bc682522981520e340b992d705c20ba45e9812b02220474803499d9aa633e46948d6d0722116c35a85130e964f2c0548b870ee204741d286d7015e26740cf81a102da05bc3d88913122221ec4429359090612e4a8783f10826365c6c692291b2526763b885131012201c40293f726b24f3ca8795092a36365a2bbc2e90701078ea5e81e32b02166c2bb8d5b07221da49e58b712aaa24749e7899c8aef15dc1c2838f2ab2547c3d64577835202a49548923117624749e7892127ee171c2b393cb2b124b442bb95292b0d56265ae88cf16cd561e5e988cf179554a61aa951d0f4a54a469041e38722078aabfc0af0756544c16a8907123e248c41d880b05fe0cc40cf555992164aacaac41e38b6a56042cd93cb01522d4c48e93cf03c606a44cec23d07020b849688bda83c7166c2da93cb03c634545b880af1a7a08f41c082e105d22f6c1c6957e83c756042cd80a90b6a4f2c5a98923117624749e781e30aef4b442e3823d07020b845e5857517dd078eac0859b0b6a4f2c0548b53124622ec48e93cf12424d243b583a925a2171c2e48567087e545c5df8bcb2a3e26644ce8b0d09c215dca978685120e53c40f187deab0352f4ac08d6d1b0206a4054811d0ee2557c6a95585828a04a2ac0d4bd0b3616d41c88d291b0206a49e58b87015e5602ac1c2e125ad56069e592d705c20ba45f8838d1aa655fe08281111eb640a4abec0d5017155ee37186a690830cf44208836aaf31b543dc4fa183223e82abbc83b05fd55d608282feaae7135c66e5571875e4b82a5ec3af2979549e2b485130b1e1d4c0829526aabf15a4aaf858eaadf1d043d6556d8a26543aab5c37d06fe1cd434f87c6aad315a42e355678d6654f2ab2c75f0f75558e2b685691aa1558607a8126aabf171c44e88b2aabb0b5419e555b98fa135c6365559a55202a29b1c6d526c5108e371877d084618b2aabc2d511e155561d587baaaa30eacaa8555387124afaaa8c6d50f79553e31b85f8aa9b1d84478554b81c206caaa4c68506d5551e1c59114aa8b1a143d75543847209b2aa0c239054d54fe11c86a6aa7b0fc42fd553b83ba0c9297bc6a90d6a1ac451b8cef03ba4bda378c19d0336047437880af1a1952661709499267554e61b9873caa6f07b49be553588d61a9aa99c83110960d3aa98c6b52a5f1ea49b687baaa5b1604a8b552b8efa1cf2055c755015554a631b8828aa4f) (ReplayFast.packedGroup 6 0x105ab92c15310d55c8e30f81f90dbe19eab90c6050cf156ae0aa95aaae3f18940fd571d888e12fc212571b88a21002b8cc44b085118a631481deae2f126c052571582aa1e6c22b8590ae27036c052571187ba11141fe570f89261422b86c6e92806595c151570b845201f23fbc84f0fed5c2633286b70e115c1e2248424ae0b021c06980a4ae070224484570181de5b5aae1c0452b855bfe009801b00f95bf6008801900f95bbeb77810c862b03c40864307862a0c1c39e56fb80e201d42ca56f9abbe4c82b7bc45301c61422b7ac5d909765962b79c8ef11964eb2b78c10f2ddf4ce407856ed8eee1dd421456eb860e077ab74c6e30c5d5b9e1879462adcb0c3c48c408d8116023435343ff8c0a0ffaaddc4512b750b3635d82cc90d700dc06d807c90c710c41ec841507e6218c43556e38e821eaa83bc6b720ed0a2e14582950d4d5b8603880790a1e1ae428456df80ee01e4312867aab5f1144ad756dd8ba606cab6dc7dd109e0d2240dc81b03e5157603a8073080200ac0ef40f98aba03e409356d989924cf2b6bc14f02194bb603a92ec90db1334a0c400590da4f7c0028414adab143c28486b909515b4e226849107f93b6618b966491eb23d476c816f1dc15b16b62817b02de367ab68c1df04d15b3e29d8e02ad9b023c9c854539c32170470b4eab8d463aaa71fd6b11c7e39dc17e8dd6a44f03046e24eab84de5af41364e999b9e04ec7194be38c7e350a5f0c5eb0bda2f845f2863f17c510f621e8e9908723aaa726d22728a63932ac0c2fd2b015b2e09f81371bc55b2606996c7810e02cab62ce1102da36a2b61ce7702f6369ab60c03b006e09bab5bc6a30e7217ac2f8872b04da09a4a8196b6ad7f4f7c3c1884d069d5af62f585f1043d5aee0a78594ad7303440618dc4ad6f0c840ef56b582865ace076810cad175a2c5f556b1ad62376417a8dd0ad630bdc17c8e40ad5f12540525227841e082471d4e97a44e0742722c0350066391221ec441087a3a5ab56c1b710215aaeb55817902de3732b55cdd902d63842b54c0c7019e36bab53c49b080534c66988d349bbb00c401a8ddcad3b5a746d481771bb15a760bc969cad4b006403080a4ad470c4cb4456a1ad0e0432b4fc087016d5a760bd8d9a9ce7587c37b4e519ca239cc1028e609ca3084c1048e50ace31124b38569b9bc617046f056998e0a5112b4bcddf0a76372ab4ac14b02255a4e1b3969182fe1ffc42c568f9a8e18e46a6568d81de0442b45c63917dd5a262f585f12ca55a1e01080a49c13383c70482f91b9938b62fa8e2cad0b01140208dfaad0703343ef4d318bd617b4698863b1a5d5a0639887370bda17bc2b284bf084d59fe7608eb70f063a02b3ec5ed0be207eab3dc5eb0be259e611181de85771acc1f882baacef3a6c2948eb6859b0b3438656758bd617bc200567380d201cc06f80e5238159c62f685ef0a9e10a2b37ceb71d5a170471c566d892259ae22683feacd30b1c1148708accf0cc46f755038072540a73fce4d1bce0be473f5665829a044ab31c44d01be124c288566184ee2d82b2fc5eb0bda019c03286769bcb36cc0bb8de4ab9f037cae7565d906a0acab2dc3270545596606f8508a84b1cc4395845528490bbe398872b05dd594e11081deaa0703bc044939095bb17ac2f68a9d80f201dc33b4a898d8e1d7c3dc4a778eb2540a2abc0410aae3dfa3f0c7e10af5269617c8991821e3d92315c3270c531afc96d460785f23d922afc3dd0801155e0228ff70ac2155c03c81288aaf18ac7ff80451fee010c7e2855f200604ac2ab80451fee00a401380ed08523d9431486070eb210047f98529151229dc3c185f51fb60c547da46078aae010c7e288171fb61e0c54489a50a520be47f98fb50c0e1002314c0451fee010c7e286290e521d5c11587552ca63fcc7da85290bea29da315c0451fee010c7e2855f2006155c0a48449024e1644076875704561e643aa8f651fe63f6c1938fb505f217d44c8455780863f140228ff71b922a740a485570892049c01495df0c5610a254eca9d008a15847fb4a9d80863f140228ff7153a18ac6e495df02552a767ff80431f8a01147fb93111fe65964985855f1f6a183c80185f514ee2a742b58adcacb3157cb2c81470f495966093855f004e1e94b2bc21b03f559560768143024d47ae13e91eaaca7077c19382230c5d0916173824506f5594631a8d670c59593e27184df16755936360826eac97059c1235649829e042aafec7432bf9588e3b99622ac8f038c07283d0ac8b037407284a4a9ab038ca6a56438d72140406d84a6a59f15d43af92cf0b8d1c0e06a94888dff1c0c37f86a6a9e753cc48f56418e1e0f243d2563fa5ea01f433887a4ac7b1dac3dc55f5abea23eab1dc77d293158e636c865b0e0d553e38781c92a9d5246358863b292158de36d9622ac6b52743db4711a81e1c3e38886930e1d58ce35c84fd0e0d58c62f488fea5471cec2cb859f25460e0ab17c7a928fa1e12320c20f0c8158b60a38128ac5722f44855629922622c437a562783aa580ab12c6490f094c9e2f69326ac470ebc3e3562185ca03c419245278f721a2c1b242ff9076225c47882ff0a4e1e22b0fc89711cd587647e8786ac3716043d0561988a21012b0bc6590f45585620991631242221425956138e321c4c38b873f286a4d6419e85430682))) (q (ReplayFast.packedGroup 6 0xf7c36082390bd6530c0ee953e87bf17ac35f94c307be605ac0dc03b006e099ac0cc025005205a2c0bd4c314ee11441fe553b8eb254ea98ec6b92639605622d8482b027413c88f81711e3960468338f2f02ee4642c07c17d232160360a695ac9e3f08f4170839307011276828912502e23c7a246c48d093a1a9ac05c08d0149582eb05808904dd6026aff86f687bf0f7c35358078d261a74250580587be100ac01c44f0801600632c97ff8eea18babfec3df07f95fee0148110aff31d5432c80ab2fef182c307844507ba1af41fe512f8ec615ac3c44f27a0ba44bc0b88f26afeb053c08757f3809a108401657f185460a843759418afdf18fc6c457ed84da5c14aa057eb820a2fc23bfc6e50b521dfa452c2a325de0aaa410c7710bd2104cb798821066e22942a457e9a7ee4eb2bf3c44b0cf95f9616597e38d761c32bf0c23105b207b419d827f2fbf4d244234c1584763052beec24326755f6ea1c80bb01220e02becc1871fc55f5eb16812902860c82beac6df057a1aec38482690c6e0724be757d388ce1ae443f57d18ebe1dac61957cf8d621d242fc57cd88da21fabe5c467270513fe016804d2f41071e0ea81c689f313fc27c485190a21eaabe4c6bb2f8f08f413457c5845219f2be1c7730f8d5f0631d8828a7b75274485868b27b55efe11c86bb0d4d5ef62258424af771eac9b692a8af731d4432497aaa77b1aec23693bcae9b1b54057974d0f71087e360964d043e09b2bdbc6cb0daa354abdac6930e521f1abd9c6b30d563342a4ed49d0f7150de2819436af6357cc9db9552af5f18e441457ad85ae0e1ca634be38c922f8abd5c3430eca1e1ab79c5e92de557a633795e888d717b4235579f8d5a5e7abcec6ad2f39000621a8000ad6f1a54b5b4005808a001220cc4370831543e3b8950ea9370134a4d450d8ed61432a3dc74b28f55856369961490931dbc424557f8d7a55faad0c6872b4155b63b8956ca3831a548e057a18dc25e82b1ec6c72c795076024941caf53032404f5723843a5c8aba3c4712e8d5bd624496f4ab03080cac056698d7659a2aecc1352bb1578610695e0aa330e44a8c54798ec251e2b90c2232e415e9e262935aaef3088cbbc55b3844656cab9ec4692e795bae11096eaab5f088cad755ab845256aa1ffc45107fd5c7e10e971eadef1784b7b56738d2a59caafec6ab2bf93aae34a8eaaac631b3cb1855a588a25692058c0bf016145f6062917cab1b0344ac648878ece221a090c777024123ce3b388f291af00e446b578181a65e02bd2c14b2b59155e01f85568abf11142af569f81a65a7abd1c44f2ce9530e3ac94c2a9731114a5c5231837a48c2904c445241114361ce850d26c15e863bc9650af3f4d3cb1e576d85ca5db2bced49d2c795e6ebcd8d40aa7f54fc246826aaf2f0af4aa1549590b6245c3d653dba5d20d928cfc667292d23fe3568d3d233e350436d88ff190a08f41c8936f875e4f6a47fc8ff10ae1a141c593f5185523fe3568d3d0d6234e435482cb233e350436d87090cae34ec35a8ccb1f5a33fc31b86810cfe4fdc47f85b71a59467e3568d3d0596467c9b78c8507165254bcb959f2f371dac6155797872e0e845ac86df04720a8aa4ac2d918554dbe3568d3d05961ac469c867f0d5208f41c88269185607745e3838d0e9a1dac9b787b6a4474f3c3d6519f8d521ab435886b51a7a34e466585eb0596488c6a086db0e121c3410e8657233e125ca4a5223a44630aaacfc67f0d0a567a911c6b11a721ab469e86a907525e5c69f86650eaa5dfca249222af2f30ac3b5867f2f2e1ee2bccc4950e195e5e0f08c2b1242247c9fb94352f2e2f1c16a834306755e5e0f0867f0d5a1ac469e8d3914ee18dc32b86191a755e56142868f09715e4e22b8594af23119c39985a2a8270894a09578f8dca18c2bc6c4550e0a5e2e113867caf1323bc421833a9db3053476c5787887e03443e6578588a61642bc1c447097e10aab90c4512e413b6676c8314af03021cad186eb016500363be86328003011429d800d000a00043fa811eaeff1d54305577d81b21314a0c577b8dd61342acbc4512b2d5de630281deaeef0504a2157758d761c2abb9c0d729115dc606f84952b515dbe00f8400ae5f053cb97810c812f1a4c34f8268812b025c04a86a68a23038c288572d81be5cb2bb6c2e3005956c60de95b0aed7036428457698dba118ca11c6b90d4d50760a29422867f0b6419f941d06c95d9e3bd9074aecb0a2cbb1c0d7255d11ee22d847aaec323e416a94e8aebf1cb439987a08553111c21342a185521a7c150575d8bd21b1446d5749ae92168abadc6e90762090c15383c727b55d661d580af1eb95826b04880d124a4bcababc65b0f495d5636084a0aea7075c0e3422ba72208ac1ee873d05ce00b2ba8c913118a17eaba6d74d0339430e0a290c2ae9f0354a0c574d9016248aba5c14b021a56b407985a2ae93146c2de5747804a00a429081690b455d1636084a6ae87137cba0c0af1ff55cfe35695f2ae7b028411f8098ae771b643165739882618ec77c5737a7be22b42be56e9884a5ba421455b981fa56e2b9ac24f0d4d5cce24b80a4ae6300d421c93deae5f006c009814f08a601f2b96c49301495abe06f96aeae57115435f87010cf95ca617c834eae4f054c2ca427188ae5c92133c2670d3209c23fcc11f0ff2) (q (ReplayFast.packedGroup 6 0x1924c168cd719ca15ac30c926d065a1e2aa95c51b2a5556462698484a577057c46c4ce79ae6339c9d28d789df32f6c5eb98c315112a5e11080972cd12a5601381688a2b1b642f6931e82c7058c28a8745152e2a541cd8c370a2615ac77c8c4731c262aa77cd4030b72311460f86cf08265ce41cf8ef918862c7431b86b728912a5654a8a97073a35743a298ab0a260e7416c87650e8a244444b88f1225e4b4c2f383430c6e35dc53b8bde952f16dc1cd8a958746312a3e4d2a131d914560b187c90a29208627993dc8f9316dc648851317fa1d943a294030b72327c63b86cf08262084a8783330a2f5fa4451451597fa058c1d48ca48a1b4e849b6916282c71e04c34850d0b6e162cc5b85b705b21d943c0858b28061d1493781630ad6639435d82cb072a1b6c1c2870917a207ac31b83432c391436c34851531d21e042c5874524de63e42b5850d1aba63ac6ad4515b1e661a21a3d70504d507ae96193cf25760d920b1c2d90eca1d141c598ab30aa5644489891112162a5c54a8d5b1ab2145c28a93f71162225c97486ad0c7e1b1430c86f70dea62943c2836703ce07ac1a381630f925e1ac7fc8d9285e20a2c7ec2d9315a242c974838b06cd63e6c7c82d90eca1d141c598552b3e4ec46ac58fb871662d6c5a98aa8a1b63cc28698f99aba63de1c598548a1b1d943c098f30b1617b43a298f70b4e49ac286856b0daa1b4c5b198e71a1563de16c876531e617b43a2850d0e4e1a1c36a98d50a262d8ac79c74531e6312cc55875f12164aac3dc86d331eb16d460f58f38e8a636e16c9351871662ac48592e9298d14363dc850d123a1a149a8450d87161432c34c74517fa61a464f98f3194a16dcc6d58f3b1d64ebc9d892731942247435885a7279e327496887ad17460e14a6181dd093623b2c34cbfd0e8a500c65298eb194261a4c78c90b25564eeac34d2d130f261a45d158efab465df425358c18d6e6302c76c4550a11639616583cd0f02162c749926f31ca15ac5b194d129ca3562c74c78131d163ae363979e9f7307b40578fb8b1d3162cc5b48db8462236ac73c46d2f7d639636f97bf047256fc98582a2b1c708e4b0058b7b16e30dac70c911112e637462298df8dc21de42db822f186d637631f92d30b6e30dac6dc7810b1662dc64858538e8a1924c2953a58e8a4e92c6cc21d03f9635e0f68618b1ab23bc478891d12225652c69c75f27b163461658facab271d142899592b19f17b43398ec0b19b0224b8958cb85ae0c0ac64c6d3258d4f5e16193d6b18f05ac84458c5812a05a2963c15f07464b1c3dc584b9aae612c6b858c38c92179c3af87451242247c462889730a623c2a9ec6b32a7a02b40e48637012e1c22c60c6570e11236e36b845b11b562fe16583d0b17b1afc19358bb8d3e09b2c5cc6bb04d55656aca87a8b16f15ac93743f9afe60fe41f358b592164aac9748526b1671b4c3db58b18d7609b2af9c6cd27594f6e1d1838905ae567c9ed95f2b15f19246b858ad8f5262ac3568ca0b1570e2c3d6422f8ec615ac2899359112e150411792d2a57f0e2495f58a992224be2c53c6ab118562963a2912f30763562c51c39f2f61628606a80b4b13362645d9589fa11a04145ed589d923e4eeabeac2392fa948de92d925f0f0648dac4dc6a508e211ccb60802cb1332f6c26c8bbab12f00ec01c832485bf0bfc48842dd85be0b743e4880f03996256846929b0a524a0abf6c2390d760af4bf6589392164aac5445891a36e43d40c2915aa92b1b54a4a588f8d8e1ab4a4e5389a712242aad0c0af1ea51c9e36f931e8d1b1a3439388f110b6247c293468d8d1a5682a4ac6d3169d4afea4a92bea7931b7c9e4407f80fe02fc04f57bf8dbe5efac46c16702ca4e42c19c0953065622e374931eb11346ec84681771e95621e0af9528b10b0dd435358838cae1c2ac40cfe921ba062c8cc587f89e6118c252587d889a1012c3dc7a925f21ad46715879a5f23272c15c56b30553bce0be8ef2b0ef5fccb285875aa7e12a2c13d79308ae609ac39c6e10c59564e3b1959325a561c62278404b0df00f401d8610b0db035495756f388265bcac35c0610059607e289981eb057104c2a055d388ce129aaa6c5e92a9954ee0ee95d3305654ea41fc83f122d61a632b8a76b0cf1814252585585b21d2cc2a586588865cdac31d76d0e7961863a58513304561562899854a1d718e4875585f87e211eac2ec1051355616e3ba862cb0b304e429758578e5e1cd43d141f3903207ca208c6b50dae1042c2ac77125e1614e3c285252bf96146025804d0c69613e352826ab09b610c4a9584b8c7e4b4aac8c7652b21612653b8ca885ff1d9416a82feb08f06f40fc46198d8a18fc3b08618b08b2314c1658438d7e1832c20c689090160fe35e92dab07b329c53b8ba4b07718fc3b08786b04717a4c11583980e25a1ac1bc0f10221517e014802b28bd60d626c847ab06756e40b458318a5246d2c17c6d92ee94b4e3a292d2a25f1d14897550d8a265432a50c6eb294160b61f895fcb0570fa40808532a5a71d8c969582980f2609e03b867cb04b136437a55ff8d92192435583f109b257f4aff86f4afcf18bcbf38634b0471db44784e738d56192473997b8838f0b8c0e358218dc21de4317581f8ad614ba17fc74505fd607622783fc838f08ec0e3553f8d2e1a9413743df8472) (ReplayFast.packedGroup 6 0x5572501c8970e8a179c50149ffab3e5272420c90b0d164ba49b0456f82020c7216fc56f05be058c3a2878113fe0ebc1d68b7510823604bf486ad0eb20b841c787a912264fdcc6b8d7d07be162c6ae97d70ad6047487a484182c627fc1d782df0ade1d941cb93891aba04745eb8bdf06860b5442088de97af0e3c5eb5519859658029fac5a110fd4e2616f816313fe0ebc1d68b750ade5fa43ac82e1071e0f7c6be81ed16ea16d468c97db015e52547e2887303fd237e3a288de93ff058ca8c83b10ade0e5c2db93892aae08c43a2838b13fe4fd2aabc5b70e8a3244289856b2ada227c44a95572f1204145d15557912a14ac1f494c2aa330b7c0b183970e8a636c65249ff90b6245cc55456f8ade0b7c0b189ff075e35dc35d8d8125f2244c462982d0d8233aa4ffc56f2a320bb435d89fe8adf0b7c0b187450ade54641d79576aa33058c3a2955707621d941cb85b72712546464e98f71aad5466358949f0d62179c5d18c910a265d829c4cb3131ee2d8a2b7c74502c60b7c176856f13fe0ebc1d6838f16ea35dc6c086490d964be49c38913055a2314be7823d2be127fe0b19557076227fa501d85311e127fe3a2966911fa058c1cb961d122623144ff815f31f927fe3b2874513fe280c64e8b3119421924afe86cb2fe24e1c3c297cf07de0b6c15782b1140315e4408456f85be058c2b783af075a0e3c5668ac916ea35dc9c4823d05963c7cbf2826d0e125f34500538982c60e5c36c86dd1afa3464be0863b015e232c41388c1055a5f3c0e497c894035f4cc4e456faaae16dc1ca816307620e5c3a2856f0716057cc2a8d572b0e2d8a2b7c6db02c60ec41cb8a05140232745988c91023a4e246339739100e0b2cbf28fad0e12115463b9519015e15bc1ea5739a6b255b2b34d3cf2c3b62acc3c555785be058c1cb8745194a63546bb552b82be52ba1efc5ed2a550bfe0ee94c30936099a16fc16305be0bfc1d683dea92b50e428ac59b20010f7e3b28163072e145448f935907be058c1cb874531d655b46ad43df8eca058c1cb874507be24749e798df31d61eb46b98385071a5ce49edcf1f03ba1d64b024515ac7a59a45b842ff85be058c1cb82ff27750f7e3dc85b531c90bfe3a2891d279e62b216fc16305fe0eb416f87450a2a0f7a5ecc6d90efa195c31645158eca058c1cb890b30d24aac3dc85b529290f7ec3d93a10f5a0e141c6823d059658045d942ff85be058c1cb874531e24e843d6838b18cd0b7e1ef839108ce63a40b183df0d720b7c28a82ff0dba13ccbe595570bd61ce43518ab72f9a0e0217fc7652cd224749e787450f521a1434087652cd224849fb891f05fe2f640f68829120e18dc6888a7717752f666b88bd917af0774b0e45158bda145216fd8e902c60f7c1d68b6d0bd614540b183ad072e2dbc11e82cb275e580416f891e8a2b1b64be543df87be1ed41da816287bf63a4161876502c60e5c3a298f50a2a1b7c1ef93db17ae17ac98f43df85b21b7c1ef8d710716567c9d858f5993a17ac39358d585b26352c74c76502c60e5cc70c7bb31bf2474c6ed3cf25f163561c5815f0d6252baa53c343294d229600d88a4b18303dc09558b78d761c22c4ec4552cb1612e36c98c0a71315ac1f8947b11262274ab64687b1aa1a0434393890f51607eab6935931395fc635687450f5253a44898911118a225cc29579d8d8e5e72bdcc23b2ef15e1eae090f52c5a0f52622c11d046702bc87a81251ffd058e0b182332f0e2e4c08292d11222224444b98df2f12311461b98dd0ef641d462341638466312c3af823302c61d146118b93071a04143d68911121622449559789186e62ccc7a57898e8a607a119c163072208ca9fdc5e903da0e94bc44ce78dd24fea672c6ad0f512296031810e85bf2c2c5b785e905fd08ce0b182df10561ce439a907525c216dc2d088a529da166c61182450e8a5ee4be5937730f6244c48888c527ee225c1198ce519cd08ce119822f1ab55ee637097b8914b20ac2dc964b0e72308c11e86e9057222949bb9541064e577413357b983fe5fc2672cce5309508ce44b8765045e08ccbdc8d56afe349cc87b8337241d58161709604aa330d4c1a8940f00fa140438654e98bce53a497c48df86860b541c6957485bf5e1cbf488df05be169c9398ebb074e2c2c17f891125a10b7e0b1839105be5e1cbf4951902c64dd40888745075262dcb9c55198d7a058c11e82cb04da63841e8537585d205941be48dfaf0e5fa49ba816305be0e442f5846704861af435386e52796137446f82b92a320a8406a97f0aaef35dc5ef86b106860b541c681051df355dc47c42dfaf0e5fa416f816307223be2c72c6c70da63452b9cd8eb17b53be677c93758b4e4dd277cc16309ba0b4c9e5968d2e723be2c70c3cd0146630e0a881b2ae730b0cb9c4ef987523be4c5bc10520e562960578fdcb0d31d94488890b26b24aacb34956d16c55fa63a28bdf06860b549688105071a55deabb891085bf5e1c3b282deae731ae4233973885ff0d0c1c682feae73090c36f948f05464f242f885ed0e7207ec1c1806d31190b7e16f9669123a4f3c96892f917ad0b7e5b68b0b2e72179c1a1838d05bd5e1e6118162ae734be45b6423397a22f5c5d9856b046559a61d39578ac3b0b2cbe4526d8572638a75ad2db2e223ad2672c7810ce6162c3b2874519ce))))) (q (q (q (ReplayFast.packedGroup 6 0x655e3ac840f29ea0ec4657568fb23e55b464945418b52324c2d585130ad615042098c78ac57169496c440f881e1d64b15968f29ea1cfc3958ca727621ab435a8ca90e4e31a2b47d68f307b2474c15d3cf31555a3e3af873f0f721a2c9a2562b881e53d43ac83a307522ffa659cc79323e3082207c40f02c61d645bb875919654b8ec8f8b1e99671d7c9f4891f26b216a42d58b6516a2144cc15440f8eb232cc2078b7d113306a444c440f9966103c971553ba6da5662207c73f0aea3aec3b0875929521b343db840f0b86247c48e84d3112e4f3c48187a90c6e1aa4a7a8d4b0dbe0b0c38554a9a9ea32ba971c75925c532ce3ac8cb316ee4b8e626991f29ea3002659c73f0aea3aec3ac872919653aee3b086ad0c7e58ba659d2fd1965352e654991f189d32ce58f8b79323e41d41d78b328c331ab430c962b0f5132c606a80b2995f314cc8f8cac96ab1b243658b54993f35146a8863b1a952f8e5f1968e991301e403b86770f4924063aa890098f70b2c332870e98d7135c22d94a892031b6c3b98900980330045d28c9f18d632cc2dc8c7b09be32bc36d8c0109a65f92635cc6b19122e9464f8899196260f448592ab32b130065d28c9f0352300264ac18f200130066448ba5193e1d2c2e488b7116a4d649e787a9307a19fc65892cf196616dc64a956d180122663a585750ebe2262635cba50352327a5d2c5ad196616a464a8c890ed216ac63d9163123a4f3c48f889125c631ac2d285130e964b443d68ebb25f22e941c286c111e2329c169953aa5c74b8c2d49956b2b34aa46005957a5c63224c3f890b25563254cab8c7b22c616b465959578b564b8a224c44908514b8e644987f122a22ec48888910e96327c9718c950a26655c96e85690a5631ec27183f1195e329c36e99590d6e32c43b193e0a5c7327c644987f122a22ec0d48c9f0b6a4b8c63d595d823a02bc7be595b811e05a29b2c2cb3161240635b86652e125234480870726ca1e7ab85c4552e1565661f483f110a6329acabc4d725b965563b493d8b2a7137c35685c30fa61ea2ca8c75f0f6d60f6af592f90d5a329c657866525a260f2ca7d94f17ed0a1e10c81c3050e07daca7c42317f5653644284b8ad5b080cb56594b8252048c3bb95deb29346948db85292065651e0a5810a8fb70ba41c140eb827603ac3ed4d658b523592ca2c46309e61282ca1c02100e2043aa5dc24329756106c2086f4b28318dcc9fd7cf327b510497c43478dbe08e415e8346b2771b7c11c82bd2c3b58741364347868e0a9254bc6b9325d0b1e1638a96b19f17acc6758ab8e9662aac07c177301d565635b9594a4db0e5493657398ed25ce2ab3c74f2acd57ce3b395f2b0ff1d2c9d056eb8d7261fa056c74f015907060e096eaa9231d24a4857618e9a5d82115c04d045560b615c982cb27301cc33e59378d721c22c9ac63b1b1964ce359991ab0ab0f54386835130a964c61d882c3079961ce2298508ac671de4c3955c989fa129c25195c908ca5c6cb1952ff8352057c46c92ff25f564be27e870cb25b16b40b157f7ab625fdac95c1c303fd64a636d97e485071de41419872b24f06a42e6592582e23d1ac91c38b298d151602280410a8964861cd836cb20b641497c591f8e8a644ac8ec2cb072a530c0ee9601012e23b411f972d2fc9646e1f8847ab233195c306591780e21422c82c63b320964561c5839b2a55644e1c598ab12164ba4a63447b89ae11eac88c8b13215643e355961f8c925894b0f990ab21b06a48cd54c785b20e6ca63590b8d92137c37a590987322c429f0c5751222245444b88bb12064f842e1590788b61a42c82d47d1205640e97c962b2f81517616c945cb20308c41b258fd857a5dd2c7cc23b03ed1abe35786f8b1eb1b1c37a58838bda1b9498f55958db2620a47dc8fd11f64f3c9559594b1e7134c2e155358dba54d2b07ca772c1e5802c78d2c32f59626e134826d03aa00b4c4d80890b4563a6057811d1ee5639636c97e4b1b70b2cc6ac6bb28d55fa61c597e8b15b1b5411888c2af571d1cbd5589da33205ec79b56258e8658925d6c4e3175961eebdf83b4b0f31b4c967557b8d760b2c352869d08e609b4abd97e4b0d31d0c35985f8b0ab0d4ca1b58538d76566e1658267012e566ac16c23904d1566e134959b2fc9607e3759540ab0f13f4ac357e98eca5fa23edc7db020d5fa63a0884090431b7441057cd8d765122bc4c6d3177d5ce636987b893ff4ba4bd6484185b20e74acf87ab108227fab34c23905495876b8282a4abe301cc038835eab0f1ae49eb42578492095c353557782ea3c3aaaec3b507a1546611c981b0d761b7c9eb944904d2523ca8c5557876a0f32a8cc223286d0a361ea828d079d4e2627e870e8c631b6431853618752607a6aec40709650fe628f939907f200b2346d56d1ac90b7e41d88de82c70b7c0b19361070a0e5c34683b1075e2c745fe823102be0da442a839511222e4c2db81052f1230da346c2df02c64d841c283970e8a312c3af839117fa357461b85130d1a0b5c1ca8b92a6c30b7c0b19361075e2ff41d88b1d04620e5c3a29345871662ac0af9344a6c30b7c625875f02c60e5c3a29361075a2c7436a87b9123a4f3c96887a925f22e4c3568c43047a5464623536185be1e045fe8d5d0b1630dc2b5838b24b5357616f8bfd02c60e5cc794bd78686) (q (ReplayFast.packedGroup 6 0x32fcaf589131222242c48a88b1286a4ba445d86f93216172432686390c9606b40d581f10b6e30fa0f8c88507360b6415988311096217c40c834f03e20db4461818708ba105c25b41f185b20e6c3478235096a07c40c583389a0333cc48387570d1a2d7a679c39f04661ac439f949e99e316b45b94cc5a79e57da65fc4df2bd61f4c96e4cb385b204743b894a2910304749804877920e21dc2dc875719a6220468340e581ca142a440c45b0eae354426c86c904661a345af80af096a63744404cafa71a60d243cc39504cd21de657890704661d643ab887725f2245445d891310f623142df86b10b72141c43c8cc509be4b742db8cde90f30fc427180ad323649f431b86390abe58cc6914877995e08cc35889070eae32cc67485b907e2345cc1a86c909b2116c43c887710ba4f0405686370c7235ec6ae9632996716b44834caf84661ac4483875719ee32ac489887b0b72349cc8d85ad1afd32ae97c8232920f1d5c6aa8d9704664be448a88bb120e360c0d495691ade16d469584df1171241e3ab890719721cb465585a50b5216ac96c8d2b1ade53d45c4943918be478ccae4cab8eae35541198cfb07e2365c355987f12262444462887b112202b4c1a86370c7234ac6ca84231ade51ec2b485ab1b05241e1c58757120e365a544c39f293d241e3ab873f04661aac3d8890b25d2531c62f4841815a51043d8441f883e59422a0d2c3279e4af2119c7570eb208cc628875704661d642a08cab05b21cfc4208d8f0ed60e74c7d48418eb208cc3ab872910824bf45bd48418eae08cc3ac8541195608c41cc873f268915063ac82330eae1504a5f8d8e8a8308cc3ac875729ea2dec1d28d470e7e1cac9da891d279e61fc67898eb0f52362c34293bd2f961b6468e92f71b0d09fe3b58840846709fc3ac82331a9230b42a08b5b276a24749e787650e7e2a2468087a9015e0e9c34286830d5a241c3df8d4503da134cc728d42951309fc3ac82331a9230b42a08b5b276a24749e797e9190e1cfc3958a891a8a1b749d093a919992d4627a97e4951309fc3ac82331a921cfc13f87590a822d6c6168a2f874e63aa119c75904fe15045ad8c2d0eae16dc2dc85ad1a5e162c6808d39023a15b4119489d8dbe4c722a0c75904fe30b42a0868d8e524bf22a0c5411a91191e1d890748a835fa4a7a8c8684ff1a3432387590d1a32bc13f890b25561d7c2a08a2f072e22746118b32945f1d7c3dc8a890d861b4c5bc97e509ea2d4244ec759195e4b8a2a0c7590daa32fc9da87b9072e308c5ff427f84fe0e4c2a0427fb0fe09fc3ac873f0a82308c78f889d145e28b43d486a90d5a21fc36c8cee913b1d64346854104fe1cfc39597cb0b521b643d486ad1ac24d8405445418eb209fc34685a90b5662ac39f872918f2324c44e86d90a8132bea7a827f0dca1a343af87590e5233cc488890b045e4aac3db86d3195e16bc6594cf38d1a09fc37287590e5262ac2d485ab192631e444ed163045e247a346c89d02c616b43464cc38d5a57aa44ec75904fe1a3444e8cc30aea4ad4c1588b4998715d437087290b6e324c11788b7256932be649991f18712276a5f868d8eb21cfc6a58397195e33cc0b1857529ea2df40d485c711662274401882302c615d462987650d1a171c2da88b7116a347c44b93cf0dae02bc3c495eb033e1a146614cf38eb2314c13f873f19e624449ac956d1ac93616ad881d92fcd21fe1bc887f2c1607549ce4cf3b0fe33cc3d486a90d5a363436c82cb325d352e3ac8d4b184632b26a5c75906c232ba68dc5d3273532fe36a823107420e2c9a698aa8c37011402195f28a831ea43568ca8881f00c401a853484ff352c20786d50ebe186c1cb87b9123a4f3cc3f854104e61d6439f872b04fe30443d486ad1e3e08f46279769184202bca4a427f9a96103c36a875f0c360e5c3dc892127ee1d6468d81ed31ae09fc9b08cbf1ac1346e9b08d5f197f16a4323c89902c509fe6a5861b072e15041c7840f0daa1d7c3dc891d279e61fc36a875f0f7224749e7892127ee4d243ac873f0e561ea4342828504fe030c4838647277a346a323c2ad0d761bbc41495f30c6e191c3878709056e1b744188a4d149e294465f95c32f9213ec280812d1b09352e2a0838f1a96103c13987590e7e1cac6c48c5303da18646c68f1f047a1aec16593bd04d2347ca1c930b194f02bc7e2461b984615066a5840f0eb215046c48ca70ebe1b541d0983d0f7115066a5840f0eb21cfc3b094a9195a15040b185751d765b6c30d88fb0f120d041ca968eadb71d64b6d45419a961d64a548cad0a82103cb6d87590e7e49cc9d885a50d6a31a2a54c7592952352c65754a9881e0e84a5456db874e2ffa2a0cd4b0eb232bc2a081630aea0e5c20787590e7e1d7c36a87b911f624743c493cf0682537caf595990d5a0e14c55968f98d232a41658fad07aa31e40d198788a830e5c6a587592d1e32b4600875f275e247c9ac8540ad1f1d64c8f8c4d1a961d646578397295360f49d74d4b9a9664b22e1c5c70b8604f406796da9a975a3ca54840f04620d843ac873f0e52352c83a839726895a3ea54991f0aea1d6439f8ebb189952a60d48759297e15d45ff85c7116e16dc9ac968e881f1d6420794a916fa1d6458f991f1666657e1d7838f2999655e35c93c8a953655c207875929521ca4cacc6e90f8d) (ReplayFast.packedGroup 6 0x647c60642b19e3e53d418d8d4d1692308c66a81ab04661cfc60c8765147a28fc5208a4305da32bc67c86490d964e1cbf892f905620abc16d89131222231444b95fd2f9e58941f78a00995f0dc436c8cae9a9b35740d58d4d0465357637081ab04660ebc6ae4d658fa64be26aed2f9122a22ecad385ad199223546654d4d8b5a058c44a94ab25f1352e2b58d4787e261fc871947a9a8734741a44d2fa88261fa659ccb32769348e64297e91855347e32498249a3b194410697ce99f71ae439587290db24ab498e82870e1532ce9c997c0974b537c65d48958aea058a18dc233063621dec6f93e8863706ac11986b10ebe1cfca97889503561d7c43b831b02c62e9448f87b70da61b541d485ab19652e9611998df112a06ac3af88770636058c39487b70d861b4c36a8ba5045e0ea465985af17f653d458d4cb397ee53d458b4ba5974a53d41d48b20995f1aec43f4cab8da61b545954877871606ac3af887704652266077816886d3057c1b44895846606ac3af8895071621da44ac1ab046622546558899191532aec6f98d29133225418d8c8511320e140d582330d621d7c39f86bb059632cca358c733166248446285d9195d226611986b10e7e5eec5fc4877a22a242c95583a30f750c6e18d8877112b06ac3af82330e7e1ac4a9783ab075253d458c4877913206aa18dc31b19564aa218dc23331be06ac3af93e90f6e1eecc59867f0d860e8c0d5872917f20c6c48895ea8637300444b822f120618dcca741ab83564ae40d5823325f2242c9558757255230143ab81ab04664be448592ab25525544a7a8b2483e30e8c61941ab9a4622543ab82330d6207c46aa8d1d122621ec68f8d2b323633ec485839503561aec1658c150e561c9c5c488030d3e1b6404b826d1b2a0c6c0ec969f03f2317c0f683a5015e3edc7aa817310ed348e44a875704661ac40f88d551a3a244c43d8d1f1a56646c67d890b03561cac3938b8925d25f2c6914d1f9a3a242c97481ab112a1d5c39586dd1a3e576c9d48b891a4732e41c5945d18bd347e0d586dd1a3a244c43d88c5112a1d5c6aa82330d6233ec1f89567015a072431b82cb072a5dd447684d30136121268ec8950eae35541198d018d6257aa60bc39f06d121de0d4819c83e31d5c44a81f11aaa08cc43b8cfb07e2360c0d586b10e7e1aec1658395182e51ac463885d1a5621f4488845b09061ec41c5809b1a0232e243bc757112a07c46c181ab0d7213f416583952fca1c3c43b869d0db25c84545c5a5094107c60f88a8b035613f43ab82cb072a5f9438788770d3a1b64b9085a52ea92a2e3ab81ab03e232ac395872715152d1e90d8fdf04ee47fa0f8c2330d6206ac3ab873f03e234fc67483f1072a0b2c5a388410f6218dc48988c510f6559c0e488ed012e026cac89774968f1d5c0f88cab0716328ca7a8a8b96e64ed462441f199562d1c1ca81ab0eae2a1c54586bb059632cc0d881af2b3654640f881d916be522ca1b807d1a9a19743874b4784662d1c48992f89a0308f41364cf38ba6168a659c7590eae1cb439587290d760b2cc0d83d5060e0d441a98877012e50dc281870930a219e25a3ccab19662d1a678cb25073a2cda659c73f046606ac4628c178d760b2c1ca953c968f231411981ab0eae1cfc5a38c6f0d620e8ca4f839519652d1e3ab94f5168e4ed460b4cb3afaa2d1a657c2cb2a9e21da655c91d279e32aa4ecc23d13b130ce3de87bb0d164fb2612c52920c1225644a85ad035608cc35887570e7e1ca483a92fd072e3094a4f8b72984b1ca497e8c25112a1d5c6578b5f25fe30ca657c75703561ca483a839725fa225411986b10e7e32bca4f8b24995f06ac3949075072e4bf42db889504661ac42f387570e7e08d4a4f8b68984b22542d682330bce1d5c39f85b70b7230946878d07046a345a44ac1ab0e5258dc2d681ab04661ac43ab873f0e52323465190750b6e4bf42dc8c05072e326459b8c7f0ad2144c08e8771015e150c44f88a7112a4f3c406852f0f6205e40cf49d98d763c7c1c9960a920f1aec165839530a9233e33c870e90bf144c42f48778d76025c386485f8ad214aa2c7c6d308b6230c42b892127e1145e28b8548835706ac3ab858f1aa21b1c42f97d10466637c3dc471f8716057ca4e871f295d217e0d587570b1e07c61d183ab03e22d7a40cc39d18911f3e1d498ea8b1f08cc97c81ab0b1e1b1c3ab890b25561edc3b58769187e06ac2c786c712164aac3db876b0f7a0e5c9f487570e5e1ca41d187cf071e4f1ca7a937506f6091462b89df0d3e61da3e7c7571809193635583f1195e61fa2c7c58f1956242c95587570b56349c0d587570c95163e11987570d6206acaf5890b2556163c693864b8da6192c3db458f8eae35fc0d582330d6257ac48592ab12224d642da8d6b0ed2233c4ec858e8c971dac62d43398d8e1ef20d5c75703560ce4483864b0b5a345a325c1ab120e0ce43ab82331a0e4be448a88bb035255a42db8d0e867316e448342358a2615a465941ab8eae06ac48385ad1afe06a43ab8d51120e16b46bf823325f2245445d95690b6e35aa0d5c1ab04661ac44838757046a32342d68ca309be1f3caf54235b2be241a0f8d4f5191906b697e8b84835733cc43b89070eae1cac0d5988b170906ae6808cf3120e1d5c0d5868d19e106ae36482330d62179c3ab82ed09be))) (q (ReplayFast.packedGroup 6 0x10140dd831b068a16bc684434583760c6c29b84050b7e2a44546831103561cfc26a84db068a06ec18d856f03551e3639f93a0868b1e143c381410fc20d1461a4405863606ec18881ab0e7e35049d08911112e101426b8d0903d216d469b41e98ec607a2202c1ab04661cfc18d81bb1a824e84489887b0d621e349728d090b6a10123c6c3110df611d43c685a710f1222e4ec8c8e90f348bc94f870525291e3604d81ab062208cc39f93a112262314c3481c9055a21e237dc233063606ec358831103561cfc6a9878d1a824e842718913118a21ec45898690df661040e482ad013621e2408c6c91a3d1e3618d81bb0356354c11986b10e7e16ac68486c91a3e23942bcd3cf274115be3b28c348a570b2c38743178896109a117c6bb2f2d06ee11992f9045e06ac0dd87650ade06ac0dd87650622244444b92d3062e15e42da852a8af31b2418d8c268a570c6c62043178356244c458831104661ac418b990b02c606ec3b28911112e4b4c18d85a918810c5e0d581bb0eca1c741888911112e224448988b1118a0c6c11982ed0e7e14ac4f386b10dee1bd406897cf041617dc1f78033015a510c44584eb0aea0c5c3c6452b8af261643c643178d621bdc37a80d12f9e082c5aa85f6837708cc35883110e7e244c46285f707de5f3c0d58911112e22c418d82ed0f0a1e1c2928d1d29d206ec2958317270e1e142bc889525a620442d48ab096ab5cc44268d4290231bd4068803310210c5e2958911112e0c5c622452b8356244444b873f06221e1444a92d3045e0c6c29543178356647c39f83110f0a2254969831b0d962d542d7831729ea2daa5aac6c916aa53d46404c45845e0c4439f81ab1222225c3c2889525a60c6c2b786c9184e16bc620456f86363172295c5a91ad908be1888233015a08cc295831b035608bc67a8a0102c615bc48592f894031d84c82456f917a0c6c295822f19ea0c442b785a919c115beb1885ab198d0dae0af836a8a5706ac50083e915e622540b182330ade1a9435c83110e7e1ac429795eb122a22ecc79852a94030c44119873f0d62563caf5452b894214ac252456f94020c440d582330e7e3114297c89502c61ac4af589131222231444888972f9e240c3c681c90e3a0d042b7852e988b0c44119873f15e60fa4358993d0bed2bce35c8af29403280439f823306221ae43588385222a244c46285f707d22bce27e8a8b88ce2a2a500c2330d620c4439f8385222a244c46285f707de5f3c01989151176244444b872b063606ac1768163112a240c3c687610eca347498e86d915e6170a295c69f0d720964bcc40ad9a5e02b2188c1ab0466192418d8a010a5633e431d8d931aa61ac431b987f1a96244c6b6887b084634a4c8d831102c5280629582330d6206ac31d831b140233d46a78c451afa2254af58d47122635a443d991b0b6a3492622c233035618ec18d8a01188a636c6924c45846606ac31d831b0a56280467a83111a9d2906c8f8c2690ff21fc6114a018db218dc450c6bb289d18b616595bf270514ae0d582330ca218ec324864f06361cb4233862d1b26353c35c852b114216a4b1585a50b5663bc6b48d250ad62bbc5798d9308ea280405795871705228611981ab0c760c6c3168d7d035214ae0d58233063618ec3168d4f0d6214ac6228d7c8a5706ac1198649063618ec3168d930d72353c233873f0b5213f42d28d69094215ac28983e90a562244c54462d84661ac40d586490c6e0c6c3968729114218b437186e50db234a45c38d53148233ec65785a90b4a50e46b680af0ad63ea42eb8ffc948306ac119864906361ca431b88a10c5a1b646a98a411a9a357662e991f196d29060d582330c920c6c3948637114218b436c8a4103523602520c31b035608cc32487290c6e228431686d915fe2bec6a986e5170e1b8c694869308ce11d4328864f0b521694c778d6d015e15ac500c5bf034a069c7fe94430baa222c2778ff8914311d40d582330ca21924327831b080e28046a98afb15fe3174c8f8cb7148206a40d281a702c6510c2d588a1111653d469488a309de2e1c36b80af110a12da6a6c1ab0466192439681e325b129060d582330c920c6c5008d530e5a1ac4520815919f758ac657cd81188b22549c095ea948306ac1198649063628046a98c5d323e32dc2038afd08ce1cbc5208385278e53d43608f1f047a308c5c38165264e4cc41cb8d29038e02bcbf98d6d0a26543ca02819c948306ac11986490636354c358873f0f62244448a9359117622846c08a3d912a171a450c5a91ada1d8c4504a018c6e33ec18d823309a613f45008d411aca22e2500c2330d6206ac0b18895296657aa202cd411a6e15b4a5992f8862f326cc8f8c408623116c11983f10d6206ac97c95ff1a96244c48888c510f6224405693a50906617c31b8a01046606ac05683f108ea1d6439f872d080a28f49408783247e0c4418b925302fa41e251ec5670bba14d40bb91a494030c6c3ac855f0e5216a46b6973b1ad1101625692830abe6014202928d0b4601d4257941920010ac6a3e96e2845f0c6c1178cd503560ac4638991f183108be0d5822f325a08bc2d68cca845f1d5c11781ab0b7e08cc35887290b6e33242c587630ada16e465d961f19a20b6e83a8cbb19920ec46058c45167908be0d582331a0224443708729045e06ac15885b718ca) (q (ReplayFast.packedGroup 6 0x33a4be587270db22dcc6bd80af03da0a1434288f88b871ad447c45798dd24ff2297c3910a5d151646295668a5f31242a28d8307521dac2978ce90d660c445ee87512a5d15162978543875e20ac39a9637047a0dfc1888bdd071a16e46748d7f1a2e141c26c859b24a914be2f9831117ba2b1c5618d3f020a14bc39787350e72501cc1b8c492706150c6c196370dc235fc6bd8673071a18e483445438d861dac1888bdd0ea21ac41c683a9293914be1888bdd0ea208f45638ac306f60e041cb83af1b0631240b3816527221ac41c698eb0f6235fc48593bd2556544c68b44d587264f6a188cc23062235fc3568397072608f4a7a83af16e631246c186d531d64ed43a489211aea22c4b07445f811200b2188c45f158e1aec1c98ac309aa0c4222fc6db1b061b646bd87670dba345c36f8b731e3e0564057955512424fdc62481ed08be20a226acc231e3e2b1c56197d284670e4c119445f8daa555449093f7275a10dc31b892310160eac5628ac1121e067410981a52d064d0c53b8d7488bb1dac62443ed87461ee21a2c161007600e4191432b82c20b84c4b963a855f058418f8ed9064908ce0b082e1312e0c420ddc7790dc258ccbfb862e83570474aaf416183560abc0dd816104661cfc176992d0a261d8c2b586b11a0253a44898911122a23144489359112e22ec1a2840f0a8a150c969912f0ca20cac2e141bb88ba06ea18dc6d7015e5e520ddc31b0e520584b1b81ba863706ec11986b106360abc0b081ab0eb21d5c39f85ad07da2a245fd43edb23e1d9436d8163112a162c6808a011222300444b89030c6e58cc9f0855f0d724a041f88c6483770abc0d581bb07da117c61e43ed855e06ac119873f0c920fb41ca852e880b3f6c868818b23110c6e157816103561ca420290750636117458d991f075e2cba202c405055e05840d5872908ba2d9c61e93a708bf647c64b445d8b6e0582202c23303560abc32486ab08ba0fb40b184051a0111760b085ad035608cc32482af02c2058c6808911112e240c3b285b90b6e30720e6c20b056620c44099443000e07321f7c0432d590d161f7864f0bed0b6e36d93dc855f15e422f81ab08ba13541f6816104661d5c3958729055e1b6c3238c1b163216dc11886d7015e162c61483450ada0b6c7ff8c5526390abe22f82af186115e622f81bb17f1117e0b081bb08ba06ac1f6875708be16dc2c5862d1905117e39f823302c20abc26a845d0356117c1f686b10eae15e45a58d05046221442db83850b1633f42b6811d05965e1a2bcc2af08ba117c2bc92ff16b915e60b0845d0356117c1f687570b6e162c2bc8b570c5b15b4ae081a9236d15e639f823302c21ca483a839705b21ac4118856f8716518222fc45d03560abc1f681bb02c21d5c39483b10c8e16dc645858b1a660e6c2b6811d21b6478c0af914488bb135415783ed02c21ca469e8cff08ba191c5ac445d82c20fb41578d3d03763214394823120ea16dc1cb8c2b015e34b416c811d07e7057c98042af82c20abc374872b263e0fca202d38532150fce26a840507e6058415786e9035608cc32486b10e7e117448988b1321633f41d895a688bb4e842db8cc8880b0fcc15781ab046619240b0873f0e561d8c2b681e9321e23f49e7988b17490fce1f982af02c21cacc4543f387da332c0d582330d624be448988b11022135467f42dd8d8261d2157c1ab046619241f686b10bce0bb41f984050d9215bc489890b118a22c497495fd2f9e642c37b803514de2d6415782311186117422f838b05ba0daa2b7d5470465146646297ce880b0fb426a840519fd13562dc8160880b0fcc0d582330c921ac40b0873f0b7216dc67e81e9198a23f21f9c1ab046619241f686b10376058439f8c8507e6642c2dc8c7287e71924473889703d216dc64143ed8b5a05821a2c5e70d66641ca43431b8d1a0582188c87f1e3d06eecaf816183760c6c61a8233063606ec35883110e7e06ac1a28cd507da101488a8913118a17dcbe7890b25d2244444b85e705da1d943c387851a3a10ec26a8b6129ea561c6478d4105b207a447883db07e6219c430881511c24ac40b0851889ab06ac119831b03760c441a28cd507da101488a8913118a5f3c0e4890b25d24fdc395945d2f82323c6a7838f0db218b2202c3850716323c16584052f910fb611983ed31ba23921f6c1bb06360fb41c58c8f29ea2d84bdb823d068a335436083851aa608cc35883110dee0ab41348405839264fa1f6c23306220c6c0dd911512262314be781c90d62242c97488b1068a33543958467186a0fb45b094f5298e323a1f6cd532f6e517437b8c8f072a4e0c1568096868b1cfc1a2857911f90d160d5831104661e3448988c530d2072448592e903760c6c39f83451a6e1d8c3c383410df611d461a811d07da531c647838f21ae595418e43ed8716222a1a2c4050b7e08cc18d81bb0d620c440d582ed0e7e14dc1a28d4f0ec251e43c2814125f2244c46285f707da15ec457884f1a861354c818b6089ab08cc18d81bb0d621cfc2b743458df610140dd831b068a08cc358831103561cfc2d78c350eca1e1c1a084d516c215bea7a8c8f05b2645226dc38b2a5513560dd831b186a34245498a8f06221d643ab872f04e602bc1d284d5076a0e3cbed8ffb2006140c282978d0cbe0f540d7807c89ab49a49ad8fec868b) (ReplayFast.packedGroup 6 0x27ce44a8788910719d4441963093df19bc338807c916758c460046318e823aea258c06300ce1632006c00d13e62b0c03180670b6a1632006c00d0e9627da16dc45b2c29003658c800d15862814031804d0096019c2b3995314261994429863107d216344fb8c0105b6224c459890b0a6a171c0bc87ac85b74aac9f485b7144109ee7a1915702e24212006ca0b0e920134025856705b628844f7827b14321d7c43b891f112e1e1431b863b001a300213dc4ad00c22b0c033827b0a1e282c02590b9096230024f7c4ad158616f216dc4ad00c22b0c033827b0a1e01340238af718020b6c3b985b713fa104c7fb80af0c8e24f216dcac300c6019c2db859284f7282c2b3874904f6286416d89111216225c955887714422bdc6008761261921de369995085b74be4505427b941609ec02590b9180212c43a48ac3140a159ca5b89ef05b618dcc6e88cb2c6216dc4fe44b190ee288213dca0b0d62179c5618a05009a012c0238a130d92137c5a58a2116aa30043ba86330c6a18dc372990b1ff64a1c905893d11ca12c413d92b296ab1ac49f48639322224825a5cac3140a284c26f8a0b00ca019c57b8c010cee18e494b4b1994322b0c03180670f02165257cc63918012bde370877930a12b1ea5291bc95872b0c2d589f2958717542e78ac30b5227f408e89b4958b062c8d584af23612b0e0268047009243a487784af1ef92b0632d985a95630e34968883f0605296e52d8a590059046e08d87a495231ac43aa8d8c94df1ddcb0d4a0187e250c24ecc8291801243e15c826a83771d540dd48e7b0021afc32c95b12efd06ee32c81ba91c34e440b0873d0a42589c016488185164aba430c3ab2e99202605286bb0119189eaf883ca87db0ea41d58b24835b0fb40d48809196a078c4308627075e16e469381ad170a50e40578fe9074a316a0d6c627101232d457b8af903c621840b38165272206b4c458cf68c4f365c4708809196a22045c294f517de0e3431348819b2e202465a81e310c2056462d86d52a2a5824ba68d6b0b6a349a430caf715f2202465a81ad19ee4b649cd92a3070a0e5c1d78626835b202465a886118b60e440d681e3101232d46118bef071a493a0d6c809196a20ac39a83a9074a06b46cb487fa49e3cdc0be907090c3316c1cb8809196a08f423a86b507220ebc6cb95152a5e1d243a68d8b17de1afc78f81dd2c15202605392b91b2d1e369be97df05090fce16c8880814f16e42db8d6b18b60b641cd8d27014e07849be884727ee0d1c6c888092805029e69383f3014e057c4308b850dd216dc6b58c5b2a160b641cd880928060aac6c8822d08261e341b6480990c20ec45c243f39a4e0fb44308b850b6e35ac62d811d07360fcc345868f02be06844048885290e12e467b8413310636421f9c5b71ad6316c08e82d907360fca3c6c85526b21e32430c5b91a4e0fb497f8c5a8f1b0fb46a8956326a5192e92890670a524962313cd9710c24db443f43ed87da0c422a2c6d50f191506aa488f887db53ac2d68d970b56349c2d48af915ee0fb465a854108ce15140b086c11e3e0e4c26a8c230c964fd42cf816702ca58146c589210d3607240ea86b1118a4e8c2fd802d07d20f9c54586272f0515165f785ad1b2e16ac69392290c9515062d68d970b5216ac69383ed196a53ac3698d6b0ed233dc35a854117de0e34b1a45418b5a365c2d58d270b5235ac0b08d511e3e0e4c6119605072e07240ee97391b16151449043ed9ad61b4c3b483ed123a0e2c1d194eb02be1502470c3a918b5222e1c592c090ff53ac3d648798736539a123c0b32912091a433d58507a521869dd8c5a8fc3111c2144579876215e233fc3b1282118be16b874d28c111763b487b8867f047419f43478eda18ba188c31119460e2c1a387af12164ba43f0434788ba0d1c9ff867f0d061ad435886ad19d235d46bf84670bd61b6cbdf8b7331a25f9468b84d327cd20669db98aa90230584350847330c51c8e2f398a68e43179c358939f22291c6e48587ae8e2b1c8438a871b0e464bc23f0d4c7189112161188c1688fb1214341847c8eb317b42f586788def61fca20956688bb360c1888ca3103211746c186cd1af617b43698d170daa2dcc3ac98e71afd11766c186f712164aac22e87b88f1b4fcc3c687192b391e363dc871327e51d666c18c490d8e0c44651839d0ed61ee448e93cf0ded1d5e1ce963c868f0c44651838b0eae2dcc1a38d7f122a0c4465191152e7e35d49368bdc8eaf21641888ca328ba312237dc6ad0f55149e3b585268def0c4465198ab1a7d0d1e37b86df0d7608e4be697e508aa1beca5098d10bda17ac33c8223043a0d1a37dc6f70dbe5f94be6845504721aec16189150df61c9cc4185eb0cf2088c10e826b2b460a9237dcce92cb209b41ca85c317b91bde42c831119462dcc95d8c488af308e42bc46cf84520d7a346cf2502da460a328c1612c05119623299568c9f435c0c58fe28c5f1b3c9b4462d8ece58d22a1c1112d1a15da297c6db26dd0c461888bdd071a31243a6852f1aea17ac3168d7f072218bcbce8d83075e150cb2597cb31161b9c5b980bb314a345a317c3910a5e35d42f583a9074a360c5b9988b0a8518b62978d750bd618b46c186db26ee5f2c1c8957a8c5b14bc6ba85eb277a345c624831117ba0ea43699513124224749a493cf0b86)))) (q (q (ReplayFast.packedGroup 6 0x1a542f8872b057209a4136930b1caa0a9419895a31bf25ad419081df00ee2fb62da812895f317b439c84dd15e30e2c60046ab8bda17c413981ff1cc62bc435581ed072217b41398af503ce1a8c39c83d507021c0c57c8e6704ee370a57cc1e70e7217b4395838d17da0c7c0ec96b695e31aac13981e70e621a8c39c85ed0e562bc457a81ed15f20ee41e083811c9638f4723879f0596306a725ce771c4e05e4b6195031bad38f62f687390d460e040f3872b06620d0c5f694c52d6a540c6fc8def02f63672578c5ed0be233ea355caf10bda17c413981ff0d56398a6c9cdf90662395257cc73910552bc657c82d90bda17ac57883853202215c42d93f7122e20a488a8d8895e3079c1b0827315e2555a624c74918912bc6395873103ce2bc43cf87a108ae17b42f582cb24c92bc62f68d9304e6391cc8f8af09b2717b42f8827319f707fc7314c498d6215ba57cc5ed0be209cc0ff8e630e621cac0f386370f3e09cc2f68e47323e33ea355cc0103da2ce20f3c1e71d82392c0f3869b0d461a5457c8c490d56392c1a086a30e7217b415683bd06f60b2c6c98c5d196e1dbc36883992fc131263558e4b1c7a05540f3869b0e721a543958c49044a393c1aa98971c421c1ca2482d108a625a403e4e4f844a38f40aa835f1c9e0ae45c34e4f8d2a38f40f3869b0e0e5124168805f08a625a497a4c498d2a392c0f3869b0d462be62f585f10e1238841ad83552da11aae624835519d217c42f5835b03be392c35187390bda1aac1de837b1c9e0e2457c8cac9c9f3a34725c1e71d82362c72183b70786079c6b58e411bb7398c6ed8e929c8317ac2f68b83170e18e45be4e3d83ce1cc4395879d1c8238f2723cd9518be07b45c44e458d361a8c34a82b92c39390e34d86a307860edc1514e4183ce1a5434d944e9c7b38847604e2d8c723a2a6cbcd971c5d388662485eb0bda06b4c9a8d929bd737ac22184411d4d37aeac48eb29b7b17ac2f7966c9b2f388c30a8e36998b33147604d918d621d24ba892f89b1717b42f896569b0717b42f78d7d885216d42134d518a765cda6a7ce950bea391a6a4ce4b0a52374267dc5eb0bda33ec6a44cc59cc618547524af593d22bd40f68968996b0c3cb324aff9d823a6c2fa8e4e95671d3c6a84317996a39ba0f3c5ed03ce360c3cd85eb062e511422a8d7d078a0d5456e81130bc6166c71c8deb02d6387a0f3c1e71b060d54b3d86ab8d461a5413441e7862e597c62d822915ba4f946c183552cf639142f585ed288a0bbc22a842f1afa1e6c3c085f103f618dc3518739077a0f241e1837b1566079c72b8e550572080c1c68333b2122eaa101cb9b0712301a0f3c7390d460dec2f585ed0086079c6298c591736301c355874905ae0e247208e85040633120f3c5eb0bda2bfc6c48be703ce1ab43a6833295ff1d243558aff03ce0cca57fc7390d460dec2f68bed18020e2474182b907322e0a199c0430d8a1dbc19986171d3a3a7c7238e2f119604fc06793cf11f25ab2199c1ed0e721a8c1bd833305722ce41c48b108667010c741833319892ace2f585ed1b262bfc6c68c5d17e2537465b875107121ac472a8e8503ce331218bcd830f361a5418b8d8b15660d7416895e895671cc434d86a10e6e17b40248047009a2bd4268856514ca4e5c5594af19a9e07b461a43179b0619bc6be879b0bda17c411481fb0d361a54386946b062e364457885ed009227a457a89692d0207b45598e5f1be614ec72d4af19b060d546c8866f1afa1a6c34a870d0a0a17b42f8822903f64ccc97a89e515e2259c54781ed30ba374a6c8cd7d0d361a546c1870d0a0a1a8ca47835d2bd135f66cb869b1afa1a8c2f685f1045207ec9fe4d8b8bd617b422a96989afb360c3cd85ed0be208a40fd85eb1b2e0d541ae8d7d1b221154a228dbd1b1638847494d8b92ce362a710c5eb0bda1154a2287051bb709d473a4dbd8bda17c411481fb1cc535f639c85ed1afa2dd462581ed1cae0e644158ca49b2f360c351869506aa0ef41db967b04d1359611487310bd617b43959445284e35926c8cd8306aa59ec3cd86a30d2a59bc1e283c904d1362e4b496732c7d360e2f685eb0ce608a45aa869b2fc934fe69f8d7f82ee05b46e64d7b844e1d626bad68904d135ae34d8695282d35a63518695059609a26b2c69b0d2a1c326a8c6b110813536b3b8dea9a9717c42f7806930d50ac615887869a8f09dc0cf4d439bda36f40c58e069a7f51cc6e74d37841a084471e4d2f8bda17c416782c303f1349e7218e7905f2376a692c69b0d2a1c2268fc7310e561e8268ec211019a0ada68bce3b0bea396267dcd4f0c76355267bce2d1c4133a62f585ed19d133d636586c5170533a65f3863917d933167438e890b7e38a4067813f0f625cdc4888539304532d66ea85291cd132be7278e8105f237aa651c21d0c11316e2f585ed00ea01cc33b43178bda17bc18b4c498bda312432486391b2931262f585ed2fde363a622c6f31ce930f631d98ce983717b42f586730e621cac1ea8c178f42115c9324bef81ea5b325eec4570ced2e9617b82f923ad2e16b7d8b7388a6143a561cac306212daebf58d5296ab11543ac4b4b8d321a7c3844b1982c2625ca4c4ac382c6350250cc4532829284e9f493932be5282e0b18310940b46ec94d85c1252927f63cc91ae93ef36dc6f581771c71) (q (ReplayFast.packedGroup 6 0x2be60a59356943f59d403c810c93ff1cc439b8049009a159249cc3371271279e0239522935b12542d348fd88a6164a420c0ed27211f862f685ef0fc11f8e06a81b28f9715ec44a857c8d57533cb3e445f8be217bc01b845e8c13086414786088bcb0e54b3d44f185225222230c2290f362d521edc7390e56094c19096bc81cf1a6c34a8d2f01ce328c38440e781ce1a54a2493d7053708745aa40e78e621cac6c580e683cf18ec31c81ac82b7056c0c281871b75039e278879e801f079c74080e7001e0cb42f685f119f6003c1cb81e713fe3b0434d86a30bd617b427882a305860a6c3394345866e37da073c345001e0e5c2f685f101ce07fc6ed8b2681cf079c00783970e621a6c35186950e560a8c278879f0e12039a007c00f07b611842f2838503ce1cc439587a10f3e17b462c85eb18a61a6c34a86b10e921aac38687e318321f2ca5a88ca8fc71cc439581e70f3e17ac62987490d6218dc4208c348f9718dc4f484f30a02309caf496310b0a3102355c5eb001e314c3a486b107b611842f283850e621cac0f3879f0f42115c31b87810bda278c4f386950bde317433b82010d561f2c3f18c4b186a5c6c4208a8b18311f8e73a8e811c723ab4066813d09ce4d023e5c5ed18b21b142f58c530d6218dc269962922291aae00783db08c217941dd8e928bcb1cc439581e70f3e1e8422b89e90bd61a8c34a85ed07aa054c35585e50ced1aae34d86950e1a038caf4446187b6003c34d86a30d2a118407387090e1a2d542f2c22304d111862f6800f18b217ac6298c5f0c76633c74983bb001e317c1ed869b0d2a1bbc692870d16aa080423083850bd6314c3a185ed18b218ec4f189e703ce39d47408e391d6e033409e86b1222a244c46285f708761f7a230c3850bda003c62c87610bd6314c3a1863b0ace1e1447e93cf22290f6e007834583ce0d14165829a868b0b2c073c5ed18b217ac6298c3d18bd003e073800f07723a4a14dc7310bd617b43958c170f3d072e2f685f1043207ea0aece3d1c4d003e4d6834501ce26b41d6800f070a17ac1ca8bab17ce0b6435887492a55056e6f781911b7d003e4d6869b0d46003c15284f113fe3b02007c0e7135a2fb414d8af90d560e1435185e50bd61a542f683ad13fe300450f8a1b195a1d343b786b102ba056c3d897611226242c46285f90bee07240e583db04d61f2c00797052b461f8c23a8fad095a1184bae8cb697db26b41a2c9ff18350a6e17686a30d3626b4a4781e70bda17c41a2890d05360a940fd84f100ee042c4ff8e1c85372fb4709829b1bd92fb601c85f10bde023c077802c868b2be417686a30d3626b4a4780e703ce17ac2f685f117da0d1403b806b00e207ec0ef82a31c122fbca0c83710b6a326a5f6c1e70d361a8c2f682a5261613c44ff8e7e868b2be417686a30d3626b4a4780e703ce1cdc39c8ce917da16d409480ff068a349c1b88c9b993604746fb8df105f2372a1a2c7310d361a8c39c85eb0bda17c4395930b2cf6077c151807b06e2526c6008c9b023a0d12674c5ed024633a401d930b2722023c6f64ce99a4e38241b8995a97db568c1768013004202d403991c095f30bb4351869b135a523c07383850bd61a542f885ef15f233a4b3d84f1121e0a9401b9705010e568c01698d115ba044c3a68bed29b2216c48b87b119eb1ab43588d8c97db1cdc39c815917da03fa674c1e70e621cac692879f319d306e34d86a3054613c47484af9935a27fe0f387310d2a1cac31b94490f3e38824d6c0e7070a1aac2f58b7d0e921ac41ca839116222ce49e697ac8c7b27fc48544f18bda17c4084c21d03f5039e3558af902123a0c07387390d460e040f38e7709e20d0c39885ed0be21cac26e81ff17121e8472a95c71c8d13c60f384f10e72137458844f18e7239dc2f6872b063e0c849858d9281cf079c39c872b19d237e407396b50641039e2788ce91bf22c4460d8e6701ce033406180c91c52370c6d495850b6a568a073c1e71cee13c45888ce91bf2306c73382111756039c41882b281cf079c73b8b111836399c10896b51bb204e44d689a90bd6212c3f7863d28860d3c745842f0f02647c3ac810700ee039c0914c1b8bd62f9c0f383c10586306c7168bf08c7b26a45f3863d288533a627881e71cee1ce42f585ed0be21cac0208331026639540fd81ff05364c249858201043a370c733831f1d16030c4d48be719d218f415a44f183ce17b42f882ed09e239540fd81ff05364c2c03b8dc31c7e5acc6fc819102163842278c1e71cee0bb42f585f1066237e4278812300ee050c0ef96b089e30bb40f38e770bd617b42f885ef01da5ac4b3d81df1d1601ec30a8d7d1d09042608486ab0e7213c426e8b83871a0e2c5d544f1871a2c42084caf90d56079c39c872b063e392c08443459be6380c30a8dfa821317b439581e70e720c7c98581c906420d1434d86a30d2a17c42f781d9170609b4b5b838119ea0a94722808701a602d401681092dfe13c47204ded9c1637b41988e0e9c831a6c2f58695071632b47208cb732821c2a720c5eb195a18e4c9f4cf587162ce25c1c5eb0bda0ab415c82cb16fa2e1c72086b119ea2e0a725c5ed26161a6c351804712d20ae41524e3dacce388a5c1d8092f9d2be62f686ab17062be471e4d93ad6a364a723c3311bf138f62f681e71cee1ce434d86a30bd6) (ReplayFast.packedGroup 6 0x1cc4350974b0d564f14a678dcb07761e840ae41ef80b626b400541cb988a016c2ec80bd3185016e005805b017a11141f486a10e6e1a5425095a90b45016e622800b017a1a8439b805b2b5233cc2d3405b888a0fa434a8a8b188a02f402d81b282bb2e3c6178d930689016e005805b00c61ce401b873701424e442cd80fe80b7002c622805b02ba03bc05e86a102961cdc67981b282bb052c39c872b00ae043c04e8255078e0c7a02dcc450016016c02b83c9013b5ae46e080c51cd9016eb518c45001602f43518021078a0f244844059897e369a02bc0370be217bc4f3400b9b6e03242bd8d270b5e2fbc3f0800b1cd637d40648e6f0a7606dc71280bd1082032405f8dc1017a11141f48dd5062e05c404e8e0d10c612b4a0c400b8b5e349c5f787e11b6e02fc0db80bd088a0fa42f585ed19d2057400581cb079237bc6df8e331c6e388c6cb8e2f066e14ec7158d5f052233dca4496a31a7d002e0ae8db7017e06dc0058609079236fa005c15d0b5e33a46938bef0fc206dc02b805b00b211140f783c91c66388c6cb8e2f07b214ec20b87f910e2002c40d41ef82ba06dc1e48dee82bb16bc6748d2717de1f840db80bd039605740f787310e561e8c1ed8e2683df072c3988ce90e561e8c5f787e103de59fc2f585ed18a2315c61f8d4f1a490f6e2f68e331c6e365c3c18c5683df07bc1ed415d839605746cc8e050662398a6ccc1cb07820d126c9c44507d217ac1988e5b1cc2345c29d87831ac52fbe398873717de15926a4c4450bd6352429488951bce5a5c2fa8d62985f39f41988e5e971f111439587310f4617ac2f68b8f1a9236649158d931d652e3e39c872b064617ac2f68c2d185e2e3c6a78e7e9b33111429488952d2e30fa2d7c5af1b6d364e2fa8c4c9a4f15ec05e8c19188b06dc71c457b9b6e15ec2ea85af81963ab22bdcdb701961cc439b857b0aca16bc6d38eac8af736dc0db8c451a4e364c6cc857b0bb237ba6ccc5d91c65364e22283e90d421a5425485df1c7115ee2df80c9017e06dc02b805b088a17ac2f685d91b7e38947178ce90c120f6429d8d97082e336c6af886907e222a42bd4d279b6e032c0db8e310ba63aa2622cdb7017e032c2f685ef0fc210b42668dc497df111cb404841829606ca407c14b2db907be0a585d9036506de06380c1036e5aa46cc81ef1b3a5df40c28d9e83df031c0db8c452d5233a46da80c11b3218246d28db11b5a1854407804717de07ba407c4450bd617b401d8ad10bea368a0f7c0c7036e31140608d992d52367c0c48dab05225e9a0dbcc45019e02f46d78d9304b2011c04386091d0e39740db81ef1c2e349c0c48e8e83df095472495032b0237820dbc0cf1b5e311412a8e491b26182472e81b7010e096402c80bd101e21046fe81ef1b720cc474783bd1cf5210601b845f10825aaa6dcc059017a0cdc0f74daf818236bc6e44db18982369a6d7d77d1b5d353e22283e91a9e185468b4daf810e1a8439b96af0b45369e2f685ef0551349e14880b299d311546744c45819a39d250fc43327bd10de21b93de888b3a6cbd18e9b0bd617bcb8d84451b4e311450f4c179ca209547264a1f888a287c1048d271b4e305c6c58dd302ee3692278c0d709e1311662282551b163942693c4451b4e5a8c622cd8b1c9911166d38c17088a31140a695ad1c320614b5a8dfe988b111474d8ebd0bd617bc6f18403093637646d84445888a3a6c2f585ef188a100c74d8ebd1b7a305c2e0849b1bb236ba622cc17088a17046d38e9b1d7a36f42f585ef2d365a9c0a68ddb02da36ba222ce9b0bd617bc6938e9b1d7a36f460b8dd11d7a3a6c6de8deb1b4e287c2228ded1bae305c09f83411be231146dd8db700ba223c0b68db91bbe603470a4db99b7a36e40a695ad1c3d36e62568de11b9a13bc25786f31b7250ac6ea4c45988a3a6a6f8cebd1d3617ac2f78dd92d4e36da6f6cdd7182e04fc1a08e9b1b7a17ac2f79675080601e424d96a91b76017444784eb1b5e05b40bb8dda9b7700c4019802f1b76366a6ebcd8b1b51374605e8d932d52021cb8b4445888a3a6a50fcdd1143e36d26e8ce9b188a3af26d3ce9b1d7a17ac2f78dd11b4e5a9c6da4da79d363af46e887310e561e8c60b8dbd0bd617bc201849b1b6236bc6d387830b8216941884dd19ba2287e60b8e9b02ee05b46f38a1f1c39374660b8e9b1ba205dc0b68dd7143e383a6e8cdd1182e1cc439587a31d363af46ec8ded1bc659d403c95ad02da38626f6ce9b0f060c442f585ef0b4a100a6edcde12b5a385a6e8cc171d363af46de8dd12d3637660bb8c169ba3305c74d8ebd1b7a59d403c95ad02da514a6e5cd1f0eb1370e11493e49b77368cb518da6908301244204da9808a010c72d4d93819e489a6bec031006637426bdcd3b0c7634e2697c163178d349675996cf1d450d1672983451cf12fa62f585f1299e077a5f0c5ed17c234940f3864917d1349e23a84029a4b17b4b458be095f3176457c4ce98bd617b46744cfb886a5dda674c70524c9328e758853b1c01326e289853298b31bbc33b4c458bd617bcb534c41acfe06b461ecec1188a3ab23eac7310d361f5261ac69b0bd61a542f686731af61c32613c1452ac1117e02480f508bd306e0718c1982a606ca60bce9b182e38e2222c4451b05305eb3a807500f25b7475e4bed81b606ca50fc0ef143d))) (q (ReplayFast.packedGroup 6 0x29d2500c863055526de1c6949c90c700dc01d823d07225932155ca0307560aac02f8a0110c626dc4ef989330fd218e155886331d6017a500c2ab10c6017c363979f1385218e3a0874b150d0aae15586f7144e218c3a6805f0d5a00ec67293b131d6242c4e889c325565fe49bf89cd0e3a2802513c05f144e19144db4a0380be1b1c04189450e96280cbcf89369407020c1d489368557017c04189ed127e251449d987f12164aac15549ed80be27b44fa89b30e9628ba4f6c05f11bf1ab4438c38b0a89218e02f896d130219163a598ea8a8b0e842a242ab8eae24da11bc39104cd017e46f8863006e00ec02f838511d9017e15588710c8a1b5411b805f0d6a52743b589c290e31d344c04645846e017c04189330e9a1aec35a8037007623ac165947f127609ac16b9482846f0aac322405f855608dc46f805f0c8b020c01b803b128a0e8447589f480bf1aec041803b007a017c358894514ea1834322863714fa4ebc49093f71052270a02fc9810e9a017c9a7887080bf1d7c02f49758db22b0246fc2ab1501017e35d805f150d08de11b8863872a11da2a2c2310a8911de01b803b11d908de01c803b072a275c18e8355046d0aae155886305be11da461c6b70c8921c60418037007a55e43dc893f0da65bac4a04477810600dc01d893713be1b543af84770f720e8447589b288ef277c01b803d123a248c9e788bb30fe11dc4db486393ae0aae04182ab12b6218c0d697e9276a284448f86f71076237c4cd486381060aac4ad93b5123a4f3cc3f92f917d120b601d803d0d6e1834322863710522bb2155c08305560b7c4b197e9127600dc01d88ea8def00e401d8161071e4b7a322c03b007a6462155c2df05564ed448e93cf30fe248c45d8037007a08dc4ba89a308ef119c35c8af3094a282c44a98f285574ed448e92c3074e554c15582df8d76017a155c03700760aac4758a1685570b7c48f423782c200e401b803b046e5fa41ca92df11da284211bc037007606b41ca88ec83df0b544f341b9a7b202b69b68ce48107280c041810503de0e541c88a030e960aac0568ce512164aac04189710eae04144b640ad8106280c0568645171d02b62d788628107020c5018037007608e432281ef072a243c35486c1037202b45538871146e266c2898a00815b07bc1ca838510c61824501874b05561bec488890b25561d5c4b689cd138e0b5c2899823015a27420dcc03b01060d8401b8239121e1b0434b82ab0f6a004c00885a90b6a169c0b4974881071bdc01b803b047219140f78391121e284436089ed05561b1c501874b04e600e401b803d0d6a339448988b11dd241e46f4847708f2230c37c8083037208dc10580c9105a0aca438c863155a1d544384be995aa28dc4dec75505e507c697492ab03e11bde01c803b207d108e0b0864285e700ec01e86bd0c2102b60569883136d02b697c89111122280c3a785e705560fc437b80ad0c9a18dc4de8423138e1da42898c9b05e623c25c7c1051335182601d803d0c112ab601d803d298221c2501ca0310c600ec01e860914e929b60b6816b1dd1280e50181ef070a4452501c90b25560aac95489c290c729b41558a0310c627d4bf489c29407218c501838503dd280e5368741006e00ec50182390c8a0ae4508826b0df61b0435f891313da61145044a03855629b43a0875f006e00ecbf482390c8a07bc15c89d7072a09ac37d896d0d7e244c48882d7139a23145014a6d85562a1c3a5864503de218c0d68385142e1bec48592ab0eae277a534c037007a3d349428479252d297e31f8ad085631d0417e82f90561283635b861093cf179ca1948718c8a2b52431c39103dd206e35687ae87b3440c7d090ac85570aac98183d88fc31ab465f46aba34660c481846098eaa53021ecc609151e08e44d58105007200dc01d803d057241e413586bf0d820f645704609855616be01c803b28b10f661f88a3e85570aac1ec83448af73b84814816d2031105e09e905a87b30aac1ec8013002205a21ecc2ab07b227d42d68a6d00d601bc2ca89c30736105c9c78a68882f01ac009812313862a1c2b6811d0762436a1ecc3d9082e10a62d68310882f0f64035806f02c616c42c88429323e105a214c06b0026049c01c8037136627ec2b5811d201a3bb40b890a0882f00e401b89c70ad60f6e8ad992521110f66035801700de16fc2ca83d90b720f6c29b84250852647c4de8417272a274220bc575082d10a603780170a6e10942ba89f10762500c506841788264a2a1edc3db271e27ea1edd91f0b6e271a1ecc9df00d601a4009801700da01bc1d892fd28061dec9838aed0852049c55685690b72297c209920721ce0cdc93042ab87b201b437483b3048600541ed82ab280607ea1edc069002216e405a43d993ca2c0c54794f513560d0c036806b06be61741ec8391007200dc76f806b00d24154b6e817b204d0f6601c985d20b90d164f28a8f1606647c50e42bb8e9e0aea18bc03b007a1af4c37860d0eaa19ea0f7c2b93035072e13b82b282bb2d4c0b0831480b7108c600400b9c0a311402d85d9188a02f460c81ef0396016c622800b0e621ce43958bef0fc205747588ea119460c5c12a8ce9063e1e8c75c96951a9234c218bcc4502ba072c05e86950d4609a439c872b10820c845f4415d80b607bc0e58c450016097c5f787e10e56) (q (ReplayFast.packedGroup 6 0x7e418b801085bf08dc009940305be01b403786090ced0c5e93a827d2421005e11b80132806029c15582df145e005c05b8aed0c722b6a05bc013046e23ac16f864c802f28cc31c8a2c8023004c0088069010623ac05b8feb002a01b404182370026500c0fc801100d223ac05b8477007200ec7e18fb31ec609d417e82f91fa23f841e18fd88027004c036806b046e005c1af8317075e0044034808311d602dc23b834513e2529c50b4345814e1ab40098317105a11da009c06d00d608dc00b835f08ee0c5c16a801302460ebc1cb80a7002201a404188eb016e258cafd893b0d5a0d0c1c494af1fb60644868401788ee0c5c16a823700d6004c09183af072e029c0088069010623ac05b82df00de0d1428780171282253449d874d0d5a137c1c490f1295e06447fd4017802e16dc11b401780de23ac11b8317075e0e5c0538083002a005c21297a10a150d1618b823700d6004c09183af072e029c47583450b62142c475806f002e109c15582df010601b44a0893f12ae252c4de8413023a254c33b90ea8a1711dc16a82ab0a16300453e8a331542554c28989bd0ee221544f38ad08a1707b43b786cb08ee0b54475874d108a27c44fa89fb0a265bca18bc237075e029c23b8083126e230c4d940a785be029c28589d6814f0b7c18b80a715aa08dc31b8a5f144e06b41558a3711d619360348037007a01bcbe186930d3a548425485d10a1d142e04182df12b608dc18b863714be2b9c0f6876f014e2b5435880150022004c475801714b611dc1cb83af142208c44129552862f0b7c0538ad50d620054008801311d6005c52d823700da01bc18b8345084e19dc573850b0b522a9a285c4770e9a00e401d96310826232c83f91e1279e0bf43d8431785be029c56a80150022004c475801714b6020c4ad86d700d201bc287850a814f0aac16f8a37046e01b403789bd062e500c1d780a68a1700f401b82ab05be28dc041895b08ee218c3608a11094a0e2411884590e410aae475864d05be296415584e3149208dc1a2850b11d60b7c11b83450c1300ec01e806d00de182435f867b0c19142e475864d14aa0b7c52c806900de11d4285806d0cee293c31c8a68855723ac32686b508ee1d3416f8083128201a403784750a1608dc00880b7002a01b435782ad30360e141c889f105ae08c4a30839704f209d4a0182aa8d5f11dc35788e5279e170a357c64d11d6020c4a082df14b21b2c357464d81060b7c326895b09b21b2435a845b00d201bc47584750a1608dc23b8015007601b439185c31226221445884b30dea101c31b86f92c6607e44ab861523851c8e01e927c8df3020c01d803d0c6e17d4c26464d846e0b7c32686f909ae16b455e46f985be01a403788eb08ea142c0088083016e5d02326c06900de0b7c47584750a16004404180b70076136432680af1f61193601c908508ee0be4922847705fa495c01b83c51e8605dc8d942ab83f23efa11bc8eb08ee0b7c02f808300d601a4036806f12ce2bf453186cb0e9a1ab43268ac90a1e137c1558a3f08b64e8448988b132161be44bd82371606287430482310e462b8a155c05f0d5a020c4b386cb006e00ec01e8ce5122622c437c82ad0d820aaa326c05f05be2bf44758a63128a244c54788b112e225ec581898912da017c326860915c1262602f82df15fa23ac531806900de262451f850b09b24a524c4c05f05be2bf44758a63128a244c458897112f62c0c0358069007600f4036806f137a2b8c94185f523c925c602f86ad0106259c3658037007a1bd44b884d309b2128c51f497b80be00ec01e86370c92610c570497180be1ab404189670d961bd426c896d8b4a28fa4a2c05f05be2bf423b89338e9a3392475c47705be017c2dc8afd11d62874b9f805f010616e44b388eb143a11dc48592e9073e554a475c23700be16e44758863147d23ae02f82df0b722bf404189670d9611dc035806900da01bc4758b03072208f4b6089e50d7e39cc57148eb88ea017c0358069007a01b4037838d0c120e445718a0124a508de1568037007608da461c6ad31452116356882d87325ec2317c76f2fc111de23b805f135616e4008808300d202cc4c482df133624cc037850f2e8625ea23bc0831266017c4d580690022005403685b3016e25ec1a281f9132a02bc4b681ed1f890d160418015002e01bc50142df85be11dc1c8862f11d611dc1c2805f00d600ec01e806d06be0d144e689df13ca26cc35b88c30c1a16dc16b89c313a218dc4e385e92b250d1616a882d06861d9402f806b00de0d1442285ad0b2a2254923482d8106258c50b8adb28ba50bc4164845810600ec01e8a7513ea251435b88c30c1a0e6453e863727f118be4b88845134623ac23b805f143a08c43588385073e18ba4d1c083126d211604188451276258cc8f89449303017c04189670c6e18ecc108956908b23ac02f8971143a1ac442297b092e31b6c2f98083002a005c036806f0d765f9416594510cf21de4b2884bf0b6e1092475c037007625b416f89a311d625c4c8f898094bf020c00a806d03ee6082053ca11014e275cc8f8a80945f297c513c6490c762b9a501c6e10ef216c421296509403017c51f83f1151d27b60b8912685e70e242a242abb09e129202fca0105560bcc02f808313da24ec49b839d31d527b650089ec85e71cfc3a5874905e6) (ReplayFast.packedGroup 6 0x44a1b49df802250724ebc0112ed9274600894128457004411549cd802258fa4e3c011254511ae008846a8a3f004428f49c380224f8a4dec011238126ce00892a6858b004416249ab802250f248dc0111235268e0089408933f0044a07499b80224e6a4cbc0112731265600893909317004498b402d802200b203ec01100f926261df894c930305841dd83c1077e5e9496a894d063a1cd417295070f3e054c111866f0d762604b7e81689303004403080db303257e21a3c1ed068d25f601787de92f733c41d383a1180923be3af9370868f0d1c9c997388ea3179c3a882d511dd25de9878197031e42da1f9c39b07e525c63a59344819f011406746418c8256c2004c20b001114960a9852492db011467d496785c22c621f7c03307dd258e0b18d2292bf1aecc9d495b8e962a22158c4d90561255e0a281b292a70514b6e494f8e8a543230cc7410c31020e170808288cb17bc23247cd87621f324a6c1612989252e0b093a2863f058418f432582c20c92190c16106411d6e0b0875a928b0584ad94941829a053c3d2493f85960e44be4493b82c2524249bc095264924d635c95c891d70af4a8c477f8dd21dfa472c1612fad218e29b95c090bf0584b0247538ea655d241ac74d257d000609a8000904b0584b104419841210623e6c23919cd1e2e0088457044e50a2391c59b24e5033e0678a1e8def0c440b18c8511fe4d1c5ac465d802262349c545c7808e013432e86c90dee1c8c23684d12ef61b7437185c7157e257c5548d210756522c48f891d112250d49e7878a890b057c242478b87561e2c38c953701511e2e9d08a3909420fa442f8a828b8f171c37b878b015a4fa23c5c6f70b8e1974391804d008e11b426886e3154602b4caa45c78cba1bdc026804708da134437187130b8e4f6448e93cf198629fa2e3c7190cba1bdc391804d008e11b4bbd85c71532253c46683ab123e50d4a9b89c88b8f171c38986f727b224749e78723198629aa2e3c7130dee4f6449188bb00c601840d9804d009206a48d590b50a76171a391c5b50cb91c8687b9001031646ea38bd0f70322400237cc1871ef91bde566865d0dee1bac0d486e300c6018402581b315ea45ca37bc047009a52c432e46c98d261a5c268465d8cba2b343648a648cbf018c03081b28cbb197432f86c980c6018402381b303521b247d441cb840a20d40e546af8e521cb42b2465f8cbe2944c6f86f68cbf1abc32f897d0dee24749e78a47071a566237bd2a9137d197e32f865d0d5e011c2de86f70a3617ac02684df0df225dc4cf92d917b205644cb87670e4e24d40d488608df3137c02686f914722f6451a922927d11be628d86bd2ba64b6404d8159071a06a459192d08def1b247fc46af8cba135435746c9809a4a54257928c8d5f018c030801b0032011c02481b302d206a4823465f8cba018c030804d008e012426b90ef1ff206cc562465d949616f4538851b009a007c024806714161ddc2b2865f0cba4b64357967508021d548d786c9157e282c33280632b5a006c00c80470e4e29dc0b4894f13160ddc08297588d931d2c3e789c88d5f119cbaa465d803e011c024806714560ff432e83f1156e214c55f84d91ff2062c877465f80c601840268047009206cc7d48ac521691976026804724f63fc425792788c9b20847d684f30d72118c36e85ef0bda1114b8c83e909a25bacb2282bd2d8d1906985865b2f9918be0a796bb0c5e1ddc2c6462f829e5712307c4cf09921a9a191c161064518262a994d6828f051c09181290ac6577a143c119099e5d8a00ac6b912ea42e42f694692c72005414383e30dfd17de32f94668b5f021cb89459380224bd229ac4bd017202d4287850901221b7ca11452d80225c2a0e7c205008204d4221864105690026bd48009039d14969e285928a1700bc05f87cc896703d4464447780ea01cc33d4345a97a0ce218bc7410e9a4f4216fd2631fd212bc933415d829e0572158c45b0d9212ca155c27904ee480a11bcfcf1f8209d47f441f9857255041509231012d029e83581771e61020e0b08393063d01be360823f014209aa036c16105ca0c92035c4e309b231da034c5350e2e14b202fc26704da00f60df81de80773e748b7827722ed00e6008807d2826089c3cf40378d6e1994bbf401780220124a1f40158d721b6427d865d0e0d0046008801505a605841ca9896802b00dc3a486b1010600ec00a89370462005c1cf9460802b005400bc38b0075005601d8037222a242c97480171222225c01c834100da020c00a81f70e9251743b289810f0d005e00b808312c651744ef403b80764be401b403b83f226cc00b8a170eca020c49d805f143a00e41a0806d002a07dc01b87490d62179c4898911118a4fdc44b88f12f823004c1086370bee1e2c29289f48073004401d803928ad00de0fc8011007a00dca618a08806f004402f808300d601a401c8037002a00ec01e806d00de08dca618ae3072a029c0fb89cd063a23b4156839906820d54be28ad530421b2c3178ad0846f0044041803d2986254a0fcc6f7002102de7ab904104fa413a053c011072a606a00bc5af0021004e18b900280230aac11b8477010600e401d80a70026500c16f81f9002e004449f89570d5a02dc4b18761211e0ac48f341f9807600f430797b50c19004616f801500da020c11b80132806)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16a4557448393c6298431b81f30d8a1bbc01a89650dda07f405783a503da20a441388d3055a1f5c14286bf045a08c450d9377072256fc13686052b463eea180c03300620d041aa89a90e9a0c0223fc2d505b21a0a23ec9c5130a21144fc433581e25fd202ac5ad15be24c45088afa80a307cc002804f00a201542d5876712520cd4511847d14ae4f6448e93cf1986291223ec7550cca4e248cf899f0b12282219ac929066a284452b4335a7b224749e7987f148902b6332907680ab16ac5264051809e00140f9805100aa272ca89891f14e61d9c3a580530d9a1d9c019803110764dac30b86370f4a0d041aa87231319015620985a91535014e01a80310ace160454d851326a65494298405183e6013c23e916300a2270448f88910e961bea028c1f3009e11f420986cd0ece458c49093f70c2e18dc48f9359110a284c0568755000a00bc018834700a20ac40298a2512561af4a4b957f25b63cfc840849312824a1c37992251386250a029d3590a260cd4c3040518b7e01540298655111a22b408e8050866b0cd42a4405180a201542a485470a2615fa1a3c3a7068d11f6056847d14ce159c01a803127d2247c448806888fb02b423e83550f4a271431b93e912424fdc414926d129111f6056847f08fa2a9223fc92d142111f6056898527d2103e48e93cf126502b62c087772a5a52343aa87a10682103c9f480ad0e961d344bf440f806600c44ea89990e9a0b5418088372556544a027c04f0b522aaa027c03500622a143a585ab14ba16b45809163123e224464d400583e611fc359804f0e9217ec463889b000a1bec54240058d6617ec463889b10fa22fc45e87490b7e00bc01a8a85090611f450b86890009013e23f81f30a561acc2fd88c710fa2174488889b117e22f43a485bf005e00d4241847d142e1a240028a672a5a170c4bf4005809e014402a8053006a00c420785330afa1c74456886f000a13b431c86168a571d2435985fb118e226c37d89c103e616b43a486b30bf6231c44d86fb117e4aac2958a8c8df700d40188c9a8a571b34979447f88fe14ac37d86b10e9217ec463889b117e4aac0f98035006216a42d68c9b12922334557472385aa0c0237dc6b10bf622fc95581f3128616b44668a8c890b0e2c242452b83e61ac42fd88bf05024c0c295838d07161a0e4d494f5143514ae95593e888ff28ec0f986b10bf6217448888bf117a11fc4d0868312c22774414863703ce13f429546f5806600c41c498ca8d07561c49981ac88ff1ac42fd885d12224454341847f12c11a0ea7a868288ff07cc35885fb117e4aac45e847f0d070e2c50a447f98460ebc4ee8b011052544c31b81e710422972140c6b1222a51042fd41f3850230040f98033006a00c46c88acf24da264c232c74d05ae2ac2140c1f305721bec497803300620e44a7a83ad28b64f2c4c981f9048a0b4c174808f2e9e1d3401683cb06820c0441d8911274228c4232893315c907ce4aa86fb14a602bc3418aeb0e4611fc37a8aef07561bbc37d8a53015e1b5c001804f00a621dc49093490fb208b411e8281050a300415b97e903e620c23ecc741006600d495c8c011b2223bc1c88a03159d1bd636d87d92fc911fe3418aeb12aa1bec5298a3108fe2ae4a6f93eb29c511fe51886b50e461a0c575874112aa1bd451886b50df6294cc94847f271a1ea23ecd35b005e00d47f984931dad1c8e572868315d61c8c41686ad0e8216b43ec8ab8905b1bec52984df0b5a2ae2391cae50d5a1d044aa86f595de1d7c1d5952e8d07255437d8a53015e24bc3418ae514321bd426c8a310d8216b437684670b4a52544d146f5806600d45058ae50d5a1bec52989550dae1c8c31b86f511c64aac2d68aef07560ce2391c6bf15ca1ab44aa86fb14ee264c4e7882d074a300450e83af0e464b8250ec955074a294c0578035088a2bbc376876b265211643df4a1995ca255437d8a53015e2ae426f802f14323d0cb4f8ffa943300bc01a935b1fe6598c76b46838df6294c057892f0596286434186b1159e1994480870f139e2bbc269876b074e1efa50cca1d1432242caf58a7a943b24bc01980351422282a50cd2ab0df6294c55c955115de1b6c4e7962325fe300250bc02f006a605223fc02f006a134c27e847f1461284616580370cca076c387891b13ca28261ae87a48df729ec37d8a310d6a284401a80310e961ec450489108df700d40188a7b0e961bec42a8a099122326c2da8a9e8df71bec57286dd006a111498f8955277a30045088a088bf700cc01a87490bf5284637d8ae5006a11149de8af09417364456746fb94161bec51886ad005e00d43d7891310f611f427185ab1571282e37d8033006a0e141c58c01047a0e344c98d9105c22b3c9e386bf2c191bee5058c01071600d42228a0b1802576c4aa8a7b0e961bec48592e91411282e01a84451416576c4aa4a0b941624842318035088a4e0c3738aef276a273a505ca0b118a118c3568035088a00cc2fd8acf0d7a52ec4aa932909aa1b9c4c98aef071a273c1d3979c94171d2c53d4a09a8ba273a501c2cb2c020e344c9401180222862500c0111ac927be00889ee91c30044470481180222042480c01112011c46008871093f7004468d49078022241a4fac011313527c6008953487f300441fc49e780225fca27cc01109f113fe00884fe93cb) (q (ReplayFast.packedGroup 6 0xfc7b54a238082288a513ca27223e065c8494a2d9fa6449c0c890ca944f06540c890c6944b46040c290ca942b25dc7f6919b031643824f9ca1513e5288e01f8f68943f032c05f8ffa88870854221441792aa105a50ed0a1031a4512503ca070621286e97e87c70d260a1a50ccefd1e6606547684a17827204dc09790a8918f011c4634a15942a061c0c28f4e942b401c0c88f5292ff25e44bf818f031a3d9a509c39b164d28460ec835106390d2e198834a9407280c7cd80bf1e09283e8868fab032242da505cffb031643c2098c13d02624022504d17d2b1a3f32503c63f315d280e06380c11d9527e64f383e689ff455c8d9818521e10256370809509fd273e09b89ce93e73d44809818b20090acea9982b28e9f1bbcb27874f168127b60618fa493d7062c84f49e3a526170494c49dd807e3dda4eac0c301923b1a08fc0e9023d273e09d812f21652736098813f201910de02284368887110cb5f49cb84ea09e47aa49c58ac204aa4e0c6b9328926ee35f875525b526c629d8aa293531a5435084a49343268490a820b23a126861068211239108264d08209042608148fc4209934247a410492169343081c10a821123dd26768fd82052431266617b82fd239d264e10697288fef08640fb43498fee0d22027c769009d23d62bd817b11e926363be856486770d0c0f6833a930b05cc0ba8eda8af73c1c2bd497fa132440c0c58f8a92f325e40ca818903263da24bcc3d9030e06147b94973853231524b7cecb1eae05c47c24479a52a3d2c23c928292373b5c2578f3e908f083410891cc8d1327b4790450583da104c42345038d12140c282891b0b260b3c1e9496b82a2038c2964967847225962f586bf0d4d149e97492ab05b20e742934961aa024ed2423c0af0dae4df43c688470d1e6532008c0470021041e09980e905ee041a4aac13b027e050481349518d421a6c268444d81be1134b87494982a6163210ed5b1043a13024a1c0a9068606b2498cf8521fa062c84942bb8ace18dc15d492f8a261dc4a82492da036440c0bb8efa92574664838816b228d21b6011886c92530454823818503163e52477c3310001238e89f914308f23bea466c17102da40aa463c0d700f922fe8199021030a404245ed157112705ac842488d8d8e5e22443c0d501ae0f4a43ec6e309a121be1d095ec90db0084175485da58a0ce2422c04b043a01f21b5c1a902be5a441b5483f8352621a41cc7750f411d3e5b884d9169d17e63a785f890230e8c408483782f63c0a416c06b2ab63282035c06b18ce137c6304827a24e455c379916090430354c61481198960e6c65247fd87520eac58247e5806a00cc0178f108fb31f646528c4b07322dd23ecc7d916620e9c5fe47d987420e7458e47d3874a0e7c1d58c068f132ce41d48b1286771dac19d476f8ee651dc1db87a08e8b460c8b482f920551d0e21887de8e4701ec03b858c8e3b0eac58347118ed21eea382d1d524660be483046fb868617ea37ac1b1035e1bd44f785870bc21c4237ac1b1035e27344f785032c811a2628285030b261e9438283d28d075614870465580e607da303cfdb0c0e3ed2238c4711021185e2e487d30f5d14e63b1936b112e553430b85390f0917ee3a289f28b671d0c42e88970bf21e1c0e48341063d15fe1a187650f1115260fb821b043a1e7a2a3c22304520c8a299c853195914c631b81e1110d14ae11d975287c311441f0840081e7168c079810e86670ccc1ce83a7160d13b611c98f8844b0894110826689830c7c17181f68907037c127847f811a5cca23ec02f01924f7a237c0d510d9119609a84350a761f2a215c5eb0eaa1cf220ec38f12cd0c0e35f977e86031dd432c87550f3d0a0622384c12ed5085e10b984683e700bc0198035006240f476e849b2075060e1d79476800b00141c88385006600c41408395030625bc3a681f311f2244441d8301060507ce0f9802f0d621ab4503841d141d060e1ca838502be060a20ed8d118f6214c332849108c9060e017803103061ff43fd880110764ba448b83352a8a4ac44b5441b8d5a2674caa4281872a169c14043358e9a1bd2140c335070a106c140842a883707cc01a8445005e00c43aa86bf08fa11bc96d860b2616097c78c8ee71e9218544a08f3d2de24c4420d841d2dd911be019846e88fb07cc017803308ca11be237825f23c911be0178033006a3c4c3028f3a88cb1afc3aa92db0c164824985825f1e7a3c6430a8f488857281c4c6874d0b8620fc37a4335806600c44b9846513d50c0616a89b080ab1dcc3d040538cca29da028c08902d1013e08e846f25e50016027800500a201540f9847f00a62b7c3aa830128962aba180c9e3066a1dbc2f48a8d0a260c0219ac2d514ee26a2180c74b006a00c43f2883711260c047e5853080a707cc01a8445006216cc981877300a61d543ce879f0ace161c2c0835529a210ac19a8483129227141d281ed08fa0ebc82244838062120c52289431382104c0f6904889071db42f4803500621d2c289853111261f9424189bb05aa25e2241c03108264202029d3030b6616c4526895114e62a6c3a585130eda104c02995110f4a26341a089cb05aa4fea23fc05508fe16b456f447f8c6e07cc3aa866d0b5a16ac5308a8d090613b446593f71072278c3a585e90ede11fc40f83010a2629bc55744edac62) (ReplayFast.packedGroup 6 0x19b40ed4d3f83ba36120e5c0430395073e01981ce921f08e4487478d874a1e320e6c03303991c7e1d1871e81d700c4075493b8ec224ea698c14f2ddd34663a68ef899ef346426c8cea9947160c3778cf70b6a141cae68ca299ef16d467b4d279f923db40c98f849a470dc41e94d1b872a2d4a67bc5830dde57346228cf699f745d4862818b1f8933de3bb815d311121761d1885c99e30eac1d187888fd71fac9344ce782da36ca65fc73d2b722bba656c5853295217642e836699475e8c2544c9b8eaa19b43cf4c57a0fa45440b88f3c988b114c617c0e30a1d258e18889631585142e06c8b72841f142c1074c0784ee3c525f4d0f724e6064c8af4bd98e622b825d6c4632ea927b64f69165041a45da4bdc97b175a32e41cc8c5e975b25ec5c44b23964645525c7c6930d320a8a593d0510de6422a591d1250de64572181c3770769076e0ed8302963300c4a324b039ec23b540b88f948387008c0e18908960346ec7a5816d22bd2bf6b43881c95f70d541ea4a6d818a03447e945dd8bba06ca053c0a7232505dea388a6d02ee4082501d24923ca4234907813914a127564ea8a02949b05ec0bc8ee8944b457c84681711e95031e06397011449193e327919285fb0bf452649378d8224da578c9d70649113e35e95d2818f16b42c585ad089e1bbc97685b916e5030606080c71dad2bb63958add0f3d113e3b9844f0f2a289437784570b1a2b74adc894915e21e6c57687c511920f542d08a5c95eb2bec1e74af1944a166c227845712926222576c7730f2a2b74adc879b079e167caf28391072a511a4e8c2e70059113e512859b13a2119c22783af25da2bd43b98a2508d2014457887552b7127469768af52b522892227d2ed09622bd43788773144a1f1c2cd8aed300e113c2c989d115f709641e94af5944a166c3788af5154a0ee450b4af5a60616e451295c70de250e450a4505874a1412578c08914b26064c014aef81120dcc0b44a0b941646ca576d2ed2b512bae8c490b7066245d2120d403048126564ca908c944b16b45124ae782d605e489e4ae5ad922a7a570c6c104a21a9a512c6f10b16535c98192ed0b7202e454f4893951e209c449816b14492b56423899c85fb0bf482582f5206926ce39587390e6e26ca0adc15b1a85275606689d494d329a48dd4995a37605ac8af48bf917e2b54a374087808e5774043899495bf05c40b98f3095b71b041364ad5917e05ac0bbc1771e052b4687c90cb0de643c23f5c6f324e91ba637487ea89db13b4ad8826a959f0cdc198923c95934384862832d21a12a0e1aa831e93d72a0c564818713d52b267c881851ef1198e331909f1f22065c8a146639592198c7bc4ac9832a064486c49d187a20f3c06e89d095833fec8ab819121e11c5e38b915e957f0a4408c4a69a4ba05bc8af4a6794d2299c8c8403981ba00e255eca8f104e061427f89290de643e255ccaaf221a42dc0c9919a95633c847a686f31e852abe557914b031a4292557c18927712ab65569052910313244404aada11e1bcc8424aab830e3fb2046c0a504ca0232553c161061e1e7a552d295154348bc379929e92f342bc4bc8187030a3dd254fca0f153e2a82551c6ef0bda17ac5ee8c3c95433e5c0c590a4953f061c0c28f7e926324c454f8187030a3db254fcf9b0322429a541d0b11f4a06448834a25a0a61bcc8474929944a449a45ec8bd23651be654f9180842b085449486f9208d26164c291ba9127209c4498a8e8cc7064c7f242ab8cc601f211bc2ab046e2a0c90f4a9fa0a605ac8934a9ba1063d040b89154951f4c548c04a8da16a065c7d44a89a32a42c40c99106950f5e8ca7c4469af462a1204cc469013129a65348f2f02da44ea534c16f14d129be53788f4838b18d4bd081c526252a1634a86a1094112a634a86a109512a0e13e91ec9503113c54549958e721cdc4ca4a7d93ae0c8253dcb9d09c62e8a17eca4d05fa0bdc8e249dd8082277253ac06700c61642315c07500e2164210ac9292145083e10a862b238a083c90b4985a8ea407c0b68ee691eb05541af457b91ea15ec4c28ef3202529ce518842494df01ecae84a6b9a7e36846bf8d9b02d6367a534c17b1e01299e7868175221529967778177201d298eb628e3485570aac11b4a61ace2254252fc13d267d2976125825d0d4d296e34a86a304d92966baa80a494af418c0b5913694ab1a5ca6d4a538d2662ea50bca53142e40c2529d81102f605e47734a17b01e3c32098c131142d0986126826094a30be41f74093812602ea527c5e70bd23622526d1c724260be48264a4ba19a48cc19b91f284c7098cb9a4a498d2e613a522c045008600fc7de4a3f806200d40178ee48be318a4adb85f093bb01144ee4a3b8422082c81b4a17942e401c0999026947328e40c48185218d28e688f818d212528de377989909be2eb210ac62b042928d60188033005e3b72519c46309a125fe4bf923921b20cc4900497f92fe433c19690c092ff0cbc19b91f487b325fc1ec499581fe2652518c5ef28bd28be0c991009413010451749799f1a062c84d46e9819a2822120c6e904810f661ec89791f02065c84847eb8fd62822098c137026127b6105821122cd1fae06889ec8c57084c10582110a16474a10ac50b042917c62f8873c8a1718ac1044215841a08548e540b18a161fac0584a2f8086))) (q (ReplayFast.packedGroup 6 0x3eb42c287770b060e142b3836b0e1e5f34269850103d618f4316879f0b2621bc4c18835128d18b639f862c8c7b159c5d0874d0c5907ae5e38c851a7607ac67f462da9661eb21b5c6b928d23eb4332863d148e29e453f86d30d621d2431642eb872a11ec03487770b0a160c1c2836b0e1e64dc28086c30f7a1e641ad85932dfe007417595ee8f7b30641e983972b32242c95587bc86d711ec03485850c7a4ae400641eb85ae1d9cc64406987220e543bb847b02ba16142c183850d7651a40f585a70a6619945278069191e2a4c5e78cd513de1ad42e1932d107e242c68488db16c101a62b3836b00d114ce35d870f16961c249ab86dd30e65964039898504d660641fe885303be0e660118a9486d71aeca3486370cca0e64299883f10020dac5dc8ab317cd0dae082836a907f1aec36f92a127ad20065a48ab316f914ce6758ab31aed0e6633286710c6e27bc5718ab3148501a66388bab0b860414488889100d20fa41f8853283d70e1423d86bb0b0a3eb40f58c8f15263504684863d0352057ca24952916c107ae2b383850b06161423d877702ba1aec7d688f910021c3ca2484d30a024d5c1cc81eb17be2f0c41f8b1083d707ac5668b750b2601f4bd88c9b0d6235da0f5c74b05ae07ac45a992686d70b5c1b548018eee11ec0ae85850f2a18f400c8061159a26bc5538c19020a200247ccfad0d7628846528bab190218f408281a90e1e512428093570a6a568459c463d8d7619944f7850101465f94a90869f0aba09aa1b5c23106d511ee1c8863d08f620f61ca80570ace2d4c41e889ba572322a41ec5a7070a20f40d189e9313d20f62d3883d0e96423413f90bc88f7169c02b83851aa633e43a586b50f62244c43d8cf91aa636043bb85b502ba141c694847b3266135c1f48d8d2106530c5b5463d872218f23a9c1e320e118f61ca863d00ae0e142b3875311362f2c47c8c8a9137068c3a58a0f113604140af8540941f32844f4d3812b311d4e31e8b5300ae0e1441e8753179623e63a6827f18611d4e02b863d16a620f41c2874b0ea6226e13f8b968ea7015c5a9883d070a226c1e9834105ae5664488883b0ea5226e1c280570c7a2d4c41e83970e960b5c0f5891d2b32242c9748c32907b322c6508ba7020a06a481948018352057c809463d8722015c3bb8cb702be0e546a9838516d62fc431e81a30a830b5c0bf87fb10024ba448b85408c7b0b5c1c2856711f218f41e983410f321d4c68c883d0d62226c6c6806907d260fa31ec3b70c7a2a443cf48f985ae36043cd83d30c7a1a141b5463d872e18f447c4399872e0e641e949698cca5dbc4f743998f36164ca24800d12d20e644f447e3998a2b4a145d33d05150a5614a81188a171f8c67b84df198d0a4e197905e80af16d402b83b9078e0f0c14988870aa6506497795a300425b5c5578d8928da3642149c55300ae0ee41e38a1485130a2414986a681330e6c1d3878880df114c351850f0132352a02bcca30b36154c377806f00ae30f428585b5188a056a02bcca30b36328c2d38d1b194601bcbd186ef18b630642a987370e7203fc50789a900ae056a507c4572cbe1cc4ae7850b13651f8e2718cf6852f520413a82791f8901be6518297141e054cbc987e30eee1e542d3851b08ce54e460c8aa730321b0403795bb29a92a3e8398f3902e2452a344c68920a52a1e8a18f3302e241b23f1ca0f052e054cbc987e30aa6289e1dd88bf917e289c0c981951efd289e7cb8197214922fe7f690e10322452a2feca271a4d0a5e5478a0f08ae0a5c45f979302925aec6af4297941e22fc22b979302925bec6bf829707fa16d4012848b816a2a7a14bca0f08ae328c45f86ef1afe609c2fe979302aa0f4c03b867b02925bec54f848b052e25cc05c829f150d0a5e9d582970c1d35fe6bf8a0f117e1bbcc138ca30b4e1af423384a49aff22fc6bf4d85a48241ec17c91de9a6308444ce4a51a022434487290bb218a10e45284297852e63e2656cb851f1e062c84e4b85830e06147bb48bf941e1e546568a0f0eee1e5469888bf170a357e0438a9e970b022455348bf994622fc2cd8a9e917f1ddc50787951a6222fc0478aa7ab7205a41b995ee941f1bbc5538a0f170932fe0b88826954f328c50796fb1832166c6af4a0f8b0a283c9ab8a0f154e365c5584aa799461ddc5538aad02e2166c41347e38b0a1f8a507c553141e2a3e2cd8ca2941f1bbc65f8a8f0a16283a65fc6ef1abe32fc0c2818b0a163e5a65fc6ef214a061c2858f7e954f2a9c5a94ca39d7a328a254c44507d2573425485069947328c6c28cbf08ae5c9a6ccc54f2f4132fe2a8854b1b32361422b8ca30dde366c6ce8cbf2df6609cad486010b425d526cecd8519465e4c0a789949b3716d4ae64d999b0a328cbc9814f3111365e06d8c189b275ad4c444d919e063bc40c98f389b1341cc81081932021142e262850a9b0b2a946518d7f8dde2e162da8b849a9f146c96c4ca39a9e328c3ca8cac9a9f353c651879b07a616140d980d51acb49cc87b81972001357e2a98abc9a9f0eec3bb851b02ba328c3ca95e71a9e32fcc444d4f953e5774c444ca399462a9204cc50b2b9a02642834aed8e622bb220bc137082d264e09c8992800b1e040024d49828a1f8a57ec0db15f92bbe07d8aee823f04bc08f4a11872a28426a1c14b17d9273609b89cc83b7) (q (ReplayFast.packedGroup 6 0x1d040dc4d5d871a0e2c5834d4b82d63d8268dc7691a3534ae3a0874d17a934a63a08ce49a4f0e44c5f43e587ca5c1a372c4fd0d72129a153c6e5054d189e16486269a3b6224b248b00916718dc4594d1b8ebe1dac61f4d19a3263cc40b6913c85d705841754d11ad6a05da684cf4b24ba05f484647858e821e12175c2eb0f410b161ca82c515f533de43b936d2add29063af9578937734ac5208d08815719644dd80aa83eb1b940fa863499d70774bfc454587161ab49bf854519c724749e7928e8a730e341c58b9e865360ec1948538998f1b8cbff4cbf8e6a1e82651c7712ec1326e31b896088f71d2c23d49bba97226ea647c7750eaa585a244c8090d760964570848910a518f631e870c990f1dc416c88f0988b5aac7144c358dbe0af4bf1492da0d6464c0b5913c8567084415947b387161ab43d947938f260f4a466c92d119a3c240b58ee2949f293c92e4707807e02c234bc6970d3a1c1a619d13320c205c47954c07978a168a5f3cf2320aa05c48944bcf88a625223f5c7eb24410236570808c979b2ab465f8ab097932004c094bc58d2e1a74233980a8aeb33f42ba8d0e978727344e7902e9773081c10891f0837f06fc4a24ba1974240aa422c44b2dbe211255acd070ada33f2544cab51771143e03c80710a1d287650e8a88977333242ba8cde895312a47f490dd0322451a254c4a91f2a064c7be4bb3976615d42b48bd497672f142b68bcc97433d4c0ca901292d325a48849197032642ca5b9cb731742436c0c88fe69743064c0ca8f7a96fb259c11c965a96c32d848ad46698cd2199c03e48d791ae465c46b9109032a3e9a5b9cf93228a065c8504b61a4b605cc84440bf96c2030c05f8ef496c33e140648ec48e171a5c34e870a96b7063c0ca910a807b294cb84803c9693294cbf24ae38192030c7674ad385865dca566c7970f221cf255ac56d0ad2334a557d10d1f5606548cd4a1d943a06240c290d8943b450c0c6909e810b061c0c28f70810302140408ed292d353bc50e48d791ae45140c38fe691af06240c78f9291333af444c44dd847a4d921e5c3ad057213741e5826714aa294c4b381c091170e8c44548999132235caee8a6691af22644b485230256085244ccaaf2bba226450b8ab5184613c413388d707a92ad60b28110955f478c3904a8d857e2a34c404aa78e9a1f3a54ac38b071a2e8a549c7412f7520464088ca507522ff2000c32f00012a467fe8ff90b823ea253fc35300f900f616586bb11da09b4112803c94f301e41af4a65a37605ec7a54a4fa37605e484648cf919e06b244cd5dd011e226450b4a2ba5ae28aa523c46708da141a101c203071a291c1d08b04948f0e345c54a438dd6259a519c0df2b5128c603a993889af142c26b4a2ba9f602a24f1c9e32371284e509878894431ff41998b9a888705042214a0f941e15d42b48b68941f2d7c2b68b5693df1d2c3a4874d179127a60f088789397090c1d6940c935f541c39a92d493530b2caae4983a36a43cc0c58ffc854b1a6415247878ebe57d43c349698b4611b42de43598a163602175c35905d513ee28084fb00f9251e03c991691f308ec01648f381de6312157c1d5055d236e33789688b9b0c440b18ac311fe173464248cf9aba354a463c6bb276521bebf4991f1aa5106613b841890a71a5c34e870c907f299485a448984a2596424486a6907b125c3864835a0e2451c0b88f369067360465097e9188d135e67c84d71a512006400883304ea09e47644833980e3b3a400c74302e21ef63de827504f23e0a3decf8b04ee44623a1c9cb208a09dc7ae463d8db218b603788ce8c371a6c34a8c350e0d17362a28b588a6b036429a45c78db65f8a299d0ed21f2185486244a9832a065c851436ba12a3e1c0c590fe857f0afc0c6818b1fd10afe86e818f1ef901be22b84530e1d00463af874725520d0ca79400f8d720daa002c391001e1ddc002872b00de1e7c33880e70d361a8c34a85850b0616dc15f870d00220a949ab83b507a501be3cd8d6a801f003c002869b2c4601bc32e85b500c22dcc2e3400f8b6e00142c196750d421a54007806f0b6a12a4250883c80df160c00296750e6e1ce42d3839516a6154c2da859b01fe01bc4d48d97010e056a243c6dd14650afe1e383b9133e01240238a14800b00142c28583078e0ee424382bf1386231c0248a14890f00141e383b90aa616d408c8a1488f71d345e34411890e1c321b5d5210e190bae1ab807c83d7213c4c940698cb226ea002c5b707220012006c0d5117d00161ca81eb00d21ddc23d815d070a00142c18777001a169c2c2836b0b4e18dc3cd82eb211a492429985cd161210445ad45cd8742151441a86b5175d14ce5d08c8708230be4c9f400583d61ddc23d85a702ba00141b5c5850b0614ca006c75510a6194c518981c800b11ec0f585a700d21ddc0ae85850b06015c1c286370cca61c41758005001a0dac996841116822acc5b644118e960e8438a85cd19c6104468845cd8d622accbd88bb286d71994338863713de2ad45598a2a801b319c5598c9c800b1d2c3cd86bb28d21e041c285672b3248bc941908d2492244c48a8005027208449fb88bb001a09fc1a6884d10660adc68e80d10b99003631b800d180227bc30d88f3017a1d0a175c6bb28d21b7c11c948f107e27ba0f5c47b00d20bac1ca86b928d2) (ReplayFast.packedGroup 6 0x17ac0ef44f3a7165d2436e84f310111c7612889ad0b9b4e2c9ea974886673d6c76681711f11003e0078333079913de1d0838d0e390cce11783b4801f083c06694cf1abe0e141dd89bd09ee1664487800f0346134c1998a8e89ef13dc12693d50b7a5d246a78853128e4d5a27bc6bb149209ac34f85f71346018c9ab420f8b42033410780510036533c27b96b72f7e555a27bc0db12ae02242cd83bb1bf262846b244b38d72574a253c70d0e1e1b6433c420f8b42606406694cf137a5efc1078b490b361aec2d084a70e064f14a6783bb2fc617dc38786dd0db209acb908ded0cf2075cb91823708f24a549469495095e2cea107c59b1abe342406685a10b360eec9e294cf13be26f4bdf87031ac907ce3118672819b03340f9859b1abe6222066cd5f019a07cc107859b08da16d41ea838504be09441328caf164e5284261858b140a1732107c4b30dba11b4593820e8967166c22283e9138256a4519970500ea360c4a8420f8b3616d444c41f39abe05dc0f980cd1abe0f541e9825f04a2099465794a1076907ce06686dd03e613cc27b88090e6e204a0f9c0cd0dba5f8a066cd5f03e6166cc4481f30b3616841e983d50b7a146c6af95a3096604c44aa88330a0e573422686c1085e114c995845504be1abc4ee8bd9131a083c305958b04e648bc57380cd2cb920ce4aa81f30b3616f41ea8963140a492402b8943106622324aac1f307a6568c6d88a33076a1b7c39380e72cd107ce6af81771c1616f428d81f3148e141c24a85a283e7357c1ea83d32b461ba42de825f132a1be451d85a7093607cc2a98a9e83e726542d381f3117a155c09c8963076a377c13989552cb9382e6af8e0b02ed003e2d3800f2fc9382e2de851b10260f4c6d8c6bb180f4f5c1da4a5790a6037c5e2490f8d761b7c5be890e91575654705481381be26b49c58c06808b383c52b816f02f24052003c2b70fbe20c44098045007e001c6d888ab1ebd28ee4f682111476082c0b5910e9c1f45e4826816b2239357eb4696951abd3836089890d02220084245c0710915357e7068d5f0b4e2c02419c1ad035220ca706d68d1abe2434b4a811307a601dc4de83b5263e0a7c54f4e0b8eb60f7a6afce031a8624346af9705153d357e7018d43121a357c5a9849512c659bcaee8a9e9c1314dc2de4e0381de0142700c057018d37fe07088409a330f041dc857a906f20dc68c4dad979a369c6d68a8e9bfb099cbdc826c9bf7036cc614df9a65a3eb40524dd59baa38940b58e0c9bef2a5429c84df0cc5292ea698a4b0151374e5298a5509a12f9e6e98be696b72d6c7d44dad928602a41cd8ba684eb09d46d64df5876e293a6f9c4af09d5073e11b921f2406476c93890dd1fd249ac06181ce9be3495c90e86f324bd29e61148a790cf937be895905702e648ca19bc33723f520de41b9577221920de0b788369bdb1c3c386844b0db2109a6f5d9471a1137a6b90870e8f4f1e9c8c44dcbaee2029a525cdcb1496434c19891fc995f633c6578be095cf37a4a1081ac949b2b9c0b9910c814f29340534de9b2922f8c8de4a4d949a3c3c0be90329bcf05bc8104de389be14e26f0d08d22be05cc92e4ddf8b82631c8ad4bd98aca26343768bd89bbb0a5c91091f104fa3f4a6edc59b311137663bb975f0ac9003e36c85f7001d07fe0ff81f68bef1a64a2a400f8e1e1aec007972104d507fe2fb81fe849703741254dd39ba605d40be90169ba73b7c0b98ef69b97292c197832d217d092e125980a9b7b4fbc9274d679ace60bc0ff447f81be11fa3ecca5509490cce3ec8dcb0b9109d613a8dbc840725ec19982029b97372c3a0897a86670d0c1994dd18416084410291be8387359cad881c29b9b59ec1314c819bba098c0f949cd84223202422c9cd1089372e91188b49b7709e415a4dab8d422f12593c25104ca1a9a325d067246a2e943254b23a9a62c8c0b98b2721052f0e7978dab2275273e218843524fd155621f8433251115362aa854c806700c40199022908b273c5e18135200d11de422862508ed3206102904294af36ec87e49bb9b72295a4aac43f0872468220bd54124620a8209cc41712aa04e209ec4df1376320209cd185027204f48174dc9886a10ec93b48ababc23eba275c43f09d622ac5844dc5842661922c1c5850b0601f26e0d18b226605ac83042ab8cc20aaa09fd1391e5a05c48324137826e40a409d918e826f04fc09b906494af295c8c6488d97e206b45e5888d259d189e31395a89b7f5b1471441c1838220aa4ccc99920720bd482b4dbd84f23eda6ddc1732049135e0de81c283830704be3435989ae0d626dccdb902de05e480e4db9a20e05cc8164b97972e06b26dac31102c62d626d9c63f0c922dda697cd2f062136c6022803f1fa92d1e7ad816b1f112c2621f857c8c97192c5a38b088397030c0e54daf8c6e58c45f54dada3d63f1a125c24b2bad36ae0b890669b4f417c89881711e5136766ce913c9b4b052ca164da3a09a3c6c0b8911c80bf1b0402f4d9f82965bc26cecadf20d505560aa858c9b371b7cbf64d9182e2421a6c6c4df181136266c48cbd09c634326c4c4df2ae535fe94d90891e8e166c0b8915a9aef318c6b5d7e91815357eb4681110a464b6255ac5691569349e11e83911a4e2d14c669364972f534c5d38b0d172e51749db956e8aff1d1c2bf41b98ebe)))) (q (q (ReplayFast.packedGroup 6 0x27e8c590d3030a44ca040cb8309ee357203fc00929960024b328177001224642cd807f078a342203fc0091232376a004c07f013e036c4ab80090b72568c06688bf00121f0c3e2807f07760e5c2dc809f2b461f3406d81b3025a255c6a193c5010230bc2db941f299e03346f085990d12568c0e18dcd0eb219f433d8a090d7e18d4c0594b91902530439f844d15aa2b045368a51017e534c8ec8b96817f139c26f93df0a721fc483591d924a6576492d409f813e165c00485b900fe4f140408c2f0b6e507ca6780cd017e4f14a0194cf0cf630bcb4a8dac817f0eec3e283b10f86099cad8813f2d2a02fa09fc67d0cf6180c5398634817f2f345ec409f8012033404f869d0f820bf4512409f801216e403f85b7019a027c3e387330b46561423998a1117d027e00485b700fe4f142dc9747084a020461794cf019a0eec1d887c314aa099c17e95b1178618d433d8b22810301fc9e280cd001216e436d808101b606cc03180bf013e171a05fd38b178a20ca040c0090db601fc9e294cf019a16e40408599017e0f34a0190750faa171c39493572dc2251c38484910cf2098450640bf8012033403f85b7278a020436d85b907760ec43e180bf0bee186c98e85a6817f55f42cc9585278a507ca67935700c604b40a596e1128e26cc353849131f211d45f386ef00be612cbc180bf1b4625bc6ae80af0a7102fe108813f017e03240618ec302e60cca09fca09147e1f7c15b882f0fce04fc6ae85390c9602bc21d84351fdd04fe09f833321ae10ec0c89134810316e404090750b8e1ccc9ab92d9128d02069e285b907761b6c2e38a5509e501fe1e980090b72020437b95a30b3203343e283d500fe24340ad8b2680ff00241ea87c500fe020437b859903fd1c0624a85068def033400485b907a60ec40bb848981760d164868a9e817702ecca180b8810303349c580090b7216dc1ea83d30f8a2c04ad18081178a01c40948a9e81034e2c593407f80121b6cc5b800907aa171c1e987c307621b6c06685b90b6e1154040859900fe027e24a9658810311549c5834501be122203fc6ef0e02162c0bb97fb00fe01dc089407f88aa1d64353823b08aa1d6435398f926b605dc21296d32ca219e448689d507a60e5c1ea82610fca184439f81130b4e24c40968475089a2b5450482b70fbe20bc3f386f700fe020404f81a91e151bde21d89788c9701fc040809f1da609dc78b407f9f2601fc77f444d86221bdc0b1815f19090d164c282fd08ce214c4a3811285fb4e2c2d1872d306d033600485b9019a4f1417e8c2f068a16dcc0c8425283e533c1cc859b079a0ec4bd0867b154a2f6217ec345001216dcc0c85b9019a4f14212974f184e507cca394cf0732166c2d081590dde1b6cc9883cd03ee5e841cb87c30fd24d5c3ec8063025a5b84028844d0e125adcadc8dcd0e7e268437b864b1aba1fbc17e8bb326691fbe3f791f704ee3f5a3f7c9dd0fde030c7b08a491ff91fbeac587df056e273c418907d24f243a494487ef174a57623f4c70f2baa1c323ecd3c509e74d5c07196e12daa37f43844345801216dc2dc80cd2e9e309c279427b846e36d4507926b1ffa065c87940cd87aa168400480cd001e380c1e987c503ff097c6578b26819b0e642cd85a1303200242dc85b70dde1b6c1e991e3076250e42e386bb1142003c0ff84551c062c9c6e68a09084a04c42228e7100162d546be858b04021f7c045c43108763a7a007d68d1bb50026004808b001e03349e294cf0346357c1e68de1072e16642cb827b068a036c4ab8c19010e1a2433d81cd0c3a19f44b383b48d132f64556882702e637c22ffc67b0cfa073430e8964868b37849e294cf1b3a099ca698bcd0cfa17fcad787d90b4d09ee6f084d32b9e36745c18a95068a534a0e6c98d10fa16f2004cd5f019a022c1dd800901b6255c04388be8013357c066800f01160eec0e689f1278a533c13d8da70d122a3c4de80d104222b9c23a84670d8212946bf843f0282250c33d867d2b5e620c2f98a3504d61a7cc3685572cba510c3ee82790fd2205476b80091f692b9e0458d5f0b4e28924a1cbcd035a1e0c7a6916102e2423a0e6d3c5299e277c61784c5144d022e00780cd299e357c2d0859b0b3e022c06d808900a2255c60c801b039a5adcaee8ae714b24f14a67925d252a423494d924916922a5421f8a6d05ee19ecad78a0312862eca5ecc1ad29a648da5a4d25d154a534a573c08b019a533c028801b039a5adc06d8c190b36168400793c51abe30bc48785b504c64974846929b24922a54524cba517650736066808b17da04b406d8c190b36168400793c51abe0eec12f8caf2bba2c9c487929524e64234800929b245e4794924843f14da09e417c81cc921f130c617408b819a357c007808b121d27c6b7d8c18921f166c68485a10b365d14c0c93c5121e13cc61395c70ac216d41fe8479252a6254800928d095e32ea487d745278a0354381974f183206cc52183fd305211e4552989519a113ce1dd820f8b363592045c59b019a4f14a678d5f13be5df468483bb1ac9003e107800f019a357c279808b121d25567ee90d3032244ca4a1c6251319243e35d8c07079922369c58bc52e921b74419c8090d72268a279c0db12ae021c513408b81b606cc03193c5299e5bd438e84f32d5e125435d80230042022cb2c89f104d2) (q (ReplayFast.packedGroup 6 0x2262344c64b0b3657742d0987b1519192e1fa864b106d199e1888ab70c762aea325c59b07ea003a314d3570e19188e12c80b080cb019c03287588c43339c70d461f8b3609ea301c063021917fe4088e928b9b1b6c3f445c1ab0a22fa2bbd14b233605b479c40938db61ae42648c550125132626486dd098a5d943864575a4d2170493744f795920cbc19b44f3ad6a2852208c6b908221a9a25dc6b70d7256f4b35870e893f10fc6e44497828e0f4a120c3b10481124e34f869911e5123e4bc843b086232b48d4448d804204aa237c59b02ed0fd61ca800085472ad42ba41f59e8a36448ac4001800207d40748e8d319e0e345f040e98d3635a4165967b316d000606280092ae207d40048001047a150a000c0e9000211bc24f8495091e126c00480c503ea21ccaee92e1047a028c1c0872f0e760a8c09f93c5299e27c41e089570bfe18a4be342a383ea0314004846f01d208f4000848f118e127c11493cb092a21cc1658d67127e1bbc1c0873b0e6a028caee849b08ea1c3c11195b70be6199c09f8dfb13e20a8c0d98565025a37b41eb83f488e72ee44ce43f594122b045168a6d1a620adc418886516c210fc3ef83f5006241e2237c5a701d1110e06d8957117d0dd6557818f03123e5a074c1f5018a0024074837503ea0314004837308c608f49524375800203140fa80092d4a266a1b9cd4f0b790dae519823d092d03162cd800900020dac9e298cd047a0dcc23783910d822fb40a98dfb299e651caee83750aae123492e929520024924846929b087e031401882f708864a7c33d95af0c3e280a237c90f092d0dce004800106d60e4411e98cd2bba272c49f852f0b424c7436186d92b620b2cc6683731bd25d521b9cdfb079a0e5c5f68153319a651c0d184d309260dcca849001245e483cc4a966086eb168425043738622058c56188ff185634bc1c68a9286d70004aee836b15ea454c50a436b80120dc4b46807e84f736dc71c816d1c3d0006000969504f503a61d7956a800303a4000800903ea4b84a6783c100120004439833394a6099c52a937703bd024e353860f01250a8e4ef81450bee15dc091427b800207d441b4229a7a616f2101c68d225507fe36e86a709761c320fac391001107361b581cd1f3a064485441cd830e06147b740e9800205da05fd69d1b4238a40be8dce800300042cd8ebc8163379471a40018b3600046f58001001f299492e40018b36003c1e3800906e202c4ba784cf09921c0c5be84ad01aa30646a4846f2efa0f1493992492536211c7a590f7252a4a340658000816302fc00783c5078e533c9e2800906e202c4a01867b01d2073455281ad24924a6c3c1929e839b4f142dc8c2e81d34f142db941e8163003c1e283c7299e4f14ca3800906e249cc92489f1253603340a08557211a3d2c9179001252a00c450f821104f210fc9ef80b11b7622b425684df1c121f2a05fc59b001e0f1ca6793c500120dc405f96370db6500c3bd95850fd2507cbbe975b03fa09ea05fc00f078a0f1ca6793c5328e00241b88375017e011cbbe80d508de3524381974f011e133c3f4870f183206cc15186130c4607d4096800902ca00b41eb927324924a6c87b908d252a4a34074832f0aaa14ec3fc40bf8012272c377800f078a0f1ca6793c5328e0dc42cf89f1039a1b742de8203019a1c3c05f860303fd02fe4d08a350b7a49cc924929b0aae3594a4a922f252a05042b080c5017d080e2cf83710eb607fea9c85631ac907364f885a10b3e533c9e2800906e20dccc4286b70eb654e40ff87e90e1e22ac3108c27039907fea6793c5019b277c6b240bf8aaa36ea04fc09f017e28bc85540178d761b6cc0580df0599004e9028acf21c10026009890d00120ae41648841002e2b9400980cd00120b244208017106d0336004801307720f1c00b82b905922434088802101660f6200bd68d00270024066801701c2255c0098087078222fa066c0cd0012005c1e483c70026038460c89570782533c9e282b903fe16e4a0180b9185e19ec6ce8df717b107fe0048017078e0ae41e4801317ce0f0454782031b39033616580088027005c00480e11832255c1e383c90782533c9e2859b0732033404482b9059602cc0ff85b9280630bc33d81fb149649746ae8333071a004c948897f248a1e0c5cc41ff80120ae400b83c70b360f04939808124b903362cd8009002e0f1c6844017802e033409fc92d149a379c81940cd802e01fe2cd8a4e802f002412c8ddb02ed0026004807f1bf6599400480170b6e58b403f85b92b46033454f401780121134066807f002e0f4453483b50b3204fcae789bb027e24b4a6988930666290c53c413f84721aec6ba97be802f002422695f1019a01fc1db8251027e265413085990b2e07fc5158893045256ac3ac80172bba17fa09fc07f00120edc22695f1019a04fc2cc871d0e1e5f8c1149781002e0f62226c07900f60d7a199cde315290bf65a38f9e84c3466c839816b229507fe2cb881283871ef40b58742827f4e2c534825114ae1732066c07f00a203d42cd8009019a16e4ad18df5142903362cd807f0012033452783b724e62044515813f140a015c537413f80a203d4bbe8a14819b01fc2d08009019a0f44af883b52b521b7c11c97cd0d72373413440cd80fe014407a808900120edc6fc95a3142902fe0c68189212d) (ReplayFast.packedGroup 6 0x17ac2f68be3017d010e021805d2f4a082202ec27b0086017439c8a5b1d560f24190427b808610b4104c209008501761e283c700b9010e2cd804280eb38e40bd8db6808701d4021868c82b72afc55c4075808601d4a8180e99c723a340b78e1e80eb166c03a40bf801617ac2f68c9e80eb0bbc021c59b04f6010c65a825900bb002c34d85eb0d2a17b438686731881010e0ad825908ea00e403a85bf001611141f4869b0bd61a542f6870d0ce630f40d6967f01d2362c60b805d00862b5c68b8e6080bb002c2f685eb0d361a543868673187a02fc222803500ba223c2778eac82b7002c34d85eb0d2a17b412c97050e1a166c2d48673187a06b4b3f962d02b506de2f08c1a82ab11141f485eb0bda2bfc3f140058b0200120a4c6a30d2a09aa074c44507d21cc439b85eb0e56088418685f081cf06dc71280c91b4102fe0db8e3101a23892045c08b088902762d296a080eb111421c843b1d4d00e6b658e98801701d40058153013a552c04e8075001600e46cb8a5a807301d4005809d000a2f3c34d800b0d2a0f1c386800b00ea027439885eb0bda1caca6783c517ba1e7a005c075001600e405f97010d1902fe01c8739017e039c12a8a8281cf00e457d40bf80ea2d4c005403980ea002c0a7803908a60274058c0050b19002e03a80b1001602fc01c8453013a1a6c39c85b52b9a039c192832104aa1184c5b40e7801603a2058c00b00720bbc03a8453013a1cc439584b10e460554b5b8ce90f3d002e03a809d0072114c002837b02aa02c412f86231ce211142f685ef08923a84218858d02925a14005812d088a00d457686ef01ce10f43ef437b86f602744d6803988be1cc439580390f3e0d54234445f80ea027422f800500fe0bba22fc9f70e621cac01c879f00ea027422283e90d42117c044859b25da296222fc2ef08e2298422f4471ac5a021a22fc7310d3617942de403988be01d404e844507d21a8434a8039094a11c400285a7092a298a238c07508be053c22b809d0b1900e603a814f08ae1e6c04e87310d361ce42f586950bda1cac23483e70b1a00e4002870d063e088c5ee446996a601d222fc9f700ea1e6c39c845f00ea59c404e873708e2154c00288e905de156c2cd84688ab701d422b87310d361a5439596a52e0a00e43868c5b2b520294010932102b511c6b3d8075013a11141f4869b0d4617ac34a85ed0e462f743868471150a4e2c311960a88e31cc434d85a70c9a16f42cd87c707720bba21ec43d08e101d668f8075059b0d54b3240758e621cac3d082cd0ab601d403080e31402524a2adc09d0e621cacc6187a088bf0c8c12f8320859b0b342ad80b12716117c5f78a33284a293c22283e90bd61cc4395879d0bda1e84a2289c10ede02742de42cd8ab602c49c5844507d202243508a590e621a6c395879d059a316a2adc09d0ab626b41bd455b8b360bbcb37872b0e621e843ce809d0d461ce42d3855b0b6e0edc1c185fe8ab70bbc53587310d36156c2f2c3b70f8d156e2f685ef2e3202742de89510c9a021c56e812888e334dc732442d8b4a633204ec471013a156a1bdc59b14d5027604e837b085a2d4cb808f1e885b0dec24a842c86f7027422283e906f6173c2ea8a852d4a19721bdc37b085b1a8c04e873907021cac39887a1076e0e0a1bdc72b0e621e8404e86a30e7217941bd83bd08e21a242f280892d5e1cc4395879d0e7210b496a967a8bcb0e4404ec72b1d7a1cc42e787a10c420272216c69b0d461a543868c5b121102763958ebd0e62173c3d0842d08e20bbc1e1842d08e20274177cc452d56381c0b98dce813b1cac75e87310b9e1e842f5879d0bda1a6c2e886950e1a51141778dd7085e11c42168dd50c06362c2f283b71c865b2404e843d1c72111401a96cb0386597221ec20b040a38ea216c60308be17bc2f685a90b5610b4b42859b00a2006c22283e91c0616b4005808908e200d4398869b0d421cac34485890b0e175401c8a592fc639c40398c5b15461e7c21e8eb90426293c1db87df1456069471546898e621a6c2f585ed0e561e742f187a108aa33a45198a972889180e238855b8ab6180c2e786888d1b5b146df8da102ea381a344ca6b0e561cc43d08621aa0e5992301c6211c69156e238859b01621256398872b2e0260343d04471888a0fa435087370ba617645428471319a33ca238c5d70e561cc43d083c50792296a104c6a10e6e33ca001c00307ea00040b082092d6a051c4a6420987ea000cb5a8209027e0dae07a805084130824b5a857a8413166cb5a8a1680070b2c10485c700050826001864b06d60fd436d820914d10dae00083f50db611c41b5992888e3022436d81691c06168417282630649106618881631af50f9e00d86028007000c0008f1f0c96577400183d907ce192c4d685a70d72301a1f3c2cb0c961a3400180011a9e5d1c28d96a5302e168c409888d08e21c2c03a80730efa19e2104c0df092a2022001c64b0d12577400082e101121bbc1fa81610d6e03bc2cd85a10b3e252c3ae86c30a6e46bc2ad898d10be56b4c068255261601e403b8063047a4cec35d81dd13ea0e5c33c83e704125cb437486f722fe278c15b8831083206a44c18003235625b48c346f78622058c5618d3b1a7224ec3dd4419a2fe2a440d490b522e646ac56284188d87166c34646b78b360fd4527468d87ea))) (q (ReplayFast.packedGroup 6 0x4948db915b0e73061c7ff44c1ab62130239bc3550d451cae14b922083cf1cac0f38b7f0c922e02398cce301091cae5bd8db316f11c9e16c8b048e4b08fc47c47238e8258ba38fc3cf09e20f5238ec70f2e2a0f52389c3a9074a2e1a385c4d516190a6e14d86ff8fa6284a2e7c5cf000d0a26144870c862f1aec18b46fd986a125425e924a8cb31d5432c86bf1d691bde26a8bd28d8b1d945eb46c38eee147c23846b7954e302a02dc6370c7e016a19dc33b03591a9e16b81052d2517466e5813e800f174400346a385962782350c21128760d3234dc77702c21e8418285dc8993348c1ea400b8016132234ac00b0df9031600580c488ff002c23f44118016104200bc00b002d08a600582288127002c049468d801661b2249c00b0925000e005800283ff002c0ff454d80161532125c00b04951a260058b268ccf002c6cf465d80163692326c00b28590236005808c8c5f002c566462980162272157c00b055d189e0058a5c8c47002c9ea428980160a22310c00b1079187e0058ae08c37002ca9c46198016602a307c00b126d180e00588808bff002c50d42638016098a2f8c00b3065025600580948bdf002c99144838016120a0a3c00b028d0a1e00582868bdb002c30742578016095a29ac00b0a6917ae005862e82bb002c0ae45e5801627f22eec00b2bdd156e005994a8a2f002c9d4450380164f22277c00b0e4d137600595da8963002ca50449780164c7224ac00b2f7d123e00593bc8917002cbe544718016252a237c00b2de111a600596f888c3002cadc431580160c52183c00b060d117e00586fe8893002caef44458016209221ec00b2bb910b600595e287e7002caf243cb801656d21bac00b255d03c600580f08697002c8d7431780164ca217ec00b0d4d0bbe005873c859b0d441a989e4800f1694003426b815e08c41f94261925e4d9cb184217840a5a0a104d36d0671072e2cd910c82ab07b467d4127873663da003c5ad000d03a60958129004201c405a409dae0a0dd202ec6df31f901161c8805d2795001e04e80450b3616a4b8886ef0d765f94165869f0e1e1144b0c95970c020ff4c8e985304d6009401480e92e0a0294374815500e2049c1db884513e627ac49880311476001c21f8433234e2e148a7415580160f2a074c111022600a40744149afca0b2c49f86d91bd104de1c5871f0e261c6496340e980f20ff204ec09d008a166c2d48137029216a41f480e9035a53ac1778d5319f232dc6b686b5071650044a740e9ad6a16ac2cd80e9062d04de02281550b56166cb5a82cd01d311441fe80250052122c086409f871e253204ec5a90b3616ac1308148810b0ea4b1e40458b5a011201ac725006901162d4809d0b3616ac2cc800b0dde5f9416597bf0d3e1b6438795cb008a0e14c29834b07aa26a410b86e92c5a3c7c2a18a45108a27cc2478931006205e40b987df040a43ea022c2cb0e1e5f9436c95cb0d3e011404283b5041102161da809e808b0b2c78f893f00b20e442a195b12e0a0114074813705fa123c4f98031039645c404291168797125c1ec409fad6a027c1ec8cb5110e0f4c16180b886f7478c50a437581d20f621a5d70518aa0464c58432985aa1412186d2e9324602a2184c74119ca244444b86c50c7e0ca430c414d801605341848acc8517046400580d705150276186809d05de16b40f188ce867730c44378c8a85df078c3da81ad29d60bba04ec155013a0c5eb5a859b0b56056c55e430d82aa0274166c2cd0f490bbe3af80a9145621bca988c6c85371ed4678405d875a53d41c8862700b909ee18b8ce482b7056c54f409d82aa09ec2d5859b1c1a02747068395106d0276a618a313052027213dc1550b3616ac706829b040209ec41b831f04aa0f5214dc00b0f223b6213dc59b0b560e5470642618b363c7c2cd8e0c841305dc1309705017d05260a4817682ab055423742018e5e32fa0aac5a90b360526b828a9f01d304a4c1c812a81cf002c3cb8146817f0e5c1ba403985aa00e2045c6f50a0501d6c6088e480cb1764487406185b2648202ec39107950066099801880b30e4426e404385c2238201cc3a7067500d63b685168033081c1a5400b9d7a00d4031801900c2177401a89ff00160194026804b009217b475b8e05198a26c47524019806a006401c96af0c3d00e601c800b006a019c1fa80432d760162021c00b00ca013402485eb0bda27fcb378a990cce349201cc00b006a0194026804b00ce173c2e8861b007230f402181551d1a095403a40438ba2002c01a80650b9e019c30d8039187a0134025825302a900e64ff800b00ca013402485eb0bda2aa456c8ae903ce349201ac0350086002c0004035806a017402183c900721ce46ff832080bb00e42cd80e8806b00d402e814b00864d5c045803500ba010c00580bf278a5aea05fc6950d361c240058c3d035a59fcb518d430291022e01a805d0086002c0a5869b0bd61a542f686290ce5017601c80350d461a541ea96a304d100d601c803500ba054c52d80db2db9017601c80598b360bba01cc04300160fd201ac6950d3600e4021869500161a6c2f585ed0ce61c345aa8059135a533c01a40398e12017201ac0e7001617b42f5867300721a6c34a870d16aa080414d86ef088a00d40458da90fbe39d2021c5d10b9e010a02ec00b088a0fa46a698cf0016) (q (ReplayFast.packedGroup 6 0x16dc3b982ad01ea031c3d087a50e7e1d5431b81550c6e0ab40e38b2c82ab055459781c78d964e1a0aac771023a144c0a78ba3193a1ab416a85e703de1d4440f89111086231419e85f905ea1ec20a7d4e1113e4f3c66140f5966a328464b8ba729ba053c3b8879f0eaa03d20a7c11d0ee218dc4248c01060203d66458ca929c2144c3a8889e81e30b2c03c877302aa0ef41dc83af07820584a88879f08ae18dc11382c9058a160c4d5814f018e0c746508c97191607240ee94e1195214644514079859601e204ad6b5153d01e61e083af07620ef404a93090f860b2460085b700f213c408c80b3050e133401086bf025619cc5758533023a061459781ed223501e660080f50c1204a48f1812b00f200a40f296e901e2483207accfb03da2cdc59a8309165d03c6a568ac70c2a07b49218783166d039625f82a8812b0f041d783b107720ef43708779038e0254b199821051a009c4e28399153d025611383c1075e0ec43bc86e1038e0b2404a86c10d7e5cacc14898b2f421b2401381230b5a20b4505409587820ebc1d883b9077a02543bc86e1038e039416e847708965e2c07881d701ea189c2db8ebe81eb0754b5a89c501ea15ea0eac5ad0c9e101467d8a0b066242ec17a81d483af112c12482571d7e131c2f785b10ac220b44f540f1844e0b244c5844b0ef21b840aa83bd07820b8c078825703ae0f8c4cb85610a9e0f2c0ab40f187721de43708155075e54fc13784a50c020f742f8872501e20972171c4670c4d0b761d887790dc25e8431a83b12b620ee411d826f05921864013860f02220972072c6e108aa5e3407297a103ae08ec23f826e81cb0b2437084bf263203942d885cf07c652e4313825705b902563bc86e1038e058410c98210c6a112cbc58365063a111418f96b505c61afc30883dd01290d9610c98210ef21b8431a844b03ba5e2a04ac095153d086610c84c082c7058c188425d87720f045348d1904970974125416382c600220eaca7b174d071e08c80d701661334011965082ab0ec41d783c10092011c0258af7038e300449e81551369071e1c5804907820ee4023864e80c30e44be34009801232140ea882b0e6a1cbc6158391048a4b840e38d4100c22d641d283652c46500c2a486e71a7633fca1c8fb886cb01845ac8009190a30ac1d281d525c20e440e38d410b72107467f94391a5a53b4c7441d5838e350400483af1909071e0308b590756002464281d51a7a1c2448e93cf1266071a0eac36500c22d6436a8009190a29c411e848b0c460e4402c893f0db233fc61596c9014256c469d80af25e60d1c0f689211a5a3edc9fb838d10522f1c26a81d508310d960308b592aa224749e78ccb001232142e181c7a5f22f1c26a8d3880c301845e381c71a820d9466585c312164aac1cf8cff2a2630aa1cfc061178e0d9466585c312164aac0e38d41001232142da8d2d32aa123c69e436580c2071c6a08bc70012321412186291a7a24cc48592ab010a30aa0e3c06126060002030c00929ea3212004c009178e018469e8c2b038e35043ab891d279e0d9493695471a710d960e38d4100c234f4615839d03e71dac2a241c7838e30ac18880611a7a00245e3839503e62d641b28d3b0dc21de469f85b71a5a031c03a811d21ea42ec2b985710b7230ac08e80611a7a2d64365823105b2002467f80af0f1a3dfc1f780bd01710d960e3831118560e6c16c80611a7a18fc42485b7023a34b20f9c1c700122f1c1ca8c2b0736018469e938f25fa0ec493685791a5a01d43bc8a0703e6437a0e3c77318560e6c16c80611a7a00245e381612a224c0c1aa80c71c022d643cf82310c6e08741c5836510ae4fdc4148d3b038e36621c4c0c72a2101861c48d410b6e34b4615811d0ee20e6c16c8009178e057cc91806110aa068ca1a833d06821a8a1c4c7b506c2258c0048bc702c20e2469d865b0eea190a1c4c6130d9a0e2469683a308ba24741cf92c3090a2d621c4c38b07121d9c0048bc702c229c43bb879f0f4219c4002815d0b060c8499682d3319233fa1c4c00906aa2f1a004c68b001235041d182d705da11ec1c498b48d170024bcd439f8dbe1aec4508c35092a13bc23687c8801323fc004930316b25ec40049303073e2d62004c2ed06c20022030c39b0ee204740cd8807100a2034a1a92c3124a21e403088d903c21a2c5ac87b90af23502388c7770bb91c269df8cff0b6a1c44696441d8622058c1d78a710ef61074000427f84fe3384297c5ad0a5d1b0e00385e2896b1d043af988e84ff303425a8c65071609fc3a58cc88a07272c9eb84bd0a0512d629786c319ba303416586bb1a4e24fca3583ad039232f459f9513124223149fb84b50c6e20a4be78cdb3096336225ac52f28d632f4a898921110a02bc369870f0e12134c36c84b519b61a3c97b46c3981a0ea43228cc88a5f1b0c5d8838d0e3633842978c6517624b4448592e932463032297ccd7072208f42978cdd103616e448a8d8926951c6e968890b25564aa460646c38d86338495c8c65184613541cb8c0d19b21dacc7046c38d863034a5f991318c91b0e3a0874919be3364361951083e30e8c1c481f131e2242c96546c3945224040638cdc8a4f567c293871a83ab0754361475b8ebe5594ac189028eb3234c42487d703220a1219fc2310eda07b419f473d823a43d443185b923c6) (ReplayFast.packedGroup 6 0x1d04a97430f9992131c3bc85ad0012162c54486470e7a302a167c42b0e1e178c16882cf061d131e36c84c18cb62282243c5f708c62d2a23dc1e92b064fa206cc69f0d3203641ba447785864f5c3878531171d11ce1d680fba9ea0ae40fc843d03dd006600c80fa850b006414240c18032030206ec01901b9006e00c801a88d7006439242cd80320b32175c01905d5118e00c896a85570064155445d8032160a225c0190cd1112600c84fa888b006453e443780322bc2045c019011510ae00c86f4883b00646e1441980325c92206c0190f15101600c852c80870064021432b80320caa119c01904650fe600c890087df00644fd43e78032241a1f0c01907f10f7600c84f8879700644f2439f8032275a1b2c01910d509c600c8270869300644e3434180324f9219ec01908d50c7e00c851e862700644e1430f803226aa180c019134508ee00c899a805b0064016407d803201f20aac0190b250136a3b83f48097006423193270476107c392404989be185a023c5d1149d00661808155009a012c0238049061e0efc1e085d70ba6176400c80ed08e6030c94a929b241e4a3487b9249095e23ba187c30102aa174c02380491ac90c0632f815582aa166c02380490e410bee26f929682ab011c0aa42f18c5e1b3a16dc51b0eee10aa07dc0fb13a205a20e2c77903890ac616b8726850b05844eb82ee84771b0411d82fc842f02bc36b94f1042e0a1213dc5bf0001068600085ad000216ac00085a9178206845d48bf3074600045ea973912424d249fb82b1176e09ecac384fd161e08c4a7882ad152e1c3c36c8dae84f72fcc0d08ba907462fcc5e081ad17aa5ce448e93cf04f50ac60d08ba907465ce448f9435124222c444287690d6a116c17881ad09b263d415882db0f7e18dc2038beb015e2c3cbc789e917310bc635a82f10bce17a45f28beb0db2195c45042f188b606845d483a32e72247ca1a8921315a2c3c16584950dbe30d425e8b9913d259a20d0c0010b5a2fcc0d081ad26e6242c13d41a18fa216ac5e081a10a062c3a0d0cbf3134e0bc40d185cf034205641c8899a834302bc1d58b992a26248c40581a1023a16a45ea42f1815e2fcc36a83ab0b522f545cc845d023a248c405819e85c7174c2e742dd888e5732162c15f10b90aa6267868c852f15d48cd428d995a45aa124d19b1556452a048c0910bd9081e06a884083cb45ec7e48187223d076e002869a83af502cac2818d8ef61122099c4690ab2535a08fc5b7018d03d642d89170f660022067d3030c8e0b0cc98800100061de41a88353278a4d5c2e640c18eee076c63d948d0b0a13ea033c2430c51018e1c782e1150500760a296b502460b94190401b879a591c53f401980363f8c00c8fab02f20f9c7b2401980323f6c0258fc500923dfc1e483bf01da3fb415082971271006e00c8fdb078a3eac00e80191fb601247bf801b2dce3d940c6816b1fda23247cb401d803a00647ed804900c60edc50a4063803a3eac76b817b1fc5007676b80191fb6006c00e8f6528c60c4c18783c904cd007600c8fdb078a05f47f14019803a0f9c7b280491efe006402580f5023e04cc7e2820706910076031801b05da019c7da801d04be3f8c17b8990803b0bb400e80671f6a0064025804901ea3f141038f7f026601347fb85571dae00bc0f28f65023e0bdc3fa8fe304a603b4064847d086e10c480197791fe5019e17681d68033018c00d801905da2644031853700ce01247bf804d1fee14ec7ff85d511fa1e0402580f51392134c493801905da14f429f81330682371c2ab82f905ee0bec1788fb51fc623c446e88b70602094c12f85cb13a603b4060840d25cd019e0248f7f009a3fdc29d8fff0a6e012c07a8fc5040e04cc0318067019e21342c887810699079617688a4803301247bf804d1fee14ec7ff853700963f140f280cf109a00643c08a74819f01347fb8ffb0866012c02480f5124e3dfc29d8fff1f8a081c0998557019e4f7c7d585d71392138427484e5137e276c24389b883cb01247bf804d1fee14ec7ff853700c6019c2ea858c83af018c00d89a483ab10f441b40ed83ae460407690cb03ca075451691270326488406a83bb1082092490e428780465c32137c61d0996572a058c0b10b290976262853484af00142ca40ed828a07940d980ed07764884861912701aa06547e940eda43a430c89380ed049305cc82941ef84ce294c52a8b7c81db03b440e41e583ca174c91741e5a302075e0d181d703aa24a20ebc1a32d6a48bc2cd86f883ab166c91741c78b4a06ca0adc11d05aa212206ec1b1035e01f201bc6b513de1ec200fc5a50d7213f406e8a8b006e178c06d801f035e236a06ec037003e199427e86b90b0216242338a8b0b4a0f8446d96430b460fcc06e8aef0e3905560248a9e806f007c33285a51269007e01b86f5271213f434b85a50dca1ae42508067003e0954bbf8400806f4e2427e86970b4a1b9435c84a10bc6055400f980304aa00da0aad38909fa16942f185890b0e267a07acfc506623dfa078c079077a0ee41d883c1071616dc07a815502b21c7c07841558b72056a07ac5b7025604a401080710166464cbec80f1a27a478c327407987620ebc1e080790b5a0b2c6018bfd162616e408c8bf7015e137ca4a8ffb0b6e2a7c287812880f303c41658079077a0ec41d783970b5a))))) (q (q (q (ReplayFast.packedGroup 6 0xea456542e5887e2c2427588ad1236155c6d3821108f909d614193c5299e16dc00482e50952169c2cc827501b6106424d92e116e60bac4088c25249909d69e285b704ea630c60c82eb18662044100837c85d71ddc97082eb152909d625485a700124f14a6785b700e2038c07085fd068e126413a92e1152a07a42768adb102220041168971009d09d6619881106fe4f2cc7c827516ea0ea458e42e5a78a533c4ab89df01b60c4c2d382e50b320d1e36084a4862721fc5818bc3032a3c040be901e85cb4f140a282830ab61d5420082bb8052502a141c0010506158c45f428382c21774172940b117d09a686483d483d30c4c11c86c115b609a405181d900f900d6282811d082600d2058c1530bae02c2021d3c70085001e2ef800681830af411c98b88117283c05782a280f318dc32d88831801013e060808b1662013c03c88d5165d03060458b31009e1d040568079165e22dc45a8897279e07a497c863714ee2cca056c08b166201e4597804f160e1d8c589811d2a4e2cb2045c04f0e8201e4597808b166a16b459c85ab1656458c48f891d11224f3c9d08b2915e60fa44a78b2c81172cb4356804f0e8201e459787630a2615ac31887a90e463004488890b0c6e4d64955828332aa2ce203cc0790b522cc203cc0790b6e2ce203cc04f0ebe01e448f891d112e4f3c596804f1a02240cacc8b330c6e29dc6ae4079809e21dc2da8b2a809f2cdc03c8b2d01822cd42d4801f08562cbc2e78b290a26013c27a80ad0d860b3c15d8b32809f2cb40608b350b522cbc2898015167232ac589804f076a159c04540c1802a2ce4947890b25560214589408b8856022c3614079966e005459c80c1166a01e4671833881832cdc5988b13165a005459c92a9123a4f3c48f93591a0261fca708b331652030459740798f1200561a38b3507f22ccc1d087c50b5a2cc42dc8b2b0b6e01e45968b13165e31aca708b2911460054c9b93f711650d1e2db85ad166216e41a38b2a874316e459585ad166251dc59a85b7068f2cbc3f08b2c867b0e1ca26409181225cf2187d10302e640aa184c46100a10bd617a846b06790bd6371841e83e7228422a97e483e307c466a81f305e716dc29741f380720bd400486ad03e2335429b80c703e62cf460583a50612318cbd88baf2a220bca184c1f119aa00e40f98b3d0a6e0bd4004830f19761b9c60583af2806333cbe1830919a50c3e37784ad015e137c283812485eb07c426541259ff655f4092943909fd0bce544873c83e70bcc0f98cc885e707c49c78cd483e707cc0f885b919a907ce0f88cd503e608ce2d6800883e700e465d81f119aa4c0c66987410a6e2a24ca941f1807207c435b8bae83e307c459e803929ea318c0f98ce512164aac3ab8c0a83e707c459e874924da33320f8c039046607c41798cd300721ab40f9863704e60bd44388c6285eb05843ba83550f460b8403184712b62331c319854d07c90bce01c81f30c6e19246668a7700722ebc1d5838d096907ce60582f318c60e8413981f300710bce18781f100721bbc1c782e118161dac9da891f09aa3334bd985b319a6018c0e48775276a248446297cf0cb23332119cbaf1816103c9da41f1999e07c41198baf071a08cc5d7874d199e00e435687670d8e52741d38c0a8467333c01c8639199a08cc26a8c62846700e43568ccf05e62ebc11986370c720bd2119cccf03e3258460540398466333c1a38cd30ec211dc59e847b19aa07c4aaa83ab123e50d460597e903da00e46319205175e64ac43a41f1868e334c23d8cd5072e08cc66784d9197611dc59e8a4112424fdc442934919a207c425c85a904fd12e605786d1082658c425b84b90c6e134c34794f70e1d13660f898db19a111ee2d681f088ef07c42658c0b068e334c66897e918c60eb4693434799a207c41198ccf0856173c23d8c630306335460586cd25e624849fb8347167a0eb40458476868f33442d48cc90466333c41483470c6e32ec27a82ce88f707c423d84cb8b5a335223dcc0b0466333c1d193af06532474961992283e311ec0f88233199e33446058329075a2cf40f686bb0596123c030805919761904ad18ca68653349c66841f198c611ec1198ccf0996332426c8baf03e2335498185b918162cf41948cba89b3318c265816119a211ec00485a7071606a495c91bb24ba3354378876e899716dc95c8cd488f7334c23d85b719aa35dc1198ccf19a611ec2db8cd527d2247ca1a892127ee08cc6678cd1091e016460595a313962cf44b080392f8218dc17a8bae88f700246698cd11992162c544847b19aa302c263c11d10c643d48db812b025258b48f1802100e219fc8ad80b30e7111ee3a08233199e11ec9f4863b123e333444b8d6b18c61354605857f175d0bd653b8ccc8467334411982f519aa131c2658b3c898f1aec2638cd30a0635da265c2f519aa0c3e5d792292aa10bd62db82f519aa1de46648baf098e334c60590752c6e0e5c631811d0d8a63c442142f5898e334c6648baf05ea0024544801118150bd65d786d905ea2d4465d42f5898e334c3a386d90da6458c490891d118a4f3c16588a1309618dc66697cf0f0e0bd488a423399a2131c669830f18c608cc6b58cd4846716dc119430f84661df40b082e10bb908ce1878cd51992131c66986d918165fa463184cb0d5208ca265c3a90ec6) (q (ReplayFast.packedGroup 6 0x500c98294e51801041e17b81a30ed64aa448e8923279e202c0839205030a0cc40f69585033e30049d580af173d041e15681e12b621fdc9b191dd004e06d4342940b2bd6578487087f3020d03de04c83c707920f0407b817b1aba083610c801d030903de04c83c9078248f204cc3c701c20f241e0820d05720264043825d2186502c01080f701660df48fd91311fb60d8c13e804e84bb0f041e483c7041a0ae404c825c84df5334129c77304a6015212ec33721a102663fb9305048a500c04c86fe84af0804397873504a710343cf420d857207d410682f702f50836196832f078e0f241e08203013e09143fe87f7074a2c44ab590c32189080e1cd83a5009d07d60fa818d01c2255a0fac3c120e640441e48292831b0f0407083c70572063412382e307de430c6b2418d831a0ae40bd81f50b5a02020fac5ad02f606340fa81af02260ae41e0820283eb430c1cc85ad03ea0ae43fb820c83eb16ac2d485ad057205640bd81af031a044c1e383c90782068c12981f504aa070a129cb9117362c145c6876910c1092e1d583a518bd083615c83c907820a6c0094185830a4382102c37d05d2502a101c08103c907d64cc870483cb452c0b9907283873ce40be9072834f095418e418d878206341e383c9003a0ae40d780e1034e043401080b3117d069e0c683c7034b0b8c6f0418d878e0b8c1e481af2b5a0c7412a8d08831317fc45f4185866248120bdc3c7010d012e360804a8247048c0c6812882db0e7c14282af063d04ae21e8a2502562c02097c777000a1e82095c0d5108216ac99e974a819713142ec93c50a69021e0438fe3019604ac86b4087a4ba166c065812f227a021c798812f02e241aa095c19102564972097c12f0196435c0b6913d02f603540c88fe282f74974407812e82f3177c9ab416daf4a04be09780cb0b36003c21e864e825f44f48c980cb030a435a065c12f2186032a0b5c5a917d904d62cd8d08825f032cb5a906b227a378456f80db12a504ae2cd913c81975ad4064c07f027d027604e85e102a6095a04ec4530bc22522046c5a30d3a11b4be185bc805f02348cd80772d6a023401780c90316032c2cd82bf087a627404e8f2a819703bc7018169011e3b3a064ceeb087a166c15f40bd851e5dca017c0772d6a023405e80410b36466c064802f151a5df493397012dca48ec0d3878124d610fcb4682ed0632297c10691da8193026cc4e924e817b166c86e409d871e5a32046d7a500ef058c3c080cb00ee027484c8041011a350c4208dff1df602f407180d5223e00bc331812b16e604d421f80c90a6e1ddcb9b866704220d5489540c982c601dc04680cb013a04ac097884101aa038c3318b73087e426409a8f8b1a863bec6ff911f017a1e042de84ad019245040b58775263644643de82050e0d05ae0a59339085904be0a593392a221dcc32e412ba78a17aa064c4331df600bc020813508ca14ec45497371b8a13ac434820b229211d4471841522220f5c1ff408d8196027484c8077278a533c0b187812036032421e80db1bf610648958b7302d636ac046914108ca14ec4578c37109e0cc44c99119222248c4131408d81b610f40b593c5299e10646fd8dab0f4a5d7c13785a3049602341e640c98196027484c901b025e00c40208077278a058c3c08efb02fa44cc8a383c5078e44ac88f8211019204ac06a8c19228a1e940b6914102f244641989341087e10ec8a1913f09220a020bcd71f0c4a00ac266842682db04bc0188041086a3542095c8bf013b01dc9e294cf2d6a56140a281b306ca062203bc0cb02c61e0488181a7034a05b4b5a901b119a24ac0b78031087a37047c5803f02d6182404e962d025204ac46b8467093601dc0388027227e023412c8529087648b488f89cd283505b688181a5034e1e041ec9099087a3bec466802f02f644cc65a820302f205b4217825d0bd6287421f896882f308441068a3904a644420b6c0412682297c08e82ed2e6e2d4c4b440cb819605e446696b5233606140b68eea831f1cd4185864c819705e40b180cb2d6a56140a281b30313035413a40cba78a1e0445f80d5108206ccc618c19025a097454381890082032c7718f251e6a00c40b9843f18660f1c78e821101a2063c58c40cb808200bc0ba8171019630cc8379057078e10fc82792e70422063e08e97368313402c0b88eea82f3057c0bc843d0885061e0a288be82f310f40bc83d902de05acc60962d025204ac6e0809d00ee009c12c825f08ce187c0f283230d3e48b41c182a1015a2e8c0e1874482f35ad46a183d882d707d41ec855311ae09d40b581790312063c7a88f950012169c294849b1f1905e61ec855311ae2e84004852916b6169c24d9105032a3e8a0b5c1f5233605e40b581871eb905e60fa892b04ea0f642a988d7203600242d38529093644fa0b7c30f02de05e480d427582ee07d6a6793c505061e043bb8275000a0f141e395070f421d5445f856112ae277c06d82e5106a12745818c5703ea2a6c793855504f20654257821102821c1c78042e58b6e14dc2d3847507b6002417281030282405c7ac819520ad0b9605e82e512de604c0ca91211be6448a172c0bd151e0b9450c82eb0afa10d48a681951fe90bae01780bd115e213c189821105d60d3c24f84350aba3612189d12d02e24162175c8af109e22b4108834d27be) (ReplayFast.packedGroup 6 0x6fe1718002834f0b2c1e9419bb19a34220c1c47903e1060621585a906ba0d6c0c083cb2e2a1b0a08cc5ab023106061ae83cb059d056e1a4847082af1decb1b4115873a0b643b58526821321b400c40f7835e06c404c844b0e1d01a640b80690211024e1f883eb1d2d01e62ec800080bf204403b403dac3261f4387403b86aa0b2c1ca83d5030a2604215801704e60ed404f82e102960e049ab85f6806f0b2c1c78afa802f00ec23a803700be10aca3b83bb077e0b2c35d85c730a6005c13680e3037e306402a403b806e017c0c1803b2606013c215947707761dcc36d82cb007a2fd47d680930d722fdc38680af01c63064420950717f22e2c082838d1eb5017e36d82cb326e017a01ec18300764c0c027803728ee0eec1fc86370cb603dc60088cb11a2234c36881ed11824f3c9ff87d7007a31a4be781c930a500f60c1803b2606013c01b842b28ee1dcc1cb86db07f20b2c7d686b90e1a134c0718c192a0e01e463c803d222901e6057935c807b0e3429c98d1173900ee01b842b28ee068c3b983970db6060c165803b007a01e47d686b9326e1c34a34863701c63064a83811502be236442c880b25f614e468186a71779045616c8231022901e601e803b28ee0e5c1fc805f0c6e196c03c41158da207b4414875931fd01e616c823102be63fc6248cec807b00eca3b839707f200f460887490d62527a02fc037085651dc1df82cb0e1e1e9403796f70b76252201ec037085651dc1df81a3072e1b6c1fc82cb1f5a1ae438680e31832015439f815f07164d1cc4386b1184100ee01d82f3007600f416c8037085651dc1dd81a30ee60e5c36d818307f24c0c16586b9326e1c3433880e31832541c0af8d5d06ce21643ff81810136017a01ed3030b6e2c6a01dc037085651dc1cb87730db60fe498182cb00762c5458f86b908ce1d24358870d05fa038c60c822d2a0e0ac42b7403b806e14dcac2842b28ee0eec3b986db03064c0c165811d00761ae438680e31832541c0af8d5d212e166c86a403b806e10ac1fc93030dde045201bc3f926061bbc01d85ad0b6e01e401b827f007a2c5408acb4316821d242f38235007100f6165803d022a01e401d85b7006e09fc0cd87730b5a51dc1cb83f902ae30446098c0f0eda104c88a891126b24bac0f84157846251740d3811d10aa33b4b0986b110a1045601d93030b6e00dc13f819b00f216e459d8c09022a069c6604037833601e498185b70b7216b40ab8115006e342c5a78d13034e307a01bc157022a01e498185b70ee616e42d6803b28ee0e5c1fc82cb0b8e1cdc00b894708de04a40ad823106d2216c48b803682b72d3458b811d02be20fc0d4859b2121055e165803d02ae066c2d6815b031218dc559800883374c0c2db85b90b5a00ec36d82cb0cb6616c85c870f088e1094284802b0ca9056e03c81570d66179c0ad93030b6e1d243d88913121621ec44292e93236066c33a8b56833701e498199231641055e03c93030b6e16b4a3b83970db60fe416581150d6a1aecc5b94690c6e055c38a815b16ca220c5bb415b88b608c4a7186d70d21055e6218d5716da069c6b84115859600f203cc1830b6e16e42d686db07f20b2c0ab8115193a324c63c8079316d04560ab82cb007a04520abc1832606013c2db85b90b5a00eca3b839705962fd4630827f02ae196c07b8c0111a2234c0f6841327fe1f5c18d415797ea09fc08e804f18c202bc38797a7128e04a47bf4115830616dc2dc85ad031218dc32d8ab3180200246398883190503de31b865b13b100f61c283d506ba1b6c16585c7316e00f406f840480771dcc981809305961b6c35c870d0a0264dc337815507aa119c07b89d528d263647d681830b6e572c5228497049a19c4224812d09a618dc00f9477072e1bbc3c0803b2e5e535c3ca8a350be227cc49881cd1ba2119c3ef82b71062212c4c9828d086225e4248830080770f541c28773025a4c0c3c09507022a013c600803b17ee31d40ad8b9e807702bc0ab81a900763e647cd81ed0d41055e648800904c22ff208ac22d025a0da442b885510b24d24442883b26b2202c0af81150012070c0ab81c116de2c744978b6282af0cd44c341158352066c08a8157092612220e1c0091a16049c60f41c18dae621c05784b70352085c20584091ab103160a880c481231b0404841b58dc207120d3c3a5067d05be0b78dc0807b0d5401e40d7899e035a078c0f10bfd063e397818e831b035440741898db62282003c5db000d06161e68099079d05ee1c881c0807b0b2c01e4107870e150207bc61f0c31035e06b860281c31ae425040c582a6322204cc0c5031a0f1c1e483c1013209bc0838000813303dc070818d10820f1c1e48099063a095409a4099878e021c04c838d07162e2a07bc0c5031a0f0407081b3028a03dc394818881ef03140c683c901c206cc42080f704a6000207bc3c7078203140a283c906421cd40c440c5878e021c0c680e107920f0442080c505720a6c0f281c3034e166c07b40c581c2063442083c707920f044a693c325c2095c06241078782308a07bd2731442423417b9248815b0e8c1d580ac8133063407088410131004e27b801281330f1c1e483c1013203dc122810700260ae43fb4107a186081207bc2b901320f241e0923d078e021c07b809903ea0f1c1e483c10716083417b81071756))) (q (ReplayFast.packedGroup 6 0x31b42638bf48127005c636809d0126319a04ec5b918c21bbc2df84df0a0e4c0c02780af0b6e0492049c1f10b5a1d2c63887cf17e901be21e8d10804b28944ca80db014a0094b8285571bc2097c12c80ed22be423480091e50062030c1058283013a01bc94d813b01d61f74c4a8815080617cc0e8406f932a42346f08a2504be4794141825901da082cb829001018600c406d80a5004a155c132981d250602c4229806f08ae4a54550929f0c1a17d46a28cef0206024a058c9950162378204ec42f07fa4a0c21d843901390a0e17682f900d2492204ed295013a4a6a140c421131909f6b5a8a8c83df4be46728d6080870b8402140d383f2034c0f7427994d20c2450b4275857207ba138d5a3052a294a137c14b1a86552cc584183b12a060a10ac7ab12164aaccaa8085187d063e7d482151f2a5ad46a540b9ab4602e4a1c8c5514ce2614038818f070509b61c780d882575d3c095426982560852130d77d2e9e178a12ed77d025506ae095871682db1dc40d540238056008c0b64219860a080204dc09b0431095e42c811d02be06a4b034253876a0612124c79508d1089600b80a90d5a4c0c2d68224848b2854a1c8ab8844b2c745fe895b0011088e6878cfd18ea647c60e42218dbe0a22062c1511072031210dc66d01b9085e1c59886841b50e40954205805a0c7c4fc41f5802602a20f2c0db1a110766003870083ab1dd431941cf82c20c14177416f87520e8c5fa4157a81609a20a1c0e30d2a11b4c76411f815e31f206fc3b502dd026e3de911304fa3e12033c395010d007e00f8bff00ce4ae46294067823e16dc61c401f80ce047c61c80df189e050c00f8c43023e30e428d80df189e06a41c68b95091e3c7c23894f5184205643ae8861163d019e00f8c43023e30e406f8c4f185a5664489890b122a221495588bb0b6e314caa8809b163e019c608414382ae314a04dc11f18721fb404d411f8286314c08f92b917fd047e06f8c4f023e050c2df85370d7608f41144143823e037c627801718a21d8c2b699290312134c31b878526aa241209bc7630ad264a40c484d30c6e4b74a648784823f310c00fc0df189e007c09b40df81be314c08f80df18a6073c1d883af163e2ffc0a1951103a9050e06f8c5318a2050c2dc8c2083ab1ab4c518b948287037c62981cf07622c7c0a18c43095a137c05785b7187204942b6935b1ffd073e0a18c4301be314c3779403189a073c62886730c7e4a742b68c390b764e3c6108b1f015e0bec9ad9002839f050c62180df18a65444be186ad172a1b9c61084df071a06a430b414381be04de2d68c5281bf037c5ca814317fe0b5c1c382c481bf1b1c356813717fe037c3a58c2c82872e541c68391010d037e672890b255653d4aa88b1e813716d4610401f803e16ac610401f803e30442d48c39013631443a0850c81371aec00f8c110b5230e435a81432e72037c48e809b279e170c5ca803b163e1b7c24a8c35057a030425e966928d24c2a0a1c39707561bf458f40df88b61aecb9c892110f64d2444293f70902134c61a963901be2c7a00fc01f18a216a461c85ab184221dc490891d269222149fb92c309de2c7c1d5848517fe122c36c80df8972313206cc0df006e03643618143140a058a0a1c0d9059617dc170859b0701037e165803705c203642fb83810e1e0584b8083212e2a151c1ef84d50c5901f61a9835100f90366170823d0702036449f936503b2037c22495a881b30d4c0c281cf048603641bc8353013e050c0a58a9e839f0b841c08353013e052c26485a108bd072606d8618838f075454f40bf817e09220c9d8950946060a0bed6b5132905ae613814502d501a60a8806882f7244448f82c0821302640764097828a3bc40c9814b1e720eec7748173010d01ce34982a480d30efc1e28069021263345f680db038e05f40e486c1012e026403983650bae0d041fd817b07320dac2d681df305a07dc14d81ce83931b04545417d80d204245f698cd00e60f72084c09903ea0422087caad156205f40434109840a01cc03483c5077e02640e481e1021e04220f0c5d926ad0426c0c859b0b3e2a9408482f0839301a41e28073328e0efc04c8a532f86043c515859b10fd043e1228332812f01a41e2843d03921c0a034c1e1087a07840398365078a0efc04c8069021e025c10b410f81320efc08782a125c2086c0f2410f83c2036c087807306ca0f1404c84d706be1984b2b406983c2036c087841d077e083419381bd00d222fa106c3c5077e4b8404c820d010e0a8410dc0810e56357210cc7bd223d08361df81e101b6043c20e846300e60d946fd82052f8619ac171869d03be008c52c420580e60d7a087c1e1040a01cc1e28dfb0132043c1e283bf25c2021cb32820c842f5f0c226420da9a62ab40b98826821f036c0bc83dd014a00840878de0840b07846fd83c501320814387938907960884c29420583c237ec21586ce83c301cc1af83c503920efc04c966503ca294c5a297c301022a3a039c1e1078a021c10d822100e60f141df822501325c0c21e823d047208320f0c35b04360f141df8099040a4b840f096c9010e08366ee8d5c840b0d7c1e2822483eb0f1452998b708c65f920f2c3c5010d07861e283bf0132088410d8b8f305907362d5974e839302641df81ee838b088c13841c3871a021a0e0c6b90949) (q (ReplayFast.packedGroup 6 0x377208bc7d3022d024e19594ff29a2024a08bc1532a9603b4387926924ea1fac09980d10882084c05490e10082552c076811717da25f479c40d381da058438780d3024649a493a87eb026603442208213015225644ae90e1022e0ad2091c16105360b841a540d382c2054ca0185bb0ef61f1c091854b2afa1a4c183860b03ce49d487c8197200501ee0b783c502a6552c1df80d302de054c0d0807b06b616520d0c45d11e905be0a981b306aa5bea01dc38b0075056e22b81530f3616520a7c09910e6533c1994119ab52166cbaa411586aa01a2067d1e321ed019e0c2806907a101762d38d0880b70e2c08a40498412330a022cafd08f1010e1e18dbc804714dc08e8682803f008c1c8815b0046010c02d8391003e01242d482e3008a01d408e90f680930e9418881a900920e44043838d0342058478f84d505c205646c792f91226242c9fb880325925ebc02283df1b2901260d483a50d9658f4c759509123e248c39f87190e9a1d243799435101606844b0811909aa0b8402283df1b0d010e09d8022803f008c02d83910276017462f81c303423c7c26a8165003e010c3ae98df2af1008e02d802312f6012403388df18bd019e0af82310d9623dc356895b1aa9012665c80cf1809008e02d80670046242c6618c8c804716b4188805b00ce30140118045029e3232011d3c102de016c0338c050b5a0c4402486cb0ef6008c0e8827703da30042da97a118fe101c26f84b683a30c4460283a503a216ec63f41d1a782208c365935e82df016c0338c050b5a0c44024815b8386068208cc3a5023101260d483a50d5a0e141ca87af0342244448582d5009250d440185bb008a046608e8d4726f9019e1c588c300ce0682024c1a90dde1ab41c698a3009231fa02dc11900b604ee2d68125a97e000208ccb25009e1ab410182d909b61d2c5af40cf8c8a323202ec3ed04962e2202dcb890e622c92022c05d035a1ab402280cf1ade08543a58d34808b016c188838b071a32640d081190089017602d831100ba0e340d082cb31aa011202ec05d1932057c067888b1add017602e81191a1e068c02d831104da06842d68d6f0da6049413f84fd02922bca092c5c312164aac9798c3e80bb049402e8c99075a1bf202ec05b06220b8c0678d6f024a0174687958704fe1ad416186df02be0e8c38a858f045a1aec2f7933722150496067805b062216ac02d831105c635bc5b48d0f310e326468d886102b20e4411d40cf8852016e2df81a900b62da402e8d0f024a32641c592b91ade01241fa80ce809306b43568048824b016c5b485bf024a0ecc12141258276247410581d080b7049448592e9090a326495595511ade016c13d83af02b504960b78125193105be0b792d1034104662d581191e3e000208cc05d16d216ac2cd816508da16e41fa80010ca22264ad8974b0e0602644c4823680bb083402e811904870fd4bee8000841b0eb402e411980ba0eb402e85ad1ade090c3758517184609fc0d08d2b0d6a0e3431182150359017664c84dd04fe30fc35a838b3246216c48b87ae808b01140d18d0f0b5a35bc02e8b6929ea4ae464c405d842e326478f81591a362182022c5bf02320e542e7825d0b560f440228d6f075e0ec464c805d041a0e2c7ef425d8b9e16fc08c8283072a01d4361825d0e41011668786d3072a01d461f92f3123a4b0cc918c9905c20114bed872085070e5436083d50c560d4c03e97851501046618880990b9e0ae404c8311072a01d408c8720841753d41c681a083a34f3cacc8d34827704ec6b7416fa5f213546b1413ba55230fa092d8ab1a69040e106900081d700d405440c38f4a1e8422a836e8183454c3ed90c8816346ec64a9272814b0dec05f409d8b8202fa049c3d10e06377202ecb69015e343a02dc735075e20aa029c6df0d7608e461a847f018100ee5fa809318e24aa401d98df18d100ee0298c6f0076016c63686dd05965c2202dc05b173a1d3404987cf18e1016e0298c6f19d6024c63880851801014e0298a7700b6024c6388741010a300432b98eb18d9014e0498c710e821dac5ce805318da1ab436389b700b7024c0b78c7080a7014c63398db0075014e5ce803b00a631b402e891f112e5eac2bf805b0ada09fa029cb9d0686014c0f8405d81264aa463840538b7e024c638874100761dac2fd88fb08da0e9c24a804e807701740298385071a2e7401d809c810b49b453b8c9b009d00ee600809318e26474c298c692616257c027803b196631ba029cc6100ba30040428c6d012631c467b93e918de24749e792d1222a2e740298c68810b206c48592ab0109017602e809d98da1ab4042891d279e57ac0f8408581260214638405d813a024c6388c610da61dac02e8385071a2e746cd926d072e31a43dc8921118a5f5202ec09318e23184369876b00ba195c63487490d6258d202ec09318e2318404e876b00ba33dc637405d812631c463086d312ea101c3db8921110a125402e8459290902760498c71009e0e9c04e8c6d012631c432281f0813b024c638804f074e3184369876b0db202743dc891f123a225c9e781f11a0231a432b88e714ee31bc37d8b9c813b1b6404e84c118dd02760498c71009e0e9c520891f26b216a413f956d03e1024e04985ad18cd00d60f686d10069024e0498c6f0b6e09fc2b685bf0b7231840f8858b0fc2) (ReplayFast.packedGroup 6 0x406377867c819f1c3c00840c5823604ea05bc3bf01a61e82054c78f0491028e0a980c481431d0c05b40238f2e008a026c5ad0099021628e828080b70b2ca34404b800e26b201cc6e30095008e3c8814c802b1ae43104011802a004401180390b5a0cea01cc011004602846998015035a1d0405485ad1aa604741d492a9123e2474a1a93cf0d8a4e845e58039071e169403a90f68047004400480a11a6602a40118c8b0736033a011c011014234cc00a8009035a016c48a88bb11a900560548011002a046c6a992a926da016a00ac0111916008c981801116ba008c0088233004616e40508085002a3432042c0a9004602741cb80ce8047008c2d580a90022322c6a98d050652544a011c0a9014632dc954891d279e4b4497c8ba7010a008a051c0a9145602840518d6d1b02033e12b9922814728ac95b4085810a33ac60040a1815216dc0088d53255224749e7889b00b7004496892f9179613546a24023a57232a200ac1a9042d0046008815f004606a4050805b00220d8400a874b0716028c0808c5d119e531c1aa885b072a245c18e87b103ba33d2051c011071605fc18687fa8143016c008801500462fc45b581a902be041a02dd2b9002100b626e85a6802302a401185bf002a1d2c01681ad112a016c0508cb71456546c008875b0d622e9c31b98488143008c2df81ad112a02842a5855108e20002050c1e32535016e01185bf005a06b444a858b2536078c067402d80b60054011874b005a0284954876b02f624749ac93cf29c2040a050c0231ada06a40b6402d802a146c3bb8471005a02845b58023002a06a42df874b0f5a245445d87ff117205fc0ac85b503c60dcc1ac40a1aa764aa2016c7770a3611c400a874b005a0284a8f94fc81431ad41c68bb4805b005409780a10e2600b2050c015091616d4376402d802a0e1409781050eee146c238823d0d82122c23380230b7e1b8c016882b070217749e3807f02ca5f1c5298327014602840e9845d023e08ac16e8118823f1ddc0ab85648143279c4a281d4805b122c1c286e304e2005409781050eee146c238823d0a86119c01185bf05d20b9c10f80a1014600b44f3820507ee598c24d81551a9e0c0c3a982df24760bdc5df410589160b6c17482e70b6a1bb413883e102ce5cf202dc0150e9632dc51592a90ed62474a9793cf0d62566465494d3010a33ac69040158046016c0d69303013a0e5c03f83af015216e42db8105002a325c63e811f0a2653843b8811d006a227c4538c01279e20340dd819f1952068c88a8751070a2bec5d34105804604149818b6725fe3432082c74b29c208d444f8681279e57aa02dc5b700b602a4067c0230eca647c64b811d0352557a02dc0230b7e1e040924023824e016c06781050e96056c2898769004602a41d4952f0d0e1ac416a870b16f1008e0ad8127029e016c0828133075a02a41d4811d004643842d580e90149056e093805b020a55640ad405b824e0414054805b0152049c515814f020a033c3a5804f192e144c3b586872a5e5374358926d1951033e0678231024e04141d58970819f049c082814f019e325caa8891d279e040a0adc14f02071d2c0f792d10ded033e09985ab05c6040c0a780a9023a0e440678082820709cc08f8102824f16b40994105829e35b40998127020a0e3c0548075023a0b8c87b4105824e2fc4082838d026608f41c8854305c6419a093c14f1ada32dc09380a881e303c41ea414f8b5204ce099838b188e2064a6341339942058c3a58391188e04bc5b8813302c20b8426a87111ae6356c35883a5297e1dc4a978d80826708f45ed8543071a04140f19066825f0e44239411b875e0272078c07f0309027e04f83b4812b157c1f184a481070b8c11d407f8772026403f883701e2025409f407f8772026403f80990772020c043859b14c9020e1de8255011203bc0b480832d1903c614896c881af157c6479208813b1dcccac80d70b6e1f1c37380bd048a55f4107809c81af1dcc04c85b70f8e1b9c14a80a48187061400983d2817f309c6b240bdac5a219a058c005078a4f14a67811b025d01bec618184805f5dcc1e84013805e030c1e183b9013201bc1c780b101ae1a640098ab90706182410083f4802710f405e977d0b36364c68e8013140a312a058c0bf0b3602c2037c0990772030c017806f02be0f0c0d38385015a06a46c086ad0f5e242c9749923189502b60e591ba80df32940d491bb0b362ae403780be805f0ee404c8391005e0ae412d8259015a4dec2bb80d70b3609f2017c0f1072202641dc83c307ea069c1c281db026600bc1d4841b17f500be8cd81a9005d04ce65092d7321900be8cd802f04b24de206bc0d7051503c61d192cc8187030c3c083f48187030c98183f481870ee4061976705a202640528ad30166123455c40c381860fd41dc940307860264be181331c02182498281f481d72854ae380be81870ee4a0183c301320c44be187730dce03c406180051c02356c5b88d7901d63452061c7732806015406187a50eaa089c33b8a9d08a209642db95210252169c54641338ee6015406187a5140a1d54113867708a20964a9085a68247034c2eb800513e1045e1d1882c81a7175c37840938776053a03dc5d7183601ec08a852480f701a41aa816100f60f140a9954b02b60efc0698093022e500c2dd94d12afa)))) (q (q (ReplayFast.packedGroup 6 0x99c4b29678801300140048ddb2d1a0012004c25901da00141288265002617bc3e2800909620ed2004c011000a606412882651c06004c1db80210bde1f142cd802d001216a4b8e97070d8500261fa85bd0466015c502800901ae1aaa016c011000a0dac128826500260edc2f787c5005a0fd42de80571bb100b6008800530320dac21e825104b2099402880fd1c06004c1db81310042097c4f680330bde1f145118aef076a09cc14e802d0dd21b0c98a965d07e646743bf95a508c100b62d480050b360dac0448e030baa5cb43558aeb235a30a2008c00504a20994009825f0bde1f1400883b4804300840c5800506d6166c87b4021800a10f428a4013800a10f41b58a14800b008421e800505c6004c1a28994800b0084009803f000a0084009804b1329001601883f50042099412c8251002600d411481d5042600b400283b505360a5a01ac03107ea1e04010825904be004c449843d0dd22a7c07380a9027203b43d38557117a00d410884e7035240cc019916d03d61f72010c01302ee24340098a9f00260084580402d802e08a440883b500ed0086009817705c600840898071016600b405a402180420442029ca27010d004e0098031077606bc0d882e30b56014c45f96d92b4603cc5124053802606bc171890d01f24b640124013802600c201cc01704a5004e0298001299e026403483bb02460274009811b02b60a6c0fe8039023e06ec0a7800b03fe05b430c81b31082255c12684bf30262f24571812d16e6282451a8dd1009e59740af8435228100e6029800107760274009829b00d2048c3d281270b7a1ddc3338039011a097c12688350b4e166410f81c0811b55f40c393c5299e02649ab8365041608da01cc7a501ae5c6c15d8dd8802701a4091800104020eec04e8053278a533c01c85bd041255f416d8777117e199c0a2895706ca02342d385990d8253542ae8a8f013a288400981950c0d02361b98835153602c4285403980d2000402985b502461e94baf83bb278a533c04c808d08da00e462c86bf017a0aa445f403982460804baf93c5299e1b8c64787750d12199c2d386c10d1a00e44ef809509a100e63ba80ff0071014e000806900620eec091975f028602b406a895700a6133426e8dd90b4e0232029c0ad01aa5b6498185bd2e92014cc4185a6815b08e41dd93030132607c15380530b79010603481848063021c1c280310236010403480ad0002005c0c283b50452070c092823908fd02b608d822b035e04ec0cb80ab823a094a040c017000501061c280310082046c11580ab0d4a1a7452a847f03dd010600b81bf14d100c60188041152a4f140408b830d8e5a5403481a3070a06146f083970b4e54246f1809189ba0ed2040c0010b724c0c29c82092afa5d0c6ae4041870a5a540d24031870a00c42dc85ad0a72000454a84df0ee603c41ae846f014e29a40ec8db880630e145c186c70062029c533890d05c62a540d480412a12138c6f1803b01221374089807101660ed450a4041870a0e5c13a808080630e1401882e314d100c6056804117061b1c54a81a90062378c0ca9508815b10f40568a9505c6063a056c041087a06a46f18fa503b2063a020c38508da0104055c1e302de0ed2020c38514d2012c2d58385152a00fc6dc84e30076137404080de807f10f41a24031835216fc2de8de30a36441c0ec82030b45004e009838500620422009c035070a004c0d490fd006300d40d480010f0202b403483bb024644c48a5915b028200c40a1829a806308440d486ad1036185c485891501a2139c40187ff007e05fc58c8031074a597201fc041007e066201ac03502be05ec2db8163002e02741cb85b901ea2f440e58bba806b058c0bd85b70b7231dc6488ba32606005c112804f0d5a00d460080ab193a179c00485131945072e9818b9304d62c2a07ac0f5067905ee0bd874d03960b5c40893508397329491492a917f905ee5d192b917bd050e11c822902f6050c0e541f583ea169a08bc3152b5a5e42058c6ef022d014e37780b08023014c00840e181c2004202dc05b0021092613780108287050c00840a38dde028a122c4a70021090e24380108303060400841c18382004206cc0d9002106fe0df8010826f04dc008403d807a004200bc017002103de07b8010806f00dc00841f383e6004211bd8b9002106260c48010809b01340084235862e0042119c6ef05b908c639b801084430884008422f859a0042115c2cb002105260a48010845330d400840658dde0192113c4bb0021002e0058010843f1a5400842178966004210ac4110021084e114801083b31bbc0ec4003800600420ffc1ff0021083631e8010841717dc00842098dde30ba102c6ef1b11080e3778a4683eb18a400841ef90a600420f6c6ef1461016602c801083cf4d9400841e3b17e004200ac0150021076ebf1801083ab171c00841d38dde14420e8c42b0021072ebe68010838708bc00841bbb1a200420d6c3e70021069ec8e801083430b1c008419fa7ae00420cbc8eb002105ee277801082df1254008416dafca00420add7570021056683a801082af1bbcad741558dde12aa0a7c98f00210536476801082774cdc00841338dde19ea093c6650021049636f8010823f1b74008411d8db6004208dc6bb0021046635c8010820f1bbc3764105857a0042081c4fd0021) (q (ReplayFast.packedGroup 6 0x1cb406384d30b722814a0592fd2afa22fc05b82a300b1015601c8017018a001406385b907ea01d402a816309be06a415191b70132533c5b08059040e090202ac0c507ea166c02a800f1c06293a02ac017018a60642cd800502c2134c2dc8099299e4f142128055076206d40998aa480ab03142dc800507ea01d4ba7820e809f16e42d385b7002e031403580c7009e058c35693032a221d3cc518a36809f005c062806b018e138c10281f10ad2144c661874b1d5e24446438054807f00fc0084047904e05d4558403f808600fc01783bf00ae011c60c8201047a013a02bc03f1e3d011e06d8092808700bc1dd8083007f00bc1df83ad018a0de401f81af0bae06c40e887a5055616ac08385ef0d82009201fc02f007e018cca38379077601fc2cd81671a12036c484403fa78a533c01f802f06f20eec1df807f075a0314bd2809f03be1d5435f83330b36633420c87a50f4218143bb85bd0bde130c5d6403faf4a00bc1bc83bb00fe00fc2cd81e52e06342201fc1bd005600bc1bc8377077e533c9e2803f319a106406d8dab0a56098c3d2859b2e36601c032821e807f00bc1dd8134805f004401f802f00520f42017cc23008e4b8401780c31232166c021405182460142023c04725c216a402b80992ee60dea02bcc230052019a023c02901f500be014839725c20e5c034812f005e01a4023839700ae454c061405780d225da023c04700d204bc1cb85a900ae0292023c39700d216a42d5804680d30e5c008803f822a00fa02bc0572afa32c42d583f52c95015eb64864b0b560b8c05c4047814a03a455c82e30b3e5064a158261110e0f443c987990c35011655280ce80471764171806900460114c4480890033097c1b89819000a00641db8322808b5df417196b50bb21c82011c5d50bb20b8c0228057004625043d2810b06ae0f74519800e8047176402280570b3e008c07840458bb2011c2ec804480d3176401480470bb25df427940578052011a022c2e3001e00f60088e02804b0114008803d0ba6175c2ec80250f4a0f2455240258bb2175c2e98025319a5e940c1961908a2086a022c025319a5e9401e85d30bae17640c18099303201141fe402580d2015c2e985d9004901a601e85d30bb20264012804588a22a92012c0290476021c01d80450049015e32997fd19e500f601e85d90ba60094ba5809903dd00f62eb85d90ba65e94c66822b01ee00f40c140559b1a303a028c07b030901360be8268802f16b400b83f5018a01342cd859f00a2015402b83b1018a004a02bc04d0b6e478c115859b0b720f44ba78d6480ab00140b0800300aa1dcc0e7980d04f1013602b804d018a005c00183b100250136026818480af16dcb168057153e0efc45f4057845616e4040957d077e015c14398a080b3624487a915b2afa06447ff40578792090a028c5b7002e162a027c38307760e02025c3bf07760072020c0c300fe132201fc029030900e600b8389018a001201ac2ff1ba61b0404a403380e204a400640118066004411e8029025e01fc1648247007100460198001005200cc11e82e3002200fc08d81e70b4200d403c98cd0292128201ac029047a079c01984c92be2068447a80352b5100fe0088029006608f401f8919328e132201fc2e3149e342403c80db319a5c0c3608a8b02ae2a92008c0110b520b8c0148033047a0e04397873531822a7c32e8de080230b8c019812f005208f421e97a700b2295401f887300222a9201fc12f0b5650e201cc067030a02640608a14806b040c36140339e3e166c1c98033149e0e4c01980f1301a3c7a019cf1f02ca08f41c9933b077e20744a64031811208f41278e03000a606421b4029872a00a2016d5a31c060f62014c3910009008604d81730141004e002822b072a046c9e294cf002600846fd8039063a077412280ab09050086009800504560e5408d8c15299e07dc9e281a302c2079c0a68a53045a08fc0ee868d0042134c07189df036e4d5c03e8039088a0c84014981905a61cd439d802d02b206241cb8679036a0bd4203808502c600c40278033044631fc09b8c728067068c36b80af096e2224406819d012e05c40ba8f5a8063057c1b688591176202c2e2808b033900b61da829b12aa2f241c5804e804300141ca822b14a6076a009c00504560e540a5824926ae082a004c11b04560e540d380f1034208bc10686c2800b0024034801300420eec002802d00720002016c005001200840a140058012008401693c5299e106400983bb000a651c09a402d8026002401093c5299e01a40029819073200b401883b50f4a16dc2dc80552f7a1d54bd08c588063002400983bb010e004c0048021076201a401687a50c6e0eec9e28099072e0014c0c8a95170608e419c89211162584401d8adb09ba620c0288bed084e04842de402d800200860108c3b002500860048013000a0e6401081cd01320eec0d781b10472065c01698cd2e061b042ec8a8b2ef22a92016d54304ce62f403940218012026400280090b4a633400380130b3a651c1cc83bb035e08e40cb8011021d004e002859b0012001400981cd0b5202fa009c009278a533c00980cb0199004e0028009002605ac21e8d648027004c00285a10012048c9e2994730325d141fe819280270104004c009000a004c053891901e1004e0028e030b360024527401194a6) (ReplayFast.packedGroup 5 0x37845128385087a014a007c001001b0b8c026803f000a05840d781170049001e00085d90002001c011804c8003009c1fa800f00020034062800500964f141d8802d0b7255f41048ac10b364a52007c00d018a00140b0800103ae000404c800d004e006c01980ed0b725d3c007401b810e00342dc838b0036009c00680c502c634a448a88bb0002068c51e8c728037009c0b18d29122a22ec00081a309be1722007c1f9003d003601383f5000200fc0028099299e4f14006820903a6024400d400d804e000401f800f001a0264a6793c5003a04ac00280451aca0404c7183b4803b009c000803f001e003404381630132533c9e281ab008a4a54080813309c600ec22786bd00624c9a007c03f000a05840a3801c801b000401f859b004e021c002809900660ed400698e300410036000859b001e021c9e28035041200348ab8173210900d6000803f012100ce0c28821117d003e0138087000200fc00280992d6a350c1038841117e038c1da804731c607b2000c02707ea03c40008161001e051c2cd81c6801f00cc007802707e900ce01383f5009a009c01e8a4e804f00a401380f1004e00cc1aa890d1232071a013c0330296533c01f8005007200d4086802703f654743ba815c8073052c99c8773085900d60198207013200fc01a83b51a8601ccaa14033819204540c280c9007e001408a831d03ba0c8439a816100664f1404f8423135e028c0f481c500b900d608a8184806716dc01c40218132533c9e281d30202209c568804702e606442d78d431ec900360068099005a134c9e2803f000a00841dd85bd0066081c6a1803480670efc01f800509ba027a010c00d0042166c1fa803300dd008608a800d2b0a00fc0028161278a533c0698467005a134c2de859b037600cc02f84e9101e06cc09680210432547445f87a501460c8c997843d30cd008608a8781007e001404c92d530ae1374176829b043a37bc01084cf099a0dd435e8154804317f44aa802105650036016804f001a00fc0b1951700090036016804f007e0014a8b84d3005a16d401f800d072e0ed402884df027a06e40248d0680a304640cf400d807e00140278051278a166c0c28161028e0efc006807c80a300fc002951707e9013e0918153278a00fc002805103d20ed2016c5b7009e16e406280550e5a1ccc2cf859700ae018c033802d0f8a0162033c4d3009e01542cb84672eaa134c02780550b2e14843968733002e031c02b81630f3a01946a1873b00c60314add832500090196251844f2e35018e0b18017018e02741db975e80b3119c3608300805b09e453396550059015e00b84df00aa148c2cb859f0e66))) (q (ReplayFast.packedGroup 4 0x594c35780cf00560392004c5cf0012001c000822b0992060400840098002001411880010031001e000800b000e003400480071e3e000400580170b520b8c2ec958504520ed45f4400d8002002c0e8800c800f002c00382e3132a002c00280430021002e005800d0002003c78f801280170034000811b00160494082802903ce00540e4400d800e00a409f400b80160034352869f000208d400dc2310009002e00386a50d3e000411a800a801f00fc002400d80021a7c0038011000a002c0d6800280170014508869f0002002c0f980dc80171a94000816f0025001e006801b2d6a2ae40078001003a001c005897303ea02ea005c00f0002007400581190b4d001e0078001003606fc003801d003e0a4414f8299042a169a00fc001006e0ed200ed6b5153e006e01f800f029605e40c696b5000222fc00b8001076a01442d3400f8002003c0a5809903c207bcba5401980120012007d6b504d1001e00b80018002001c171800f00361b0c00e8a4f3112022421e801901d50076000800700361b0cb80800e8037003cbd2800f003a633436080db0112006c0008007007e06bc04c8029000a60642228437142216b454583bf082e0d0414d87ea803b000400782e3000e00fc04c9819154a0194012401b80020734007c0010b520b8c0269585001e) (q (ReplayFast.packedGroup 2 0x22404798190b42166c86180010456005c684808715f2085c01d84791aca089c11083b4800b001cc0c85a10b360004115800502d203bc036844502a2078406795bb01c2066a001c0090002000c00d800b8022000408d8007005e0dc406c837906ee0024020822b00c2016c8a982130b3e0b6c38885e50c5e) (ReplayFast.packedGroup 0 0x2000c062800a800700fc000c001002e000c0148007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39552 : (runProg 6 (evenMask 217) (s39552,get4 s39552 0) p39552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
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
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h46 h62 h64 h78 h86 h91 h96 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s39552 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3458,(R (R (R Z7033 u46 46) u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z970,Z4394,Z7599,Z970⟩,⟨(R Z1762 u106 106),(R Z5426 u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2600,(R Z6218 u46 46),Z2600,Z2600⟩⟩,⟨⟨(R u1 Z180 1),Z3682,(R (R Z7157 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1153,(R Z4574 u106 106),(R (R Z7811 u64 64) u128 128),Z1153⟩,⟨(R Z1948 u46 46),Z5541,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2722 53),(R (R Z6530 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z440,Z3861,Z7297,Z440⟩,⟨Z1312,Z4725,Z1312,Z1312⟩,⟨Z2072,(R Z5711 u106 106),Z2072,Z2072⟩,⟨Z2897,(R Z6775 u46 46),Z2897,Z2897⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),(R Z4274 u106 106),(R (R Z7433 u64 64) u128 128),(R (R u14 Z676 14) u46 46)⟩,⟨(R Z1498 u125 125),Z5304,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2274,Z5849,Z2274,Z2274⟩,⟨Z3052,Z6917,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3521,(R (R Z7067 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u68 Z1010 68),Z4420,(R (R Z7659 u64 64) u128 128),(R u68 Z1010 68)⟩,⟨Z1805,(R Z5458 u91 91),Z1805,Z1805⟩,⟨Z2647,Z6294,Z2647,Z2647⟩⟩,⟨⟨(R u86 Z264 86),Z3719,Z7183,(R u86 Z264 86)⟩,⟨Z1176,Z4602,Z1176,Z1176⟩,⟨Z1971,Z5568,Z1971,Z1971⟩,⟨(R u117 Z2747 117),(R Z6638 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z523,Z3884,Z7336,Z523⟩,⟨Z1337,(R Z5217 u91 91),Z1337,Z1337⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5743,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2926 57),(R (R Z6828 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z4301,Z7463,(R (R u15 Z731 15) u47 47)⟩,⟨Z1568,(R Z5330 u106 106),Z1568,Z1568⟩,⟨(R u111 (R u109 Z2336 109) 111),Z5970,(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨(R Z3101 u128 128),Z6937,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3572,Z7095,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1062 117),Z4511,Z7712,(R u117 Z1062 117)⟩,⟨(R u4 Z1837 4),(R Z5480 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2672,Z6362,Z2672,Z2672⟩⟩,⟨⟨(R u4 Z339 4),Z3776,Z7221,(R u4 Z339 4)⟩,⟨(R u96 Z1216 96),Z4661,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2010,Z5658,Z2010,Z2010⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z6710 u64 64) u128 128),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4210,Z7363,(R u4 Z566 4)⟩,⟨Z1394,Z5251,Z1394,Z1394⟩,⟨(R Z2210 u47 47),(R Z5773 u106 106),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u62 (R u57 Z2947 57) 62),(R Z6870 u46 46),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4329 u91 91) u106 106),Z7491,(R u65 Z845 65)⟩,⟨(R u96 Z1640 96),Z5370,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2472,Z6054,Z2472,Z2472⟩,⟨(R u111 Z3254 111),(R Z6967 u46 46),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3632,Z7128,(R u68 Z160 68)⟩,⟨(R u86 Z1120 86),Z4549,Z7777,(R u86 Z1120 86)⟩,⟨(R Z1893 u45 45),Z5521,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2700,Z6442,Z2700,Z2700⟩⟩,⟨⟨(R u68 Z377 68),Z3823,(R (R Z7264 u64 64) u128 128),(R u68 Z377 68)⟩,⟨(R u121 Z1268 121),Z4690,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2039,Z5679,Z2039,Z2039⟩,⟨(R u117 Z2843 117),Z6738,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u14 Z605 14),Z4241,(R (R Z7397 u64 64) u128 128),(R u14 Z605 14)⟩,⟨Z1447,(R Z5276 u106 106),Z1447,Z1447⟩,⟨(R u111 Z2233 111),Z5803,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 Z3001 57),(R Z6897 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z917,(R Z4359 u91 91),Z7550,Z917⟩,⟨(R u65 Z1694 65),Z5403,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2498,Z6146,Z2498,Z2498⟩,⟨Z3355,Z6999,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3464,Z7042,(R u1 Z13 1)⟩,⟨(R u4 Z980 4),Z4398,(R (R Z7617 u64 64) u128 128),(R u4 Z980 4)⟩,⟨Z1770,(R Z5443 u91 91),Z1770,Z1770⟩,⟨Z2607,Z6238,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z206 65),Z3688,(R (R Z7166 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1157,(R Z4579 u106 106),(R Z7823 u46 46),Z1157⟩,⟨Z1954,(R Z5546 u106 106),Z1954,Z1954⟩,⟨(R u53 Z2728 53),Z6550,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z469,Z3868,Z7302,Z469⟩,⟨Z1317,(R Z5198 u106 106),Z1317,Z1317⟩,⟨Z2078,(R Z5716 u106 106),Z2078,Z2078⟩,⟨(R Z2907 u128 128),Z6784,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u15 Z708 15),Z4286,(R (R Z7443 u64 64) u128 128),(R u15 Z708 15)⟩,⟨(R u62 Z1507 62),Z5311,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2287,Z5856,Z2287,Z2287⟩,⟨(R Z3075 u64 64),Z6922,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3540,Z7072,(R u65 Z32 65)⟩,⟨(R u68 Z1016 68),Z4480,(R (R Z7677 u64 64) u128 128),(R u68 Z1016 68)⟩,⟨Z1815,(R (R Z5464 u91 91) u106 106),Z1815,Z1815⟩,⟨Z2658,Z6310,Z2658,Z2658⟩⟩,⟨⟨(R u15 Z289 15),Z3725,Z7191,(R u15 Z289 15)⟩,⟨Z1180,Z4608,Z1180,Z1180⟩,⟨Z1975,Z5573,Z1975,Z1975⟩,⟨Z2753,(R Z6658 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z3930,Z7343,(R (R Z544 u79 79) u91 91)⟩,⟨Z1343,Z5223,Z1343,Z1343⟩,⟨Z2151,Z5749,Z2151,Z2151⟩,⟨(R u121 Z2930 121),(R (R Z6838 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z4309,Z7469,(R u15 (R u14 Z762 14) 15)⟩,⟨(R u15 Z1572 15),Z5337,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u111 (R u109 Z2428 109) 111),Z5990,(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R Z6942 u46 46),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3579,Z7100,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1103 86),Z4526,(R (R (R Z7729 u46 46) u64 64) u128 128),(R u86 Z1103 86)⟩,⟨(R u68 Z1853 68),(R Z5491 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2677,Z6378,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z346 4),Z3784,Z7236,(R u4 Z346 4)⟩,⟨(R u96 (R u86 Z1222 86) 96),Z4670,(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨(R u111 Z2018 111),(R Z5663 u106 106),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u53 Z2809 53),Z6718,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4217,Z7368,(R u68 Z581 68)⟩,⟨(R Z1415 u32 32),Z5257,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2215 u47 47),(R Z5778 u106 106),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u62 (R u57 Z2951 57) 62),(R Z6879 u46 46),(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨Z864,(R Z4344 u91 91),(R Z7508 u46 46),Z864⟩,⟨(R u96 Z1649 96),(R Z5376 u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z6098 u64 64) u128 128),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3317,Z6973,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3642,Z7135,(R u68 Z164 68)⟩,⟨(R u86 Z1124 86),(R Z4554 u106 106),(R (R Z7786 u64 64) u128 128),(R u86 Z1124 86)⟩,⟨(R u117 Z1907 117),Z5526,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2705,Z6462,Z2705,Z2705⟩⟩,⟨⟨(R u1 Z389 1),Z3829,(R Z7274 u46 46),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),Z4696,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2050,Z5690,Z2050,Z2050⟩,⟨(R u117 Z2847 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4252,Z7402,(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1471 u61 61),Z5282,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2243,Z5810,Z2243,Z2243⟩,⟨(R u57 Z3011 57),Z6902,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z930,(R Z4368 u91 91),Z7567,Z930⟩,⟨Z1712,Z5408,Z1712,Z1712⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6165 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3375,(R Z7005 u46 46),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R (R Z7052 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u4 Z987 4),Z4406,(R (R Z7632 u64 64) u128 128),(R u4 Z987 4)⟩,⟨Z1779,(R Z5448 u91 91),Z1779,Z1779⟩,⟨Z2611,Z6254,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z213 65),Z3697,Z7173,(R u65 Z213 65)⟩,⟨Z1163,(R Z4587 u106 106),(R (R Z7836 u64 64) u128 128),Z1163⟩,⟨Z1961,Z5552,Z1961,Z1961⟩,⟨(R (R u53 Z2736 53) u61 61),Z6594,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3876,Z7311,(R (R Z491 u78 78) u106 106)⟩,⟨Z1327,Z5207,Z1327,Z1327⟩,⟨Z2082,Z5732,Z2082,Z2082⟩,⟨(R Z2911 u128 128),Z6798,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u15 Z716 15),Z4291,(R Z7449 u46 46),(R u15 Z716 15)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R Z5318 u91 91),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R Z2292 u106 106),Z5863,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3087,Z6926,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3547,(R Z7078 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1038 53),Z4493,(R (R Z7687 u64 64) u128 128),(R u53 Z1038 53)⟩,⟨(R u4 Z1822 4),(R (R Z5469 u91 91) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2662,Z6326,Z2662,Z2662⟩⟩,⟨⟨Z304,Z3756,Z7196,Z304⟩,⟨Z1192,Z4619,Z1192,Z1192⟩,⟨Z1990,Z5578,Z1990,Z1990⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z6674 u46 46),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u4 Z551 4),Z3970,(R (R Z7352 u64 64) u128 128),(R u4 Z551 4)⟩,⟨Z1349,Z5228,Z1349,Z1349⟩,⟨Z2160,(R Z5756 u106 106),Z2160,Z2160⟩,⟨(R u121 Z2936 121),(R (R Z6847 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4313 u91 91),(R Z7475 u46 46),(R u96 Z804 96)⟩,⟨(R u96 Z1588 96),Z5354,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u111 Z2433 111),Z6010,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),Z6953,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3589,(R Z7114 u46 46),(R u4 Z149 4)⟩,⟨(R u86 Z1110 86),Z4532,(R Z7744 u46 46),(R u86 Z1110 86)⟩,⟨(R u68 Z1860 68),(R Z5496 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2681,Z6402,Z2681,Z2681⟩⟩,⟨⟨(R u4 Z353 4),Z3791,(R (R Z7247 u64 64) u128 128),(R u4 Z353 4)⟩,⟨(R u96 Z1228 96),Z4674,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2026,(R Z5668 u106 106),Z2026,Z2026⟩,⟨(R u53 Z2819 53),Z6725,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z589 68),Z4229,(R Z7379 u46 46),(R u68 Z589 68)⟩,⟨(R u96 Z1431 96),Z5262,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u111 Z2221 111),(R Z5783 u106 106),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z2955 57),Z6885,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z890 u22 22),(R Z4350 u91 91),(R Z7518 u46 46),(R Z890 u22 22)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5383,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u111 Z2482 111),Z6114,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3333,Z6980,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3649,(R Z7141 u46 46),(R u68 Z168 68)⟩,⟨(R u86 Z1128 86),(R Z4564 u106 106),(R Z7792 u46 46),(R u86 Z1128 86)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5531,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2710,(R Z6478 u46 46),Z2710,Z2710⟩⟩,⟨⟨(R u65 Z421 65),Z3837,(R (R Z7282 u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1291,Z4706,Z1291,Z1291⟩,⟨Z2057,Z5695,Z2057,Z2057⟩,⟨Z2869,(R (R Z6763 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u14 Z657 14),Z4258,Z7413,(R u14 Z657 14)⟩,⟨Z1476,Z5294,Z1476,Z1476⟩,⟨Z2250,Z5838,Z2250,Z2250⟩,⟨(R u57 Z3015 57),Z6907,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z940,Z4378,(R (R Z7577 u64 64) u128 128),Z940⟩,⟨Z1729,Z5414,Z1729,Z1729⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6178,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3417,(R Z7012 u46 46),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3501,Z7058,(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),Z4412,(R (R Z7642 u64 64) u128 128),(R u68 Z1002 68)⟩,⟨Z1790,(R Z5453 u91 91),Z1790,Z1790⟩,⟨Z2635,Z6274,Z2635,Z2635⟩⟩,⟨⟨Z225,Z3712,Z7179,Z225⟩,⟨Z1169,Z4596,(R Z7844 u46 46),Z1169⟩,⟨Z1967,Z5556,Z1967,Z1967⟩,⟨(R u117 Z2741 117),Z6622,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u15 Z500 15),Z3880,Z7323,(R u15 Z500 15)⟩,⟨Z1331,(R (R Z5212 u91 91) u106 106),Z1331,Z1331⟩,⟨(R Z2105 u45 45),Z5737,(R Z2105 u45 45),(R Z2105 u45 45)⟩,⟨(R u57 Z2918 57),(R Z6814 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R u15 Z727 15) u47 47),Z4297,(R Z7457 u46 46),(R (R u15 Z727 15) u47 47)⟩,⟨Z1564,(R Z5324 u91 91),Z1564,Z1564⟩,⟨(R u111 (R u109 Z2323 109) 111),Z5954,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨Z3094,Z6933,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3564,Z7086,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z4500,Z7699,(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u4 Z1831 4),(R Z5475 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2667,(R (R Z6346 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R Z332 u79 79),Z3761,Z7202,(R Z332 u79 79)⟩,⟨(R u96 (R u86 Z1210 86) 96),Z4653,(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R Z2003 u47 47),Z5585,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2782 117),(R Z6694 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4196 u91 91),Z7357,(R u4 Z560 4)⟩,⟨Z1362,Z5234,Z1362,Z1362⟩,⟨Z2191,(R Z5768 u106 106),Z2191,Z2191⟩,⟨(R u121 Z2943 121),(R (R Z6855 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4324 u91 91),(R Z7484 u46 46),(R u1 Z817 1)⟩,⟨(R u96 Z1634 96),Z5362,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u111 (R u109 Z2441 109) 111),Z6030,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6962,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3595,Z7122,(R u4 Z153 4)⟩,⟨(R u86 Z1116 86),Z4538,(R Z7759 u46 46),(R u86 Z1116 86)⟩,⟨Z1871,(R Z5502 u91 91),Z1871,Z1871⟩,⟨Z2694,Z6418,Z2694,Z2694⟩⟩,⟨⟨(R u68 Z367 68),Z3799,Z7259,(R u68 Z367 68)⟩,⟨(R u57 Z1248 57),Z4680,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2033,Z5674,Z2033,Z2033⟩,⟨(R u117 Z2833 117),Z6732,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z599,Z4237,(R Z7388 u46 46),Z599⟩,⟨Z1436,(R Z5270 u106 106),Z1436,Z1436⟩,⟨Z2225,Z5797,Z2225,Z2225⟩,⟨(R u121 Z2981 121),Z6890,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u86 Z901 86),(R Z4355 u91 91),(R (R Z7530 u64 64) u128 128),(R u86 Z901 86)⟩,⟨(R u1 Z1663 1),Z5398,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2489 111),Z6130,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3341,Z6990,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3674,(R (R Z7151 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1137,(R Z4568 u106 106),(R Z7799 u46 46),Z1137⟩,⟨Z1937,Z5536,Z1937,Z1937⟩,⟨Z2716,Z6498,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z428 65),Z3854,(R (R Z7292 u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1302,Z4712,Z1302,Z1302⟩,⟨Z2067,Z5704,Z2067,Z2067⟩,⟨(R Z2883 u64 64),Z6769,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u14 Z664 14),Z4269,Z7424,(R u14 Z664 14)⟩,⟨Z1487,Z5299,Z1487,Z1487⟩,⟨Z2258,Z5843,Z2258,Z2258⟩,⟨(R u121 Z3036 121),Z6911,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z966,Z4385,Z7586,Z966⟩,⟨Z1744,(R (R Z5421 u91 91) u106 106),Z1744,Z1744⟩,⟨Z2582,Z6194,Z2582,Z2582⟩,⟨Z3430,(R Z7023 u46 46),Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3460,(R (R Z7036 u64 64) u128 128),(R u1 Z6 1)⟩,⟨(R u4 Z973 4),Z4395,(R Z7601 u46 46),(R u4 Z973 4)⟩,⟨(R Z1763 u106 106),(R Z5427 u91 91),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2601,Z6226,Z2601,Z2601⟩⟩,⟨⟨(R u1 Z181 1),Z3683,(R Z7159 u46 46),(R u1 Z181 1)⟩,⟨Z1154,(R Z4576 u106 106),(R (R (R Z7814 u46 46) u64 64) u128 128),Z1154⟩,⟨(R Z1949 u46 46),(R Z5542 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2724 53),Z6534,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u14 Z453 14),Z3862,Z7298,(R u14 Z453 14)⟩,⟨Z1313,Z4726,Z1313,Z1313⟩,⟨Z2073,(R Z5712 u106 106),Z2073,Z2073⟩,⟨Z2901,(R (R Z6778 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),(R Z4276 u106 106),Z7435,(R (R u14 Z677 14) u46 46)⟩,⟨(R Z1499 u125 125),Z5306,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2276,Z5851,Z2276,Z2276⟩,⟨Z3072,Z6919,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3536,Z7068,(R u65 Z29 65)⟩,⟨(R u68 Z1012 68),Z4469,(R (R Z7666 u64 64) u128 128),(R u68 Z1012 68)⟩,⟨Z1808,(R Z5460 u91 91),Z1808,Z1808⟩,⟨Z2648,Z6298,Z2648,Z2648⟩⟩,⟨⟨(R u86 Z270 86),Z3721,(R Z7184 u46 46),(R u86 Z270 86)⟩,⟨Z1177,Z4604,Z1177,Z1177⟩,⟨Z1972,Z5569,Z1972,Z1972⟩,⟨(R u117 Z2748 117),Z6646,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z3885,Z7337,(R (R Z540 u79 79) u91 91)⟩,⟨Z1338,(R Z5218 u91 91),Z1338,Z1338⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5744,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2927 57),Z6829,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z758,Z4302,(R Z7464 u46 46),Z758⟩,⟨(R u15 Z1569 15),Z5333,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R (R u109 Z2346 109) u125 125),Z5974,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3102,Z6938,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3574,Z7096,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1064 117),Z4512,(R (R Z7717 u64 64) u128 128),(R u117 Z1064 117)⟩,⟨(R u4 Z1838 4),(R Z5488 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2673,Z6366,Z2673,Z2673⟩⟩,⟨⟨(R u4 Z340 4),Z3778,Z7225,(R u4 Z340 4)⟩,⟨(R u96 Z1217 96),Z4662,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u111 Z2011 111),Z5659,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨Z2806,Z6713,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z574 68),(R Z4213 u106 106),Z7364,(R u68 Z574 68)⟩,⟨Z1398,Z5252,Z1398,Z1398⟩,⟨(R Z2212 u47 47),(R Z5774 u106 106),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2948 57),(R (R Z6873 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4330 u91 91) u106 106),Z7495,(R u65 Z849 65)⟩,⟨(R u96 Z1643 96),Z5372,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6062,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R u111 Z3256 111),Z6969,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3633,Z7131,(R u68 Z161 68)⟩,⟨(R u86 Z1121 86),Z4550,(R Z7778 u46 46),(R u86 Z1121 86)⟩,⟨(R u117 Z1900 117),(R Z5522 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2701,(R (R Z6446 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨(R u68 Z378 68),Z3826,(R Z7268 u46 46),(R u68 Z378 68)⟩,⟨(R u121 Z1270 121),Z4692,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2044,Z5687,Z2044,Z2044⟩,⟨(R u117 Z2844 117),Z6739,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u14 Z607 14),Z4242,Z7398,(R u14 Z607 14)⟩,⟨Z1450,Z5278,Z1450,Z1450⟩,⟨(R u111 Z2234 111),Z5804,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u57 Z3002 57),Z6899,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z922,(R Z4365 u91 91),(R (R Z7560 u64 64) u128 128),Z922⟩,⟨(R u65 Z1698 65),Z5404,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2506 u128 128),Z6150,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3357,(R (R Z7000 u64 64) u128 128),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3465,Z7044,(R u1 Z15 1)⟩,⟨(R u4 Z982 4),Z4400,(R (R Z7622 u64 64) u128 128),(R u4 Z982 4)⟩,⟨Z1771,(R (R Z5444 u91 91) u106 106),Z1771,Z1771⟩,⟨Z2608,Z6242,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z207 65),Z3691,(R Z7168 u46 46),(R u65 Z207 65)⟩,⟨Z1158,(R Z4580 u106 106),(R (R Z7826 u64 64) u128 128),Z1158⟩,⟨Z1955,(R Z5547 u106 106),Z1955,Z1955⟩,⟨(R u53 Z2729 53),Z6562,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3873,(R Z7303 u46 46),(R Z487 u78 78)⟩,⟨Z1320,Z5201,Z1320,Z1320⟩,⟨Z2079,Z5718,Z2079,Z2079⟩,⟨Z2908,Z6788,Z2908,Z2908⟩⟩,⟨⟨(R u15 Z710 15),Z4288,Z7444,(R u15 Z710 15)⟩,⟨(R u62 (R u14 Z1510 14) 62),(R Z5313 u91 91),(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨(R Z2289 u106 106),Z5857,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3076,Z6923,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3543,Z7073,(R u65 Z33 65)⟩,⟨Z1018,Z4488,(R Z7678 u46 46),Z1018⟩,⟨Z1816,(R (R Z5466 u91 91) u106 106),Z1816,Z1816⟩,⟨Z2659,Z6314,Z2659,Z2659⟩⟩,⟨⟨(R u15 Z290 15),Z3727,Z7192,(R u15 Z290 15)⟩,⟨Z1181,Z4609,Z1181,Z1181⟩,⟨Z1976,Z5574,Z1976,Z1976⟩,⟨(R u53 Z2754 53),Z6666,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z3934 u106 106),Z7344,(R (R Z545 u79 79) u91 91)⟩,⟨Z1344,Z5224,Z1344,Z1344⟩,⟨(R Z2157 u46 46),Z5751,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2932 121),Z6839,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z765 15),Z4310,(R Z7470 u46 46),(R u15 Z765 15)⟩,⟨(R u15 Z1573 15),Z5339,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u111 (R u109 Z2429 109) 111),Z5994,(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z6945 u64 64) u128 128),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3583,Z7107,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1105 86),Z4528,(R (R Z7732 u64 64) u128 128),(R u86 Z1105 86)⟩,⟨(R u68 Z1854 68),(R Z5493 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2678,Z6382,Z2678,Z2678⟩⟩,⟨⟨(R u4 Z347 4),Z3786,(R (R Z7237 u64 64) u128 128),(R u4 Z347 4)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z4671,(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨(R u111 Z2020 111),(R Z5665 u106 106),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u53 Z2810 53),Z6719,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z583 68),Z4218,(R (R Z7369 u64 64) u128 128),(R u68 Z583 68)⟩,⟨Z1418,(R Z5258 u106 106),Z1418,Z1418⟩,⟨(R u111 Z2216 111),(R Z5779 u106 106),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u62 (R u57 Z2952 57) 62),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨Z873,(R Z4345 u91 91),Z7510,Z873⟩,⟨(R u96 Z1653 96),(R Z5378 u106 106),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6102,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3321,Z6975,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3644,(R (R Z7136 u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R u86 Z1125 86),(R Z4556 u106 106),(R Z7787 u46 46),(R u86 Z1125 86)⟩,⟨(R u117 Z1909 117),Z5527,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2706,Z6466,Z2706,Z2706⟩⟩,⟨⟨(R u1 Z392 1),Z3830,Z7276,(R u1 Z392 1)⟩,⟨(R Z1282 u91 91),Z4697,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2052,Z5692,Z2052,Z2052⟩,⟨(R u117 Z2848 117),Z6755,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4253 u91 91),Z7404,(R u14 Z653 14)⟩,⟨(R Z1472 u61 61),Z5284,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2245,Z5811,Z2245,Z2245⟩,⟨(R u57 Z3012 57),Z6904,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z932,Z4373,Z7568,Z932⟩,⟨Z1723,Z5409,Z1723,Z1723⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6166 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3382,Z7007,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,Z7053,(R u65 Z21 65)⟩,⟨(R u4 Z989 4),Z4408,Z7633,(R u4 Z989 4)⟩,⟨Z1782,(R Z5449 u91 91),Z1782,Z1782⟩,⟨Z2613,Z6258,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z214 65),Z3707,Z7176,(R u65 Z214 65)⟩,⟨Z1164,(R Z4588 u106 106),(R Z7838 u46 46),Z1164⟩,⟨Z1963,Z5553,Z1963,Z1963⟩,⟨(R u117 Z2737 117),(R (R Z6598 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3877,Z7320,(R (R Z492 u78 78) u106 106)⟩,⟨Z1328,(R Z5208 u91 91),Z1328,Z1328⟩,⟨(R u57 Z2086 57),Z5733,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2914 57),(R Z6802 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z717 15),Z4293,(R (R Z7452 u64 64) u128 128),(R u15 Z717 15)⟩,⟨(R u86 Z1531 86),(R Z5320 u91 91),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2293,Z5865,Z2293,Z2293⟩,⟨Z3088,Z6927,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3548,(R (R Z7081 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1039 53),Z4494,Z7688,(R u53 Z1039 53)⟩,⟨(R u4 Z1825 4),(R (R Z5470 u91 91) u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2663,Z6330,Z2663,Z2663⟩⟩,⟨⟨(R Z328 u79 79),Z3758,Z7197,(R Z328 u79 79)⟩,⟨(R (R Z1203 u22 22) u32 32),Z4620,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R Z1998 u47 47),Z5580,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2759 53),Z6682,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4190,Z7353,(R u4 Z554 4)⟩,⟨Z1352,Z5229,Z1352,Z1352⟩,⟨(R Z2161 u46 46),(R Z5757 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2937 121),Z6850,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4314 u91 91),(R (R Z7478 u64 64) u128 128),(R (R Z806 u78 78) u79 79)⟩,⟨Z1594,Z5356,Z1594,Z1594⟩,⟨(R u111 Z2435 111),(R Z6014 u46 46),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨(R (R u62 (R Z3184 u46 46) 62) u64 64),Z6957,(R (R u62 (R Z3184 u46 46) 62) u64 64),(R (R u62 (R Z3184 u46 46) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3591,(R (R Z7117 u64 64) u128 128),(R u4 Z150 4)⟩,⟨(R u86 Z1113 86),Z4533,(R (R Z7747 u64 64) u128 128),(R u86 Z1113 86)⟩,⟨(R u68 Z1862 68),(R Z5498 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2689,Z6406,Z2689,Z2689⟩⟩,⟨⟨(R u68 Z361 68),Z3792,Z7248,(R u68 Z361 68)⟩,⟨Z1235,Z4676,Z1235,Z1235⟩,⟨Z2030,(R Z5669 u106 106),Z2030,Z2030⟩,⟨(R u53 Z2820 53),Z6726,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z590 68),Z4230,(R (R Z7382 u64 64) u128 128),(R u68 Z590 68)⟩,⟨(R u96 Z1432 96),Z5264,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u111 Z2222 111),(R Z5785 u106 106),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z2956 57),Z6886,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u86 Z891 86),(R Z4352 u91 91),Z7520,(R u86 Z891 86)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5386,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u111 Z2484 111),Z6118,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3335,(R (R Z6981 u64 64) u128 128),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3651,(R (R Z7144 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1129,(R Z4565 u106 106),(R (R (R Z7793 u46 46) u64 64) u128 128),Z1129⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5532 u106 106),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2713,Z6486,Z2713,Z2713⟩⟩,⟨⟨(R u65 Z422 65),Z3839,(R Z7283 u46 46),(R u65 Z422 65)⟩,⟨Z1296,Z4707,Z1296,Z1296⟩,⟨Z2059,Z5697,Z2059,Z2059⟩,⟨Z2878,Z6764,Z2878,Z2878⟩⟩,⟨⟨(R u14 Z658 14),Z4265,(R Z7419 u46 46),(R u14 Z658 14)⟩,⟨Z1479,Z5295,Z1479,Z1479⟩,⟨Z2252,Z5839,Z2252,Z2252⟩,⟨(R u121 Z3026 121),Z6908,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z941,Z4380,Z7578,Z941⟩,⟨Z1734,Z5416,Z1734,Z1734⟩,⟨Z2560,Z6182,Z2560,Z2560⟩,⟨Z3418,(R (R Z7015 u64 64) u128 128),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,Z7059,(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),Z4417,(R Z7648 u46 46),(R u68 Z1004 68)⟩,⟨Z1796,(R (R Z5454 u91 91) u106 106),Z1796,Z1796⟩,⟨Z2639,(R Z6278 u46 46),Z2639,Z2639⟩⟩,⟨⟨Z228,Z3713,Z7180,Z228⟩,⟨Z1172,Z4597,(R (R (R Z7845 u46 46) u64 64) u128 128),Z1172⟩,⟨Z1968,Z5558,Z1968,Z1968⟩,⟨(R u117 Z2742 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u15 Z506 15),Z3881,(R (R Z7331 u64 64) u128 128),(R u15 Z506 15)⟩,⟨Z1334,(R Z5213 u91 91),Z1334,Z1334⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5738,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2920 57),Z6819,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z4298,(R (R Z7460 u64 64) u128 128),(R (R u15 Z728 15) u47 47)⟩,⟨(R u15 Z1565 15),(R Z5326 u91 91),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u111 (R u109 Z2325 109) 111),Z5958,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨Z3098,Z6934,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3566,Z7087,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4501,(R Z7701 u46 46),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u4 Z1833 4),(R Z5476 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2668,Z6350,Z2668,Z2668⟩⟩,⟨⟨(R Z333 u79 79),Z3762,(R (R Z7214 u64 64) u128 128),(R Z333 u79 79)⟩,⟨(R u86 Z1211 86),Z4656,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u111 Z2005 111),(R Z5653 u106 106),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4198,(R Z7358 u46 46),(R u4 Z561 4)⟩,⟨Z1363,Z5247,Z1363,Z1363⟩,⟨Z2198,(R Z5769 u106 106),Z2198,Z2198⟩,⟨(R u121 Z2944 121),(R Z6859 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4325 u91 91),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u1 Z819 1)⟩,⟨(R u96 Z1635 96),Z5366,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u111 Z2444 111),Z6034,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z6963,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3596,Z7123,(R u4 Z154 4)⟩,⟨(R u86 Z1117 86),Z4540,(R (R Z7762 u64 64) u128 128),(R u86 Z1117 86)⟩,⟨(R u53 Z1874 53),(R Z5503 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2697,Z6422,Z2697,Z2697⟩⟩,⟨⟨(R u68 Z371 68),Z3801,Z7260,(R u68 Z371 68)⟩,⟨(R u57 Z1250 57),Z4682,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2034,Z5675,Z2034,Z2034⟩,⟨(R u117 Z2834 117),Z6733,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u15 (R u14 Z600 14) 15),Z4238,(R (R Z7391 u64 64) u128 128),(R u15 (R u14 Z600 14) 15)⟩,⟨(R u96 Z1438 96),(R Z5271 u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u111 Z2226 111),Z5798,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R (R Z2998 u106 106) u126 126),Z6891,(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R u86 Z903 86),(R Z4356 u91 91),(R Z7535 u46 46),(R u86 Z903 86)⟩,⟨(R u1 Z1668 1),Z5399,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2491,Z6134,Z2491,Z2491⟩,⟨Z3351,(R (R Z6991 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3675,Z7152,(R u68 Z173 68)⟩,⟨Z1141,(R Z4569 u106 106),(R Z7804 u46 46),Z1141⟩,⟨(R Z1945 u46 46),Z5537,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2717,Z6510,Z2717,Z2717⟩⟩,⟨⟨(R u65 Z430 65),Z3858,Z7294,(R u65 Z430 65)⟩,⟨Z1304,Z4717,Z1304,Z1304⟩,⟨Z2068,Z5706,Z2068,Z2068⟩,⟨(R Z2885 u64 64),Z6770,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u14 Z666 14),Z4270,Z7425,(R u14 Z666 14)⟩,⟨(R Z1495 u125 125),Z5300,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2264,Z5844,Z2264,Z2264⟩,⟨(R u121 Z3037 121),Z6912,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z967 u91 91),Z4386,(R (R Z7587 u64 64) u128 128),(R Z967 u91 91)⟩,⟨Z1750,(R Z5422 u91 91),Z1750,Z1750⟩,⟨Z2585,Z6206,Z2585,Z2585⟩,⟨Z3451,(R (R Z7026 u64 64) u128 128),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3462,Z7037,(R u1 Z7 1)⟩,⟨(R u4 Z976 4),Z4396,(R (R Z7604 u64 64) u128 128),(R u4 Z976 4)⟩,⟨(R Z1764 u106 106),(R Z5428 u91 91),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2602,(R (R Z6230 u64 64) u128 128),Z2602,Z2602⟩⟩,⟨⟨(R u1 Z186 1),Z3684,(R (R Z7162 u64 64) u128 128),(R u1 Z186 1)⟩,⟨Z1155,(R Z4577 u106 106),(R (R Z7817 u64 64) u128 128),Z1155⟩,⟨(R Z1950 u46 46),(R Z5544 u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2725 53),Z6542,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u14 Z459 14),Z3863,Z7299,(R u14 Z459 14)⟩,⟨Z1315,(R Z5193 u91 91),Z1315,Z1315⟩,⟨Z2076,(R Z5713 u106 106),Z2076,Z2076⟩,⟨Z2904,Z6781,Z2904,Z2904⟩⟩,⟨⟨(R u15 Z706 15),Z4277,Z7439,(R u15 Z706 15)⟩,⟨Z1500,Z5307,Z1500,Z1500⟩,⟨Z2278,Z5853,Z2278,Z2278⟩,⟨(R Z3073 u64 64),Z6920,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3538,Z7070,(R u65 Z30 65)⟩,⟨(R u68 Z1013 68),(R Z4473 u106 106),(R (R Z7672 u64 64) u128 128),(R u68 Z1013 68)⟩,⟨Z1813,(R Z5461 u91 91),Z1813,Z1813⟩,⟨Z2649,Z6302,Z2649,Z2649⟩⟩,⟨⟨(R Z276 u78 78),Z3722,(R (R Z7187 u64 64) u128 128),(R Z276 u78 78)⟩,⟨Z1178,Z4605,Z1178,Z1178⟩,⟨Z1973,Z5571,Z1973,Z1973⟩,⟨(R u117 Z2751 117),(R (R Z6650 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z541 u79 79),Z3886,(R Z7339 u46 46),(R Z541 u79 79)⟩,⟨Z1339,(R Z5219 u91 91),Z1339,Z1339⟩,⟨Z2138,Z5746,Z2138,Z2138⟩,⟨(R u57 Z2928 57),Z6830,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z4303,(R (R Z7467 u64 64) u128 128),(R u15 (R u14 Z759 14) 15)⟩,⟨(R u15 Z1570 15),Z5335,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u109 Z2376 109),Z5978,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨(R Z3103 u128 128),Z6940,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3575,Z7098,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4513 u106 106),(R (R Z7722 u64 64) u128 128),(R u117 Z1067 117)⟩,⟨(R u68 Z1848 68),(R Z5489 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2674,Z6370,Z2674,Z2674⟩⟩,⟨⟨(R u4 Z341 4),Z3780,(R (R Z7226 u64 64) u128 128),(R u4 Z341 4)⟩,⟨(R u96 (R u86 Z1219 86) 96),Z4663,(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R u111 Z2012 111),Z5660,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u53 Z2807 53),Z6715,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4214 u106 106),Z7365,(R u68 Z577 68)⟩,⟨Z1403,Z5254,Z1403,Z1403⟩,⟨Z2213,(R Z5775 u106 106),Z2213,Z2213⟩,⟨(R u57 Z2949 57),(R Z6874 u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4333 u91 91),Z7501,(R u65 Z851 65)⟩,⟨(R u96 Z1644 96),(R Z5373 u106 106),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2476 u46 46) u47 47),Z6078,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨(R u111 Z3257 111),(R (R Z6970 u64 64) u128 128),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3635,Z7132,(R u68 Z162 68)⟩,⟨(R u86 Z1122 86),Z4552,(R (R Z7781 u64 64) u128 128),(R u86 Z1122 86)⟩,⟨(R u117 Z1903 117),Z5523,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2703,Z6450,Z2703,Z2703⟩⟩,⟨⟨(R u68 Z379 68),Z3827,(R (R Z7271 u64 64) u128 128),(R u68 Z379 68)⟩,⟨(R u121 Z1271 121),Z4693,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2045,Z5688,Z2045,Z2045⟩,⟨(R u117 Z2845 117),Z6740,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u109 Z644 109),Z4249,Z7399,(R u109 Z644 109)⟩,⟨(R Z1469 u61 61),Z5279,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2239,Z5806,Z2239,Z2239⟩,⟨(R u57 Z3003 57),(R (R Z6900 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z924,(R Z4366 u91 91),(R (R (R Z7563 u46 46) u64 64) u128 128),Z924⟩,⟨(R u65 Z1700 65),Z5405,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,(R Z6154 u46 46),Z2507,Z2507⟩,⟨Z3359,Z7003,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3467,Z7048,(R u1 Z16 1)⟩,⟨(R u4 Z984 4),Z4402,(R (R Z7626 u64 64) u128 128),(R u4 Z984 4)⟩,⟨Z1773,(R Z5445 u91 91),Z1773,Z1773⟩,⟨Z2609,Z6246,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z208 65),Z3692,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1160,(R Z4585 u106 106),(R (R (R Z7829 u46 46) u64 64) u128 128),Z1160⟩,⟨Z1957,(R Z5548 u106 106),Z1957,Z1957⟩,⟨(R u53 Z2732 53),(R (R Z6566 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3874,(R (R Z7306 u64 64) u128 128),(R (R Z488 u78 78) u106 106)⟩,⟨Z1325,Z5204,Z1325,Z1325⟩,⟨Z2080,Z5721,Z2080,Z2080⟩,⟨(R Z2909 u128 128),(R Z6789 u46 46),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u15 Z711 15),Z4289,Z7447,(R u15 Z711 15)⟩,⟨(R u62 (R u14 Z1519 14) 62),(R Z5316 u91 91),(R u62 (R u14 Z1519 14) 62),(R u62 (R u14 Z1519 14) 62)⟩,⟨(R Z2290 u106 106),Z5859,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3078 u64 64),Z6924,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3545,Z7076,(R u65 Z34 65)⟩,⟨Z1023,Z4490,(R (R Z7681 u64 64) u128 128),Z1023⟩,⟨Z1817,(R (R Z5467 u91 91) u106 106),Z1817,Z1817⟩,⟨Z2660,Z6318,Z2660,Z2660⟩⟩,⟨⟨(R u15 Z295 15),Z3729,Z7193,(R u15 Z295 15)⟩,⟨Z1182,Z4610,Z1182,Z1182⟩,⟨Z1977,Z5576,Z1977,Z1977⟩,⟨(R u62 (R u53 Z2755 53) 62),(R (R Z6670 u64 64) u128 128),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨Z546,Z3938,Z7347,Z546⟩,⟨Z1346,(R Z5225 u106 106),Z1346,Z1346⟩,⟨(R Z2158 u46 46),(R Z5754 u106 106),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2933 121),Z6843,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z767 15),Z4311,(R (R Z7473 u64 64) u128 128),(R u15 Z767 15)⟩,⟨(R u96 Z1581 96),Z5352,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u111 (R u109 Z2430 109) 111),Z6002,(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z6946,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3585,Z7108,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1107 86),Z4529,Z7733,(R u86 Z1107 86)⟩,⟨(R u68 Z1857 68),(R Z5494 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2679,Z6394,Z2679,Z2679⟩⟩,⟨⟨(R u4 Z351 4),Z3787,Z7238,(R u4 Z351 4)⟩,⟨(R u86 Z1224 86),Z4672,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u111 Z2021 111),(R Z5666 u106 106),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u53 Z2817 53),Z6721,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z586 68),Z4226,Z7377,(R u68 Z586 68)⟩,⟨(R Z1419 u32 32),Z5259,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2217,(R Z5780 u106 106),Z2217,Z2217⟩,⟨(R u62 (R u57 Z2953 57) 62),(R (R Z6883 u64 64) u128 128),(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R Z885 u22 22),(R Z4346 u91 91),(R (R Z7511 u64 64) u128 128),(R Z885 u22 22)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5379 u106 106),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6106,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3327,Z6976,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3645,Z7139,(R u68 Z166 68)⟩,⟨(R u86 Z1126 86),(R Z4562 u106 106),Z7789,(R u86 Z1126 86)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5528,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2707,Z6470,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z415 65),Z3833,(R (R Z7277 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1288,Z4698,Z1288,Z1288⟩,⟨Z2055,Z5693,Z2055,Z2055⟩,⟨Z2857,Z6759,Z2857,Z2857⟩⟩,⟨⟨(R u14 Z654 14),(R Z4254 u91 91),(R (R Z7410 u64 64) u128 128),(R u14 Z654 14)⟩,⟨(R Z1473 u61 61),Z5292,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2248,Z5813,Z2248,Z2248⟩,⟨(R u57 Z3013 57),Z6905,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z935,Z4374,(R Z7574 u46 46),Z935⟩,⟨Z1724,Z5411,Z1724,Z1724⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6170,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3413,(R (R Z7008 u64 64) u128 128),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,Z7056,(R u65 Z22 65)⟩,⟨(R u4 Z990 4),Z4409,(R Z7639 u46 46),(R u4 Z990 4)⟩,⟨Z1787,(R Z5450 u91 91),Z1787,Z1787⟩,⟨Z2623,Z6266,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z218 65),Z3708,Z7177,(R u65 Z218 65)⟩,⟨Z1165,Z4593,(R (R (R Z7839 u46 46) u64 64) u128 128),Z1165⟩,⟨Z1965,Z5554,Z1965,Z1965⟩,⟨(R u117 Z2738 117),Z6602,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z493,Z3878,Z7321,Z493⟩,⟨Z1329,(R Z5210 u91 91),Z1329,Z1329⟩,⟨(R u57 Z2091 57),Z5734,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2916 57),Z6809,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u15 Z719 15),Z4294,Z7455,(R u15 Z719 15)⟩,⟨(R u96 (R u86 Z1537 86) 96),(R Z5321 u91 91),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨(R Z2294 u106 106),Z5867,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3092,(R Z6928 u46 46),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3550,Z7083,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1041 53),Z4496,(R Z7693 u46 46),(R u53 Z1041 53)⟩,⟨(R u4 Z1827 4),(R (R Z5472 u91 91) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2665,(R Z6334 u46 46),Z2665,Z2665⟩⟩,⟨⟨(R Z329 u79 79),Z3759,(R Z7198 u46 46),(R Z329 u79 79)⟩,⟨(R Z1207 u32 32),Z4650,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2001 u47 47),Z5581,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u62 (R u53 Z2761 53) 62),(R (R Z6685 u64 64) u128 128),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u4 Z555 4),Z4192,Z7354,(R u4 Z555 4)⟩,⟨Z1355,Z5231,Z1355,Z1355⟩,⟨(R Z2162 u46 46),(R Z5758 u106 106),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2938 121),Z6851,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z811,(R Z4316 u91 91),(R Z7479 u46 46),Z811⟩,⟨(R (R Z1605 u79 79) u91 91),Z5359,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u111 (R u109 Z2438 109) 111),Z6022,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,⟨Z3211,(R (R Z6958 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3593,Z7118,(R u4 Z151 4)⟩,⟨(R u86 Z1114 86),Z4534,(R Z7755 u46 46),(R u86 Z1114 86)⟩,⟨(R u68 Z1863 68),(R Z5499 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2692,Z6410,Z2692,Z2692⟩⟩,⟨⟨(R u68 Z365 68),Z3794,(R Z7253 u46 46),(R u68 Z365 68)⟩,⟨(R u57 Z1239 57),Z4678,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2031,(R Z5671 u106 106),Z2031,Z2031⟩,⟨(R u53 Z2821 53),(R Z6727 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z592 68),Z4233,(R Z7384 u46 46),(R u68 Z592 68)⟩,⟨(R u96 Z1433 96),Z5267,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2223,(R Z5787 u106 106),Z2223,Z2223⟩,⟨(R u121 Z2974 121),Z6888,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u86 Z895 86),(R Z4353 u91 91),Z7522,(R u86 Z895 86)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5387,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u111 Z2485 111),Z6122,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3337,Z6985,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3670,Z7145,(R u68 Z170 68)⟩,⟨Z1134,(R Z4566 u106 106),(R (R Z7796 u64 64) u128 128),Z1134⟩,⟨Z1924,Z5533,Z1924,Z1924⟩,⟨Z2714,(R (R Z6490 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨(R u65 Z424 65),Z3840,(R (R Z7286 u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1299,Z4708,Z1299,Z1299⟩,⟨Z2064,Z5701,Z2064,Z2064⟩,⟨(R Z2880 u64 64),Z6767,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u14 Z660 14),Z4266,(R (R Z7422 u64 64) u128 128),(R u14 Z660 14)⟩,⟨Z1481,Z5297,Z1481,Z1481⟩,⟨Z2254,Z5840,Z2254,Z2254⟩,⟨(R u121 Z3027 121),Z6909,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z956,(R Z4382 u106 106),Z7582,Z956⟩,⟨Z1735,(R Z5419 u91 91),Z1735,Z1735⟩,⟨Z2576,Z6186,Z2576,Z2576⟩,⟨Z3427,Z7016,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3506,Z7062,(R u65 Z26 65)⟩,⟨(R u68 Z1006 68),Z4418,(R (R Z7651 u64 64) u128 128),(R u68 Z1006 68)⟩,⟨Z1802,(R Z5455 u91 91),Z1802,Z1802⟩,⟨Z2645,Z6286,Z2645,Z2645⟩⟩,⟨⟨(R u14 Z243 14),Z3716,Z7181,(R u14 Z243 14)⟩,⟨Z1173,Z4599,(R (R Z7848 u64 64) u128 128),Z1173⟩,⟨Z1969,Z5566,Z1969,Z1969⟩,⟨(R u117 Z2744 117),Z6630,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u15 Z512 15),Z3882,Z7333,(R u15 Z512 15)⟩,⟨Z1335,(R Z5215 u91 91),Z1335,Z1335⟩,⟨(R u121 Z2123 121),Z5740,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2921 57),Z6820,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z4299,Z7461,(R (R u15 Z729 15) u47 47)⟩,⟨Z1566,Z5328,Z1566,Z1566⟩,⟨(R u109 Z2330 109),Z5962,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R Z3099 u128 128),Z6935,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3569,(R Z7091 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4509,(R (R Z7704 u64 64) u128 128),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u4 Z1834 4),(R Z5477 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2669,Z6354,Z2669,Z2669⟩⟩,⟨⟨Z334,Z3763,Z7215,Z334⟩,⟨(R u86 Z1212 86),Z4658,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2007,Z5654,Z2007,Z2007⟩,⟨(R u117 Z2785 117),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4200,(R (R Z7361 u64 64) u128 128),(R u4 Z563 4)⟩,⟨Z1364,(R Z5248 u106 106),Z1364,Z1364⟩,⟨Z2204,(R Z5770 u106 106),Z2204,Z2204⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z6865 u46 46),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4326 u91 91),(R (R Z7488 u64 64) u128 128),(R u65 Z840 65)⟩,⟨(R u96 Z1637 96),Z5368,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u111 (R Z2452 u79 79) 111),Z6038,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z6964,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3613,(R Z7124 u46 46),(R u4 Z158 4)⟩,⟨(R u86 Z1118 86),Z4541,(R (R (R Z7765 u46 46) u64 64) u128 128),(R u86 Z1118 86)⟩,⟨(R u53 Z1883 53),(R Z5505 u91 91),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2698,Z6426,Z2698,Z2698⟩⟩,⟨⟨(R u68 Z372 68),Z3803,(R Z7261 u46 46),(R u68 Z372 68)⟩,⟨(R u57 Z1253 57),Z4683,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2035,Z5676,Z2035,Z2035⟩,⟨(R u117 Z2835 117),Z6734,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u15 (R u14 Z601 14) 15),Z4239,(R Z7393 u46 46),(R u15 (R u14 Z601 14) 15)⟩,⟨(R u96 Z1439 96),(R Z5273 u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u111 Z2228 111),Z5801,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z2999,Z6892,Z2999,Z2999⟩⟩,⟨⟨(R u86 Z908 86),(R Z4357 u91 91),(R (R Z7538 u64 64) u128 128),(R u86 Z908 86)⟩,⟨(R u65 Z1689 65),Z5400,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2493,Z6138,Z2493,Z2493⟩,⟨Z3352,Z6992,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3677,(R Z7154 u46 46),(R u68 Z174 68)⟩,⟨Z1146,(R Z4570 u106 106),(R (R Z7807 u64 64) u128 128),Z1146⟩,⟨(R Z1946 u46 46),Z5538,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2718,Z6514,Z2718,Z2718⟩⟩,⟨⟨(R u65 Z431 65),Z3859,Z7295,(R u65 Z431 65)⟩,⟨Z1305,Z4718,Z1305,Z1305⟩,⟨Z2070,(R Z5708 u106 106),Z2070,Z2070⟩,⟨Z2891,Z6773,Z2891,Z2891⟩⟩,⟨⟨(R u14 Z669 14),Z4272,Z7428,(R u14 Z669 14)⟩,⟨(R Z1496 u125 125),Z5302,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2267,Z5846,Z2267,Z2267⟩,⟨(R u121 Z3039 121),(R Z6913 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z968 u91 91),Z4388,Z7588,(R Z968 u91 91)⟩,⟨(R Z1760 u106 106),(R Z5424 u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2598,Z6210,Z2598,Z2598⟩,⟨Z3454,(R Z7027 u46 46),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3463,Z7038,(R u1 Z10 1)⟩,⟨(R u4 Z978 4),Z4397,Z7613,(R u4 Z978 4)⟩,⟨Z1765,(R Z5430 u91 91),Z1765,Z1765⟩,⟨Z2606,Z6234,Z2606,Z2606⟩⟩,⟨⟨(R u65 Z202 65),Z3686,(R Z7163 u46 46),(R u65 Z202 65)⟩,⟨Z1156,(R Z4578 u106 106),(R (R Z7822 u64 64) u128 128),Z1156⟩,⟨Z1952,(R Z5545 u106 106),Z1952,Z1952⟩,⟨(R u53 Z2726 53),Z6546,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z464,Z3866,Z7301,Z464⟩,⟨Z1316,Z5194,Z1316,Z1316⟩,⟨Z2077,(R Z5714 u106 106),Z2077,Z2077⟩,⟨(R Z2906 u128 128),Z6783,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u15 Z707 15),Z4285,(R Z7440 u46 46),(R u15 Z707 15)⟩,⟨(R u14 Z1506 14),Z5309,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2285,Z5854,Z2285,Z2285⟩,⟨(R Z3074 u64 64),Z6921,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3539,Z7071,(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),(R Z4474 u106 106),(R Z7674 u46 46),(R u68 Z1015 68)⟩,⟨Z1814,(R Z5463 u91 91),Z1814,Z1814⟩,⟨Z2656,Z6306,Z2656,Z2656⟩⟩,⟨⟨Z281,Z3724,Z7190,Z281⟩,⟨Z1179,Z4606,Z1179,Z1179⟩,⟨Z1974,Z5572,Z1974,Z1974⟩,⟨(R (R u117 Z2752 117) u125 125),Z6654,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R Z543 u91 91),(R Z3914 u91 91),(R (R Z7342 u64 64) u128 128),(R Z543 u91 91)⟩,⟨Z1340,(R Z5221 u91 91),Z1340,Z1340⟩,⟨Z2140,Z5747,Z2140,Z2140⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z6835 u46 46),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z4304,Z7468,(R u15 (R u14 Z760 14) 15)⟩,⟨Z1571,Z5336,Z1571,Z1571⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),Z5986,(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨(R Z3104 u128 128),Z6941,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3577,Z7099,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4516 u106 106),(R (R Z7726 u64 64) u128 128),(R u117 Z1069 117)⟩,⟨(R u68 Z1851 68),(R Z5490 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2675,Z6374,Z2675,Z2675⟩⟩,⟨⟨(R u4 Z345 4),Z3782,Z7229,(R u4 Z345 4)⟩,⟨(R u86 Z1221 86),Z4664,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u111 Z2014 111),Z5662,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u53 Z2808 53),Z6716,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4216 u106 106),(R Z7366 u46 46),(R u68 Z580 68)⟩,⟨Z1404,Z5255,Z1404,Z1404⟩,⟨(R Z2214 u47 47),(R Z5776 u106 106),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z2950 57),(R (R Z6877 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z859,(R Z4334 u91 91),Z7502,Z859⟩,⟨(R u96 Z1646 96),(R Z5375 u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z6097 u64 64) u128 128),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6972,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3639,(R Z7133 u46 46),(R u68 Z163 68)⟩,⟨(R u86 Z1123 86),(R Z4553 u106 106),(R Z7783 u46 46),(R u86 Z1123 86)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5525,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2704,Z6454,Z2704,Z2704⟩⟩,⟨⟨Z387,Z3828,Z7273,Z387⟩,⟨(R u121 Z1279 121),Z4694,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2047,Z5689,Z2047,Z2047⟩,⟨(R u117 Z2846 117),(R Z6744 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u109 Z645 109),Z4250,Z7400,(R u109 Z645 109)⟩,⟨(R Z1470 u61 61),Z5281,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2242,Z5807,Z2242,Z2242⟩,⟨(R u57 Z3010 57),Z6901,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z926,(R Z4367 u91 91),(R (R Z7566 u64 64) u128 128),Z926⟩,⟨Z1706,Z5407,Z1706,Z1706⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6162,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3373,Z7004,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,(R Z7049 u46 46),(R u1 Z18 1)⟩,⟨(R u4 Z986 4),Z4405,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u4 Z986 4)⟩,⟨Z1776,(R Z5447 u91 91),Z1776,Z1776⟩,⟨Z2610,Z6250,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z212 65),Z3696,(R (R Z7172 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1161,(R Z4586 u106 106),(R (R Z7832 u64 64) u128 128),Z1161⟩,⟨Z1959,(R Z5550 u106 106),Z1959,Z1959⟩,⟨(R u53 Z2735 53),Z6578,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3875,Z7309,(R Z490 u106 106)⟩,⟨Z1326,Z5205,Z1326,Z1326⟩,⟨Z2081,Z5722,Z2081,Z2081⟩,⟨(R Z2910 u128 128),(R (R Z6792 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u15 Z713 15),Z4290,Z7448,(R u15 Z713 15)⟩,⟨(R u96 Z1527 96),(R (R Z5317 u91 91) u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2291 u106 106),Z5861,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3086,Z6925,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3546,Z7077,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1036 53),Z4492,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u53 Z1036 53)⟩,⟨Z1818,(R (R Z5468 u91 91) u106 106),Z1818,Z1818⟩,⟨Z2661,Z6322,Z2661,Z2661⟩⟩,⟨⟨(R u15 Z301 15),Z3730,Z7194,(R u15 Z301 15)⟩,⟨Z1189,Z4617,Z1189,Z1189⟩,⟨Z1984,Z5577,Z1984,Z1984⟩,⟨(R u53 Z2756 53),(R Z6673 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3954,(R Z7349 u46 46),(R u4 Z548 4)⟩,⟨Z1347,Z5226,Z1347,Z1347⟩,⟨(R Z2159 u46 46),(R Z5755 u106 106),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2934 121),(R Z6844 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u96 Z803 96),Z4312,Z7474,(R u96 Z803 96)⟩,⟨(R u96 Z1583 96),(R Z5353 u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u111 Z2432 111),Z6006,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z6952,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3586,Z7109,(R u4 Z148 4)⟩,⟨(R u86 Z1108 86),Z4530,(R Z7737 u46 46),(R u86 Z1108 86)⟩,⟨(R u68 Z1859 68),(R Z5495 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2680,(R (R Z6398 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨(R u4 Z352 4),Z3789,Z7242,(R u4 Z352 4)⟩,⟨(R u96 Z1226 96),Z4673,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u111 Z2023 111),(R Z5667 u106 106),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u53 Z2818 53),Z6722,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z587 68),Z4228,Z7378,(R u68 Z587 68)⟩,⟨(R Z1420 u32 32),Z5261,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u111 Z2220 111),(R Z5782 u106 106),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z2954 57),Z6884,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z887 u22 22),(R Z4349 u91 91),Z7513,(R Z887 u22 22)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5381 u106 106),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u111 Z2481 111),Z6110,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3331,(R Z6978 u46 46),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3647,Z7140,(R u68 Z167 68)⟩,⟨(R u86 Z1127 86),(R Z4563 u106 106),(R (R Z7790 u64 64) u128 128),(R u86 Z1127 86)⟩,⟨(R u117 Z1913 117),Z5529,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2709,Z6474,Z2709,Z2709⟩⟩,⟨⟨(R u65 Z418 65),Z3835,(R Z7279 u46 46),(R u65 Z418 65)⟩,⟨Z1289,Z4705,Z1289,Z1289⟩,⟨Z2056,Z5694,Z2056,Z2056⟩,⟨Z2859,(R Z6760 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R u14 Z655 14),Z4257,Z7412,(R u14 Z655 14)⟩,⟨Z1475,Z5293,Z1475,Z1475⟩,⟨Z2249,Z5815,Z2249,Z2249⟩,⟨(R u57 Z3014 57),Z6906,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z938,Z4376,Z7576,Z938⟩,⟨Z1726,Z5412,Z1726,Z1726⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6174,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3415,Z7009,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,Z7057,(R u65 Z23 65)⟩,⟨(R u68 Z999 68),Z4410,Z7641,(R u68 Z999 68)⟩,⟨Z1789,(R Z5451 u91 91),Z1789,Z1789⟩,⟨Z2634,Z6270,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z219 65),Z3710,Z7178,(R u65 Z219 65)⟩,⟨Z1166,Z4595,(R (R Z7842 u64 64) u128 128),Z1166⟩,⟨Z1966,Z5555,Z1966,Z1966⟩,⟨(R u117 Z2740 117),Z6606,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u15 Z499 15),Z3879,Z7322,(R u15 Z499 15)⟩,⟨Z1330,(R Z5211 u91 91),Z1330,Z1330⟩,⟨(R u57 Z2093 57),Z5735,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2917 57),Z6813,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z722 15),Z4296,Z7456,(R u15 Z722 15)⟩,⟨Z1553,(R Z5323 u91 91),Z1553,Z1553⟩,⟨(R u111 (R u109 Z2322 109) 111),Z5870,(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,⟨Z3093,(R (R Z6931 u64 64) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3563,Z7084,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1044 u22 22),Z4498,(R (R Z7696 u64 64) u128 128),(R Z1044 u22 22)⟩,⟨(R u4 Z1828 4),(R Z5474 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2666,Z6342,Z2666,Z2666⟩⟩,⟨⟨Z330,Z3760,(R (R Z7201 u64 64) u128 128),Z330⟩,⟨(R (R Z1208 u22 22) u32 32),Z4652,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R Z2002 u47 47),Z5583,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2780 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4194 u91 91),Z7356,(R u4 Z557 4)⟩,⟨Z1358,Z5232,Z1358,Z1358⟩,⟨Z2189,(R Z5760 u106 106),Z2189,Z2189⟩,⟨(R u121 Z2942 121),(R Z6852 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4322 u91 91),(R (R Z7482 u64 64) u128 128),(R u1 Z814 1)⟩,⟨(R u96 Z1633 96),Z5360,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u111 (R u109 Z2439 109) 111),(R (R Z6026 u64 64) u128 128),(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z6961,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3594,Z7119,(R u4 Z152 4)⟩,⟨(R u86 Z1115 86),Z4537,(R (R Z7758 u64 64) u128 128),(R u86 Z1115 86)⟩,⟨(R u68 Z1864 68),(R Z5500 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2693,Z6414,Z2693,Z2693⟩⟩,⟨⟨(R u68 Z366 68),Z3797,(R (R Z7256 u64 64) u128 128),(R u68 Z366 68)⟩,⟨(R u57 Z1242 57),Z4679,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2032,Z5673,Z2032,Z2032⟩,⟨(R u53 Z2822 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z595,Z4234,(R (R Z7387 u64 64) u128 128),Z595⟩,⟨Z1435,(R Z5268 u106 106),Z1435,Z1435⟩,⟨Z2224,Z5796,Z2224,Z2224⟩,⟨(R u121 Z2976 121),Z6889,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u86 Z897 86),(R Z4354 u91 91),(R Z7527 u46 46),(R u86 Z897 86)⟩,⟨Z1659,Z5397,Z1659,Z1659⟩,⟨(R u111 Z2487 111),Z6126,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3339,(R Z6988 u46 46),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3671,Z7150,(R u68 Z171 68)⟩,⟨Z1135,(R Z4567 u106 106),Z7797,Z1135⟩,⟨Z1931,Z5535,Z1931,Z1931⟩,⟨Z2715,Z6494,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z427 65),Z3841,(R (R (R Z7289 u46 46) u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1300,Z4710,Z1300,Z1300⟩,⟨Z2066,Z5702,Z2066,Z2066⟩,⟨(R Z2881 u64 64),Z6768,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u14 Z663 14),Z4268,Z7423,(R u14 Z663 14)⟩,⟨Z1485,Z5298,Z1485,Z1485⟩,⟨Z2255,Z5842,Z2255,Z2255⟩,⟨(R u121 Z3028 121),Z6910,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z964 u91 91),(R Z4384 u106 106),(R Z7584 u46 46),(R Z964 u91 91)⟩,⟨Z1739,(R Z5420 u91 91),Z1739,Z1739⟩,⟨Z2581,Z6190,Z2581,Z2581⟩,⟨Z3428,(R (R Z7021 u64 64) u128 128),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3517,(R Z7064 u46 46),(R u65 Z27 65)⟩,⟨(R u68 Z1008 68),Z4419,(R Z7656 u46 46),(R u68 Z1008 68)⟩,⟨Z1803,(R Z5457 u91 91),Z1803,Z1803⟩,⟨Z2646,(R (R Z6290 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R Z251 u22 22),Z3718,Z7182,(R Z251 u22 22)⟩,⟨Z1175,Z4601,(R (R (R Z7851 u46 46) u64 64) u128 128),Z1175⟩,⟨Z1970,Z5567,Z1970,Z1970⟩,⟨(R u117 Z2745 117),Z6634,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z517,Z3883,Z7334,Z517⟩,⟨Z1336,(R Z5216 u91 91),Z1336,Z1336⟩,⟨(R u121 Z2125 121),Z5742,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2922 57),(R Z6825 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z4300,Z7462,(R (R u15 Z730 15) u47 47)⟩,⟨(R u15 Z1567 15),Z5329,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u111 (R u109 Z2334 109) 111),Z5966,(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,⟨(R Z3100 u128 128),Z6936,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3570,(R (R Z7094 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4510,(R (R Z7711 u64 64) u128 128),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u4 Z1836 4),(R Z5478 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2671,Z6358,Z2671,Z2671⟩⟩,⟨⟨(R u4 Z335 4),Z3775,Z7217,(R u4 Z335 4)⟩,⟨(R u96 Z1213 96),Z4660,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u111 Z2008 111),Z5657,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z6709 u64 64) u128 128),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4206,Z7362,(R u4 Z564 4)⟩,⟨Z1367,Z5249,Z1367,Z1367⟩,⟨Z2209,(R Z5771 u106 106),Z2209,Z2209⟩,⟨Z2946,(R (R Z6868 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z843 65),(R Z4328 u91 91),Z7490,(R u65 Z843 65)⟩,⟨(R u96 Z1638 96),Z5369,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2454,Z6042,Z2454,Z2454⟩,⟨(R (R Z3237 u47 47) u61 61),Z6965,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3620,(R (R Z7127 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R u86 Z1119 86),Z4542,(R (R Z7768 u64 64) u128 128),(R u86 Z1119 86)⟩,⟨(R u53 Z1887 53),(R Z5507 u91 91),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2699,Z6430,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z373 68),Z3806,Z7263,(R u68 Z373 68)⟩,⟨(R u57 Z1254 57),Z4689,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2038,Z5677,Z2038,Z2038⟩,⟨(R u117 Z2836 117),Z6737,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z4240,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u15 (R u14 Z602 14) 15)⟩,⟨(R Z1444 u91 91),(R Z5274 u106 106),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u111 Z2232 111),Z5802,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u57 Z3000 57),Z6894,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z914,(R Z4358 u91 91),Z7546,Z914⟩,⟨(R u65 Z1692 65),Z5402,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2495,Z6142,Z2495,Z2495⟩,⟨Z3353,(R Z6997 u46 46),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3680,Z7156,(R u1 Z176 1)⟩,⟨Z1151,(R Z4572 u106 106),(R Z7808 u46 46),Z1151⟩,⟨Z1947,Z5539,Z1947,Z1947⟩,⟨(R u53 Z2721 53),Z6526,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z436,Z3860,Z7296,Z436⟩,⟨Z1311,Z4719,Z1311,Z1311⟩,⟨Z2071,(R Z5710 u106 106),Z2071,Z2071⟩,⟨Z2895,Z6774,Z2895,Z2895⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),(R Z4273 u106 106),(R Z7430 u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨(R Z1497 u125 125),Z5303,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2268,Z5847,Z2268,Z2268⟩,⟨(R Z3050 u91 91),(R (R Z6916 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R Z969 u91 91),Z4393,(R Z7593 u46 46),(R Z969 u91 91)⟩,⟨Z1761,(R Z5425 u91 91),Z1761,Z1761⟩,⟨Z2599,Z6214,Z2599,Z2599⟩,⟨Z3456,(R (R Z7030 u64 64) u128 128),Z3456,Z3456⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39552 ok39552)
