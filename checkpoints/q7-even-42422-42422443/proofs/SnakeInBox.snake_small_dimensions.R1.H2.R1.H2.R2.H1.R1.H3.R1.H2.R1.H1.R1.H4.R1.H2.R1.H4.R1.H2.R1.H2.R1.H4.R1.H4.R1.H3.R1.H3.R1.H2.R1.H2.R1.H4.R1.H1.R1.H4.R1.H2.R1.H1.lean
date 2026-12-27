import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s32351 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473717) (lf 1153024870511509552) (lf 155653)) (node (lf 87421577519247) (lf 1035953267681312868) (lf 87421577519247) (lf 87421577519247)) (node (lf 4094107681) (lf 1022418279878557708) (lf 4094107681) (lf 4094107681)) (node (lf 843875) (lf 7010483402019495477262) (lf 843875) (lf 843875))) (node (node (lf 1138699) (lf 3359083) (lf 122058542088254) (lf 1138699)) (node (lf 11879653543) (lf 9371927861033094037534) (lf 11879653543) (lf 11879653543)) (node (lf 1044949476249747652) (lf 138003608715290) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1958115) (lf 999902481301864468) (lf 1958115) (lf 1958115))) (node (node (lf 14027202705) (lf 102263641554988) (lf 14027202705) (lf 14027202705)) (node (lf 11879702697) (lf 8043699246124900122670) (lf 11879702697) (lf 11879702697)) (node (lf 122609439694991) (lf 1022438073504071728) (lf 122609439694991) (lf 122609439694991)) (node (lf 958547) (lf 6936768489915630878746) (lf 958547) (lf 958547))) (node (node (lf 10671579275) (lf 918836587491065914) (lf 10671579275) (lf 10671579275)) (node (lf 1515701) (lf 9371927876426256826426) (lf 1515701) (lf 1515701)) (node (lf 118211594469526) (lf 17181728990) (lf 118211594469526) (lf 118211594469526)) (node (lf 2105597) (lf 1153030366995988512) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1597575) (lf 3195205) (lf 140752387964976) (lf 1597575)) (node (lf 270367) (lf 837756396002181150) (lf 270367) (lf 270367)) (node (lf 8338874188302428700867) (lf 1130491476929937422) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1044961022799544484) (lf 1153022669206519822) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 9887652990688889487364) (lf 3391869) (lf 140752388145222) (lf 9887652990688889487364)) (node (lf 12550791339) (lf 1144013269854748716) (lf 12550791339) (lf 12550791339)) (node (lf 8043708269824413548682) (lf 1130517866417356832) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315497005) (lf 6493974572352735019030) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013756563) (lf 138547391594540) (lf 12013756563) (lf 12013756563)) (node (lf 12550824099) (lf 9298194936729743179822) (lf 12550824099) (lf 12550824099)) (node (lf 12396576851988690042896) (lf 1022438074309378108) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8389566565) (lf 6493992592248802672672) (lf 8389566565) (lf 8389566565))) (node (node (lf 12684894363) (lf 1144016568860000314) (lf 12684894363) (lf 12684894363)) (node (lf 9224227824150620029098) (lf 8412697194487219961932) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733439179) (lf 6051252709085342334988) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178765) (lf 7674692301558441803812) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1105927) (lf 3293521) (lf 7674701321951836094524) (lf 1105927)) (node (lf 88255274414891845003001860) (lf 6862999530218191224862) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821732469624815622) (lf 1022401787740766228) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282128667113555558440) (lf 140747018534926) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 96217938927759) (lf 86870478651422) (lf 96217938927759) (lf 96217938927759)) (node (lf 1433647) (lf 981897974504865836) (lf 1433647) (lf 1433647)) (node (lf 121510062301381) (lf 1022421580024102948) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958095) (lf 7010609507207108591638) (lf 1958095) (lf 1958095))) (node (node (lf 10256524826167014998022) (lf 963865986829303854) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 93091568025198314593222676) (lf 9298086853637220974644) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728659) (lf 124809469526084) (lf 1728659) (lf 1728659)) (node (lf 1007675) (lf 8117360113933724549152) (lf 1007675) (lf 1007675))) (node (node (lf 14832607381) (lf 1144026463994478599) (lf 14832607381) (lf 14832607381)) (node (lf 12685107381) (lf 9298194954321929224270) (lf 12685107381) (lf 12685107381)) (node (lf 14832853197) (lf 7674638245168773726220) (lf 14832853197) (lf 14832853197)) (node (lf 3162391) (lf 999900283486535718) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1106053) (lf 3318163) (lf 122058407870524) (lf 1106053)) (node (lf 11745419427) (lf 9298077834343338311710) (lf 11745419427) (lf 11745419427)) (node (lf 4899528773) (lf 1022424877619511318) (lf 4899528773) (lf 4899528773)) (node (lf 909421) (lf 720657310145576980) (lf 909421) (lf 909421))) (node (node (lf 5435957263) (lf 1026907585519583262) (lf 5435957263) (lf 5435957263)) (node (lf 105015105904807) (lf 1135033558256893996) (lf 105015105904807) (lf 105015105904807)) (node (lf 43435743043599) (lf 1130517866820010022) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906709681) (lf 999913476552523798) (lf 15906709681) (lf 15906709681))) (node (node (lf 3825475609) (lf 918833288956182580) (lf 3825475609) (lf 3825475609)) (node (lf 12819308711) (lf 8043699252721969889338) (lf 12819308711) (lf 12819308711)) (node (lf 48934106587207) (lf 1130531063778312272) (lf 48934106587207) (lf 48934106587207)) (node (lf 1139548160517701820) (lf 8117414157129253093408) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 34636696870935) (lf 1035945570965700694) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819325087) (lf 9372081016405773746266) (lf 12819325087) (lf 12819325087)) (node (lf 122609976598687) (lf 5682272792713718054926) (lf 122609976598687) (lf 122609976598687)) (node (lf 3162407) (lf 122056931475494) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286731) (lf 3359035) (lf 1153029268558086192) (lf 286731)) (node (lf 122608365592731) (lf 1144039658604183652) (lf 122608365592731) (lf 122608365592731)) (node (lf 1441185969646010400) (lf 1022425976460066828) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1859747) (lf 8560009904213916385294) (lf 1859747) (lf 1859747))) (node (node (lf 2885902347) (lf 3285391) (lf 140752388079678) (lf 2885902347)) (node (lf 12416524453) (lf 9371981904228622581790) (lf 12416524453) (lf 12416524453)) (node (lf 6107553867) (lf 1022413883174158368) (lf 6107553867) (lf 6107553867)) (node (lf 1859787) (lf 1153025968144105492) (lf 1859787) (lf 1859787))) (node (node (lf 1812111379) (lf 113258757996588) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 9298086850338686091310) (lf 3959857203) (lf 3959857203)) (node (lf 8781650092566125297862) (lf 140752723509296) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974899) (lf 7010609509406131847194) (lf 974899) (lf 974899))) (node (node (lf 14698111123) (lf 963872580610506759) (lf 14698111123) (lf 14698111123)) (node (lf 12416622745) (lf 9298194943326812946490) (lf 12416622745) (lf 12416622745)) (node (lf 5973401625) (lf 6936615359831718608908) (lf 5973401625) (lf 5973401625)) (node (lf 3293443) (lf 1153035864554209312) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335443) (lf 3211591) (lf 8117414170323392626744) (lf 1335443)) (node (lf 10805829777) (lf 981871586225520670) (lf 10805829777) (lf 10805829777)) (node (lf 13758931139) (lf 1022424877082640398) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798918) (lf 999902480899211278) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9887797121270329483268) (lf 3506557) (lf 1153042464845299792) (lf 9887797121270329483268)) (node (lf 837765199679471754) (lf 981886979388424236) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132727140421) (lf 1130524463487221792) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980484325) (lf 7305631311597431685142) (lf 16980484325) (lf 16980484325))) (node (node (lf 1243006692703223812) (lf 139646903238700) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 33538661834789) (lf 8043618184630142189620) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027448465) (lf 140752723607612) (lf 14027448465) (lf 14027448465)) (node (lf 8523800663) (lf 1153011675298037792) (lf 8523800663) (lf 8523800663))) (node (node (lf 14832328853) (lf 963882479503720524) (lf 14832328853) (lf 14832328853)) (node (lf 9224227823600260169882) (lf 9298185946023162839116) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245001371) (lf 7231844329804901122060) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326221) (lf 1153024869706203172) (lf 3326221) (lf 3326221)))) (node (node (node (lf 581639) (lf 3178841) (lf 8560145037491505184828) (lf 581639)) (node (lf 1026913085091496068) (lf 9371756724247253647390) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 127007486189767) (lf 1022418280415428628) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257893) (lf 1153049057485979662) (lf 15638257893) (lf 15638257893))) (node (node (lf 113810124955787) (lf 810734797835190279) (lf 113810124955787) (lf 113810124955787)) (node (lf 34637770711055) (lf 981902372551442476) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306960629957) (lf 1022438072698765348) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911023) (lf 999902481436082198) (lf 16040911023) (lf 16040911023))) (node (node (lf 14429659287) (lf 1026916381478387758) (lf 14429659287) (lf 14429659287)) (node (lf 103916265447589) (lf 9371909858729212428340) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698569923) (lf 124807858028614) (lf 14698569923) (lf 14698569923)) (node (lf 2056379) (lf 6936804522011184791584) (lf 2056379) (lf 2056379))) (node (node (lf 990895282853200020) (lf 1026933973798649934) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1564735) (lf 9298140915524447191126) (lf 1564735) (lf 1564735)) (node (lf 16980353243) (lf 8117414146134136815628) (lf 16980353243) (lf 16980353243)) (node (lf 3293463) (lf 846767995316830246) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1646727) (lf 3514795) (lf 1153042463503122492) (lf 1646727)) (node (lf 1384489) (lf 8412643126002923978782) (lf 1384489) (lf 1384489)) (node (lf 5436416069) (lf 137998776336406) (lf 5436416069) (lf 5436416069)) (node (lf 909387) (lf 1153009475469443092) (lf 909387) (lf 909387))) (node (node (lf 3288604689) (lf 1134993976442454046) (lf 3288604689) (lf 3288604689)) (node (lf 131404458746023) (lf 8043591159733843034158) (lf 131404458746023) (lf 131404458746023)) (node (lf 12322920481182758551566) (lf 138003608813606) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17248886993) (lf 1153042460952985622) (lf 17248886993) (lf 17248886993))) (node (node (lf 10805780631) (lf 981883683739484212) (lf 10805780631) (lf 10805780631)) (node (lf 12013854871) (lf 9371864826031473524794) (lf 12013854871) (lf 12013854871)) (node (lf 47834326425623) (lf 15235530840) (lf 47834326425623) (lf 47834326425623)) (node (lf 1720444884832141374) (lf 7674701306558673305632) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 10551816850933027127310) (lf 1144031961552699399) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 140200551866527) (lf 9372081023002843512934) (lf 140200551866527) (lf 140200551866527)) (node (lf 1004422578034032798) (lf 7305586271203111387150) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3375405) (lf 6936804530807277813808) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 8117504237917893689392) (lf 77978150488493595035746308)) (node (lf 122608365592719) (lf 1144040758115811430) (lf 122608365592719) (lf 122608365592719)) (node (lf 1597507) (lf 1022438071088152588) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280612) (lf 1153011674090078222) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13624254603) (lf 3424627) (lf 999920076709396548) (lf 13624254603)) (node (lf 15637881001) (lf 1135002771930857516) (lf 15637881001) (lf 15637881001)) (node (lf 13758980291) (lf 1130506871300915232) (lf 13758980291) (lf 13758980291)) (node (lf 1663147) (lf 140752387735572) (lf 1663147) (lf 1663147))) (node (node (lf 5570256915) (lf 119855827861548) (lf 5570256915) (lf 5570256915)) (node (lf 3959840787) (lf 9298122879135705120814) (lf 3959840787) (lf 3959840787)) (node (lf 8781650092566125265038) (lf 1022431476971077688) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111830139851395718072385586) (lf 1153024869035114522) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 102815008776339) (lf 981886982408585274) (lf 102815008776339) (lf 102815008776339)) (node (lf 94905178124558541550665770) (lf 8043708269816829296716) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696388745191374922) (lf 7231790286609372577804) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3547567) (lf 1153042461624074272) (lf 3547567) (lf 3547567)))) (node (node (node (lf 106501) (lf 3490125) (lf 999903583229427768) (lf 106501)) (node (lf 11208532131) (lf 1144001175226777630) (lf 11208532131) (lf 11208532131)) (node (lf 15369576645) (lf 124804099932174) (lf 15369576645) (lf 15369576645)) (node (lf 128108608413863) (lf 1153025967741452302) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1171471) (lf 3408255) (lf 140752253059160) (lf 1171471)) (node (lf 33538393350157) (lf 1144016568389681196) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114947140) (lf 1130531060557086752) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735143) (lf 1153009475603660822) (lf 8523735143) (lf 8523735143))) (node (node (lf 12147925139) (lf 810743599498428462) (lf 12147925139) (lf 12147925139)) (node (lf 33538930286613) (lf 9371783757939645825076) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728595) (lf 124807321157694) (lf 1728595) (lf 1728595)) (node (lf 17181769912) (lf 8560036935707285307424) (lf 17181769912) (lf 17181769912))) (node (node (lf 10805747853) (lf 1026932874287022156) (lf 10805747853) (lf 10805747853)) (node (lf 8389107771) (lf 9372081008709192351820) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956933029609626) (lf 999887087601975308) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260687) (lf 999907979933827108) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1630343) (lf 3293529) (lf 8117459208518689669180) (lf 1630343)) (node (lf 1368103) (lf 8043618172535514284062) (lf 1368103) (lf 1368103)) (node (lf 127008023044291) (lf 1022431474555158548) (lf 127008023044291) (lf 127008023044291)) (node (lf 15638257833) (lf 999883789603913748) (lf 15638257833) (lf 15638257833))) (node (node (lf 7600770206283894702214) (lf 918821194462494750) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318524510375) (lf 1144031961552699436) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132676) (lf 1022413883576811558) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17248936169) (lf 8117423158830949711894) (lf 17248936169) (lf 17248936169))) (node (node (lf 7895918115861830975622) (lf 1035923580867362862) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 846777897163571364) (lf 9371927873127721943092) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14161584277) (lf 1044959921408114758) (lf 14161584277) (lf 14161584277)) (node (lf 14020088513050675347516) (lf 8117396142730743578656) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1302559) (lf 1135020364721520718) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 9298194958719975735382) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 1153025967607234572) (lf 16980353229) (lf 16980353229)) (node (lf 3244315) (lf 1153024869840420902) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1646725) (lf 3457381) (lf 1153029269497610302) (lf 1646725)) (node (lf 7046766631) (lf 8043744273325080887326) (lf 7046766631) (lf 7046766631)) (node (lf 7047094345) (lf 1022405086678351898) (lf 7047094345) (lf 7047094345)) (node (lf 1007659) (lf 6936768486617095995412) (lf 1007659) (lf 1007659))) (node (node (lf 10805715087) (lf 1144001175697211422) (lf 10805715087) (lf 10805715087)) (node (lf 8781505959783715651750) (lf 7600896323561772761134) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858300559) (lf 1022418282294476848) (lf 114912858300559) (lf 114912858300559)) (node (lf 1153052362330144976) (lf 6936696432321592819738) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 12416458905) (lf 1026919680147488820) (lf 12416458905) (lf 12416458905)) (node (lf 101167016493206) (lf 9371873833230728282170) (lf 101167016493206) (lf 101167016493206)) (node (lf 12618104419557713690646) (lf 17180680280) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 140203773386943) (lf 8560145022098342395936) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 105014166282395) (lf 1035947769988956250) (lf 105014166282395) (lf 105014166282395)) (node (lf 1144019321196232862) (lf 1130484879725854732) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 6241853521) (lf 5903651735997144842254) (lf 6241853521) (lf 6241853521)) (node (lf 3522861) (lf 999900284157624368) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 122057602564144) (lf 1597573)) (node (lf 8191210140627843104910) (lf 1144052852273938439) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14161584323) (lf 1044959917515800588) (lf 14161584323) (lf 14161584323)) (node (lf 128108474179749) (lf 6936768483318561112078) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11476885643) (lf 3449251) (lf 122059078959174) (lf 11476885643)) (node (lf 3959791659) (lf 927840484519739436) (lf 3959791659) (lf 3959791659)) (node (lf 14698537163) (lf 1022424878290599968) (lf 14698537163) (lf 14698537163)) (node (lf 7315693645) (lf 7305604289999667413014) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161191059) (lf 125353386082348) (lf 14161191059) (lf 14161191059)) (node (lf 12148170899) (lf 9298140893534214635566) (lf 12148170899) (lf 12148170899)) (node (lf 5436465229) (lf 1022424880169648188) (lf 5436465229) (lf 5436465229)) (node (lf 1859795) (lf 1153030366593335322) (lf 1859795) (lf 1859795))) (node (node (lf 120409073868939) (lf 1135009369000722437) (lf 120409073868939) (lf 120409073868939)) (node (lf 94905178124557991190806554) (lf 8412679180088710447180) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12765696388194831515674) (lf 1153002877862707212) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3227913) (lf 7010555471708161441828) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1155205) (lf 3178833) (lf 122058139435064) (lf 1155205)) (node (lf 8338730055520019054755) (lf 8043564129339985739806) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687883331) (lf 138003608616974) (lf 56630687883331) (lf 56630687883331)) (node (lf 1044962122311188646) (lf 8117504219226196017166) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 81605370723237347941498886) (lf 3539327) (lf 1153049062720471132) (lf 81605370723237347941498886)) (node (lf 90673421238059478307651620) (lf 1026932871938015276) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510062301387) (lf 1022413883442593828) (lf 121510062301387) (lf 121510062301387)) (node (lf 8523735087) (lf 6936768487716607623190) (lf 8523735087) (lf 8523735087))) (node (node (lf 1253525) (lf 927837189676056622) (lf 1253525) (lf 1253525)) (node (lf 64325524299797) (lf 9298077846437966217268) (lf 64325524299797) (lf 64325524299797)) (node (lf 6107586579) (lf 1130517868833275972) (lf 6107586579) (lf 6107586579)) (node (lf 2056315) (lf 7010555469509138186272) (lf 2056315) (lf 2056315))) (node (node (lf 14832377997) (lf 1135019264605519879) (lf 14832377997) (lf 14832377997)) (node (lf 4094074925) (lf 8412697195586731589710) (lf 4094074925) (lf 4094074925)) (node (lf 6241869901) (lf 1153011673955860492) (lf 6241869901) (lf 6241869901)) (node (lf 3227925) (lf 1153042461892509732) (lf 3227925) (lf 3227925)))) (node (node (node (lf 335889) (lf 3440987) (lf 8117504244514963456060) (lf 335889)) (node (lf 10847144904496058220550) (lf 9371783745845017919518) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8486466154191170060422) (lf 138003608666132) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241449) (lf 6789122476433113088020) (lf 15638241449) (lf 15638241449))) (node (node (lf 1187857) (lf 981871589111578654) (lf 1187857) (lf 1187857)) (node (lf 97318524477583) (lf 1144034160575987756) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854107422429315212) (lf 1022420480646676518) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248936113) (lf 8117459187627968741398) (lf 17248936113) (lf 17248936113))) (node (node (lf 5972893719) (lf 1144009971319816199) (lf 5972893719) (lf 5972893719)) (node (lf 846777897163456660) (lf 9371981916323250487348) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14094467220) (lf 1022438075651555408) (lf 14094467220) (lf 14094467220)) (node (lf 1153060609606910172) (lf 7010609512704666730528) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 18144022421519) (lf 1144027564110495822) (lf 18144022421519) (lf 18144022421519)) (node (lf 69823216705583) (lf 9298185953719744233562) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202699612367) (lf 999913475881435148) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178789) (lf 999907980068044838) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1384601) (lf 3457383) (lf 8117504245614475083838) (lf 1384601)) (node (lf 3825606697) (lf 9371909846634584522782) (lf 3825606697) (lf 3825606697)) (node (lf 15638012103) (lf 1022425977399590938) (lf 15638012103) (lf 15638012103)) (node (lf 1941731) (lf 828743701202665492) (lf 1941731) (lf 1941731))) (node (node (lf 11879456909) (lf 98964972404780) (lf 11879456909) (lf 11879456909)) (node (lf 8781505959233624260750) (lf 8486340039101441851438) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609573945487) (lf 1022421580829409328) (lf 122609573945487) (lf 122609573945487)) (node (lf 1153052362061512880) (lf 8560009910810986151962) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 50031738707979) (lf 1135006071204577332) (lf 50031738707979) (lf 50031738707979)) (node (lf 3825639465) (lf 9371909862027747311674) (lf 3825639465) (lf 3825639465)) (node (lf 118211661586583) (lf 140752723869788) (lf 118211661586583) (lf 118211661586583)) (node (lf 1148555359906676926) (lf 8117450185926272122912) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 122606352326807) (lf 1144034161046044762) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228325425) (lf 1130491476795719692) (lf 4228325425) (lf 4228325425)) (node (lf 193520221225040) (lf 1153006176531857422) (lf 193520221225040) (lf 193520221225040)) (node (lf 3522863) (lf 846773492874969136) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 548869) (lf 3522869) (lf 8117423173124600873008) (lf 548869)) (node (lf 122606218076311) (lf 1135032458745249797) (lf 122606218076311) (lf 122606218076311)) (node (lf 4094042145) (lf 1022420478901846028) (lf 4094042145) (lf 4094042145)) (node (lf 1876195) (lf 7305631307199385174030) (lf 1876195) (lf 1876195))) (node (node (lf 1006739467) (lf 3391851) (lf 140750239760446) (lf 1006739467)) (node (lf 12416524455) (lf 9298185920734395400222) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 1022407286104293408) (lf 1663051) (lf 1663051)) (node (lf 2056431) (lf 8560136008302017871892) (lf 2056431) (lf 2056431))) (node (node (lf 7674638256168252850316) (lf 112159112134700) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11879702673) (lf 9298077843139431333934) (lf 11879702673) (lf 11879702673)) (node (lf 131406606491847) (lf 138003608895536) (lf 131406606491847) (lf 131406606491847)) (node (lf 958515) (lf 999895884634652698) (lf 958515) (lf 958515))) (node (node (lf 12550660251) (lf 918836587625283642) (lf 12550660251) (lf 12550660251)) (node (lf 1515689) (lf 8486529196882861523002) (lf 1515689) (lf 1515689)) (node (lf 122060220711062) (lf 17181925598) (lf 122060220711062) (lf 122060220711062)) (node (lf 3162371) (lf 936836689329520672) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204363) (lf 3260741) (lf 1153049059767681072) (lf 1204363)) (node (lf 270361) (lf 918821190502809630) (lf 270361) (lf 270361)) (node (lf 1613893) (lf 1022408384407977998) (lf 1613893) (lf 1613893)) (node (lf 1062975421309026468) (lf 7010609502809062080526) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 9887797105876965343236) (lf 3416479) (lf 122059750047824) (lf 9887797105876965343236)) (node (lf 11745452171) (lf 918836583665713196) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 124805307891744) (lf 1679437) (lf 1679437)) (node (lf 1941733) (lf 6936696430122569564182) (lf 1941733) (lf 1941733))) (node (node (lf 14161240211) (lf 138546786959367) (lf 14161240211) (lf 14161240211)) (node (lf 12550824083) (lf 9372080992216517935150) (lf 12550824083) (lf 12550824083)) (node (lf 14027448525) (lf 138003608993852) (lf 14027448525) (lf 14027448525)) (node (lf 8389566517) (lf 6936714450018637217824) (lf 8389566517) (lf 8389566517))) (node (node (lf 14832378011) (lf 1144016568389681159) (lf 14832378011) (lf 14832378011)) (node (lf 9224227824150620029082) (lf 8486484170782192386124) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733439131) (lf 6493974566855176880140) (lf 121510733439131) (lf 121510733439131)) (node (lf 3195149) (lf 846766895805202468) (lf 3195149) (lf 3195149)))) (node (node (node (lf 122887) (lf 3424599) (lf 855787289199493180) (lf 122887)) (node (lf 125906229436579) (lf 7600869293167915466782) (lf 125906229436579) (lf 125906229436579)) (node (lf 113812943986883) (lf 1022405086275698708) (lf 113812943986883) (lf 113812943986883)) (node (lf 1621353597059530792) (lf 999920073085517838) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 113810124972175) (lf 783713205506916382) (lf 113810124972175) (lf 113810124972175)) (node (lf 26941189316623) (lf 1026933971449659436) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724033677) (lf 1022424878559035428) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958063) (lf 7674692293861860409366) (lf 1958063) (lf 1958063))) (node (node (lf 84023517438318590189256710) (lf 981880385204600878) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103916265447603) (lf 9371873829932193398836) (lf 103916265447603) (lf 103916265447603)) (node (lf 14698602707) (lf 1044959921273897028) (lf 14698602707) (lf 14698602707)) (node (lf 2072827) (lf 999895885037305888) (lf 2072827) (lf 2072827))) (node (node (lf 14832607373) (lf 1144026464598868044) (lf 14832607373) (lf 14832607373)) (node (lf 16980091067) (lf 9372081009808703979598) (lf 16980091067) (lf 16980091067)) (node (lf 16980353243) (lf 999895883695128588) (lf 16980353243) (lf 16980353243)) (node (lf 3211543) (lf 1153022670817132582) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1187975) (lf 3375457) (lf 140750105542716) (lf 1187975)) (node (lf 15503515811) (lf 9371864810638310735902) (lf 15503515811) (lf 15503515811)) (node (lf 5436416071) (lf 1022425977131155478) (lf 5436416071) (lf 5436416071)) (node (lf 893003) (lf 8117288049742616723476) (lf 893003) (lf 893003))) (node (node (lf 2214731789) (lf 1035914782559158279) (lf 2214731789) (lf 2214731789)) (node (lf 96218744414351) (lf 1144040757645852716) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028197523471) (lf 124805710544934) (lf 61028197523471) (lf 61028197523471)) (node (lf 17248919761) (lf 1153035863883120662) (lf 17248919761) (lf 17248919761))) (node (node (lf 5972959257) (lf 918833289090400308) (lf 5972959257) (lf 5972959257)) (node (lf 12819308695) (lf 8412634134196832010298) (lf 12819308695) (lf 12819308695)) (node (lf 48934106587159) (lf 140752723771472) (lf 48934106587159) (lf 48934106587159)) (node (lf 2089087) (lf 999902482107170848) (lf 2089087) (lf 2089087))) (node (node (lf 34636696870927) (lf 1035945571099918422) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325179) (lf 9298194966416557129828) (lf 17114325179) (lf 17114325179)) (node (lf 140202699579551) (lf 5903633721598635327502) (lf 140202699579551) (lf 140202699579551)) (node (lf 3227943) (lf 999920074696130598) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548875) (lf 3391803) (lf 999907980739133488) (lf 548875)) (node (lf 105014031999119) (lf 1144039658738401380) (lf 105014031999119) (lf 105014031999119)) (node (lf 1441185969645944864) (lf 1022431474018287628) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1876069) (lf 1153009475066789902) (lf 1876069) (lf 1876069))) (node (node (lf 9597722763) (lf 3482023) (lf 1153049060707205182) (lf 9597722763)) (node (lf 15637749925) (lf 9372080983420424912926) (lf 15637749925) (lf 15637749925)) (node (lf 6107521091) (lf 1130500274231050272) (lf 6107521091) (lf 6107521091)) (node (lf 1859755) (lf 882786896731209748) (lf 1859755) (lf 1859755))) (node (node (lf 3422724115) (lf 117656670355500) (lf 3422724115) (lf 3422724115)) (node (lf 3557187619) (lf 9371873826633658515502) (lf 3557187619) (lf 3557187619)) (node (lf 8191291231262545068174) (lf 140754334122032) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 811091) (lf 7674692296060883664922) (lf 811091) (lf 811091))) (node (node (lf 12550627467) (lf 963872583899070522) (lf 12550627467) (lf 12550627467)) (node (lf 1531963) (lf 9371981919621785370682) (lf 1531963) (lf 1531963)) (node (lf 1549287205854838808) (lf 1152999579327774732) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3416479) (lf 122056528822304) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597587) (lf 3260743) (lf 999902483717783608) (lf 1597587)) (node (lf 88521290481808) (lf 1026907583170314270) (lf 88521290481808) (lf 88521290481808)) (node (lf 15369543875) (lf 1022425976594284558) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563847118798886) (lf 1153024868229808142) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13758472331) (lf 3539325) (lf 140752388227152) (lf 13758472331)) (node (lf 26941055131661) (lf 1026922976333217836) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 124809469231136) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676941) (lf 8117288050842128351254) (lf 15906676941) (lf 15906676941))) (node (node (lf 10182836929063844724740) (lf 139646432804871) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33538661834773) (lf 8412553066105004310580) (lf 33538661834773) (lf 33538661834773)) (node (lf 14027432137) (lf 140754334220348) (lf 14027432137) (lf 14027432137)) (node (lf 7986798679) (lf 6494001599448057430048) (lf 7986798679) (lf 7986798679))) (node (node (lf 12684845197) (lf 981896878013235276) (lf 12684845197) (lf 12684845197)) (node (lf 1548349) (lf 9371972922318135263308) (lf 1548349) (lf 1548349)) (node (lf 120410684874907) (lf 7674566187574735667212) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162383) (lf 999903581887250468) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1171591) (lf 3211609) (lf 1153025970828460092) (lf 1171591)) (node (lf 8412526037914533249156) (lf 7527109338470707314718) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 1022420479438716948) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608659625) (lf 6936651393026784149524) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 113811198697611) (lf 810734803405406238) (lf 113811198697611) (lf 113811198697611)) (node (lf 91277957943850287122169894) (lf 1026938369496236076) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121509793800333) (lf 124809469263908) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718415) (lf 1153024868766679062) (lf 17114718415) (lf 17114718415))) (node (node (lf 10671546515) (lf 1026916381612605486) (lf 10671546515) (lf 10671546515)) (node (lf 103916265447573) (lf 8412697181293080428596) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698569875) (lf 1022438074980466758) (lf 14698569875) (lf 14698569875)) (node (lf 2072701) (lf 7010591498306157215776) (lf 2072701) (lf 2072701))) (node (node (lf 990895282853200012) (lf 1035941172919189582) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 4228341807) (lf 9371927891819419615318) (lf 4228341807) (lf 4228341807)) (node (lf 16980353229) (lf 999902480764993548) (lf 16980353229) (lf 16980353229)) (node (lf 3326231) (lf 8117414160427787976742) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1187973) (lf 3375461) (lf 1044957171957956668) (lf 1187973)) (node (lf 2751782949) (lf 8486430102297896402974) (lf 2751782949) (lf 2751782949)) (node (lf 5973286981) (lf 124809469149206) (lf 5973286981) (lf 5973286981)) (node (lf 909355) (lf 6936714443421567451156) (lf 909355) (lf 909355))) (node (node (lf 5436088337) (lf 1134993975837704199) (lf 5436088337) (lf 5436088337)) (node (lf 131403384938639) (lf 9297969756748374245422) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920480632667160590) (lf 1044959919260631078) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 17248886961) (lf 1044957169407819798) (lf 17248886961) (lf 17248886961))) (node (node (lf 12416393367) (lf 981883680853491719) (lf 12416393367) (lf 12416393367)) (node (lf 12819161239) (lf 8043708259921224646714) (lf 12819161239) (lf 12819161239)) (node (lf 65426780905495) (lf 16846143576) (lf 65426780905495) (lf 65426780905495)) (node (lf 1720444884832075838) (lf 855771896036704288) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10551816850933027094542) (lf 1144031962157006934) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 12819226783) (lf 124805308178464) (lf 12819226783) (lf 12819226783)) (node (lf 1144036915530088606) (lf 8117243010447808053262) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3391789) (lf 7010591507102250238000) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 999913478297354288) (lf 1138821)) (node (lf 7010483411371519295630) (lf 1144040757645852679) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4765294659) (lf 1130524462145044492) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 6936723447322287325198) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10403045515) (lf 3506547) (lf 8117504250012521594950) (lf 10403045515)) (node (lf 1400875) (lf 1144009971319816236) (lf 1400875) (lf 1400875)) (node (lf 14698520779) (lf 855771896774901792) (lf 14698520779) (lf 14698520779)) (node (lf 9224444023323630321834) (lf 5903651740395191353366) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10134659219) (lf 125351036813317) (lf 10134659219) (lf 10134659219)) (node (lf 1482931) (lf 9371909855430677545006) (lf 1482931) (lf 1482931)) (node (lf 8781650092016033906830) (lf 124806918504504) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056419) (lf 999903581216161818) (lf 2056419) (lf 2056419))) (node (node (lf 102815008776331) (lf 1026922978548154426) (lf 102815008776331) (lf 102815008776331)) (node (lf 94905178124558541550665754) (lf 9298086866831360507980) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12765696388745191374874) (lf 666609716570521612) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3383707) (lf 140752387833888) (lf 3383707) (lf 3383707)))) (node (node (node (lf 172037) (lf 3408207) (lf 1153025970560024632) (lf 172037)) (node (lf 11476967587) (lf 6862972508620426952734) (lf 11476967587) (lf 11476967587)) (node (lf 15369609413) (lf 137998239465486) (lf 15369609413) (lf 15369609413)) (node (lf 131407143297191) (lf 1153029266276384782) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 43433863667727) (lf 3441023) (lf 17181687896) (lf 43433863667727)) (node (lf 33538124849165) (lf 927853678659469356) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114947084) (lf 140752723378208) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927759) (lf 999889287296352278) (lf 7449927759) (lf 7449927759))) (node (node (lf 1220755) (lf 837765197128482862) (lf 1220755) (lf 1220755)) (node (lf 31339638464533) (lf 7896125296833490157620) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107619411) (lf 138003609010238) (lf 6107619411) (lf 6107619411)) (node (lf 2097336) (lf 1153012774809681952) (lf 2097336) (lf 2097336))) (node (node (lf 12684894357) (lf 1035940073407561804) (lf 12684894357) (lf 12684894357)) (node (lf 33539064504365) (lf 8412679181188222074958) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224362949183415074970) (lf 1153009474932572172) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293455) (lf 999913477492047908) (lf 3293455) (lf 3293455)))) (node (node (node (lf 204807) (lf 3342681) (lf 999907981544439868) (lf 204807)) (node (lf 56628003282983) (lf 8412553054010376405022) (lf 56628003282983) (lf 56628003282983)) (node (lf 127008023109831) (lf 124804502585364) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257865) (lf 8559982885914686996500) (lf 15638257865) (lf 15638257865))) (node (node (lf 7600842263877932630150) (lf 927828393717252126) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015240155307) (lf 1026940568519524396) (lf 105015240155307) (lf 105015240155307)) (node (lf 8117504253868195217548) (lf 1130500274633703462) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040927441) (lf 999903580947726358) (lf 16040927441) (lf 16040927441))) (node (node (lf 1677910037) (lf 1135002772535476270) (lf 1677910037) (lf 1677910037)) (node (lf 846777897163571348) (lf 9298185932829023305780) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14832672917) (lf 140754334302278) (lf 14832672917) (lf 14832672917)) (node (lf 14020088513050675216444) (lf 999900283083882528) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 18144022454295) (lf 1135020364117164039) (lf 18144022454295) (lf 18144022454295)) (node (lf 8523341871) (lf 9371981935014948159574) (lf 8523341871) (lf 8523341871)) (node (lf 122610245099727) (lf 882782498684698636) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277083) (lf 999903582021468198) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1253521) (lf 3539301) (lf 8117459209618201296958) (lf 1253521)) (node (lf 3288670245) (lf 8412679154799943008286) (lf 3288670245) (lf 3288670245)) (node (lf 7047159881) (lf 1022407285701640218) (lf 7047159881) (lf 7047159881)) (node (lf 614443) (lf 1153018271562596372) (lf 614443) (lf 614443))) (node (node (lf 11879456911) (lf 1144001175226662919) (lf 11879456911) (lf 11879456911)) (node (lf 8781442908838841073806) (lf 7896044228741662457902) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609573945543) (lf 1130504673351368752) (lf 122609573945543) (lf 122609573945543)) (node (lf 1153052362330144944) (lf 7010483408616565243930) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 1269787) (lf 1035926879268028468) (lf 1269787) (lf 1269787)) (node (lf 104465954029718) (lf 8043744288718243676218) (lf 104465954029718) (lf 104465954029718)) (node (lf 12618104419007622332438) (lf 17181728856) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1153061709118554334) (lf 1153025968949411872) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 122606352326811) (lf 1035947770123173978) (lf 122606352326811) (lf 122606352326811)) (node (lf 4228358201) (lf 1022399588180606988) (lf 4228358201) (lf 4228358201)) (node (lf 6241853473) (lf 7010456380421731205134) (lf 6241853473) (lf 6241853473)) (node (lf 3359023) (lf 1153022671488221232) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 140749300236336) (lf 1138823)) (node (lf 8191210140627843072142) (lf 1144052852877934716) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13624729795) (lf 140752723214348) (lf 13624729795) (lf 13624729795)) (node (lf 130307497435301) (lf 7010555459613533536270) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 13624369291) (lf 3187075) (lf 140750776631366) (lf 13624369291)) (node (lf 3959808043) (lf 981883680853491756) (lf 3959808043) (lf 3959808043)) (node (lf 13893197963) (lf 1130511269347491872) (lf 13893197963) (lf 13893197963)) (node (lf 7315693613) (lf 999883789738131478) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403111059) (lf 126452763508780) (lf 10403111059) (lf 10403111059)) (node (lf 1532083) (lf 9371927869829187059758) (lf 1532083) (lf 1532083)) (node (lf 5436465225) (lf 1130512370738184252) (lf 5436465225) (lf 5436465225)) (node (lf 1859763) (lf 999920073890824218) (lf 1859763) (lf 1859763))) (node (node (lf 8043618172539877081226) (lf 1135009369605242938) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105016045559987) (lf 8486466156383682871372) (lf 105016045559987) (lf 105016045559987)) (node (lf 122610379350227) (lf 6936651388628737638412) (lf 122610379350227) (lf 122610379350227)) (node (lf 3260681) (lf 999895885305741348) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1220741) (lf 3211601) (lf 999920075904090168) (lf 1220741)) (node (lf 1351717) (lf 8486285987109820284958) (lf 1351717) (lf 1351717)) (node (lf 56630687948871) (lf 1044959917650018318) (lf 56630687948871) (lf 56630687948871)) (node (lf 1071983720075411622) (lf 999913476015652878) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 81605370723245044590043142) (lf 112159246352389) (lf 140753059430504) (lf 81605370723245044590043142)) (node (lf 90673421238059478307651596) (lf 1035940071326973996) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724082829) (lf 1022418281489170468) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449731119) (lf 999895884366217238) (lf 7449731119) (lf 7449731119))) (node (node (lf 12147957909) (lf 927837189810274350) (lf 12147957909) (lf 12147957909)) (node (lf 93091568025198314593337380) (lf 9371864822732938641460) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761491) (lf 124807723810884) (lf 1761491) (lf 1761491)) (node (lf 1024123) (lf 7305703374689027883040) (lf 1024123) (lf 1024123))) (node (node (lf 14832607393) (lf 1135019265344110668) (lf 14832607393) (lf 14832607393)) (node (lf 8389107765) (lf 9298140911126400680014) (lf 8389107765) (lf 8389107765)) (node (lf 8389369947) (lf 6936723446222775697420) (lf 8389369947) (lf 8389369947)) (node (lf 3277077) (lf 6936768496512700645414) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598033) (lf 3473755) (lf 999913479102660668) (lf 598033)) (node (lf 10847144907794660253702) (lf 7600977379558972555294) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8486466157489772093574) (lf 1022405086409916438) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15638241481) (lf 6936696429023057936404) (lf 15638241481) (lf 15638241481))) (node (node (lf 1140973581) (lf 981871586225405959) (lf 1140973581) (lf 1140973581)) (node (lf 105015240155279) (lf 1035953265466703916) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898083468) (lf 1130506871703568422) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040730801) (lf 999907978994302998) (lf 16040730801) (lf 16040730801))) (node (node (lf 2214797333) (lf 1144009971924451374) (lf 2214797333) (lf 2214797333)) (node (lf 12819308723) (lf 9372080995515052818484) (lf 12819308723) (lf 12819308723)) (node (lf 120960373522580) (lf 124809469624400) (lf 120960373522580) (lf 120960373522580)) (node (lf 1153060609606910140) (lf 7305757417884556427296) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 34636831121431) (lf 981902375571374166) (lf 34636831121431) (lf 34636831121431)) (node (lf 69823216705567) (lf 9371972930014716657754) (lf 69823216705567) (lf 69823216705567)) (node (lf 122610245034143) (lf 999920072951300108) (lf 122610245034143) (lf 122610245034143)) (node (lf 3195173) (lf 1153030367398641702) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1646745) (lf 3228009) (lf 999913479236878398) (lf 1646745)) (node (lf 7046832169) (lf 8412697169198452523038) (lf 7046832169) (lf 7046832169)) (node (lf 14027399365) (lf 1022431474957811738) (lf 14027399365) (lf 14027399365)) (node (lf 2056429) (lf 7231970434992514236436) (lf 2056429) (lf 2056429))) (node (node (lf 14026940557) (lf 98965106622508) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 9297996778346138517550) (lf 1450033) (lf 1450033)) (node (lf 131405666967695) (lf 1022424879364341808) (lf 131405666967695) (lf 131405666967695)) (node (lf 1153051262549885104) (lf 1153009475872096282) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 10404224882845061103626) (lf 1144013270325116980) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 3825639449) (lf 8412697184591615311930) (lf 3825639449) (lf 3825639449)) (node (lf 122609976533143) (lf 140754334482524) (lf 122609976533143) (lf 122609976533143)) (node (lf 17249067261) (lf 999906880153747488) (lf 17249067261) (lf 17249067261))) (node (node (lf 105014166282383) (lf 1144034160575987719) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228325409) (lf 1022407284762116108) (lf 4228325409) (lf 4228325409)) (node (lf 193520221224992) (lf 6125039686479826386958) (lf 193520221224992) (lf 193520221224992)) (node (lf 3211569) (lf 8117414165925346115632) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 286727) (lf 3277113) (lf 999903582692556848) (lf 286727)) (node (lf 105014032031887) (lf 1135032459349426276) (lf 105014032031887) (lf 105014032031887)) (node (lf 3825606689) (lf 1022421578413490188) (lf 3825606689) (lf 3825606689)) (node (lf 1892579) (lf 8117288046444081840142) (lf 1892579) (lf 1892579))) (node (node (lf 1812045835) (lf 3457387) (lf 999920076306743358) (lf 1812045835)) (node (lf 15637749927) (lf 9371972897029367824414) (lf 15637749927) (lf 15637749927)) (node (lf 5302231115) (lf 1022408385615937568) (lf 5302231115) (lf 5302231115)) (node (lf 1958091) (lf 1153024868632461332) (lf 1958091) (lf 1958091))) (node (node (lf 1204243) (lf 112155286667271) (lf 1204243) (lf 1204243)) (node (lf 97318457376912) (lf 9371864819434403758126) (lf 97318457376912) (lf 97318457376912)) (node (lf 122609439662223) (lf 1044959919931719728) (lf 122609439662223) (lf 122609439662223)) (node (lf 974947) (lf 1153018271965249562) (lf 974947) (lf 974947))) (node (node (lf 14698143899) (lf 927843786745823290) (lf 14698143899) (lf 14698143899)) (node (lf 1515673) (lf 9298185936127558189114) (lf 1515673) (lf 1515673)) (node (lf 999917328870719638) (lf 5903597691702104670220) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3195139) (lf 8117504229121800667168) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335435) (lf 3342661) (lf 7010609525898806263864) (lf 1335435)) (node (lf 270353) (lf 927828389891768350) (lf 270353) (lf 270353)) (node (lf 11953832472922519257092) (lf 1022418280012775438) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892455) (lf 7674692289463813898254) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017446539126980612) (lf 3441021) (lf 140751447720016) (lf 81000834017446539126980612)) (node (lf 12550758563) (lf 927843783054671916) (lf 12550758563) (lf 12550758563)) (node (lf 44535388921925) (lf 137999447425056) (lf 44535388921925) (lf 44535388921925)) (node (lf 2072813) (lf 7010483406417541988374) (lf 2072813) (lf 2072813))) (node (node (lf 7748434236364146507923) (lf 138547525812268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 7527109350565335220276) (lf 1482805) (lf 1482805)) (node (lf 114912858316945) (lf 1044959920737026108) (lf 114912858316945) (lf 114912858316945)) (node (lf 7852564533) (lf 7010501426313609642016) (lf 7852564533) (lf 7852564533))) (node (node (lf 10403094669) (lf 1144016568994218042) (lf 10403094669) (lf 10403094669)) (node (lf 9224227824150619963546) (lf 9298140910026889052236) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733373595) (lf 6936696424625011425292) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244301) (lf 999902482375606308) (lf 3244301) (lf 3244301)))) (node (node (node (lf 188423) (lf 3473751) (lf 8117423179721670639676) (lf 188423)) (node (lf 125906229469349) (lf 8412526032412612132894) (lf 125906229469349) (lf 125906229469349)) (node (lf 118210990497987) (lf 1130491477332590612) (lf 118210990497987) (lf 118210990497987)) (node (lf 1621353596925313064) (lf 1153042460416114702) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 113811198713999) (lf 783713205641134110) (lf 113811198713999) (lf 113811198713999)) (node (lf 34637904994319) (lf 1135020364117164076) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510062301325) (lf 1022431475628900388) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718439) (lf 846759199223808022) (lf 17114718439) (lf 17114718439))) (node (node (lf 10256777027746147745798) (lf 981880382318559239) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101716973740197) (lf 8043744285419708792884) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134467) (lf 140752723673156) (lf 14430134467) (lf 14430134467)) (node (lf 2089211) (lf 8560081971703559094304) (lf 2089211) (lf 2089211))) (node (node (lf 846764701211852940) (lf 963883579015348302) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 16980091061) (lf 8412697199984778100822) (lf 16980091061) (lf 16980091061)) (node (lf 1810651) (lf 1153018271025725452) (lf 1810651) (lf 1810651)) (node (lf 3227927) (lf 7010609516003201613862) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1253511) (lf 3408225) (lf 999920076172525628) (lf 1253511)) (node (lf 15503581351) (lf 7896134291938117009438) (lf 15503581351) (lf 15503581351)) (node (lf 5973286983) (lf 1022431474689376278) (lf 5973286983) (lf 5973286983)) (node (lf 892971) (lf 999887088138846228) (lf 892971) (lf 892971))) (node (node (lf 3288473613) (lf 1035914784774340638) (lf 3288473613) (lf 3288473613)) (node (lf 105015105904783) (lf 1144052852273938476) (lf 105015105904783) (lf 105015105904783)) (node (lf 12322920481182758551622) (lf 137999850078246) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 17248919729) (lf 140747555405846) (lf 17248919729) (lf 17248919729))) (node (node (lf 5973155865) (lf 927840488345157684) (lf 5973155865) (lf 5973155865)) (node (lf 12416508055) (lf 8486421110491804434490) (lf 12416508055) (lf 12416508055)) (node (lf 48934106488855) (lf 140754334384208) (lf 48934106488855) (lf 48934106488855)) (node (lf 1720444884832141422) (lf 8560136014899087638560) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 34636696838159) (lf 1135024762902249558) (lf 34636696838159) (lf 34636696838159)) (node (lf 105015911243935) (lf 9371981942711529554020) (lf 105015911243935) (lf 105015911243935)) (node (lf 140202699514015) (lf 6124994650483552600078) (lf 140202699514015) (lf 140202699514015)) (node (lf 3260711) (lf 1153042462026727462) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 286739) (lf 3473723) (lf 1153030368069730352) (lf 286739)) (node (lf 122606218043535) (lf 1135033558861054054) (lf 122606218043535) (lf 122606218043535)) (node (lf 1441185969377509408) (lf 124803965714444) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 57731139018789) (lf 6936714440123032567822) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10403029131) (lf 3359091) (lf 999913479639531588) (lf 10403029131)) (node (lf 12416589993) (lf 837765192095219756) (lf 12416589993) (lf 12416589993)) (node (lf 6107521035) (lf 1022418281220735008) (lf 6107521035) (lf 6107521035)) (node (lf 2056395) (lf 1153030366190682132) (lf 2056395) (lf 2056395))) (node (node (lf 5570207763) (lf 117656804573228) (lf 5570207763) (lf 5570207763)) (node (lf 3557187603) (lf 8043744282121173909550) (lf 3557187603) (lf 3557187603)) (node (lf 8781587041621250719886) (lf 1022420481854636088) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 811059) (lf 8117414153830718210074) (lf 811059) (lf 811059))) (node (node (lf 14698111115) (lf 981886982274367546) (lf 14698111115) (lf 14698111115)) (node (lf 34638710399003) (lf 9372080998813587701818) (lf 34638710399003) (lf 34638710399003)) (node (lf 1794139) (lf 5903624713299868942348) (lf 1794139) (lf 1794139)) (node (lf 3482023) (lf 140748226494496) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597603) (lf 3342663) (lf 1153024871048380472) (lf 1597603)) (node (lf 1335331) (lf 1035914782559272990) (lf 1335331) (lf 1335331)) (node (lf 13758963909) (lf 1022431474152505358) (lf 13758963909) (lf 13758963909)) (node (lf 108203214782563297027211302) (lf 8117423154432903200782) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13758505101) (lf 3359103) (lf 1153049061915164752) (lf 13758505101)) (node (lf 33538393350181) (lf 1035930175722176556) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132727140365) (lf 138003608764448) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980484301) (lf 999887088273063958) (lf 16980484301) (lf 16980484301))) (node (node (lf 1243022086067363844) (lf 139647037456428) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 29140480991253) (lf 8486340042399976734772) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432081) (lf 1022424880303865918) (lf 14027432081) (lf 14027432081)) (node (lf 17248886969) (lf 6789149504627947126816) (lf 17248886969) (lf 17248886969))) (node (node (lf 14832328845) (lf 1026932874152804428) (lf 14832328845) (lf 14832328845)) (node (lf 4094124085) (lf 9298194953222417596492) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956933029675210) (lf 720652912099065868) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211535) (lf 1153025969217847332) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1237127) (lf 3227993) (lf 8117450201319434911804) (lf 1237127)) (node (lf 1026919682161262724) (lf 7600896314765679738910) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 118211393151171) (lf 1022424877485293588) (lf 118211393151171) (lf 118211393151171)) (node (lf 1908967) (lf 7010438369321756573716) (lf 1908967) (lf 1908967))) (node (node (lf 113811198828687) (lf 837756396002066439) (lf 113811198828687) (lf 113811198828687)) (node (lf 91277957943850287122169870) (lf 1035945568885194796) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886822541) (lf 138003608797220) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718383) (lf 7231979443291280621590) (lf 17114718383) (lf 17114718383))) (node (node (lf 14429642899) (lf 1035923580733145134) (lf 14429642899) (lf 14429642899)) (node (lf 101716973625493) (lf 8486484157588052852788) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832787653) (lf 124809469542470) (lf 14832787653) (lf 14832787653)) (node (lf 68727329366109) (lf 7674674284960909033504) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 990895282450497676) (lf 1035941173053407310) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 4228341791) (lf 9298185951520720978006) (lf 4228341791) (lf 4228341791)) (node (lf 1810637) (lf 1153024868095590412) (lf 1810637) (lf 1810637)) (node (lf 3162395) (lf 999902482509824038) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1253509) (lf 3391845) (lf 140752388063292) (lf 1253509)) (node (lf 3288670247) (lf 9298086841542593069086) (lf 3288670247) (lf 3288670247)) (node (lf 7047028805) (lf 138003608682518) (lf 7047028805) (lf 7047028805)) (node (lf 811083) (lf 999889287162134548) (lf 811083) (lf 811083))) (node (node (lf 5436219409) (lf 1134993976576671774) (lf 5436219409) (lf 5436219409)) (node (lf 131404458745999) (lf 9371756733043346669614) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858300615) (lf 140752723427366) (lf 114912858300615) (lf 114912858300615)) (node (lf 15638077617) (lf 140752387751958) (lf 15638077617) (lf 15638077617))) (node (node (lf 10805780629) (lf 981883683873701940) (lf 10805780629) (lf 10805780629)) (node (lf 104465954128038) (lf 8486430117691059191866) (lf 104465954128038) (lf 104465954128038)) (node (lf 12618104419557713788998) (lf 127558583386200) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 14093884496544902529086) (lf 8117423164328507850784) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88521357615255) (lf 1026940570734198874) (lf 88521357615255) (lf 88521357615255)) (node (lf 17114325167) (lf 1022395190134030348) (lf 17114325167) (lf 17114325167)) (node (lf 1144036915530023070) (lf 999881590177972238) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3440941) (lf 7674674293757002055728) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 1153035865627951152) (lf 1204357)) (node (lf 8191075032088930599054) (lf 1144040758250029158) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13356277955) (lf 124809469067276) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132933) (lf 999890386271125518) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 11476787339) (lf 3539315) (lf 999913479773749318) (lf 11476787339)) (node (lf 3154485291) (lf 837768490630152236) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 1022421579755667488) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 6936669408524805292054) (lf 1941613) (lf 1941613))) (node (node (lf 10403094675) (lf 125353251864620) (lf 10403094675) (lf 10403094675)) (node (lf 12550840499) (lf 8412697177994545545262) (lf 12550840499) (lf 12550840499)) (node (lf 1712209) (lf 1022438074040942648) (lf 1712209) (lf 1712209)) (node (lf 2056403) (lf 1153025968546758682) (lf 2056403) (lf 2056403))) (node (node (lf 120409073901723) (lf 1026922978682372154) (lf 120409073901723) (lf 120409073901723)) (node (lf 94905178124558541550600218) (lf 9371873843126332932172) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12765696388745191309338) (lf 999880490532110348) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3178761) (lf 6936723459416915230756) (lf 3178761) (lf 3178761)))) (node (node (node (lf 303109) (lf 3457359) (lf 999907981276004408) (lf 303109)) (node (lf 12013838499) (lf 7600842271570151194654) (lf 12013838499) (lf 12013838499)) (node (lf 8412634141899923931268) (lf 1022438071222370318) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1071984270166999238) (lf 8117459183229922230286) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 81604190059559036492267526) (lf 3473791) (lf 1044957174105440348) (lf 81604190059559036492267526)) (node (lf 59926403915789) (lf 963882476215304236) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939107644646129676) (lf 140754333990944) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449927727) (lf 6936723451720333836310) (lf 7449927727) (lf 7449927727))) (node (node (lf 12147925139) (lf 837765197262700590) (lf 12147925139) (lf 12147925139)) (node (lf 33538661720085) (lf 8043699249423435006004) (lf 33538661720085) (lf 33538661720085)) (node (lf 5839151123) (lf 1022425980218163268) (lf 5839151123) (lf 5839151123)) (node (lf 1900728) (lf 6789194540624220913696) (lf 1900728) (lf 1900728))) (node (node (lf 14832378005) (lf 1035940073541779532) (lf 14832378005) (lf 14832378005)) (node (lf 68723570860085) (lf 8486466157483194499150) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224371956382669815962) (lf 7010501415318493364236) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178773) (lf 122056797257764) (lf 3178773) (lf 3178773)))) (node (node (node (lf 139269) (lf 3359067) (lf 1153030368875036732) (lf 139269)) (node (lf 10846892702916925472774) (lf 8486340030305348829214) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7896134315035445444742) (lf 1022438071625023508) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1908965) (lf 1153006176934510612) (lf 1908965) (lf 1908965))) (node (node (lf 7600842271574581174406) (lf 963857187447488519) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 97318524510351) (lf 1035947767908483116) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707800064226900869260) (lf 1022418281623388198) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040927409) (lf 1153025968278323222) (lf 16040927409) (lf 16040927409))) (node (node (lf 2214797335) (lf 1135002772669693998) (lf 2214797335) (lf 2214797335)) (node (lf 828761849185206420) (lf 9371972909123995729972) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14765670596) (lf 124808529117264) (lf 14765670596) (lf 14765670596)) (node (lf 14020088513050138345532) (lf 8560118000500578123808) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 18144022454287) (lf 1135020364855738446) (lf 18144022454287) (lf 18144022454287)) (node (lf 8523341855) (lf 9372081014206750490710) (lf 8523341855) (lf 8523341855)) (node (lf 140202699612375) (lf 8117450174931155845132) (lf 140202699612375) (lf 140202699612375)) (node (lf 3490079) (lf 1153025969352065062) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1384593) (lf 3408231) (lf 999907981678657598) (lf 1384593)) (node (lf 3825541157) (lf 8486466131094915432478) (lf 3825541157) (lf 3825541157)) (node (lf 13490512069) (lf 1022420479841370138) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133264657432618) (lf 6936804515414115024916) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14026940559) (lf 1144001175831429150) (lf 14026940559) (lf 14026940559)) (node (lf 8781505959783715651726) (lf 8043618181331607306286) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912858267791) (lf 1022420481317765168) (lf 114912858267791) (lf 114912858267791)) (node (lf 1071986469257216176) (lf 7305631313796454940698) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 50031738740763) (lf 1035926879402246196) (lf 50031738740763) (lf 50031738740763)) (node (lf 104465551376534) (lf 8486466146488078221370) (lf 104465551376534) (lf 104465551376534)) (node (lf 122609976631495) (lf 17181925464) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153061709118554302) (lf 7674728328156437577760) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 88521357582479) (lf 1135026961791287386) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228358193) (lf 1022401787203895308) (lf 4228358193) (lf 4228358193)) (node (lf 6241787937) (lf 7305604285601620901902) (lf 6241787937) (lf 6241787937)) (node (lf 3408175) (lf 7010609521500759752752) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 999920075367219248) (lf 1204359)) (node (lf 8191210140077751713934) (lf 783713199668428830) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14161600707) (lf 140754333827084) (lf 14161600707) (lf 14161600707)) (node (lf 1062977070778040516) (lf 999895883829346318) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 999920076843614278) (lf 7453250302387237781643)) (node (lf 3959775267) (lf 1026919677798285356) (lf 3959775267) (lf 3959775267)) (node (lf 14698504387) (lf 1022425977802244128) (lf 14698504387) (lf 14698504387)) (node (lf 8389501005) (lf 1153006177068728342) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013723795) (lf 126450682658823) (lf 12013723795) (lf 12013723795)) (node (lf 1466531) (lf 9298185929530488422446) (lf 1466531) (lf 1466531)) (node (lf 5436465169) (lf 1022431477239513148) (lf 5436465169) (lf 5436465169)) (node (lf 1728691) (lf 140752387784730) (lf 1728691) (lf 1728691))) (node (node (lf 10805797013) (lf 1135009369000722439) (lf 10805797013) (lf 10805797013)) (node (lf 105016045559963) (lf 9298122895628379537484) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610379350219) (lf 999881590043754508) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293449) (lf 1153018272636338212) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1351813) (lf 3244369) (lf 140752388030520) (lf 1351813)) (node (lf 55528894341157) (lf 9297942726354516951070) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 140752723230734) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 1153035863346249742) (lf 1908841) (lf 1908841))) (node (node (lf 81605370723245044522893318) (lf 139647037456389) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 90673421238057828838834188) (lf 1135019264605519916) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 112713566560397) (lf 1022420480512458788) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958119) (lf 1153018271696814102) (lf 1958119) (lf 1958119))) (node (node (lf 1482901) (lf 963865986695086126) (lf 1482901) (lf 1482901)) (node (lf 93091568025198314593337364) (lf 8043708256622689763380) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1794259) (lf 138001863344196) (lf 1794259) (lf 1794259)) (node (lf 1040507) (lf 7674638256163890004000) (lf 1040507) (lf 1040507))) (node (node (lf 12684796045) (lf 1144026463994478597) (lf 12684796045) (lf 12684796045)) (node (lf 8389107757) (lf 8486529207877977800782) (lf 8389107757) (lf 8389107757)) (node (lf 68725718605901) (lf 6936768482219049484300) (lf 68725718605901) (lf 68725718605901)) (node (lf 3293461) (lf 999895885439959078) (lf 3293461) (lf 3293461)))) (node (node (node (lf 335897) (lf 3490139) (lf 1153035866433257532) (lf 335897)) (node (lf 11745435815) (lf 7896125284738862252062) (lf 11745435815) (lf 11745435815)) (node (lf 8486466157489704943750) (lf 1130491477466808342) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908937) (lf 7010483405318030360596) (lf 1908937) (lf 1908937))) (node (node (lf 2214731791) (lf 981871589245796382) (lf 2214731791) (lf 2214731791)) (node (lf 131404458762415) (lf 1135032458745249836) (lf 131404458762415) (lf 131404458762415)) (node (lf 1695823) (lf 1022425978204897318) (lf 1695823) (lf 1695823)) (node (lf 17248919785) (lf 1153030366324899862) (lf 17248919785) (lf 17248919785))) (node (node (lf 3825410069) (lf 837768495663366196) (lf 3825410069) (lf 3825410069)) (node (lf 12416606375) (lf 7600977394952135344186) (lf 12416606375) (lf 12416606375)) (node (lf 14765555860) (lf 138003609157712) (lf 14765555860) (lf 14765555860)) (node (lf 1153060609606779068) (lf 7674692299359418548256) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 34636831121423) (lf 1026938371710943318) (lf 34636831121423) (lf 34636831121423)) (node (lf 69823216607263) (lf 9298194960918998990938) (lf 69823216607263) (lf 69823216607263)) (node (lf 140202699612319) (lf 140752387670028) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227941) (lf 999913477626265638) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1646761) (lf 3260777) (lf 1153035866567475262) (lf 1646761)) (node (lf 7046897705) (lf 8486484145493424947230) (lf 7046897705) (lf 7046897705)) (node (lf 15638012101) (lf 124804905238554) (lf 15638012101) (lf 15638012101)) (node (lf 1941707) (lf 7674692292762348781588) (lf 1941707) (lf 1941707))) (node (node (lf 11879587985) (lf 102263507337260) (lf 11879587985) (lf 11879587985)) (node (lf 3288719405) (lf 9371783754641110941742) (lf 3288719405) (lf 3288719405)) (node (lf 122609439695047) (lf 1022431476434206768) (lf 122609439695047) (lf 122609439695047)) (node (lf 974965) (lf 999889287564787738) (lf 974965) (lf 974965))) (node (node (lf 10404368998033136959498) (lf 1144013269854748679) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1405154423310975000) (lf 8486484160886587736122) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122060220809414) (lf 127558584352872) (lf 122060220809414) (lf 122060220809414)) (node (lf 17249067261) (lf 8117459193125526880288) (lf 17249067261) (lf 17249067261))) (node (node (lf 122606352326799) (lf 1144034161180262490) (lf 122606352326799) (lf 122606352326799)) (node (lf 4228259873) (lf 1022408384273760268) (lf 4228259873) (lf 4228259873)) (node (lf 193520221159456) (lf 6493974567954688507918) (lf 193520221159456) (lf 193520221159456)) (node (lf 3375413) (lf 999902483180912688) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155659) (lf 3309881) (lf 1153025970023153712) (lf 155659)) (node (lf 122606218076303) (lf 1135032459483644004) (lf 122606218076303) (lf 122606218076303)) (node (lf 1441185969646010416) (lf 1022424876948422668) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1859779) (lf 999887087736193038) (lf 1859779) (lf 1859779))) (node (node (lf 1812062219) (lf 3506539) (lf 1153042463637340222) (lf 1812062219)) (node (lf 11879653541) (lf 9298194927933650157598) (lf 11879653541) (lf 11879653541)) (node (lf 6107537483) (lf 1130494776672829472) (lf 6107537483) (lf 6107537483)) (node (lf 1958059) (lf 999903580813508628) (lf 1958059) (lf 1958059))) (node (node (lf 1543675923) (lf 113258623778860) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 8486430111093989425198) (lf 1466419) (lf 1466419)) (node (lf 131405532684431) (lf 140749300326448) (lf 131405532684431) (lf 131405532684431)) (node (lf 974931) (lf 999900282681229338) (lf 974931) (lf 974931))) (node (node (lf 12550627475) (lf 927843786880041018) (lf 12550627475) (lf 12550627475)) (node (lf 12416622761) (lf 9371972912422530613306) (lf 12416622761) (lf 12416622761)) (node (lf 5973401673) (lf 6493893502061884063756) (lf 5973401673) (lf 5973401673)) (node (lf 3260675) (lf 999913477223612448) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597579) (lf 3162439) (lf 7674692312553558081592) (lf 1597579)) (node (lf 10805829785) (lf 963857187447603230) (lf 10805829785) (lf 10805829785)) (node (lf 11953940559313576148996) (lf 1022420479036063758) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731273252903) (lf 8117414147233648443406) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9887797121270128132100) (lf 3473789) (lf 999920077514702928) (lf 9887797121270128132100)) (node (lf 12550758539) (lf 963872580610506796) (lf 12550758539) (lf 12550758539)) (node (lf 42336231399437) (lf 1022438072430329888) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941709) (lf 7231844335302459260950) (lf 1941709) (lf 1941709))) (node (node (lf 1220629) (lf 139646432804869) (lf 1220629) (lf 1220629)) (node (lf 31339638579237) (lf 7600896326860307644468) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027448521) (lf 1130531062436134972) (lf 14027448521) (lf 14027448521)) (node (lf 8523800679) (lf 999889287967440928) (lf 8523800679) (lf 8523800679))) (node (node (lf 12684845205) (lf 927853682484691020) (lf 12684845205) (lf 12684845205)) (node (lf 9224218816401005428890) (lf 9371927886321861476428) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245066907) (lf 7010483400919983849484) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260685) (lf 8560136017098110894116) (lf 3260685) (lf 3260685)))) (node (node (node (lf 319495) (lf 3490135) (lf 999903583497863228) (lf 319495)) (node (lf 810740302977712260) (lf 9297969747952281223198) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 118211393167559) (lf 1022407285298987028) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257893) (lf 140752387686414) (lf 15638257893) (lf 15638257893))) (node (node (lf 96217938911371) (lf 810734803271188510) (lf 96217938911371) (lf 96217938911371)) (node (lf 25841409253391) (lf 1144027563506122796) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323533) (lf 124805576327204) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911055) (lf 8117414151631694954518) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671562903) (lf 981880385338818606) (lf 10671562903) (lf 10671562903)) (node (lf 101716973740181) (lf 9298122882434240004148) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134419) (lf 1022431477910601798) (lf 14430134419) (lf 14430134419)) (node (lf 2056411) (lf 1153018272367902752) (lf 2056411) (lf 2056411))) (node (node (lf 990879889287708812) (lf 981897977524863054) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 138551150198964) (lf 8486484176279750525014) (lf 138551150198964) (lf 138551150198964)) (node (lf 14832853197) (lf 7010609501709550452748) (lf 14832853197) (lf 14832853197)) (node (lf 3277079) (lf 7674692302657953431590) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1384583) (lf 3490145) (lf 8560280145480326545468) (lf 1384583)) (node (lf 8486285992611741450374) (lf 8043708244528061857822) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028807) (lf 124804636803094) (lf 7047028807) (lf 7047028807)) (node (lf 909411) (lf 8560009907512451268628) (lf 909411) (lf 909411))) (node (node (lf 5435957261) (lf 1134993975837704197) (lf 5435957261) (lf 5435957261)) (node (lf 105015105872015) (lf 6862999539014284247086) (lf 105015105872015) (lf 105015105872015)) (node (lf 12322785372643846045710) (lf 124809469280294) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 15906513073) (lf 999920073622388758) (lf 15906513073) (lf 15906513073))) (node (node (lf 10268893333) (lf 963869285364187188) (lf 10268893333) (lf 10268893333)) (node (lf 12819259543) (lf 9298077849736501100602) (lf 12819259543) (lf 12819259543)) (node (lf 65426915254295) (lf 124809334456408) (lf 65426915254295) (lf 65426915254295)) (node (lf 14093884496544902529086) (lf 1153024869437767712) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10551816850933027127318) (lf 1144031962022789206) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 140200551866543) (lf 9372081021903331885156) (lf 140200551866543) (lf 140200551866543)) (node (lf 1144036915530088654) (lf 7010438366023221690382) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3309863) (lf 140752387883046) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548883) (lf 3506491) (lf 936845485422542896) (lf 548883)) (node (lf 122608365592727) (lf 1135033558995271782) (lf 122608365592727) (lf 122608365592727)) (node (lf 1441184869865881632) (lf 137998105247756) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 107598678076773038304280644) (lf 999889286759481358) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11476770955) (lf 3391859) (lf 8560226106682844512324) (lf 11476770955)) (node (lf 15637815465) (lf 1026916379263352876) (lf 15637815465) (lf 15637815465)) (node (lf 13893214411) (lf 1022420480244023328) (lf 13893214411) (lf 13893214411)) (node (lf 2056363) (lf 999920073488171028) (lf 2056363) (lf 2056363))) (node (node (lf 1812127763) (lf 119855693643820) (lf 1812127763) (lf 1812127763)) (node (lf 3959840803) (lf 8486466139891008454702) (lf 3959840803) (lf 3959840803)) (node (lf 8781650092566125297806) (lf 1022424879901212728) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 679987) (lf 999902481704517658) (lf 679987) (lf 679987))) (node (node (lf 14698373275) (lf 981886979388424199) (lf 14698373275) (lf 14698373275)) (node (lf 33539064487979) (lf 7896134317226884448332) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398212635) (lf 6936642381429482881036) (lf 51133398212635) (lf 51133398212635)) (node (lf 3514795) (lf 999920074293477408) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 8117423177522647384120) (lf 7158066364012550996100)) (node (lf 2617548835) (lf 1134993975837818910) (lf 2617548835) (lf 2617548835)) (node (lf 125907840344261) (lf 1130517865209397262) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407277777095) (lf 999903580410855438) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 918813498284261508) (lf 3383707) (lf 122060555386968) (lf 918813498284261508)) (node (lf 26941055082509) (lf 1135009369000722476) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132458639373) (lf 1044959918857977888) (lf 51132458639373) (lf 51132458639373)) (node (lf 1957999) (lf 8560009908611962896406) (lf 1957999) (lf 1957999))) (node (node (lf 10268876947) (lf 810743599364210734) (lf 10268876947) (lf 10268876947)) (node (lf 33538930286629) (lf 9297996781644673400884) (lf 33538930286629) (lf 33538930286629)) (node (lf 941365585509941392) (lf 1022431477373730878) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2097384) (lf 999890387479085088) (lf 2097384) (lf 2097384))) (node (node (lf 14832607387) (lf 1026932871938015239) (lf 14832607387) (lf 14832607387)) (node (lf 4094124077) (lf 9371981929517390020684) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029675162) (lf 8117288045344570212364) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244303) (lf 1153029267752779812) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1368199) (lf 3277145) (lf 1153029269363392572) (lf 1368199)) (node (lf 1026919682362613892) (lf 7896044219945569435678) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 127007486173379) (lf 1022425976996937748) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638257865) (lf 7231817312605183361044) (lf 15638257865) (lf 15638257865))) (node (node (lf 6420178585566483398790) (lf 837756401169678366) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 91277957943849737030778894) (lf 1135024762163740716) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306960629901) (lf 1044959919126413348) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040714415) (lf 7674701301061115166742) (lf 16040714415) (lf 16040714415))) (node (node (lf 14429708439) (lf 1035923578652311559) (lf 14429708439) (lf 14429708439)) (node (lf 103915996881045) (lf 9298140896832749518900) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832787605) (lf 138003609075782) (lf 14832787605) (lf 14832787605)) (node (lf 14020088513050675347548) (lf 828750298272432160) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 990895282853150860) (lf 1135020364117164037) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 8523341883) (lf 9371972927815693402198) (lf 8523341883) (lf 8523341883)) (node (lf 2072797) (lf 999903580276637708) (lf 2072797) (lf 2072797)) (node (lf 3195163) (lf 8560136018197622521894) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1384581) (lf 3424613) (lf 1153049060572987452) (lf 1384581)) (node (lf 3825541159) (lf 9371873817837565493278) (lf 3825541159) (lf 3825541159)) (node (lf 5973352521) (lf 140754333909014) (lf 5973352521) (lf 5973352521)) (node (lf 811051) (lf 6936723450620822208532) (lf 811051) (lf 811051))) (node (node (lf 9731956877) (lf 1144001175226662917) (lf 9731956877) (lf 9731956877)) (node (lf 7010555477762724118670) (lf 7527109347266800336942) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609573945547) (lf 140754334040102) (lf 122609573945547) (lf 122609573945547)) (node (lf 17248690353) (lf 6125039693076896153626) (lf 17248690353) (lf 17248690353))) (node (node (lf 12416393365) (lf 1026919680013271092) (lf 12416393365) (lf 12416393365)) (node (lf 104465954128022) (lf 9298086856935755857978) (lf 104465954128022) (lf 104465954128022)) (node (lf 12618104419557713788950) (lf 138004279394392) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 141304358756543) (lf 999903581618815008) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 88521357615247) (lf 1026940570868416602) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114325151) (lf 1022398488668962828) (lf 17114325151) (lf 17114325151)) (node (lf 1144036915261587614) (lf 1153003977508569102) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3457325) (lf 8117396151526836600880) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 990888681219489840) (lf 1335429)) (node (lf 8191210140627843104918) (lf 1144052852743716988) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624713411) (lf 138003608600588) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132901) (lf 1153012773601722382) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 13624270987) (lf 3252619) (lf 1153035867104346182) (lf 13624270987)) (node (lf 3020251171) (lf 918833285130780716) (lf 3020251171) (lf 3020251171)) (node (lf 13893198019) (lf 1130507970812559392) (lf 13893198019) (lf 13893198019)) (node (lf 8389501029) (lf 7010456384819777716246) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013707411) (lf 125351036813319) (lf 12013707411) (lf 12013707411)) (node (lf 12148170915) (lf 8486484154289517969454) (lf 12148170915) (lf 12148170915)) (node (lf 44535523156041) (lf 138003608961080) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056371) (lf 8117459189826991996954) (lf 2056371) (lf 2056371))) (node (node (lf 120409073868947) (lf 1035930177937129530) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178115550791936065562) (lf 8043744298613848326220) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584816600607743361050) (lf 8559955859918876213260) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211529) (lf 6936768495413189017636) (lf 3211529) (lf 3211529)))) (node (node (node (lf 565253) (lf 3490127) (lf 999913478834225208) (lf 565253)) (node (lf 11476983971) (lf 7895990176750040891422) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 124809469083662) (lf 1630279) (lf 1630279)) (node (lf 1071984270166999206) (lf 1153030365788028942) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 81605370651179753903570950) (lf 3506559) (lf 140752388325468) (lf 81605370651179753903570950)) (node (lf 90671650296583557193433100) (lf 981896874993221676) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912724082885) (lf 1022408385884373028) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735119) (lf 999890386807996438) (lf 8523735119) (lf 8523735119))) (node (node (lf 12147957909) (lf 918829990421299246) (lf 12147957909) (lf 12147957909)) (node (lf 64325524299813) (lf 8412634130898297126964) (lf 64325524299813) (lf 64325524299813)) (node (lf 6107586627) (lf 1022431477776384068) (lf 6107586627) (lf 6107586627)) (node (lf 17181769912) (lf 6936768493214165762080) (lf 17181769912) (lf 17181769912))) (node (node (lf 12684894349) (lf 1135019264605519877) (lf 12684894349) (lf 12684894349)) (node (lf 68723570860077) (lf 9371909873022863589454) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810525) (lf 999889286625263628) (lf 1810525) (lf 1810525)) (node (lf 3195157) (lf 999920074561912868) (lf 3195157) (lf 3195157)))) (node (node (node (lf 204817) (lf 3391835) (lf 936852082492309564) (lf 204817)) (node (lf 88859811084653856798556166) (lf 9297996769550045495326) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486430125394151096454) (lf 124809469132820) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241481) (lf 6493974571253223391252) (lf 15638241481) (lf 15638241481))) (node (node (lf 7600842271574514024582) (lf 963857190736281630) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015240155303) (lf 1135026961187029036) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898132620) (lf 1130504672680280102) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17248936145) (lf 999906879482658838) (lf 17248936145) (lf 17248936145))) (node (node (lf 3825410071) (lf 1144009971790233646) (lf 3825410071) (lf 3825410071)) (node (lf 846776247694688404) (lf 9298194940028278063156) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14765670548) (lf 138002668650576) (lf 14765670548) (lf 14765670548)) (node (lf 114852565098911132447113276) (lf 1153022670414479392) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 34636831121435) (lf 1144027563976278094) (lf 34636831121435) (lf 34636831121435)) (node (lf 34638576082975) (lf 8486529214475047567450) (lf 34638576082975) (lf 34638576082975)) (node (lf 122610245099679) (lf 999906878811570188) (lf 122610245099679) (lf 122610245099679)) (node (lf 3522847) (lf 8117459196424061763622) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1646737) (lf 3424615) (lf 1153030369009254462) (lf 1646737)) (node (lf 7046766629) (lf 9298122870339612098590) (lf 7046766629) (lf 7046766629)) (node (lf 14027399367) (lf 1022424877887946778) (lf 14027399367) (lf 14027399367)) (node (lf 1958125) (lf 7674674278363839266836) (lf 1958125) (lf 1958125))) (node (node (lf 10805715085) (lf 95666437472300) (lf 10805715085) (lf 10805715085)) (node (lf 8781505959783715618958) (lf 8412553062806469427246) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131406606508239) (lf 1130506872374657072) (lf 131406606508239) (lf 131406606508239)) (node (lf 1153052362329948336) (lf 999887088541499418) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 50031738707987) (lf 1135006071070359604) (lf 50031738707987) (lf 50031738707987)) (node (lf 1515577) (lf 9298122885732774887482) (lf 1515577) (lf 1515577)) (node (lf 122609976631447) (lf 138003609256028) (lf 122609976631447) (lf 122609976631447)) (node (lf 1153061709118423230) (lf 882793493800976416) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 105014166282391) (lf 1135026961925505114) (lf 105014166282391) (lf 105014166282391)) (node (lf 4228358177) (lf 1022405085738827788) (lf 4228358177) (lf 4228358177)) (node (lf 5973352481) (lf 999883789201260558) (lf 5973352481) (lf 5973352481)) (node (lf 3457327) (lf 7674692308155511570480) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 1153042462697816112) (lf 1335431)) (node (lf 1318945) (lf 810734797835304990) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 1022405085873045518) (lf 14161633475) (lf 14161633475)) (node (lf 1062977070778040484) (lf 1153018271159943182) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1155085) (lf 3375485) (lf 1153042464174211142) (lf 1155085)) (node (lf 11745452195) (lf 1135006070465789996) (lf 11745452195) (lf 11745452195)) (node (lf 14698504331) (lf 1022431475360464928) (lf 14698504331) (lf 14698504331)) (node (lf 8389500973) (lf 6125039690877872898070) (lf 8389500973) (lf 8389500973))) (node (node (lf 14161207443) (lf 126452897726508) (lf 14161207443) (lf 14161207443)) (node (lf 1466515) (lf 9371972905825460846638) (lf 1466515) (lf 1466515)) (node (lf 5436448841) (lf 124807186939964) (lf 5436448841) (lf 5436448841)) (node (lf 137454121795762) (lf 6125057710773940551712) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 10805797005) (lf 1135009369739460666) (lf 10805797005) (lf 10805797005)) (node (lf 105015911276715) (lf 9371909871923351961676) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610379350171) (lf 6936669403027247153164) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326217) (lf 7010609514903689986084) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1613957) (lf 3260753) (lf 7231979464182001549372) (lf 1613957)) (node (lf 88253503491431971867082756) (lf 9371729702649489375262) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217785703672605851654) (lf 140754333843470) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498665) (lf 122055320862734) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 96216999387275) (lf 86870344433694) (lf 96216999387275) (lf 96216999387275)) (node (lf 90673421238059478307602444) (lf 1144026463994478636) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793849485) (lf 1130506871569350692) (lf 121509793849485) (lf 121509793849485)) (node (lf 2089199) (lf 999900282412793878) (lf 2089199) (lf 2089199))) (node (node (lf 1237015) (lf 963865983540641799) (lf 1237015) (lf 1237015)) (node (lf 93091568025196665124454420) (lf 8486430114392524308532) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1728707) (lf 1022438074846249028) (lf 1728707) (lf 1728707)) (node (lf 1007707) (lf 792721501253402656) (lf 1007707) (lf 1007707))) (node (node (lf 14832279693) (lf 1144026464464650316) (lf 14832279693) (lf 14832279693)) (node (lf 68723570810925) (lf 9371972923417646891086) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389369933) (lf 7010555458514021908492) (lf 8389369933) (lf 8389369933)) (node (lf 3326229) (lf 1153018272770555942) (lf 3326229) (lf 3326229)))) (node (node (node (lf 79791760605869320014184452) (lf 3539291) (lf 990895278289256508) (lf 79791760605869320014184452)) (node (lf 15503532199) (lf 8043699237328807100446) (lf 15503532199) (lf 15503532199)) (node (lf 1646665) (lf 1022418280549646358) (lf 1646665) (lf 1646665)) (node (lf 1908905) (lf 7231844334202947633172) (lf 1908905) (lf 1908905))) (node (node (lf 3288473615) (lf 1026907585385365534) (lf 3288473615) (lf 3288473615)) (node (lf 131403519221903) (lf 1144039658134208556) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523106831) (lf 1022431475763118118) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906709713) (lf 8117504223624242528278) (lf 15906709713) (lf 15906709713))) (node (node (lf 5972893717) (lf 837768495797583924) (lf 5972893717) (lf 5972893717)) (node (lf 12416606359) (lf 7896125300132025040954) (lf 12416606359) (lf 12416606359)) (node (lf 1761367) (lf 1044959922079203408) (lf 1761367) (lf 1761367)) (node (lf 9445872513899808129212) (lf 846764696781946912) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 17044242358287) (lf 1026938371845161046) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325103) (lf 9371981937213971415130) (lf 12819325103) (lf 12819325103)) (node (lf 140202699579599) (lf 1153002877996924942) (lf 140202699579599) (lf 140202699579599)) (node (lf 3260709) (lf 1153035864956862502) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7379454317793767374980) (lf 3309929) (lf 990896377800884286) (lf 7379454317793767374980)) (node (lf 11342766245) (lf 9298140884738121613342) (lf 11342766245) (lf 11342766245)) (node (lf 15638077641) (lf 137999044771866) (lf 15638077641) (lf 15638077641)) (node (lf 1941675) (lf 846758099712180244) (lf 1941675) (lf 1941675))) (node (node (lf 14027071633) (lf 102258474057735) (lf 14027071633) (lf 14027071633)) (node (lf 11215841098488869093392) (lf 7896125293534955274286) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 113813078204559) (lf 124806381633584) (lf 113813078204559) (lf 113813078204559)) (node (lf 958563) (lf 6936723453919357091866) (lf 958563) (lf 958563))) (node (node (lf 10671579283) (lf 1144013270459334708) (lf 10671579283) (lf 10671579283)) (node (lf 12416622745) (lf 9298140900131284402234) (lf 12416622745) (lf 12416622745)) (node (lf 122060220809366) (lf 138004280361064) (lf 122060220809366) (lf 122060220809366)) (node (lf 2105599) (lf 999907979665391648) (lf 2105599) (lf 2105599))) (node (node (lf 122608365609119) (lf 1035953267547095140) (lf 122608365609119) (lf 122608365609119)) (node (lf 4094107697) (lf 1022413881831981068) (lf 4094107697) (lf 4094107697)) (node (lf 827491) (lf 6936696425724523053070) (lf 827491) (lf 827491)) (node (lf 3424565) (lf 8560136023695180660784) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p32351 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e8a90cc20f06e1349e07e807e9a370edc1da88f899b748ac38986832432488c91386550de61bc430e8731051a040401f807f225a336c3a48d2b077a0ec44804cdb8d061c4c31b80510e92283c4cf8cdb075e249266dcd2719b6189c68d522b8cba1cba914c0ff00fd489e90c8749244e34ac1de83b11555489e90c8749170a2b74912c3af1a55488e90c87490e5e34ac39986550712488c5c283ad16a5488e1c4865507760ec45955219a4321cca4f7c43b139127b64f789ed00fd1f6e3ed8796a4431c542ab479b8f3604a444487baa43f1e6444b883ca43b012c17c47dd912e1f7290dca09141601fa90cc74907020f1a90bc6ed0e5d485614c83b70729484e36182f4a423055c0b2856ea41f1d0c2e78760a41b0e549028598a4170dd41b6811b02d60542904c41d082a1552903c323064245ba8c2c7450d9a4612902c811103a217a901c7450d8a1dd288bc5fd222e2152900c7470b861d62870c74321c147fe07e822a9087226442151fd90d220da8fdc81d102121e644588788fef19d43fb880ca3f30bf416651f788a618d28fac8ad10121d9e39e87670e120e428f9d119113d44863a083cd02ea47b41c98673224147c62998590a3df1d040ba8594a3db0f34868479390aa08843c991eb90c617f28f4c8a310c91e2e450878b10ca46ba8abc60122ad479e1ea91c2a3cb1c9c3588764a3c703cc06851e18d121c642d951df887618a28b5c86722d54776214802ea3b7148c28651d9877a475e17e840aa3ab11f403f51d3892614f42e085b2a2e71d2486283a7218e0c8419191728b970f0c2e551d18a4613422e5c7490d5a172a3e6c89b0f99451e8a3805ea18b1d2434882a5054e4312403c861100d473e3c987e8a39b1a9c37851cb8d861bda8e4c8850ce9471e35f8772a38b1b0c17851c38e761ca43b451718e921c74190832322e216d28e0c78b1141458639f84870d3a45828dfc793113e1d428dec2a10d2546ee21984d0a373060c8cc51b78e3a155a8dac2650c6d46ce4578854a2d71cfc2ca85930cd245aa8d8c73d0ed546be11085fca35b114c86051ab8b9e1d728d4c3c30e92173c3528760a34f1adc3b551a58e761a7c1de82fd0eaa468e20591a19142228c40b48678e7622b445887930f16227c42b91a08f1f1e3c43351a18b2a164c33187010e9d467e29d857ea33b0a9c0c9916ca337060c8b6c3e10e9245b28ccc74906360f841d151878d3e461c3b251978a7e15040175195851e0c128c9c14f06e9464624d8497005d463e39e874f231b45648c5c73d0e4e1ac43b3462d8c0218b28c4c6050d8e114c31d5187a2b21d528c2c3e70ee9460e1f68774a3031814304826691031e4c4408674a2ff19d444f88af110121763c7885ca2fb1a742de917b8e7a45dc3a79179913e1e4c42a88ad21f945de24486b70e7a1bf43808765222a16428bac8a310ad45ce24f9171893a00ba8b7c495092200ba88ad11510ad21de43b88b2a2db0c6c1d4516b8e0e1d928b4c6070c1200ba8b3c7290ec94596453882f911620ba8b1c53b0b014586458878b10ae22b43c9889f0b7a1d3c3808590a2bf1cf43b3515d86361d241f082a122a5456e0a7836ea2b3453c45647f98e3a16123c8c7910ff11e3639e878c90ef226443b4883910619d28abc43b0c59452e0ba8ef68f1b0a541e9878c8edb1db48a582ca8fef222c442478d8eda22d43c687f705fa0b2a3b2c73d0ec9455618d915383060ea28a8c855229f22bc44f514d91161fda8a5c7f7111622d28a4c0d701aa008c0398150a28f22243cd5145882a115a8a1c03f012212f40575141807a09fc118824a8233150c2d741178232045c38f513f862a0e8289ec31306dd44ee01d816f00fd18ce30286330d2544e61188248a26f13bc297513589fa106c22a5133a25e44c422d845909e61054268513188ea11dc268512f89fa42fa78fc27104ee3c7a790c27b04ee3c82896c04f050601fa895c4930d2515d62ba871ea253014423c807ea24f39a43b78e648fb722743ed512582e208aa413c89b104d448e39d8809101e1e4c3c7889f10ba164c2ca87010cc61d5a890c70f0b2d447e3a186a90eb5447623f807ea2371b3c2895119915e202288bc8af10c544563c588b0a227053c10e44b38a32121425950c3a18616d2888c5190bf943762ff87250d364372887c31506ad44360588212a217180c30e51098f8a225c3d7510784760bec15c510585f60aea881c53d22031d1c24985b2a1ff04f40e450fd8e7a1adc24487650e0e164287dc8b90816206e3c8881aa1f305d41cc50f7a196218a87ac7550cca0e42879c7470a86174c24c85aca1e31d1c2a185d3093216d2877c6030866188a876c7230d3e0efc3a850eb8e920c6c1d050e58e7a43aa405c73d21ca1e4c44f90d910161e2c45890eb8ed21dac37e86610ea143661c9870321b143a645890e79146202a872c73d101222b41c987090ed1438e1848390a1c3173c3ac50df8bfe437611e8612a1b714642fc50d9872a19943a850d78e7a215442b87930f16227c458874f0cc21d9286ac73d0d720a543b390d38cea22c4441c8a31105434639f81750729433e17e86b907a6101c3b390cd902a432e45788aca1931a7c1de87548b97172c3b050c78b661c741d350c58b66430e2a4854b005d430630286c904ca18ea85fc41b08b942f6242843b09c9) (ReplayFast.packedGroup 6 0xa842d583bb0e461b0c01f861d0e72460c18d83df07420ea48a9818f034206bc45f8a09122a237c34f83d510e227fc32691b4917f00f4871910f07aa22fc46c823d0b763ee2887c03d125223c411e82211e51438e34b83bb0e4600f401f90e310e23eb4930823d0c9a246a871c03d125223c411e82211e49005e00b8719247d0aae1d583bd21c623e200bc5ab0e720aac00b50e3807600f4887401780d601bc92b801712e60c149354017802e495c49783d3007e18744b787210d2e21c41de88f880c300ec01e87ed12f5005e01f861d24ae25bc4bd86970e42492c93283c907de0184937801680c31afc32692490c6d005e4ae83b1002601ac03080cf118e24bc39d801700de099c11087511c16228445188171e660b0c2054fafa19a10223a9c73b0ea5253614d90e2910b193492242aba4ce49a42d58723007e1874035806f060a49ac1558949122a27fc1dd83d30d3e21c2155c69724da08f41df85ff00d601bc18287230e7600e401e803f0ea23ea47d78db91f3a229c15582fd111606ec4a688851f721ac433a84af0906136449b52678e7249a4937803f0c3a499c504526f80da01ac8e3924b03fe08aa933c3250b5601ac01e806f0e7217fc34b9267060a0f1c9359270a4cf01ac01e806f24ca255c1829266a4d316ac391803f0c3a01ac037873924d225241dd926f14120f4c182891524d649d634f887113fd49be1dd873b007600f4925926507920fbc4c988df05360c241c88809115e2054110912708120ccc79452698b561c8c192806b00de1ce434b830524d649a41e3926f0d2e17fc01e9271a4e20efc939c23d1f5149c600b801305521cec49488fd11ee246c35f83b105360c241e586b50d260e4424187f6a4d301ac03783050d2e1c8c932926924df49b41df823d007a3ca47ce82fd07fa21c44a6526d8e4623dc48d83bb07a621c2935c64d0d7a1bca934c06b00de0c1401e895724cf24a417e823d1f3949961f1924aa3eb14cc2c9514f8ea2453c8fa503fa07e4122930d08b0c1a41c241ac88b1069497e1e983cf126540fe306903ea4a7227c45788ad0ec946fe01d8039002a004c0e781c5231b167c0cd4cc1a37e20224fac8ab1036101a438c73b231a1d422d5c5ab007e1874502873924c22484340868b0e3600f48c19257142e25dc11e83b9197a0f1c1ef8cc107520f540c188e890df08f492f48379172462a400c03b007a1fb618a83c106ad19c619d8871111620022d5d25324c21b0c397803f0c3a281439c85ab05f61bdc8c18a170ce20a841ef869305ea13c441b4671924200f44cd83af24ae0f1c7d445ab92421a6c31e85ff24ae25dc39283b90c2221ac43788af113221543f682b9052619c433982990d26266c18d83df07521c7c0b985ab0a6216644fa5261a4c2498e92b8976a4c300fc30e8a050e5e18f44a992531242497e39285ff0d360bf414a83b90c220ae492ec86f11321fb290fc2fd243d496e34386f6a4b311bc91c5253807e1874502925324af00ec01e9255862649523f9c8af0fe549561c08354a4a725dc11e8920a4a308f465e524f84d633aa91cd23900bd02a602f92390151493636182a107be0be2925c6bf0ee94926901924786c21cda922c6bd0c6d490e88c8814a47f00ec01f8558a43f0a5416551558a7a17142ad483780d601c441b852e8c3b180c30e49d186360db241bc52313a21adc3b18515007e487c24186910d0a1a242498837141a479445a888b106a13a4058923f22aa281430ec6550c39455650687270e7217fc8aa895307a6248434d90d4a48301ac0378304a2ab0fac01e803f05ea1bb48aa908b20e218347d6523f80da01ac474822b0bda48de1108f92a2ab0f241ea83cf11d245544cd48378d6e1cf432686350c6e10dc272883710d222dc3b583d304ca254a90fc039007e173426c47398e7200ec01f87150ab135d64458870996b1d143a482db07e118a635886288f33225c3cc805e98df487c02f4739a4561cbc32f86830e721bdc6378cb48fb7017c3ed823e9acb1c8434b85ff06aa0d4c11d83ab0c221d44693c86f1132229265acd651a4e32d42fb8d74a2f705ac03f4d5385ae099a693ccbf0e6533be42487c191361f0266dc7470e8a48da65fc1711a4d31be341868d009601442868c6f19b632fa447c8a3111e1c4266dcd651aa6137c61f4cbf8e2a01340288581138a35d42b28d5298df01346374c1d8b7645ea39cccdb197e1cbc32f863d24561bb460e8cef0e7148f64cb83b512e91ce639987210d2e17fc39c8715227615642ab84230b6e183c4378899114a1d3a3cdc79b00bd33be6ba8d0b0e2a1a3c341804d0096013c0288c6f187e33bc1798d530b020b0c2b289408f6f22743db4c1d99b61cbc65f86ed0c7a036407d80ff01ea307291bc5e71a9d307639086970bfe1ce46858d75196a307461f81630062020c02192370e9e229c44588710c22183c13982af08d648ee02f80a124731e8c3cb52378e421a5c2ff87390e2a16dc2aa84230c1e21bc44c88a508061d4291ac04f19d148ce027804d0e2e0dc2918c107028548be22c8512a44f0f3c913522d809a013c1ba52258e4a224644c88910e21213644b884c8f57226c3d54cbf8e5e336c32f87330702182c3a483c7049e48945578b2f047a0ee465f52258e920f1c9128a9f075a34aa913c3cb1645488e41d87a3913a)) (q (ReplayFast.packedGroup 6 0x16aa054c0310151359639d8d64a26f1d04906476d8e7a1db2899c73b230d43d639d90f4a1f30a6494450d980964a1a867c01b23094326916920aa1871d1c86150c78e76436285ec73d219d354e39591de8f1b1ae43c64cc180a244ca65fc749218d25363a090f8915f1acc85e48a3897244da44ec60124e5226e3a38cc091331d1493248978e8a460a44ac7411299224e02292308c531804314488d809e354a445c28d197d222639e91f4910f1d0490a487f8e7e47c243ec73b219121ee0269148872b1d041ca460f8bfe183a120c035048108fe01a823e884b00dc2124427806e109a052c0310149029e01880a6814300c405040a38062028a0a2c0450289050e0228142828301140a0412b806604aa05ac043016902e602180b8816f010c05b40bd808602f205dc0430175095e023825684b3011c12c4255808e0952096c0330259096e023825a825300cc094443f809210fa220c049088110f6024843c8ed31cf43b4462b8c0218aa3f5c8a30fd521b6451886c8f3b22bc3ce401191120042411c88910451f9644487e48fbf22243ef47a791121e9a434c88910f91ec644487b0907f222441f482b911220aa40ec89710f51f8e44b87e28f8b225c3e247b9912e1ee2401c81d10051fc640e87f08faf20743eb484790d2211a418c86910611f5643487d4904b222c8e447ff91321ffa409c8131049214e4098852905b204c416486190c221fa3f3c8610fcd1e1644e87849043227441047cf913a1f3a3c1c89b0f051f8644d87e08e232254388479f91261c423cec88d0e2119d6443867480bf1e7c02f47978f3a017a3cac79700bd1e1e3ca805e80231e1c00847898f1200423c2c78500212046408881d1172457a42bc3db02ea0e4c387873d072a19cc384866b22be22c445188570b31469e39e91a687231d041c843998e820e621c9c74107250e5e3a083968e9f1cec3a747578e761d5a3aac73b0ea9165639f85948b331cfc2cc45918e7e16422c9c73f0b25165e39f85968c2317fc30846138bfe184a937c05124dd13b602884eca4db012c936524b8e8a492a8f1c04b23c549163029244a29f148c8a748bf8d4e22fa39cc7430e71471e3a291c6a3571d0c8d5514580a24512945c6b722cd04663a38118a27f1d2489f512f80a244ba89ac051226944e613f913884cf013c133445980a2116222ec05108b9115e028845688ab014422a445b80a2116a85fc051217d1dde3a287768eeb1d143ba47738e8a1dca3bcc7450ef1092601e82488b631d1c2d845af8e8e16ba1d4c749075116d63a385b48b5b1d1c2d645b38e8e16ca3aec7430eb908e630482388843181c21040d38096034a06bc04b01ad18ee302863a82a301340a840d580960352067c04b019d034602580d0815f00e4057461f8c06187a310c6030c4118e630286388c6f181431b46358c0a18d2123c03d048d093e01e824e849700f4125424d807a093221ac03f08690e863a483a087471d241d143a58e920e921d3c749074d43b639d90ec8c47180c31147618e861d823afc7430ebd1d6e3a1875a8eb31d0c3ac5271809649c2934c73b24d1492639d9248a3a71d1c8e948c7807a231a30ec6a30c3947863a391e0a303013c8c05289876e05d489190d09b730ac41568db88f071e0c0085287819e0254942c0970d254a0e22c8607083a1c7a940c71f024a49e293fc68b054e0a9438f927d8a8a151c017527b9ece41742fb9062a4f31a2c344809d22d1486690c836ca4ef3d9c8168405200149d60e781c9011a02ba7e5d0510c4e3f2a939c6b10c5549c607a84f124d913b6276926f8836115a936c09701a122163028265110949a639f874116fd499e32a872ea4c31a6c11e82b8a4931cfc39e8be0a3ef1b04302864d23ed48fe0288582a45f17fc3008be289d3121428c84e8a3d340f42028f92a39f1c9c3948bd091bf0e1446f51b58d721ac45905185804e126c917515382d61cca8a7c6c1091e143a660c53d0e3d237e1c1807e91b3197c1c18730918f019c00f824a917f1b0429186f6915b0e140a3836e91431b0432e85270de120de408881d106d215639d8cc090130a6c3fec3d90ff920068f488a08ffb1ae43b5c73b229d1d468e788088b5717fc43587fd0c220cec31e83770e610b5e390869705571cec3a840618c0a221200bc8bf007e187400b925712dd005e2d580610ed61cec34b87210ea2227c4579257115a16ac155801700c21dac45f895d078e0f3c16b904a8557005c45f873924ae0aaa3b5c3bd076223f2155c6c3230625ea030c8010b561ce400b88bf230a018415082ab0e7600fc30e896f0e421a5c3a8889f115e22b442a82d70636454c46c88c70cd20f543b548d98752454c0b9818f118e25a41ea87690e0e166216bc3c9231625cc30282d6917f0c942d583bb11b222fc1e38d28917f005c1ef801711b24614344868b0e3618142d583bb0e4600fc30e80390e720e841d49153031e06bc0d084d9117e26b450488df13fe1a74887c3d510e123662d58325002e1ce446c83c707761b0c01f861d2306443c8da8a0913260f3c82551b5877600f48da8fa9209608f41e788fc8fdf222c3f7510f87761c8c01f861d07920b5c88783bb0e4600f434b91b510e23ea411e891aa36b00f49398928a21f282493a891485af1b0c326863705ae49aa871cfa91d0a0ccc81648d9802e) (ReplayFast.packedGroup 6 0x308c13b846f01c2190c29088611081326e1358c6e990f31bc07080eb183d31fe14686030c12128c6aa8ce31ada09c42388c3101c2148441e87e30492331c117825898d31814247850501e60b6c9cd80cf2292022c26a4c5d851a123c9ca850c9843148c353848f0d8230849d3850c9867352467186271ad930be07982db196a4362610c6250a461a9c24786c11982157c8a484d527561dfc396861d0dea0a341b093af0d264ec49ca80bb83a2123c26e850f041e08240ff80bb186631fc6ab8d3d19ca31a46528d6f0086038404380b7006e11a41388155262d02ee07c828d060a0b0405d846b08e611bc84740bb985e17dc62e8c8719363084658804502b209c401b80e1262e02ea617cca119c230bc69c8d6102c6011c13880dd017600dc98b53b18e8e32d42f5850ea75f123c312855f22920d8414684d10946181c30484590492117c9d785051e3e171c2f54f1f89ba083c0ff93b11e3e327c66f8d37198a357c6168163008e09c401b860d01ba4eca78fc5f7190a32646578f1f1906316c60f8047006e18340ac80e127671e5c4308644a76330c46aa8d3b19c635b46338ca30086038401b827102aa31ba9d7c28d091e4e5428753ad98b617dc63253ab8d4e148c24786251982157c8a484d50d824eb49d5872d05a61bd29d6c0f927494eae35385230d821cb437a93a9851a0c129d3d3a3274b1cb437a53a3851a4e529d0cf41202e17dc808539fa4fa15fa9cec727231621dc31442cd85360b328a4c47522914e6e1468051091e4e34223807f02d6467a9ccc22f047d4e5e110840c9983014429186a7091e4e3436083c906ee1e043bf872d0dea0bec1c08cc1272e237c2238b4717aa462c45c881b080e10341d6822116ee0f8453b5397891e1a9c291939699830e1429186c10d4e1bd41468051091e4e34660844700fe4e5e07c85cd09ad4e4e3918b4a9983189429186c10d4e1bd41468377272e0bec312848f07924e542878cc10b6e4e4a9cbd10b085e45229cac2db01e60c129c9d395077a4e4c5688acb231f1c848c753938d2e4e4a9cac9f50eaa0b5c9c9c69f15954e461d78ace952b0ef41d883bb15294e3e2e68556a71b00fc01c84d4a717181c38c84590bc2143c105857ea1ef08848d890f70bf94e268e083bb0ea54e1e34f8754a6a31d249a8537586364dd29c2c0f101a94e0e09593818f6e1f0a700c6b922bd205e0ef8e008fd71fac40b537f86ee10229bec2a1227d4dee13b9146a6f31e9c3dd537786120eb41c9537587be0a841d45371a28e4dc2677ccef0b154dce0b983a6a6e3213c2c5536f86360f7c99a536d8e521da29b5c26506e94da61ea935aa447488c05253678d3a1d529b2c11b02a14d8e38386690b214d861e891a4a66b0a8499a92baa6bf0f049aec381267d4d6e45b88a926b346c43b4866126af1bf43a7535582ea0f349a9c3b1218d4d4618d871ea68f217c42e91fb116e4d1a3b6c6b90ed94d3e36384530c694d3611e87250c214d2e3398398a69305d49a3c3db23621da4335870907314d161ee9340a6870ed444a53418d7246c299fc31306a54cf61bb836e912f1b3444b533b87021cca99cc31307020d42994c3e306364ca43ba513f878244fa990c3c1264149fe18a927f227d4cde09e8352a66b06bc1d45333890e47ba998c74f265f45643b4532da4fe0e9a995c66d0b214c8e391869f26454ca63439327875206bc1d053258d3e1d3a959c69d25654c8e1df8756a6430c541d1531f90ce1da28c1c6bb23054c7609e8558a6371c8c3a953198f3a227a98bc7990f5d13a605986bb09d14c5624785e8a62704f42ab53118ce61662987c53b0af94c3629d8556a61745442ca53098aca4272983c4290aa94c16227802ea6070c541a9530187aa469a97fc18f22e54bf60c792f4a5f70ebc14c8394a5f31b3c34952f78ed243dc2fd52f58926171c2d94c6f98de1482979c6970e421d3a2e8c5d10ec1035e04a80d6a5e30a94977c2a7232d4bb609e855ca53f124c94f52eb8c9247d2929c69f077a0aaa86bd0d70b22198c33492530e9d4ba61ea8768a5cf432c2c892e58cd21d92971c85d0b254b8629e8554a5bf456415552dd81ea0bd296dc41508a94a262df92990a324a2445451dd827a0c5c8ee855aa5b347cc1c952d78366157296ac53b0aa902fe15180bf05e94b4e7c48f8109be382a968c5cf0aa94b3e8ba8590a59b1094409805ea5971aa43ac52c98b9a1342963cf8d1f021594758442f8d5610bc88552c5911e22c2961c3290c211e7e42e879ea583024c0674fb188763ec295fc3c1074d4af61388798a5770a841d052b9a566165295bc09301ad47a68f49020a56b208421252b3a2a21d5a958c4990a7a4abe2e285aca55b14f42e084330aa94aae08392a9828a4a9e3e08786a3771aac8dd52a581260342951c4930b8216b2950c5b9090e21fa94fc5c1253b14f42d6529b8b72499294cc5bf252f1a743a751f58d5647d2457c519115d4a5634e85bd24e64a4e8a8874ea52303d406a528f906a216a946c1d50bf91d7e2e886ad0ebd4a263c785f8a50f1ab42e88758a4e714cc2de9265890e1642918ce0b03b637ba90ac2210bf548362448590a417121c2ca51f58866442a8f8c69d0b7e463a8efc29b073147263658772a30f210c2b6518581e603528c1c2951049142e342850aa293105422c45ab8e4a))) (q (q (ReplayFast.packedGroup 6 0x1362a56c09505aa034aa55c4750a0a4b6a88ec101223952a616c8267004a034aa53c0870169529610890d8a9430ff41fb8cf49a1b528467a84051a19528e60585f718195286200840319e1527e0499168a91b1594650c0dd194131f663e85f718f53126a468cbb1a1a0cd4624549d86620574095549b82a652260838140a49f1c6c0fd81f506e9333ea44924f199d526619a939898a7058c0ad8c52a92f1eec094549581de524e04580cea923038ca47c08501415236a468c4b065e311aa46c331066632f2a45cd1d0bee347aa44c27704e232da3edc22f0fb5521e3dd812aa90b0d34a2f54839abe17dc6b654818116034aa3fccab28fb356c2fb8d68a8f7314c2fb8c50a8f3036c8a354778f820502a2fc6030c12517aa3ac8230f8d51ce024804518c5345664685f31a2951c638c86050c0e16042bf84f308ad359e061850e9ab335642fb85f51acd35666ac85f31aa951be30186090516092aa36c4f91a7951ae299859290c321843cb4d639ae6358c2fb8cb2a8d31304a33c47b086951960fa836ea8c703ec297546188fe1cbaa2fc289049551766a68d690aca31aa0c4c18d031200baa2dc6cb0bca1de2a2cccef0289515602294551bdd515e33b867f05e951560238e1706ca1ccaa29c823109d15e62bc871ea8a308c4123544f86420a941d0544d8c460a2c885544b9b963e941578ffca89303c496054478dce1b6c349421d809a012c10e5445832a45c4a2247bd8c8621843de5445832a430c1d451718e3a45c2861c691054a0a9c86154438a661662a10c289049d49ae030926b28820a04a1054418d7a1934378543f8ab2132c2ab543d8f621f4aa1dc53b0e3d50e639485330df54ace93985bd256550ce96f8764a1af14cca1946fb8b76435a37cc6fb0cee1be26a9c6011aa550de21d8f80a86b05a40a854338b7650c63a79151241950be80283f71ff945c62da849f22e150b62a1857ca85712142725429a2b2469aa13c4230c1d509686591e4a8471df43ad47fb8bc2053c2c142ff84f6039405082ff0f461feaa10c1010609507e8af866b0721507632386bd0de1506e145824ea83314fc397941788fa10d2a0ac3cf053234e2a09c43b251622d441a84e4a82316ec906940f90ba22a43aa540d82ea4ddaa05c1751df5490e9218406a8131d14a03c3130e3d501614c8390a80710cc30e52ef8e3a4f6c97783a6a803124c24e8434a7ff05cc40553fd869e15729fdc0ff04554fe6865915ea7ef0c640988352a7eb14f42e29312a7e704f41ac53f1827e0dba9f7c38122794fb609e935ca7d71c8c1da82aaa7d306548e953e7831e474a85cc62721714f96219855aa7c7150c97a527f8e9249fa9f0c3670e3d4f7e32f801700fd4f760ef8d6e823b047c08e871ea7ab009407881f504c2033a26dd3d50f0d134e083812a899f136c33e84d2897f133c25f8692a7b70c8415283a6a7b311842098129278a10929ebc62704ad4f563e087e1028209540e882c1019d4f4e01880e70f0d4f460718031008a041c3cd53cf8dbe1b4c34953b588fa1a9c9da4511905a1f2a285c50b0a214f3602480451db54f2e2fb90b28f53109440987a8801b05040068254a79311e422d53c78cee1a1426b53c590261efa9e1c15f27454f062338798a77f0c4c1b647f9829e1fe48c953bd8d92099431b53bb809e059c12e807ea77309d401a804502ae451a9dbc027015d4ed630a8434985f03bc61753b182421c7a9d7c6c70c6d4eb60838128a75708d412553a786be1c7a1b4c3690e3d4e969bc8128a7470424094539b89e615ec22a51d59ed611bc7b4847323a94e4644987c3271b1edc0944d6f810635ba9c5c7a30f5947568ea8f70a62f01cc29751d58dd23dca847c83d0f5d35be05b8d6f0f593c7e087817d02861f143e84d6f8f46028a6b0c0850142355e0be87cd0f4134f604580ef01a11d9e86591190ecd1c16382870d1a73457c675d0e90721339624c85db0b69338609e8cc186a60d5c1448248996b16ec98f4cb181fa4492650c1d902aa214408787af0f8a050a64dc03f23a9321e8a3805f0f8e20b40a2800f08792fc6019803117e131a63a48a950e921d0c6348c7f965e0ebc54f4c698e921d0c62ec3b9075a2aba617c08b015d015636085230d4e01549d24c2d87624e423f5c7eb080d15d6693860e81771c241c840558d82148c24780552746143a02ac0550d4e148c360872d0dea02ec1088c2e8177148c36086a70e5a1bd43b78055091e4e34286805118ba15d43a480bb27620fc4223830311bd02ee1b0848f0a1a17848a480bb09a915d6028828d091e1a4c1698c2d06b615d49414c5d86c24912616c07706093086087814090a3021c05b483d8f8a050202ac72d0a461a9c36086f5051a4e5436085230d4e308437a805506c20a3430186090492148c24786c10a1a18149c5847508be143c2518f1e80ab18141b0848f271a128c26e8c5d00a231a42878c7f107a13548a484750abe15ec44593ad008a056402a8473108311bc6af40558b1621444278861107e015402c852119be09c46af40558c8601546af483d89ba0d8462e8c6918fe0a343018609094603e41248841008e449441e8c3b195e357c66780e102c611bc01a8c9a907b011c23982710c862074430883d00aa327c6628c2d02c600d406e879680ab148402b8055190d210665b8cdf19d6) (ReplayFast.packedGroup 6 0xbaaf6c5970ce60e52af5c26506e1174635685d0abd31fbc15d55e7985e071aaf2c72b1121578e128837706d957860ba9136abbf1b341f68778abbb123c26b55db8056066aaecc1230335575e1d78ad6abab295c1d78a2eaba7100c1fa8f6ca2570f949be50258cfa1bd27f5c6a7225501e603c8073060912d624284b49c5303e405744cd9d92076471444bd897a13343494f4ba04a3fac2018f4a8f3b1e7443555d18c9218daae7ce271ec20764763553f87be54faae6c05108a200baae5c04d0096086a8f1c2f123c60be2ae4c02701a1571e13082eeab8b3fe41fb8f3ea2df133c26b803f22dd45c686191710751570e4238572a89b188ca268246ab8321e431655bf85420f941d452cfa2ce14cc96788b0ab7b05ac0a855bb82260542adcc29f04c208e2adbc6970e421842adac49f005d56ce2a4849d0b594c2e24385bd26164bcaad8d3db049156be1dc82fd052a4982ac8c89f0cd65642ad6c17523621da433586690e0e44daad5d0c1277a56a623c8454ab4f43b48ac9344ab4b063cad1c31b074d4ae624385bd257156860c285b4ab3f1fc445552dfa5be457a9a1d3eb23e64d0aa02c30907665012447c601111d4f7e32e93dea65b1d2499650d38e7a434a000c4650001212e0af884aa9c31184a70480782ae201aa5fc271297d4a0e0289282a4870eb4921545388ca514aabbc4732aed0bde0ef82f6a99b0ebca66551b84e2546aa91c0e12a4551de0879476a9b3021ca6c53dd81b64f729e8c15527a1504e35b94128e0b199c38253bb80764eea643c159190d55b623d956ca453013491454c182ba5302a92c0e12a49536e07094daa98b0564a62549984d65262a54c0f3295156760ad81289adf036c6b753d784e24f5aac3c4f92b0d55e614595788ba30f142e8434585120d12a78c16729e1537e23e94dea73309ac9cc54b3840e52ca9dfc381277d354e3598d52a83b1a8ca0e539b88ee4e6aacdc28704912276393889c9127054c44946298e4e18a2446c2811119000e0778002a95b03cca56545580865152a40c0ef2901516e1f7945aab331ab42e852db88ea4b6a276c47709d91ce633d8738a28b11d48a25139807a44e2acbc6cf019a0be2869c60121a6462aab3c3192acd490e1e59243299d56568fd88ab0ea5564e114822700fd564688c8390ab1f124c2e385b0ab1b19843328d38a76f4edc21a558b850e091aa29c1590826159421394530b15562623b84f308b554ae2a8871e990f159408781448007022c69e86cf019d00060248565190e000c000952aab0f08349485585808a05643cc5583a2160922ac0c2a305d64a12abfc0f509f2081c952557d8d821bd4abdc67d0a1d55e630c824aaaef09f4abac1650f3155ce07992c0aae31a1c3488512aadf0754a53556d807e03ec261807f004210d2ab5c7b9274555a607a80d2a23b0a3c88e409b81360264349538d81f64e32ab3c317005d559604780aeaac700b4124556189f2557e07a852eaabb1b04247955b8d4e1a4aaacc197005d555e34e84870b7a12c2914c169245155563bf91c6aaa7062c0c39168aaa30b5407990d8aa9f1214258554d88ee115a17bd4d7021e423a177c2f70d0e0bbaaa5c3e12641552632493bcaa8f1aa43b05545917246c2aa1c5b10b66150c2f75541914e35d4309553f86364aea84cc5430baa16b271fce3f2146137c84c553d8b6607cc2d6553b8f9a1ed2a44c107291154e60a993acaa6f52ec38f55358af60542a99c7a32a1554c603c807504554e3626180ae90534e34414480786fa201c0a053b188aa4ebc22c412382464ec2a97c4ad2a5b020ca9650ef8d5643baa8dc2c92a3554b606d80a2aa571f1c0a25529845e0952a93c41308c21092a92c08729b551de01880eb02aa074c02294770f0d548e0f194daaa4307e4115546d841a51b2a8fc47709ea1152a8ec50503fa34f2a8dc62704b5546604280e72472543a3d4c4ab0f52543aa8bc52d0869212e2c5938d1095545623c8458aa27130c2975511820e054c3dc8128aa1f039c25580a2aa1b039c256950b810a028aa84c5df29a1541e231843caa0b0a4403f55038b8a540629e85b2a9ff03c41154807900e1f22a44c153291153f60f69364a9f7020c06d80b6a9f3074411554f78d461bcaa7ac11d02a1522609487b50f825222a79c77f249553c6089820b02a153be1ad871ea9db0a2c89454eb8a7a16ba478c8f511e201faa74c7b902594f0602493c0a9cf005400e807ea9cb004c00d807ea9c712bc0514417882e10d2447c88f10ea18b2a70c04908264b321a2c345049502460ad93a2811f023c0488692a9bf186421a54dd859202d2a28c27f28a1536e26f80b6a9b3077c16180b4a9af077c428479b80661e6aa6ac03302be11bc3cd4205840a4b02a69c03901ee01fa911c46901c212ac04192230a4113c627884fb0d2553463658778a99f0eb41e58894a99b0f3c14c8766a997177c8e454c989fe141c34942d585aa0b7c34954c784064d92a62c5650285530e07d84bb012202baa60c109066604aa15fc07300f61a9c29742b7856e199415f526f88f218c493754bf808e119c31387970fce0962a5ec03502b20114239937aa97715dc08f81508a03140493654b98a0a1152a5bc267004a033aa5ac26b045e0902a59c505254952c629d8558800720ac8a38003087952be29784d98d4e)) (q (ReplayFast.packedGroup 6 0x5b663bd96d0adab19f4900c78124015b163c0928682332e24b6a8119113e5b1208cd6d916ca5b0c5c5811916ea46cc86592a125162df45b696db8a7a3392b6ccb892daa5b0c5c5811916ea5b345be943922ee1c845b692c917055b562df85bb16ca2df4b66c18523a533960c28ce4ad871dfcb1b52d1955a0efc5964119ad9a04645c484dd0a76053c2c0914525a10466b6696d516ca1de45c581192dae227c8d990cb21fa2df42a185d72545046608c85bb2d855b5e979940317055b56b6a8b8b0ef31afc3bc56d5ad9a45f4b2f8b7ca5931a8c24784330a464b22b69c5bb25e55b4635290e0ad9f053c8cf56cd96da5b2e0a785e1233d4e7e0db84d6a227053c2f086cf019a0fac889821b2d9609849cf87fb0afe0264223871d05ea222c1b756cb87d617843fc91932b2e113415195eead9347043aa56c78e021d3a08cc5b70b7604645be56c590fa2ab2b61c18516f95b06284850d019a17aab1dc6a50d4e2d9a3edc26b0fb500363e287e30019474604180b4a0670ff48194cbf891e47423cfc73f254214cc3cf45c9997e1724b1d56bf80221f4c0bd56bd8d4e56fc38d92072bf95a0699183bf047a5a0445256bb878204f498151cd8a461b048e652f985424be2b5cc53324195ade2a2889e9a4f56dc69392f2aaaf11ac2379556ad6b027c88253fda1de10cc9fe56b3820e1e6ab58c48710495abe1e2969ead53173caa3485787b6215a2a2c73f0a8957f63a495fc9fd71d1c7f55523810e548aa6cc0df29b158d6351963496131ca4584462d8e4e18b226ac6a709a945b6345916ca69b1a6c9a64345846a0d1265fc5c90786063cb548cbe89b7011c26d545982b25162338c69b269a08f433844e989d25ab68fe880e859b35bc16656ab8a461422b15c6a92c55446e066911aaa9f1464aa756a98cfa1d82b53c8650bf15a6e043969aad4b0a6c1c852d987624b643a956a3aa723a12b50cd270e9d5a7e2e7964aad3b105421a534ba1ce45d49a541038186040ab4dc1df1e3d5a66360850ca8571464a1556358d7a58d2b4bc5bb0b7e2adab4ac6f509a218f4a1356938b8a53aa09dc5550aae10b409d534ba6961662b48c4230aa91c463888b08827704ec03f568b8d9e5a2ab47d1450b0156b6239879890af215c87495acad1b47ec45c880f10ba14cc8af86690b315a2e06682f296131adc8af464f8d721adc584444b8c9e1af42258634ad1310dc27240ab815606040e556878156125426b468f8d1e0bd2b42c0b31c5d5a0eac692de8c8f1af43238634acdb1af4b3656818ffe0ceab3fc28d22754c662ff931925e55706026804b04254cae452889f112246cc9954845ab822112b2cc1852cb159b6351966cacfb11fc297567b8b6e5972b3cd13906e159de92e9260aceb0f748af4d3987b21ae414d8d38ace7150c9a85671878a1d82b37d11910d559b632386f2ac631b0c3a386a72c61582624496088eef1dd43bb86cb0bd1461e8c388b2acd743cc0d190f0ab6b1a8c88545b58e3a57bc24e85b4ab6756ccada85acacd3063424f85b4accf09848f148818c022202316c6b10c591ff61db82990d3e1ff299ec13f267956561da9594accb0c2498c93ea811b07240e7808d033552a614094a8acc70f5c9a1566181e20342b2fc543029e175c2bf55ef863a57bab2ec185023158e61e7880aa13342643429638acb31264b2c565b8d4a1df43ac56598bb616c208cc5d70231595e2d681af0b693ebe7d7918aacab1a442d95653807a00ec1ab56518bb25342addc1672b75593e1e98e00ac9b1ac4869564b8d4a1d82889c3eb2225592606682eeac8f1b0429186f48e0b1cf43825645878646e2b21c0cd229d507e0c79374a22b0ee485e47eb877256bc17e87ea8e23445490647058cde1c4444891fb1166507a337c66f0e095906296912cac7f0f04a9f5595ab2a2252afec6c32379552e0c1954a8a8f0a0418245458c02122444041998afe160c38a87190a8e151402895fc832f06640cb9168a643063c990563d8bb24722b1dc18f218958e62ea8772ac6f0fbc925540d879a5032b1ac6470de958ce2ee81852b1d58c624985c725ea47842a4854b2bfb57f4349562f8d4e148caee52bb862a0f0495d562d9c5a3b440ec8f6c89ab148c24784d48ef30fbc2f18778a01f17d48074abb820e054c55d524385fa490a95dc3e725750dfe189813706fe0d4ab15c03f007a188ab14c3cd079628fab13c49309ad58960c782a1257d57a634f925305fa0a54af488a6a20f1a8c37a91070c3d588e38a87192ab945b618d83e122da064c916819122d158860c19320ac3f2afc17e8b04ac3b494c8f994048e1b4464386561b963609945ef56198d8e18d2386c66f0e1a0e42b0bc7830f41585631e960eac2744e41aa561187021cd2410c8211075583e1bb87349fdf57dc7f7560d807200ec0e352bf862a4afab05c19522d909663f18258ac131aec4125607809e014431d47e584aa1f943e3560580fa099ab01c17326e957deafb9002ac0308c41b855ff8462099a9a7c3f9080a3db255dd38302812ace5598ab5269e2aeaae1c72b0c02122421d95c30ce9579630095e48f131f9c3c455b9863a56e2902d20526ed57f6151829f005d57ee13093beabf30fac9b5515b87d6456aafbc3fb1e8157d61e5829b072957ce211809f099d57c62a1871e91031acc44055ef863e) (q (ReplayFast.packedGroup 6 0x309e13a82791971309660f8c250802309abc1c4c308695e061de95e8aeff03f4bab577d84464ecabbdc69d2ef316fc3aa5517807e180c303847b2a2e237a4fac9f505ad5dde66397758bee3312bb9d2532b3e56babb8d553074d5dbe0d8819d24f1522ea458c8eaedb1cac3cf576b8b722f82bb4c5bb0b7e2e9abafc6090c0e5d7ab50d6a10c1d0cee18483b506755d9e33c81b703721d82bb2c07100d21c6438d8713036a068c9405763850a4602bb0c7190e361c4c0fb81f125015d7e0c491e0a8cb1c6c11581fb28c95d7638d82db05b20db2686cd0d191e32341ff8c88aeb7180c304959aab8714ccae1575986d60bd2babc1f704555d5638c8556aea70d84179549f8236527aba8c6032e915d3e07e93a8ae9b479443b862c9e533ca46d982af1e8d42c6ba3916d2e9142a67c890b10bee42a2ba5c02d04c6115aabdc6772af55d2629d9350a14b17d42f990a4ae8f00ec01f94b0ae8b0ec43aa57438cba197c03f57419aa60152b9fd0a71c86137c84e573da156428426f8e46ae7724d405988ce8d97126436557398a325a9e2dd97352d4d5cde8f28054ae6b45d48e0929b0e025c62b99c7810eb1476e36080510096123c8ed46c58d8a581ab98c1d91efa137c7c244ef8d8219f427786f0ae5f193431a54ed807a53b28fcc29523f1161602680510b095cb618e871eae57171487957298aca3bb2b93c1591e3d5c9620183fd20955c8e0b594c6ae4322c4873971f879e50123a8d4cf0ea256bab8ec3d92e371ae43b550d38d620a6435090d2ae3316f494b568d83aa38ba08cc53d0b8a0462365c6cb0a254d2e299968d26960e64458866b22bd5c5e8c5887711395c5617d82eeae271c0c15551578e56455a4cbd1e10e8e16cc24e849f132d5c461e2875c8e1b1d0415588a7113e1c3497b517f8bfe1a5c8bf82d690ab21541cb570f914e5c366ba934c99d70a641db83cf0ed71dacb86870319d55c368af86fd0ed5480e9018266ab53217445b885f23f6576220dc63b0c6e106cad4570b851609229fcc321054a0ea28ecc6b923b2468440a86fd27f112462488b64ae13388c7ac81d91d815c1e76581d91c555c168d990cb0b2716542c986690e0e457a8abc6b322ad5c0e2448594a31f1a5c8c755f18e8e57c2b80c2992dff0ebc1c848118e1e1c1c1ec881123bd5a0e38787070e020ec4ac8c3cf1acf5634b419591055514962928d66adfb060c95f56fba3e65a92b55c48f2d551f6e02387da89631a5c2df84b0adf30edc44391f305ad468692991a123b15bde1d5953ea30717fc8c155ebabd60fc2b78d6f10bf95bd6804860d1f395bce07982d90a8d5bc640092f2aceb1ae4b3a56ef8d821422b71c2bd01ca0ae2b70d6e10bfa03a407182baadc303b407382baa5cf46cc97351838d36460a226c44d0a115b5e35b86b915e159560c79655257d46568e6962f117e03e48ca56d5a10a077472156c5a77a2c42b48d0cb2bb30f3c05d53f18d724e0e1e991b0a6c345648d8530590ba4d6a05dd1b10ed219ac05d52f78536582297ac07b04554b460c292f4a07f40fc7cf5111820e054c9c14b898fbe2012422c8450ae52e0e3c791ae96fb1b1c131850f0a1203249824b7584424d825b6c6c31fd52d9635395fc965b01e48ff4aad89125b82430d3f103cd190e430864294ab08841ea92f68b5b08848884119893217642d64055823201545c48723165a04f4aec4055823201545be85c50a7a29542d9805516fa171429e93f50aae2cb40d387252a8e2e0a52ac0552daa2df2258c51916e904665568b6502322954110805516fa1714b6f8b890d3a16fc94c95d9096206740d38f61027a4b42258c05516fa14f42d984b109322db2aecc05516fa17149cfc53d0aad4ba63c092ca96db14645b64aada5d210cc5c1805516fa474c2e2853d27ea155c59681a72b322e2434b83bb05ae229c6ba8aaca5d301545be92938b8a4b82258c8a7105e14f42d984832d2212c26bcc555036a15625c5c69d0b721c1c37e9293253501566bc8b8b00aa2d9408c8a5507aa4694b6f8b88a34b16e48b0935b0ed22174383929aa1bf2194431917521964a6c38387689af31dfc02a8b6524ce2e0c6bc8b890d4a01545b29267170635e48708b889af31a7408c8a55044216e43908b75252a1464b714b758e421d3c40085fc95f3026caec405580aa16ecb628b8880ab01543bf8af8955b437c556405580aa2e2c08c8a55044217342c68b6d0bda4c0424486b71f1e22c496791c116ea5b5c29d8b892b3206cc9c74055823229545c583d5044217342478d790a7601546bdcf6d2c5e06c4a1f4d799716046452a82210b9a16345ba85eb0e523e3c97488b1116e47043c796d70bfa2e2428a86ad273e566202ac05515f1265eaf7871e80ab14ec24785cd132e1a9c291962f09a202b49c780550e6a04e432f8c9a95f3173408c8a550b1a35e46bd90b715f22e2c2f683d50d4e123c84383f10d9e1a4c16988be95f34a1c5c4811914aa08842e68f91234a177c44b8af8addb4de4a9c4af996da046452a8af901664e1472251a5823229541108777112e0f2457c91a515595bae0118150add3046cb73c09303355b9626f8ee2a1bf108c21990df1705541623f9504adc72dd4a658b6cadc31adc967511b8932446a2eec5dd2aa9046608c96df8d4a1e0487052018d4a4802b6ec5e52391) (ReplayFast.packedGroup 6 0x2fbc3cd815d180244b41448bfd17f60b0c11780b927ae1f9c3d9405799f6306423d80b1007e2e445fa8087176a02f402b80b70f5e1f1462a8bf3009a49e44458113180205745f740bd99f603fc01f80bd05825e245fe862705923014bab8bf5176a02c438c871b0e26181460a81ff11ca47fc0b69280817b33ec058803f17ea2ed404380bd0f5e1ee43e28c5517e6013493c8105022604a45f74bb581fe078c0ef8c052eae2fca5c8d46918352c9e21b8b2701b6037c5c88cfb0dda2ffa593c6030c0e11f421a84a3086e2c9c3d287af2a5a2e44a348cfb0dda2ffc5da80b9010e2fd460dc71918952ed616082c32ec62ff25c8c0b117692c9e301860708fa10d4251843701621a043448b9103a235bc5938cfb0dd2306a62ac10f298a30325c8c43701621c645c88083010e2ed4a348cfb17ea312e0ce8556972302c421b8b910c06181c23e8435094602e43d687a301462ed407f8c498dd22fae8928732976b1a043448b278a1a302c345871b0c0618240cf9767036e06c4b8583a706ae34746288b2719892e46301860708fa10d416097631722337c1618cfd051e311c344867909ae03dc1824b9185825d8c67d86ed172200c45fe82c317fd2e465c882c12ec6010c6688bb319aa09e45528ce2976703fc8924b9181fe010c16186ed172244946784b9184de33fc552c4652ae910fe3018607193e11eca348cfb086a2fdc25180310106036c05187a50f421eac05c82c1087e5d8c64282c30dda322221fccaf1946043623387e300861c64abb8557191a521464182772b0a316c1b18365192a546c642410b886e010c05881150d021a2438c86030c0a145407084630a1a2e445528ca71946311c65785530216310c62d858102be1594b598bb30c7e2ed2085caa5022a2e4465385150d1210dc34080b10a1a311c3018605021604345de410b822a145434484370d0202c42868b91154a329c2a98c430b9e311c6578ca317d60384021860502162f04086d54106ca1cd2085c15f0066118c39092f30326229413b94d500be003c086810b105a10fcaf29506988f180c303847d1773173421a4aa59722045434484370d0202c428a850d01c2010c01f868b0e36180c3048607177234dc0d181bb036a02741d38c41086a173c034807d08fa5d94017810515331c6c3018609049233845528c47197a331c54c94d518920d946674c47964e347c692827729a92a965f78c4b188e0acc54c8ac5076a2a92620c0b10b9a34da5dcc68b0e36180c304819f03725d9c0db81b1074e348462a8cc10c0618241268b2719912e4634484370d0202c428a850d022a1a2c38d86030c1216dc5c88bb91a6e067cbb381b703620e9c63a8c4119c209346398b27866a2a665938b41076e2a6269bc6890c0619e430384d7086a01a4baa8d3582665dba5dcc5f119452e462db8689086e1a0405885150a1a1c6433c81730b6617c469a85bf0b762e4426b8bb9036e328a5dccac10c062ee4345871b0c120e9c6708b6b167a09341db92509a6b17c42db87190d1205cc2d984370d0202c428a850d0c06182469a8bb917765e5c5608b3d049a08f46634d358be216dc38c868902e616cc23180e10b72148404381730d1210dc34080b10a2a1434070883910761eac3d195252a46028c0e88175194634d46028c1518361dbc2f64d358d161c6c0db9767074e2dba68cc0f72ead343e34b872110e133ee301860708f65e0a661cd5b09be353264cc7210d2e5a8263bc16929f9313638c86030c0e5e52614d38b0141301e5d28b6702ea298208ad7b1189a350408a8d3b185215ec69a804908ca34b40d481c1036a06fc63b8d191932301c0b1803101c6330ca4887a50f3217dc69b8d4519f6343ca4283650dd2333a8b4c04d00a2160269fd697157931864f985bb141d0456bd88c4d022a56ec614cc61185234b638c855498535ec462681a9036a31dc64c8c292f6d04566a097b1189a00ec344868b022a01340b3811303f2531c107820d22d23264696809d037a0fdc68c411598c2045469f8c76822b3504bd88c4d00761c6c08a8181041248b48b44d3f8e3235e40e88c992f6e34fc2f98d3aaf6f055408797b1189a07040df8d19180e330ca48883d0f4930a6bd88c4d03a6076463b97a118515ed638c85ed0bce08342c057a180965e82661c2b30562330abd9c28105b246026a1c08501ca028267dc27d04f2350c3768cfaaf63049cbc9420585b60812bd7c1f504555eb60738794af5708049604cc399865d6c67d4b89808e09c43ca423f86fa2e2411f57a9809a044cbd4976eaf4f067408997a6af5307d48ff57a7809a49e29ccc2b327315e960c09168af471c943918adcaeb31a0434597592ec55dbe01d976ea43b012c02782f88323064402786810d160f9490e81918e360642b87d70f05ad5e8601d86090c0e024c08a802eaf3f17342974d5f9abe351aaa0d54119392106420847308e23552420c8411ad95e7623384651ad951a6301860728d1357e6af862719bd55066428627195d064e34b87212a824bca0c8d5bf0322064c8b457718d161c6cbb8579b83f64492bccd34d2cde5012bcbc71b0c0618241e28ce0af2b11f4a1f8434af271c642ac53df870a1cb49ef579181fe1bdabc7cbf719120abc641578d81e24492bc5c28504cd5e261409180af0f2a54bc2cae5075e2e32babc1692ead))))) (q (q (q (ReplayFast.packedGroup 6 0x181408a847b28e24524125813b28e633ec12b811519f6029c02b80dd0c06181c23d8435094600fc3408609010654b43d287a10f321eac1348ccf014a013c160802f00fe02d408080bf03b2309c1b08c5e89b7049438c8557026604e426d4135af4204d226dc057022a33ec23d860528e245241258257026a015c07180310c0a045423d9471229251cc3018607086a128c67d803f0c12012c07a802f00fe020413484da8ec303a40718bfe89b704ec3ca87a30146095e60685f31821092ebce8d4908e6354209dc16302aa319a09acc310be630d2096c049008e3372092cd5900ad042e0b181611a25029e01a803117f502961349181199d015e08a80a5014e015c092812d2eaa05b438d813502162e4403e97b3272a5ea41ba4135807e05b4078847b225a493c115412f895a0ac455e412d81e25d540b69464824b029408a946900ae029c0dc81b5021601ec03e8475108203c4025803f0c12181c092822b005e07d40fe80c728e651748c08ce7182a356c6b48c6b1afa315c138803101ce057c9554057814e029402b8115025a51a40dc810b00ee01ecbb2812f045504b60969754825f07e461b412d836a00fc33c81b3033a092c0d887611a6a22345da40a7822a02945f986e9160d02965838057022a1c6460f80a7025a1bac3968a99022a2c1c02b8c1f025a310c646815d193e00cc3018607014e11f421a84a30c7a1c6464480ed04f21e046518c4d0aae11bc5fb8bf50b6e04bc641946f064a04d464280470f2a1e8c3db80a5000e04aa09acc8d19125d8c17383f9192904be38d860304760ccc1aa8a9f19322a72096c6030c0e029c23e8435009600fc34486790c12154c651812d193e135c23780ef011600bc0828113025e04d462d8c9b28de05641348285051e320c6428c89006a08bc07684da825b1ba4053c13b0dde51a438c855719f62fdc64480e5025a5e3c657860502fe327423380490c06181c23d8435094603d46418277007e5e8465180a718e23234042816f0152028c89681590f4a3214aa08c5b0fc608bc12b82c12b0e32aa426c3cf00a904ee09d8ca3193e154c593413b995e327c2388c4302762fdc0738b91109a04b464197b3190a08bc0238caf04ee00d401f87950f6e2ff49d18c7097fb5ecc64280f3009618243038093293e00bc62d810509b521360af8ca282771c64a1f8c2e825b32bc096975b172104b6025803f0e32180c303847b28d203d421a812d051204eca2f412d8c0a05fc64e846719f62fdc01886030c123234426975b049a44e46448325190a03941588c8f069e310c0ae812d0f6e2e22426cc8d014f180c303847b086a128c67d8bf728d21c643028ca30aae11cc0b297a118e2474c04280a70f4a21342c5855f1956452427c8c9d0bd215941068c5a960f015c5838cb297eb180c304970b2f1d05fe27a9144824b012c38c871b045605fc0fa8124960f2c1c08a4bf388fa042e34487190c0619e43038435271e17340854bb58c0a012c0278c2b187630d4611862718c12c1e3018607176a10d461e80f10e322c1c0b6938e976b01dc03d8c3d160f08ac0fe8d80849717148f0410b8362135a02bc11500ae042c08a80b104962c1c30284dd228a330c05887190c06181c2ab85cd037210d4bb2807700f65482125c11504961c6454cd4690aad05fe0bf822a8497045467d80b1007e5e9c08a860509ba451454c945d0e32160405886030c1234d409e806713be092c4b3890d047a332a54cc605228a1c642c094690d1206742d985e70bd204360ff94f28217181426e9145193a137c64f86030c0e11ec21a84a319f62fdca9687a528d21c642ab884d19f651a465184650216316c2b281590b15042e09e87e317ee036c01880b10c061824126810d190632bc37697591912321413982c32a51015e08a860500ae042c64e9145153213cc6554a998c06181c23a84350c0a45248a280b10d021a2464f850f0af6328c62d8a9909962c9e2f88ca69533128c344867917ee135ca9685530f4a5444621410b822a180c303810b08f633ec21a84a3153230246b781d101fe2c9c631816904552c9ea9687a50f724f74a9c8c79033a313a54cccfb28d202c401f8c1b111b014438c9279087f04cc2ab417f82fe5e92085c0b1022a1c643018607021611f421a8b07271d042e0588b07021606e4baa410b816210fc34486810a1a042c0708043007e180c3038c41086a5d54034807d2eca068c0dd92792ee204142e78a98887f1c64301860708ea4e3c21a410b81621a0434487190c0618143038d47228a11d48a4850f086a15ec2518c65160e3144a1f953918161eec3d3952c80af02c408a810b087e2c9c02b888d160f06c40da8d36911b2c9c02b8689086e1a04058850d0d161814628888d1a5e1cd45da8d5f19be0be41648b06976b0d946328b3f83ca5222446cc510d121a04058850d0e3618143048b91111a357c5da8d112eb633141aa8333167d2ed630289cd01fa00fc38c855703725d848924b918d0219e437a40578e3251a42ab80570c06181c23d8435094635bc0e880ff017b05b4115405799f6010c60c846700ae2ffc06f827b017a2e440b481ed27f52e4667d8bf3033a2fbc3d9c1532d6502f606f847b19f600fc5fa80bd17e6077ca6b87af0f8a315205ecbf5010e09ec06f846701fe010c058804d245205a493c81050226) (ReplayFast.packedGroup 6 0xc6c8d682652b2e43225c8c6b728652c9e01e803f135d170e29e803b007e170a00cc03b007e455441689f9007e00eca5889e7003226fc950885d1152216c6ba85b924ae25ec494861d2646282450b934d0f02284631e872e803320b492b897b007e00eca5889e70072006401e807121de282449484d5110a08f44eb84550bce3ec45084b078bfe489254cc2b11f3526be35186228b87170c2ad491d8b7e5b22482c533282123fe1e690f8911b1a7495c484183be3ab241bc71d0ab520b63bf8896902f00fc01d91548fcb3bcc40b8ea48fc70334ab895968ec3264cb15899a8d031a5c34f89148c67020c06d8c2923a113b69a683b32ced12fe18995f086930f1411b42eb906e501211bc3132ca507ee027804d0e3a0dd20f7c04f00961a4434282f8812f025c3538097279a1a8c17581fb1dc2011c75b80970d4644e475981ef1b3a12ac48289af055e183475d86e11dd507ee0238eb7012e1a8c89c8eb303de36749e684770dce1b7cb4e8ebb1dd63b5c157860d122d07be1a48ec9279a010c6f68237290213d477080ef2926025c33f8677008e3adc6368c6b185e12fc77385f51d5a07ec0f78ed31d360e94b79838d1d7618cc47f4349a79a010c6f68237290213d477081c3036e3b9c2fa8eac846f0d2411b8d9c86931a0427680431bda011c75b82e71da60b6475d82af1d6651441a483f91d7d08de27680431bda011c75b82e71da60b6475d81b7046d13b60238eb7008637b41738ed305b213b475d4681808e3adc13295df009224acba6891c8c67025c0218ded008e3adc15682b11d66367489c86ab185d13b61fa8ec885d73b5c171c4752d3908de1fe8eac812f010c6f6809701e23ab40798ebb008e3adc11b8361080a3afa11bc0431bda025c0788ead01e63aec1fe8ed2812f4f340218ded18da011c75b82e3012e13d411b86310a0e1bd40218ded008e5bcc75b4237a79a011c75b82e318da010c6f6809718d6532411b850709ea099c14082850de9025e0698027004a025404b86332c0a115a171c0431bda011c75b93cd18da31ac17182d905d65324349926f0dea4ef427644db8062010ca3c43ed83c6529a12cc3d5079a2bf212bc00f084634b20bfc00f08465e4a096c413087904563f28140814b4de4a85405d88c6451a02bc467228d003e02e8115188e180c304800f04d2015c12480a480af003c39a811500ba51a402b86030c1204b413d827702fe0d84bba945f2b360d24a508cf8840b4424a4d417f84d2180c3048249199d04b608a805d28d2520c02b412581e60812052cd6d04ee331a007c125022a0174a34884100ae1814a3e817f181a003c8a4857b0aa6319c9e8947a801f1cd41bb817f014a04946068057022a0174a348d5501d621040968d49001e128c08a805d28d2015c2a98c5328f61e543d180a3000e1e6a007c057022a0174a34947d1aaa03ac3018607086a154c03d8c5328f61e5402f93d1026a1e8c416879b18ce31f4003800f298e028c2af85192a0d05fe02b811500ba51a40928d5501d61cd442086030c0e154c2658c5328f610d423a812d026a06b463e412580ae089402b85f70e6a045402e946910820494096816304ae00cc3ca805f0f6e20b40bf813518fa09640d68c0a84b3351cace93d1001e319422083651abd095e02b811500ba51a42a9947a849754cc3ca40a5806600d401880a517dd04b6096836528e505fe2af805702c60454a348d47009215946ad8c6502d6531c63d81350aa63142092c115024a017209ac1090f350496301860708ea2ee2085c00904a902fe1488c9a814f1a0434586050c120a0c133912d06c2040496e40a597f65214600405d80ae045402e8cfb1ab1017602e8607022a180c23e843500ae1a2433c84d70dda029467f85f31a01029602b805d022a11f433c86030c0e10d434484d7014a0134a8b810b043e101468a40a5822a00fc02e847d0c06181c21a87190aae04e4989946f0cf21a2426b80bf014a015c376876109461814a38813b2292029c085c6e91ae502fe3768c2704e609b465d9641196d029e05382af0be63322053d4730152119444640a584ae015a02ec057022a00fc38c871b0c0a049423d8cfb0aae04e426d804d014a017406c80e901c601fc5f68bff02fe5ecc146836d2eba53c4ac3857c80bb045401f812519f61c6423d85570266136c05286070c12013401780810c0610d425180570c0a029c02e8163021630c4606948506ca05fc0518cc719c630cc3d2822f04b1029e08a803f024a1c642ab81390266136c052804d2ebe4c4c02b80bf026a181c3048115007e013401780810c0611ec21a84a30e32155c67d80570d021a2c38d860524f203d40bf807f049609a405395bb0afa561c9dd836d051a0bc2053c603041a1f8c8a080a707da01246a4888d8be6352a3f1c71b06da5214053812d07db1e543d180a3182902fe0268115026633ec02b821f007e1c643028363017e49e40bf94f10afa13e4ac383ed2f6902febd081a71849029608a812508f61c642ab81330c0e182401f84db009a00bc0408603086a128c09c931319f6015c302824d014a02fc1258523228902fe05380dd0086095ca9687a50f421e643d5816302160d8c1b28d3119c60774a6e40a5809a1a041348ccf014a01fc1b58101017d136e09287190aae04cc09c93130c06182426d824d00ae)) (q (ReplayFast.packedGroup 6 0x12c71f8221124317c47c3491b8bda0194031801d003623d44fe89d9121e16e42dd89c3143656641e1822b03362694110914a921f0144025973e9217402c7bf84052069241e950928f115d240e00982a52ab113468e688bf051e148c353848f2c5e134407c8423001e57f418248fd949616fc52b48f982d652ec9d348f7802657bc8c948c3862650ea388c6b70a661224388856d0be2139244ac2b11a85205e93880d501a214bc04a86c32ab5202600995048fe703cc96080d1091e0b52125c031049510f60e9814280171ec441580b7001610f2213c41308c2109a3cbc03101ce1e5a3bec1f92a6d1dde01880db0f0d1d8627a80d08ce30e0c1b646218eee17aa30fc57d0b02053c2f645c3a0e638b426f90788b57038ca854597806600c46c644ed87020c6c9f793bf2b76584a236c093219d0e5e1d98299061208f4392869b114e229444f8d750fde1ffc88c90dd05725b8c19d833f072e11b413c815d0269135639283b3053213b433883f92f31129e0098717240e46f2178c2f11ee60fe47ab42f1880a40ca15ac46b084901c601a937a80df068c0d0811b03da31dca24809301e254fc06890f3033501b60ac814280d70a8c065809c807f203c8fd885d1156165c01ec6630ea900ee1ef86c305420bc200cd1b32232448200bc6a30caa187a00ac013009a45ea009d2570076004c00a89770e76006449782b512f600fc30e877f0c9a25bc00b89730e421a9c37086b512c223e414a82fd077a57a48bf84a7201100ee00a803b003224bc15a897b0efe490447c82fd204500ee15a801512f60064497803d007e18f401d896f0efe490447c82fd2de900ee01e803f0c4100e61f189d0802b004c15a8019007e187400a8a1712a62814a7989210ea20f8c4cd40158e4600fc30e80130032005401c877f29e6005c35389f1135a24dc3a883e3130100e601f803b2962187415a806d00d600e40378071243626fc4f3869709aa2fd44eb90d713f1005634e803f0c3a0ad400c801512ae25243bf94f3077622641e4893311ee0c24a02823d223216aa00ac01300da01ac00a877f2aaa58dc44c83c7045646fa00ac03f0c3a0ad4036806b00de01c490d82b5002a24a21a4c0610c9a1dfc92394f2802b1c8cbb940138d4a004c00a875a846f40046e282b31f3900563be823680270f0c11b877b00260fbc3ba867721c1004e036806b0456005400985c30336173cb064237856a58ac50489290ec208dc11e834912f51d8615a89292c56282400c8957078a0f0c4bd8751134108de15a801912ae24a417e9241007a3e5c1dc823712f5188e1848d38856b188c404876107a6205c35c82fd0fe6593c45a914d24c647e400c9241007600e401e803f2d3e1e041d58f9d1ce640246e28d07217a0ad406d808302ba435425380a329d21e923f9c7610c46498c393876100321a943c0926b24ae25ca3b0c81710120bf41e986b90c461d8439387f30d4a58ac00c9241007a1e049358f9d047a27fa3f9ca0d18020184ad782510fd21fcc90f47619012205c1dc83d30c46593c45a88b10fde439cad788950ec246a46004817902e188cb4f8920902f188c49083c511f21a941d5880900320f4c3c0926b1236462c45890e7112a0f0c47e4809901208dc311801912a60f14404c0190c46254cb4f80190c46254c1e1801911ee0064499892f24be5c8448187688ffb0ed43f6c3d90fd9188e5939257120e188c00c803b007e1ff449788f7077e205c4a192b311851ff692b89070c461ff447c83bb0d721a74ba3876b12151ff692b89070ffa188c34e803b007e202460483bf121e1ca4a5889dc921f1ae4a194809877a0a5435c86230e7a0b5c8bf88a7090e35d4af484a7001e43744b4831b11351ff6311869d121e202447e87fd1325202668d88088ffb17fc35c869d0e7a0a545f787fd114e25746ba87ef104a0efc11e90dd094e0af2487c73d003224bc47b89491266240c87685ff06122294b418890920f1c843918c089207006401d803f0e52230ea58893c8ed71ca4a1946818d7a5cba311c76b120600f401f89f10c4600e401f84d50d02205c4838c1d121d1fb614d971a8ed7230c01d803d0fda1a7c01c803f0ed6260426a881713091dae34f83b705325c7400c8039007e24dc92f84d50ed61adc49c498d876e1daa4c2c985183a2632461c019164e230c497896f0d720ef41e9936105ad230e00c8039007e1c8c605893724a6135444f893921964464980928b2e3e230c49e90b11265302e35c90ed113e432c9c14c09964e25ba4f8c6a71205278644f89cba232432c1ed80ba936759bc86e49158d4a5cca474d5a92535006601d803f2dbe52c448a89b31396248492b897700321d8c01e9721047a266c9ba83df0306063c47485eb07aa3eaa4e5c915180126ce00c91e5110a283248ac9b3122a26cc92b89cb05ae0eaca9f8a949397006444f90cb23ca221448d49b3807e00eca589257003200e44428c0923ca27844b9872925161c8c3b289cb09aa26cc94a881713e1302601f9257116247048768c090c3a25ba604c69f24ae1c8416b96f717dd27c600c86b1110a27c2602c25100c1300601f861d1409245601f861d12291ece02287b297fb19343974bfb8e424a625fac039007e124c2e384d897e719ac15e4befa1da0aac1db895c97db01149544bb9847a349a5dac2a126ea) (ReplayFast.packedGroup 6 0x7e4add486183fe47fa40cc6c70c76113c06683eb05f20a8c14f8c3d005e052cafc47118e9e211c8fe843b0e211d3e3a788b7115216ec9ac47d788ee13d4aaf474f8fae1d3c45b8cc48faf32ec661874f116e462c40c8a0f164201548d3876923622f0438391cf0cd2311ca9f937507be0c6c54383ab02e608842cc840910be0ddc3eb8860998b1da48d88729198d330e45b91a719861d3c45b918b178222146624cc39976330c3a788b7199219349b696c49993330c3a788b7239e1da2661c74f116e462c40791f7141e32ec5908c4726922a1a65dc8b726811d3e335891487271c3c1c9466b8b9e16dc45b88a90cd632ec3b491b10dfa19843a78cc6997722dc9b6466b916e4db445b91b10b6e22dc45486610cd64d5c3b4466b916e462c5e88769116e462c8da8a0f0d6e2f046238a870cd6203c384894d1976330a663c6b90c9a5b148fb88850c9d331632791b09987462c660c88500a932ee9b791b4996f16dc659c13d26191c361e5870c9957453ca4a962e994f14ec229470d87621c3264fc13d06a9327613f95fe992b0ec489195f493a304dc1aa465184be1944922445388a615f23c4c0470f122742646c6a31913195437a4c858e7e5ac263ecfcb20cd31ee92e82bc98f319543784c7785320af2639c7232e31318e01a80370d2e318a635c6b122cd319e1d883cf22be22c487391c118cb1d4c3abc70321e912d634e84b522ca1d5a43bcd5310ee4a2a25ac031006e12d2631c7210c2531860168233097a10d262fc3bb07622c9262bc10f03c205ea62ac0e504da48e46a140a7a9320cd43ef87bb09a5004e00980a68323004c0c84c538026554a628c0132e85313e0099592989b004c8b849978026265a625c01325fd311e009911296fb004c5be4c4380265af22e4c0130b9131060099444987b004caf74c3b802656ca2dac0130b6930de00996308333004c0cc4c35802645b2619c0132b9930c600995669857004c861418980260622614c0132239309e00992f0984b004c9774c2380264cb260fc01324f9306e00991dc9833004c93a4c15802649e246fc01311bd222e009888a9823004c8624c0d802645ca605c0132321302600991969803004c8964bf5802644a2017c013005d01fe009807e97df2bfc17e8ab4976b37341578fa89613455c43b8b08964f004c978871d25de0e840b983c9263d2a9644b9202942f48c40f281dd1d6128360ab814094131accae1405d80920172502c049154927fe39d917e93f31ca49a547db806a1f6a4f8c73f25ed266e391968092071c844cd40998132240a4f3c74925f10cee391833a93c303c4bcd441b8d0a106a4eec6092e59204635c88108a4b123c29244d382a6134a3b0c1092939126e07a8760825b1184096406b893601aa4ebc3df176927461359528937f176c88d460781ba55ba248c60709211b2e2ec86ca935b036c8e84097808a025a4d0c6a72d29266e39d931893271cfc99543dd87ba5a124c2c7232b29260639f960892f74d3cafb400182b200024bbc03729c125ce1a7945080bb03ac02e496fabaa0ec41de8a2092d33d9c1fd902c92c34704873830927d619941c8495d8e5256424abc68b0751047e1ba836d023e56f24a9c01307020f04b10837f27ee4fbc93f8150832f004c0cb91e092931264b4c49439dd239140ec8f90927b05d49a391ee8ba31744360804b00a21744285850d093224e62f5893780a201348b1491b8caa282a337c6770cfa14322e8c5d113b219bc47a46478bde4a7a2e8c0690c8e008448d843525c2174248dc5d10a7a4a8c8b485ee921f041c0a993d88fef36bc7c284ab1ef1191e4a189390c8e234c4b287f71162470487689088fef01449a291e5139a430449d46478ba2191c3fb85f51292019403185ef126d1fde323895300ca018c48785ef0fee08ac7c3490f92921742323c953127a24e44a185d1121e17bc323891b12c5191e028872312ae191c4da91e5271222c24abc5430096013435596272202063c0d5819f2b9e0efc1da890092a724f44ae85d0927b250c2e885bf12a6243a49cc9430c06174449e85bf1272234c4ab890e9273250c49e869d0b7e24e4032806300a2012c02689610a323b7c71c822b2e6125864c38909076e27843aa493d8ba224f448d89a6927b174449e895d9236234249ec5d100ca018c49e8603097d24e62e8895d12d2269c4b088d100ca018c49c49699286180c2e88051009a16fc4b488d3097e17bc4e2909d1dce1ca42b28a5492d3250c2df85d1121e25862f785432ca925762e88493031e550a4abc4bf0bdd250e4a192e911d9250e4a1866f8ba20194031822b044219bc4a9c5ef1293150c8b44943a5d2275249ec5ef1273243c3fb8937845619ba48dc49323751aa635496708ba317b42e8891a92673b6c26f8ee0925f07740ed8dec92530194031822a8ba3019403185d1045624a446989c713aa08842dd8f8e9253243c33786ad0fef012c02685f51c76076477046ad91ba16ec47645d180ca018c11585d1138e2374110866e8ba3007400d804b009a174446982211c0e3e3c42085b91dee269c2e5819a8ba3012c026890f0b7219bc2fa8e3b1dc207642e888d08cdf01440258f871c0e137c7bf45d18ba21ab424486b70e7a007c033920f07560f0c12390ef1252232c46088cf11c20f3cb8f82990cde1a6c3fb492980a2))) (q (q (ReplayFast.packedGroup 6 0x16dc195889f23664a6a195c53b10fa2b42193c3270a760c2c2e68b9f0b8a2f2c2e78b8b17a90c9e3958327061615342e685cf0b8a0cac5d88be117d24a8442d87ef0c3a22145f38b23065b56bc572432b864e0c2c2a685cd0b8a16dc39587090dfa18741958b8b175e2eac326873506ee266c55f432b974e2f7c5ed929900c2229cb0d87ef2b5e2b62193c30b0a76173c2e2832b064e2f2c5a8872b0cd62f7a195cbd516b61cac3358be8864f173429d830b17162cec5cf872b0cd62eba186d611070218f46b2430b8a7617342e284a50c5a0c2c186872916662e2c5a2430d86161294316854d0b8a16dc186861d16964bcc44f90cb23ca1d945a686b900c20994574430d8a621294316830b0df61c84186854d0b9a187459b430d8a6216dc25292e7113e1bec390854d0c5a0c2c34e8755075618744b88b2715290c2e25285c50b9e49242a6853b0a62173418583270e520c345c5861d17310c9e39186fb064e4a64452889f219647943b286670d722244184884d0c3a19349de8b14864f18745d0430d8c3a2f12185c4a50b6e4bcc44f91b30d2e18b42e285cf2492153429d853f0a9e1c7429885cd06161c243938729061a193439a837713362b2494d8c1d15650c363948727178e4a6c5cd430b8b6e4bcc44f90cb114a210c30587230df6240c184830b0e6a0ddc19391e5061a1d9435786b9109a18d431b8437228215cc19585eb03a252241dd8e7b1d061834735432b86560ca41968e80865739b41958fa4861b16dc979889f2196479434b87232662240c18486fb114a210c3ff83ab038606ec0d7830d06821dac35786b9109a18d421b8573291207440f081db0bd63bda426cb1726de0152193ca7116e50c3618686970e4608f4196884d0c1a397c6c883271c9d21366cb8e531cce0c9e0718d6103ae4cc2185c5b712060c3418592f3114e35d463188a50d2e1c8c31e8d2719324d34426832d064e220c0e181bb035e1934a8a88891d1a36647348e550092104c071948f010a585a444c72d0dd2396473c85f71ced220e742872d1ce921369618b06903f1ac4633462d894a14ec29885cd0b8a16dc31686fd0e4e1ca440f9297113e46cc94d866b178d207e5cd866b8c9a5842316c4a50c5a153429d854f0e3a17142db866b103e213444f90cb23ca593c8f3928b26be294457a899116d6206402a484da5e621f430e8ad2903f16dc3358ac916e621f48ac8a708cd70f3c1d88c670cc24cbc3aa462d8a9e153429885cd0b6e4b9c37d889f0e4221f431691610c3a2ae2316c7650cc21d541d5935c894b173c2e685c50a7614c42528ba5173a16dc335885d111221fc246848b109a22cc2a6861d17521ca497388630c5a207cb088b38903f05cc2e685cf137626dc4dc85c52492153429d85310b6e2c1c1858309061a1e0c5b396bf103e30940e8921504420ad40dd85eb1ef518b62e785cd0b8a14ec298871d249212945d28b9d0b6e19ac42e96b9172622240b9887f0906213445a88791166153430e8ba90e524b9c3f489bb0a7e18f43268bad2a2a2274128862d184e4dbc95f8b03157a56bc59c462d93762d9c603862d16721fae1848b068c5b1b0499d838114aa486428444a58b8a173c298853b24921534335885d25362f24394861d17b217fc34c884d116622c4252862d17ba1ac444187eb07025aec5bf829915ad1fae5ec9249169e2c1c1848b7f26de2c6414a8ad68c5b193444287352c222c641bb8b4f07a61faa252c5c50b9e14c429d866b10ba4a6c5e4884d116a35d42a6861d17b21294397863d26762d3c9a68ad6894b17142e785310e3a14ec335885d253612145dd86c109062f2442688b121ce22d443c854d13ee211c3c7853f0a9e16dc66f8bdd094a2c6456b936f14aa2dfcb6083cf280a5454b088b4e894b0f4c2428bbb0d82120c5e4872913ee18b42b78573086e2954284850d0bd6083424185090a1a08442528ece94ab1ba4294852711be1cd2252c4830a2a17dc25285091d9a07fc753462d8c3a2f64394813f0c5a15942fc8a55094a5224745462d87a618b431482510c7a0dc4b088377169e1fae3f58ad699bf17142e7853b17921ca40308251110a2c643c68ad699bb14a446f466b8a76173c2e288b70cd6213639492e5109919ae45b91e517922f44335864d07a65b12426d1e50b9e171439487650d7221345ee88851631213639487690eca47942db887f10b2210c1e486b90d5e1c742e78cdd236a4cd44264cdd87921ca438e85310b9e1a04b0384370ae604fc66e8c27264d33761e4936b079e2bea40cc265103129c666e8a712cea4dbc5864cdd830656fcb278b0c999f13cc2f34ccb879e457c8749376999302140bd4cc7820e5272662c0db291d330e0228c8708ca4a9a629c0f129653136073950a9847078c3194961876a2582587c5430ba6114a566c10f03be05f208ac18f189900363948727022a42c4006964517a128ee971874e801b1c9c39481152162003437e8acd24a6227c8658a3b26ea4d045874a3b830604563938c23150e04549ba8a3b0d72003437e8a2d26c2494a611c727022a1ca453a88e506360f0c61141158e521c9c53a88e518a65d22006c7290e4e003485883d322ba2c3a006c72707a628ec9ba953f0e521c9c53a81af034e4c32004c74f0ed246c442e9362800f09b400687af016a001c00481149977) (ReplayFast.packedGroup 6 0xab41598dc28d132a646db460da79642aa2e4c2b30b6718340cb44ed8cfe19dc90e44a59d3607646fb42e585ca49c4349437d890e16e42ca42cf8cc61c043a68590832f13b41678add06fa2b4c29e8197155612941e488d915be24640c793e70b8a16cc6068ab909320eac34e8ac328521d52276c2cf15ba065c3ab8aaa859f0df41678ad286fb065c555837d23522b721bec8d915be12941e4874f10ba065c555891322d605cc1be8a9d062a245c95f437d832e2aac48984a50792236456f800911621c8c1dd88f4859f065c2e441e78e9e217494d4197adbe065c5158add09da2b4c1d888d915be12941e483eb151e1ae414d8767113e079c37e85bb0ea5079e46c8adf094a0f2414d83b10d721d9c44f862318ce0df454e419791b22b7c25283c9032e2b2c34488b121ce4704b6f8add059e079a481d3bf22724952252d6df15ba236456f84a51556079c1d883cf0b7e16ec55c8ad327fe474a252d6df15ba12943abc5bf120616ec55c92fd15a51296b6f8add11b22b7c48c8953153a0eecbd18753094a227a0f3c8d915be0ec41e781e71596295445890e723821d5c47a4a5591b21a2456f4993893a127c0174971862e09221bec5b711b22b7c09e930d15960b3c874837c8b932aac48c85c8922f0f041528ce0922716ec2dc8add0b962ae246cc77f11b1240e2dd853d15a523d687391c1059e1d4a46cc89915565b7c56e83b12c6e28aca7983c90d7e225c54791c70e8a23d4481900111b24cec9ca8305153a38ac07c89852cc602cc2db869d158658bc55c4903adbe2b741d88a2b0e660bec6948a8f07020d8454e8fd12cc60b0c34a8e2b0dee03d4a5248f591325b7c99d83c6911304f492a488383421d72402c29b07b20e52344d1a723162b0c8fb8ada89db17142768689093a127c48c8c3d113513b60c2950083cf065c515837d116247040f3875486fb065c515872912324794945964f15b62b0c40c8a8e83cf1ca433086630d3a319c9678ab915564fa456941978e520f543b488b121ce47040f38add032e0b3e2df85bb15722b4c8e993e702e64d4c555419783ce2b7439483d50ed222c48e0819715565d143308c6683cf5a7c110872907aa1da445b878f03ce17ec2c485870bfa22e440d8913122e0eac205840901da09e40cb914715562014441837c83cf0f540f381971556220c1e28a9c83cf16dcb254197832e0eac48188f4832f0f5439487691172206c110840906ee065c3c08732832f0f543948769116e1f5445c881b04422224547840906ee0c6c45891c122ea1d8c56e8197027e0b3c1b8913926722a74bd1929928722ae49f38ad2832f0c6c0e8891903d6079c05880b302e62b0c276889b23a6065c55c85b726cd13b62af8ad30bd64a848a78ab8859f088439483d50ed222e440d840906ee22dc3ea8889151e1ae418d88b1238222d48a681d10abe04fc2768371073a09444b881df059e19943aa85bf0b762ae48e98ad292e30c6c48c8cb515a6226c2e2819692070eec34c8a9c89db0c6c276836f153a0ddc20483ab077623d6b4f8adc91130c6ca9f83df26ea0eac0b98409267a079a441c7290ed222c44b096df15b9200618483ad0721199e2fe88010ea916f62de86668df7068c7a3469987025aea26ac71f0aaa108c00744a5a19624642528a2b21620f84565943925162b4c56185db18810f8e1f194f2894b07449a291e5151e0c9c56d434186121352196c23b06ee0d42195c89f2e890c9e36482a107be09949ba89d723c6024c17c430d8cde1bda185c5cf06160cb418697850a9a187419584a50b9e0c2c18685cd17624a8442c832d171a0c9c2e292490a622f9c1a087eb16b50d0619584a50b9e0c2c18685cd17624a8442f91fb065a2e341a08a8b23da0a6457243418b9e0c2c2e6830d17622f9c34c832b094a4a8442f881b10b61fbc1968b8d0a9e1c74572829906822c8c1e582fd05721bec203484d86ee0d521a0c5cf0a7e14ec2e2924906160cac252830d0b9a2ec45f38ae506820cb45c682990d324a8442d87ef1436153c38e80cd07d621341ab95b9038606bc0358c08909b08ec89c971505710d06950885b090e2f0c483918317d256ac591430d894a0cb419583270616153429885cd0b6e187442683b106720c341a0484d96d22e1c357c72125290c3638e854f0b6e1734185832b065a12942a6861d0d5e0ef419c830d17551bee1bb823b06a90d065b48c5f16761c8c18483408d5f2afc558866787620ce2252c5c5061616dc2e79249064e0cac5f0832d170217345d3869d2e8a229444f9119094a2d442a7871d061a2f6c316c6552c21129629887230612533c48195e516362f6caa48bde8683264c3a943398d3a503c950432da6de0c2c2e685cf0b6e0ce41968bb113862c14613919b14c62dd455f4339a6de0c2c2e785c517c227f458d8c27233616dc5408b7515b10cb6195830b0a76153c38e85cf0b8a16dc950885d11520cb4026804f00c6286c91683710d3a0f8447a85eb224a0e041108e6512fe4a5419c8754865b0cac950885f1036216c3f7936f0616173c2a68341164612945ad832d0c3a2f9a252c5cf06164dbc5918c272d7644fcb7e8ae506ee0f2454582fd272d0d0619592a110ba22a434e8c732e321c84185854d0a9e16dc3aa83ab26ba18745aa432b8a760c2c2e28bcb0b9a2e7c2e78bd50a62)) (q (ReplayFast.packedGroup 6 0x335407680e51b5532e601395da97ff003c5ff8cf51a0a172465c484185ea46023bac8410ee900a6014819a811b150429e808c9a0716e42df8a7e99f707847784cf9808a33e25daccfb204e100c7f647e59e7a2ed47a644978a16125c22c47758fca1dd46f881e51d2534060e981db1e2533fe123802d04624ec267ec09b005d1826304871e99f710042028ff699f3011c0218de499e7043c5064cf18bee3d1a673c0f102d25eba671ce1f1e0a077c75e4a17942e38c47b981d91da92c9e5938580997f03ac65f4b8997123efa324ce0b1b66020c32440afa9ca02ba66fc04f00fd2e262388b8890831dd442081dd03b6378266dcf47200210047f94cd78be2406a66accd501c603ac6e04cd59b46039c79e4ca9995237f406d8da299a73bec70581df1d61334671e81d91dc533362fa901e997f037471e4cb5996a403c80b4cb58bee17cc8084c41827a310499b4cad8be6407a23ec47b08f932a607180dd1b0d329680f8c9b8be6406a640cff31e8e0fec8034c73a03e2f7e2fa90148c9336cc73480a11d6111f607d8bde88af11f420a82e30c92115a346c5bb0ccd135e33d868d09ad15d616b87210ae931a617d8c6898db1b24b034c69a4ee100c1ff8f5698c70a8c94282f298b30c4c1aa4c4580a211d403f4c4185120d5a61cc2072dcd305e0ea94fa98270abc0cb45b3855e16ca607c0df01ca36120a2c1070289303685985f31f2518ce16286328ab74b6c22a841d0ab5301e23987b2980330c4017823106ad2f7ea72938c80af012402b4bb587fe3d7255cc067049116163538cbe80bf017c6ae85f71ad5017e02f8cac823b224c9c0953880bf1c5434686831aba047402f806900ee01ec03e845f1af211d464d84310a12336c0248d6b1afe17c46bb81a3037206d46408c1718b20424073815f0f3609dc1388ccd19d258448a0457d806e4b3202fcd830d0604742be867b0dea197c326872d1aba1c543468d6b1a06345c23780ed04f205942c2816902da025c6368c590ab200cc8a4805f0a12336c42987a98aca162a2c2cd031a2e09e407687450d1a1a0c3a4923300fe534c0788c170a1e30e4018808308b6010c3c38cdb0f56137ca6d80b903a20b0416283f11a6515f6346868301fa1bac39a81711802222c030804d009601442878cdb246a35ac6bf8c6d0c4e15944f1411d823a15f469181b3261915f655c811da33e360c08e857d07561c5c341867b0dea1cb45da457d8f52053c8ff411da33e1ea438a85851aba087c08e8bdf180e15f423a8d78980f03f41d58717111601fc143835118d12f7e5ef8365277e31a25efc3ab0e2e1a0c1b68c69191a44e41a84bb586a631a255cc1bb1a451ea638a81690afd11a623495188efb11a420987a8823b1df45ef8ab9037e1df45ef8db106d61df45ef8f8b0a2a51fc55c81a91dee02145da846f1e5e011c08e81d10416381c5fc816506c63d4a5fcc0e70f0e1e643d587a529f61464051411d995a059cadd811d261d2ae655c8f8e97e33d4c7a183ff1ec52f7e0b3977f03620d8c1b581b3036a06745ef846f0be2376c81d8fe3203a419478d8165008e0ac462a4bdfa0c240641ff90388efb00cc01b80310efa2f7c5f88d191b252fc6007836717e206c4607952a97e306c46e94bdf8efa00dc6528f7717be00dc00783672a552f7e3be80331cc11df601985f10efa2f7c73191271cca2fc410785c5029217aa5f8c20f006e00cc622800f17e12f7e01b800f0062059c5ef8bf91b62083c5f8c3672a6d2f7e0078367037e32a4a958f788efb1df40d88367006e003c01881b5182654ac6ea477d82d20d9c01b800f006200cc68c8bf10efa36525dacbb502d25dfc1b3836b17be09bc13c8cd11f7a334c3be4bdf82d25dfc1b1836717be09b46798cf10efa3fc25efc16906d60d9c1b18cd71f8233543be4bcb9f8609b47f94bb58bee0d8c1b58bb51e663cb413e82791e621bac7954bb584da09c41378f551e6a1bac7ab4af98d2616a457c4b93a78a109a593c2030af9220e24395e090833a5c77981d91be51dd63ba81e303ae07846f147758fca07540e98de6800f0b0c00347738eba21040e98dec8ebb3bdc4208e068eb305540a98e5681435bb4050474382ba1e6a33bc77b0e86220c59381710b9e1d64965875d0cee19e433e867f036e1dd43b989e104560274b88807500c60d6c127871f06c208e460447738ee607fc3ba4b8b9c3e137c8064b278ef61cca441c77b0346220a11bc2371b722ed258bc63309652c562dc9332960f1a7c14a873b09121aec583882510b6229c906870126492c1e38586ff28612b7e1db82990d3e5c4c1c84add82ea46cc88c931121a124f62dc848712792b6e3bf92668c0b1814a034ad38e4647c2565c17101fe2022253c71b094d263614c898c95870fe493045798b7254b208ec11d02a20d9c2bc4ab98be23e2a559c6b119952aae1198246953b1a0c346850c9533008c0a580ce951f1864ab194de950303c40fe94b90a0a5722538c0fb08f6544a52ac619227128ae08d95bc92bb0474a1a4953820e212a48cc73b2cc9245e1e691ef02ea4812489c309075a1c8c4ae456fa42210240aa81630add21060ea884091eb167c10948d99eea12bc6d547579f660ccc81b474d9e0e39441998efc86e7179c83d4285809a013c1b9424d809e0a1403f4235846a0932344d44b0d12) (q (ReplayFast.packedGroup 6 0x1ca43b488b50e9e2174353853316a62a7c5a085ff0d36122435b871121aa20942cc8b5715d60a4c0b986bd094e0e9a055c6a70e92148c2c2955d2d0e10a41528c27087e00ba046c705015602345bf8b8d16ee060482f8f6120ca41a42fb85e720b21bbc2918ffb16ce0ff41abd2a110ba1d3a0c0c705011a02ac1ab8181165d0d5e5c68b7716fe31045b392a110ba2dcc3a7408d8e0a02ac3b595d7185a5e1429983af075a0f3c39492e70e9e21ac42e808d153d02ae38280ab16fe2e345bb85b916ce31045978181154e179c2c292c92c5e108c5c28aaf013e1a6c11e90dd10d621cc86587f117e6459a0c0c3b9155d02ae0c08aa70bce17ac38286c113f22f245ea85b9173a500cb17858501562f345678423085210b41ab8b4713665c7a1abd313027a30c438a8c0918c20d5a4fcc9f917c20f3c39487691162439c9f68b4f2e3e2b5a4fccaa70bce49242dc853313f22d145ad8bb1280658bc2c28be715ca027c211869b053208f463d90dc968b0f3c3948769116a22cc4588d750fde439c5a28b392e3e2af25a2c6c1091e58bc291809f28060f3c5a282992e3e0e445a987030d3644144d04b45832e1fac54f4aa99ebe17c47ae4aa79ec617cc83049f98b7227e46208bb093f30f3c39495a90ed222d44588d7521ce02346f892fa83031c1461683af15ae5e145538729079e1da445a8d750e9e21741d7808d8a664c4c09e90ff0e3a02342ae817306ae060421189f90b3208ec60487030cc6090c3098196954f0ebc1d68a9e8e0b1c145a28aa720be3d8483485f720ca416466786e90dde1a047fd805507fa101463e904506c240a2553cb45077a2a9c5544b7387ee0fcc1c08f50954f1c145a283bd15620ef45538a95262604f487f8541011a14fc0b9818110ce3004635806100a92d1638283b10ed741a482f8f610bee416483286ef0bd6179c66784f91ff613748288e2707fa4114104820f1e1a523476347058b761c145b98cfd17022d14a018b7b0e421a5c3b586b10d7201544428af4968b0ef455447058b7e16ec3828ba70762500c5ed82d7168a4fb45a84b4593f61ff61cb8ad88e0b0ec41e78df32d060f3c1d885bf0b7637f45a28b9706121c8ca018705178a1c9c34b8bc70ffa22145864dfd879e0ec42df85bb1226470c68288b12806470416b8b4a9beb418c2f98f66988304f4989855d039e1c7421680ad266e31041c4807e9be7202c6f8c17321fd37ae5b7851916cd37a6743903106663eaa6f2ce0703ca3ab25dac6d71bd122fe36085231bca22fa4bdc97b176a3d4240bc0f5102d37a637186929a6b428485d86271fcd33f65b085bf16fd32e60128cb9023633f268dcd351a35379e6f381db03b238b26f3ced103ba37aa289c6c10a253796aa8850c9bc747ecaa24de1809601442854dd984c600ba40fc727103d375e11083d51edd375684f90b91fc9374e24390d286030c04181807e9b8747dc02a403d8b7600f26e0c2211b731a742df85190ccd36de1e783d314650b3e3aa82cf0ea536662dd8d989b671b0481285089b631a5ca084dab8e7a1c9c96291e4807b5a0c1e780092b5222c42c891c1007936a69e386f49b471a9cb234da1a23236761e596a4870f0e1c03f4d99a2ee45e43a94d97916200226cac697032d0e5e45383972e19364e93682d49b23150cb2b42dd85a60b743494d8d9f1e3b9c0ec8e429127104c23084408ee71dcc7018ea903be3bd23b9c75d1bea076474c475d83aa074c6f444a58ee612943ae400b9126002c3e34d878f4616aa21ec10f087916d6b3485b49b0b150c8804d83987a0dba08fc71d023d13362668f6294131cfc504477382e61dca2bac6970ae910f60aa843c8eef010c3bb4d8187a647626bfc2012dd105160a98144951f0a2c5474d7d8d825aaa60dc71d1835092e071824a847f09d411f4d779cda0abc6ca4d73adaa3e3a12cc3d104b135ae6b590b699030824178c2f1190135b62f0850a959b021c5664d6b9f2617d485540a581ce02926b4c6910472302a6b2c5eb0bde1264a804d479a8e429c6ed84ab212135861e983cf15dd236668a8ff120620ff47a947f791b21fda6a3cd471bae12a46ec4d47895a12bc84648d99a8e23626afc183031e17aa6aec2ad056236826adc3bf07662d9a6acc28706b133fe1438cfe9327264ca80435986b2093a6aac0f5258135460de8c689a9b2dbc1d68b409a9703840768e1e995303940739014981f303c6544d47895a12a46d44d45ae0e3d9a6a0c34d284134ee55586929a73225c1334d3781ba038c6c54d358b7e16e458c4d31a91239ca668ccd11f110d0e1a183c69a5f124c98a4d2d948e287c1db8a409a5334a48114c0f81d2303a694cfbf0c4e40323c4c22f0f11001e06f80069a47382477c81df1d5d34864dd85b913ed34762dc8ad69a372c0c2dd8b0099b70b6c8c24c6998d2336a681cd3d038d334e6698d031bf2076474e4d0383aa074c6f74a5f9a0629842dd8a5e867316ec19c4d199d560794702497187f23cda1acc35312e20d6268bcf411ec20ffc7a84bb59fde25ec1fe902e8fcb2ed43f24d159a2a0fe42028f6e9a2b40141fd8f429a27539ca72819a9a230ee455e46cd8d9a0bca683cc0b0a19341659c85bb166904d651083b5145d00a60ad8134804b00940144609848e4eac304484186ba1c7c345884099ab34140748cd49a0b) (ReplayFast.packedGroup 6 0x31e62318c6e8cb71a8c63c442f8cb610ba289c04b00a2144a22ec41d08b9321630086b5190938b612895d09bb300b422c444fac324ebc2278dd89c53482422e4e1585fa0a5415c4e0f87a6475a6d5cc0926a131b640c8054988718f4ba0465387d657ea31ac6011b55112636384490ca618d240ccc6d103100feb4183cf007e431c8a88c429bbb20346ce445ba262116a621c3932bd920163558ddc87cb0f64402419183220f945b281ef18852236391888c9c1314fc9834ddd8866513261ac3e1063630d49168ddc9c0b005c0cb4e0385ae0aac34f81968c0b1d1c29e860492331c8c48c4e0185420c126fec4b9176937d610c8363042934464b4904a97e334445f848059c0243a440244d989261362190c2a5064208e24abcddd0e36255a32cc6591fe937cea2b91ca89df13bcb4c471799fa484a1dfc717077e3dba688cd11205610147fe4d83a06e10148094285850a360a6f8c0db05ed07560ea8d6e9bcf09bc13c8fbe9bbb4d446d7c31b184e0ea26d6c0330062363a26ac71b0e321352609c289048d225644a8d9503c237b2306c60d1f25196681f8f9f1826371a32bc6590cae01fa696c2332b3531ee04280871b151d863b08f1c8db749c437386db2aa11d863b09020912b078c6ca47619bba3a44836903d0ec24de444a4497892e31ecabe450f8cfa1a1437a44978d82143cabe864d092d04d609a8d2c9b53022ca4a8261005d1c5e1df87169b2b38bc78981df1da5357e3538da89ab7148c36094f728cd34fe83e85f1210d34760ac815f1c99346616e83f09a23100c2008ff09a03011c0218e1499ff33fc0eb968c99ff3c4c0ee8df6877f0efc6808e9a99fb19fc34386f492e3057c09547778eee3d644b88f4899d705aca7a4cdd8e8e16742ed94ad0d25333eb92900107ee401a65ad06d080640821dfc1d703a63b4a09ac13507660efc52b4c8998124c1c0174c7d9c5e3b4c0ec8f6e98f711e42854c6b9bce3464b1648558e460c2442a47179dee0784756436f8e2e0dba630c10f298931062938529227530de7078eb303b23c9a612d4511556565a60cc2e32c6a4522606d6971a3a34fa600c3d923bd2fce65a93a11e7a17c479f4bcd8c7a4e725e2c31d06e12d1623d847708412b7e34f8d94955329c42ae4aa7a82e519c37a400184ae0002490d13924311e762ff874106121e7486e40ab815624823fbc53314751fae3a087ea83d32aa40f44705855e3c8a000d64b000106060c090a889a3303485b43878d621a7c675408da1ce470456f4001811a312c000412fa292560a07cc389070d000600080f90e0a419207cc001025e03e40f4d05f1ec217dc82c40f9825e02340f4818501f2072a0f4c08d27ea25bc11085ef000204bc854808d152a5e1c1ea8bcd07e222148e78769116e1f546b286c1093213743a38173031a169c60081e9016214348a484d11c5253bc68b44d19ef23e146d787f72446356c59c412f800202342688f6120d21bbc0978ffb0bde1014293852911be40a2268c08d154e13445a281850396072407d816f10e52d162f7852719b92a9e000808d0dde04bc4b785ef0442149c29488df1a2d24865e28f8e90e731443974001811a312c00080ab011a00045538c0d0dd204bc4b787470a7a4fd44908dd72f0d14ae296852b00fd00060008181011a21cc0c281cb29865402439cdf5030217bc4b785230a5213cc1108c192b763e347588f810aca30b45bb85bf16bd00060468873000126ce03d9316825f1d1c0c281cb220604ba439d6cd030a072c3a3812f01f11b5ea1e8acc81f34b84a8091430cfa1a1403b80f919125002097c6d71365000604687470bde1374360812f15521b8c29185270a5213cc27c887315521bbc60787471832072cadd85a715521ba409c807f04d224845a28f5f1d4600047ad412f92de17bc046812f2c5e2fcc600d62f0b4e06942ab412f8bde02346b285a712de1b0424c874727ea155c9708a952f0e069409c83d5180204bc37286eb2aa21434171847519fe005a097c96f044204bc2f887e529de3da2097cf831b5a04bc79f4c018dd2149c294807f07061cd2554caa90be617d482b4bf3839230dcadd83f1292a1dd25e6d5d31eda0fdc83f90030bee1bbc83c4bc5a14e17dc8574b739aca16ba5a2c5f30bea410c82b83fd0dde3fe24fcd3a70e692486a7787348eef1ddc1fa83f31e691dde7a583ff1e71134663486ed0e6d06068528f8d0be23e22055c0ab12423e2a055c5f30bea428a046c4d1015602343a4818120be3d840b185f720b241a483286ef0dd21b5c37185eb0bce13e47fd906710e6074426e8e2704f611cc6e494fb0f561dda0c0c0ab011a060438249b38dc621ca382c705216d21ce07d956489a302ac268905f1ec241942fb85e70a464162268c08d015613440c0870489a313442f390b68ed745dca1c4705a15e3e3c2fb8403214e129e377901c887f08ec00b40ab811a02ac0c08aa6815702ac1dd83bd0b76023434c8a9a815702340558699159e0ee45a340ab815610fc5a783b915ad10fe34c808c830317ac6af9198815702ac2dc808d181a179c2688d5f21fe0602055c08d01561a645ad83b915c902ae2dc808d01561a640c0cd111a0902ae0468699249202ac2f3818107ee0fd47c58f430be21bbc7c34181a80614cc3a7885d03020ee456284890b3205cc61293508303)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53ccaaa874509fa1164941869305ba009c016839f05512b768a98c82869b0d346a0954715292ad634f8d212b3e0ae252ec04d247d15862b485611dc9158e84d85631db9275e5fb873293032ffc2f647edab1e171c67d470d83820d521c9d11902ea0f341c98adc8dff0ec414d870d0dfe1c0c4c08ddc832b065471746a588664b52227d61900a2113a2d7cc2528a20a1cb2444d587b60ed44e58961113e22c4872400d801a16bc26a89d70fda1a945cf8a5d07aa16ec01e800910ce580c5af49d7801a5abc57f85af173e135452e8221173a360455a44d58b5e2e7c00684d50fdb5abc5ce44d58fda1d2caa584d48fdb1fb48958b5e8fdb00f4352d3f5172d16be00685af173a0f1435245af8fda1d2c2d747ed801a4aec3f6400dadbe00345cf83e30b5d26a61e891a08b5f20b426a400d96665b7c5ce8723077600345af84d506120f3c6b38727110a2e6a165c5bb10cd0036b6f8b9d16662ad4876889f219616bc4eb8a5d1352297455a90ed113e432c453914d0fde4dbc8cd8aff17de0a4c34383d32c9e1ae4ad7800d059638b45cc49d7a1da227c865869f0e460eec1ea91a72b4e443c5c78aff13ae2e6a4d4c9a903064dd48cd8aff18220f4c0048b968b5f1d8c4d485b70b762e5c29e818f182216bc8cd8d648fdb0f8c5af838b09aa2fbc57f83cb05365a7c3f68b9f1aba533c1e28b328fdb5a7c48a87810cee58dc0d78a5d1ab60884a058b9689ab2d7c57f83cb173a0ec426a8b990d2e2fbc16b87ed11562e7c40d840b04425b0c52e44d5973a2d7c57f8adb09aa2e7a6aec6b9101a47ec8a688b923160b2c6028b9a9ab72bfc1eb8adb1732356c9008b9c9ab71a5c9a193f51665135635c83d909aa2ad2196c8ab1036229c3f782b9065a101a6a4c53d194534962998adc9a431a7c1554d1f8e52459c29991869a3311bc80d4d0d82b2041c9c842f39cc20bca684d5bb038933fe13b8fa899eb2c1459d8bab2b5e2afa226cc0b089a00ba676c69f0d3a2ada675c3c1260519d630086b50ce92df67008b7c85db4a4417682e499bb03d4952400f801e4f3a1b4c00f06d133660078dfc8d57003c3554cc3801e36aa65ec00f1a311b6e00786da9973003c66e4caf801e33aa5b6c00f16d922fe00788be976b003c5da4ca3801e501a647c00f19710b7600782dc95f3003c57c4c83801e53d2631c00f18c50b9600782e492bb003c4ae4c7f801e55923f9c00f0fe5230e00788c293cf003c4f34b65801e2d9240bc00f102d31d600793a6897f003c25f4c71801e554262ec00f2be1316e00795fc98ab003cb39409b801e026a60dc00f1fd5305600795809807003ca954bff801e5572047c00f011d13c600784f085ab003c16a4123801e048a5fcc00f29912fde00794ee96fb003ca234b27801e50ea53ec00f281127e60079350935f003c86c489b801e226a08bc00f022d1a4e00786928e3f003c38f498d801e5d2247cc69f0d3a2afa121c243135d1106209844080330ec400c489586260dc2195ca7d064e28e200cc019065521568c2800f01e6364a422c3cf14a1210600789f89043208467f8ef703c6381a410ccff1edd202600793e08f3b003c47c4789876a21523b5c6b91bc513be277850a807f0ec401f445ba17e116a3adc04b1b511c6e0b988948e33356c37c47138e4a1e72388c5bb0ed516d638e85b48633173418c468b876258e201ec3b1007919e60218bf885070a0c4204603809e2df2234c03308d117260ac8cc28b671cac42243198632306a26ac69f1319095e01a878882ff1cac388416f90421092098cb270bcd004e69085bb0b7e26aa007c013001e108c38c8d788027095c098801302771cd437587328263323c68680138e2613540bf81a90e2613540bf85c9038206fca4280130e5a180c2d9401382fe17240df948503821a2c38d83a702de19e439794610eb61bb40098d0917fe33b409d880902622a5209dc047001e00dc0268051027631742018c7117ee357462a45b399061bbc2d94809901203d460a4bff801e00dc68f8c7518b6300c65e8cf519b211ac157804718a9172638984d517fe05fca42800f0c06358c3968c7f0382522c64194830b925dda641c00f0c06320a647c1c102fd2ffe647817e8b672ffc201800f0c06300c65e85b31a490fa62f483e90bcd31fea518bf698bb35240074a95952a317463f4c8f837e095a62dcc8f02c6347a420c361108104ee09d8c5a9907320c6478bf70b9232ba62dcca302b2316a73dc0e118f11a9635294229cf311ccac24d619ac22c141e58b6898f3137c63c4e75a0fa17dc8414de79812155a5e5cde7179533ee2f68d850bdd076e73a81db19f63a8a73bd06920c617c482e41db83b6075c74a4e759eb23b040e98f089a9311842358d489a7f34fc84144bdaeaa12f2736d4b108ae4c3a02bc27100ad39ae397864d0a765a3ca584e698542484a733c20f05e1398eba58e529cc319fc92d4e5f8d8255ec37b4e598be217d47a74e558b020b8c2aa4e538c625e2a725c5f71eb138e671c906097db041c5f6415b82b6396c0af8f5e82b7058c0ad8e7e8e0b36943828f369a77057c72546aba8360a2c3558d3a897b12f42ae4e518bce4192727d0cd1c1d393687388009103027caee474185321d044404e3b8aca3b7a71cd05b0bee3d8a718c055277a5b5a6f1c3d91bc65a92717cc112c15) (ReplayFast.packedGroup 6 0x313a125c16103a202e475e902103e63c14087901b00da1f1c41581fd1c3e021c022807508be11fc23d84772012403401b8413025a110400884dd0c4a34a41168d390bce1634b93416183a202e475e902103e63c14087901b00da1f1c41587b10f861edc0fe8e1f010e011403a824b08be11fc23d84772012403401b8413088200443128d29045a099c16089ad02c23712125d0210bc203fc0e880b91d7a07cc782810f203601b43e1852f09460752103cfbf05de0b244a0407594e23af403a8f0503a2081c0ce8d30840f130c1bb80751e0a3d1c63481e3834e309203ac4c306ee01d475e80b9099501d6261901b00ea128c1bb82071e8e078c3d187b70b5637149e18d511ce5078e261810f03a2078a103c10f03a207540f1c7c3141907563d187b702c23714a96824a82c306c49e18e7280eb01d4810407d812239ca03ac2071e8e078c03a807d03aa058480f828b0a5e2f7a0eac28f1b8a081c7a381e304d21f5c10690151d7a3464a3b4161840e3d1c1478dc50062130c0b081e306ee515470f81d507e6399c75e41d59c3e51547a38c69038239cc17884dd09e6075428f901485e309a403a807d0a5e405423484712012408c171864b22890a3e10384c306ee305c81082071e8e078c03e828b28c631ca145cf4709e631ca103c20704972f2c70f4207898602e475e815702ba09a403a807d03a2081c6e28a0d1be21f0c3e384dd0f46136c297952d0a2e4052103c0b91d7a07440db81b1200239cc1988aba83c7130c1258f0503c63d1c05c8ebd021e081c3e187cf0516371481081fd03fe387c8038087036e2e3c800428ba04200c480681e31e8e092c78280b91d7a09a40fe8e1f01b6172480d420781723af40e88a0c83c7074403e807504d2130c806820704963c143e98dc5051e19e470f80e300920bc4811828b1f3a2e2c071803102c2087c1bb914718d21eeca6081e285e3130c10f837704d2119c63482f10382082c1c6467981c600c40b08679140a405233cc4630cf1281629784dd10a21ebc502901a851f1f4c6e280e30062092c26181611e0a081c806826900ea01f40e8901f1712387c66690150a5e137442887af27820a3c8114b8989860fec8108211200d1f4e5c48ebd0986087c3e94c17838631a25c4c4c303a2087c1bb8c69037a34c2125cb8904963d1a5c5c46520352e268108209043e130c1bb82f0840f081c538c0b909861f4e1bb84cb9cce4082103c207201a132c81084c306ee128c80f8ebd02ae3d1c3e98f0514e2387c10882f094e33af413480dd171210f465087c309ba2f7c3d189770b5640245388dc497133af42b2901a8fa7130c1bb8c812041132e265824b1e09132e5e58e1f1d7a128c26181d1021e021c81081ff200e28343e187a30f9e54b45c78d5b1b89081e8068049098609a40e884cb1b8a00c41038f4701723af40ab87d3202a32a4231914704961f1c6798f048fa7130c1038f4701723af4251900d03a2130480484610826092c782810f141a4ad43e1424b83e64082103c4cb1b8a128c80684c304d205840718207202a13044bb9008840f403402481d108c6092c9e98f050f561f4ca7d82071c3d1f4e1038b8a8997128c80684c3098a132c80a90090fa62e247a347d3a01a130c05c8ebd02ae1f4c6a58bcb83fa40825c4c16101d61f4e134897689873fcc03a806700fa237a256ca710d82130a1f9c0e304d201d403e878728ee092c3d590150946305c26e852e871b3af43d98e7286d30834810434d9e0a081e103902083ef058cad641e3838239ca0aec0b91d7a043c0838d571e0902e61a68e73006605a467394551c3e02e40fb975727f6036407b8363202a37147f9815d03c63c140d1901f06d654bc5e587a51a321e620f1c16919ce02e40fb975727f640541a68e731a160d8c7f9815d1c3e03dc6e2808301b200cc08490212976078c3d2952f189a543c662901f094640240dd9001046e527454787b720460da45c441e3869a39cc05c83631fe60574ab540b999ce387c05c81f9204102e60589007069a39cc0b4822b27f6036407b90151b8a020c05c8f050212078c1c690010376407c2568c9b1ade40842c68b8b0af618821c6c1e3071a0fcc0bd8ff30fa60d943d894dd1f7d02e604180b1200e05a408d81a30342407c800952f07e61e847f987ab06ca3efc16480b9204254d45c5434d869a3fcc61181b1036a0dac6e2901b203e3efc5e58165008e00c40fb81692eae4fec06c80f1202a387c92c952e9847401c1a68ff303660fcc800434d9a160d343ce9020869b07d470f8363200e067478283651f7e0b240da81b103663714800919918460d3411b4d6385923efc1b282f0849b11fc1264d5d80fa09a422a84110af9356e0db90009aaf06747394cfba74a54ba64dcca9010a12b46ab80a298af13cc96d4c259ce60884a444c1189f2205a5f7c46b08ca4024806841527352fae06c80eb01a213e480a4b9f82c6406a0d6c1ad203d2e761b18cce8987342c07d84c308f631fc35193b69737041c9dc8333290d0a461488bf4851f0a3c64d4933926637b25ccc5f121652e5e2fb90388fc31ca43c695e32229042eb858354816b1eac3f0810b01692e3e1c68c568cf3020c018867896bf1b3c3649144840b079410294dc966717340c04aff89e65532450cbeb09fb03f4bc8439f8efe510435f86f71142)) (q (ReplayFast.packedGroup 6 0x32fc23e80af0946243c71940bd864a01346f7813d1bbe134c3dd88230f6e00cc0aa80511c6e013c70b801f28aa015c72481571c2205843ca826d00e205f471980bd003e2ae20bec6192b350586028817b1c6d055e192804d1bde04f46ef84d30f761f7c019815500a238dc0278e1700ca019ca2a826b045e4e64120805d228e362c3058e3d08c255b4719414380c6019c25d84c7060a2df416e95c112dd04d60268def0286055c0b081351bbd05ee2328e4082c304f40ab8143009a01448b1896682af007c033832502ae05761238e1082af050c0268def02ae0ccc1978ddf1c5606cc0de81a70382382c6c58df919a6391463d843d1e3e1f0c2dc8d86828b07fc4944143809a37bc0288e370aca390209ad111028902f6305842681730cd426940a187720eec517407d808e4af2038c0a100e201f47a38143017204d467180f10179050e03e8f47017204d40508ce31d7a3c140f0900713c23fcc8108e73028637140db951d2002403466387b50f82321c80d41439ce601f47a380b9026a0284782902119c603c40388d0b028606ec80f822b20364f0c03d87bb18221e9ca869014828739cc03e8f47017204d40508ce31d7a3c140f0900713c23fcc8008cc70f6a1f040a2855f00fa3d1c05c8ebd026a0284782902119c603c4038822b203601ec6438a81201902868108143203e057403e8f4701723af40389531034206740cf8e731b8a054c09487bb0f4e058470f808301b633eca9680a129c64054251823720124fec5d989b3151e0d64215871882c3050c80f957f203617c480a415d80fa05747a3414380fa1bea09ac07d1e8e02e475e901b02b2057409a8e73204205842b2900d035a407c0be8f05033e314c6e2817b028505f603e8f4701723af480d815902ba04d473981290f6a1f343d581610aca40342af902100e2070c2f4858d02fa2b3404096611c3d06b603e8f4701723af480d81610aca403481081a31e0a07540e181ad0f59075603e8f47037237140d18f05010a02e475e901b02c2157c81081351ce605740ac80710bd216340be953b0251070e2828206835b01f47a381b91b8a06ec80081a31e0a04d4739815d20361edc3e78971075a33220b0c1351ce601f47a3901b0172343475e413580fa3d1c038816d02c204d20bdc07d1e8e03fc05c8ebd0abe1594806847709e6315c89a94ae82c301f47a381b519ae407a0a1d01519f6387a09ad3fb202901f603e901a8123146c8a3407d835a04d403e821f0bee405404884ad038902460d68f0502f604d4739810902c240840a18071201211ac425855f06c6024475e8081010e159470f849b201906b60e185f30359070e0b0813500fa087c0e785f7202a40842cf81351ce608840e181d5023a3af20eac07d1739070e038855f145617a475e84f30aca403209ac13503863c1209accad027a06fc6e2817b00fa2e7c110821f18d20d8c75e810f026a0e2c664883d0fa104d680080710b9e04d20e1c1a9195905ee03e8cce8287038c0a18dc482c301f410f8c68828701c406e8e1f01162faa03ec07d038632b2048d021044201c408480910f6a1eac3e6817d0b1a058203ecdc501c601f47828085204208840388cad038239cc08485f7202a02443da87bf0f561f043e6885302fa16340a1855f02c317a426e84f910a2387a0a1d021173e08842c5814317de3af203ec1af195901d63178503279101c603e8e1f069a01f470f8215202a03d403a8f4703aa3714071803102f61e8c80d81611d7a055402281d1021e16ac25187d7201a1194a6287c7228e408410884f9199e59f4811948900e209c47398f9d12e63efa10ad01b00ea33c20f1c4a308220ad20eac07d1c3e30bc80d80751e8e17dc80a84c5195905ee3e180751e8e058475e807d1c3e074405b834c82c301f41b48e1e80fb01f47828161041240820b0c07d1e0a058475e82032041058603e8f0500ea3d1c0f18cce80fb01d47a381d502c23af40b980b1042a01f40aa80dd03a20fbc05b82f70f861374125407d82e602c403a8161042a178c75e810f010e07447a3855f087a1f0c3e7817b03aa01f40aa969b0bc2175c685825b1fe6100414d8ebd0abe328424486bb079214ec14583070722203441a901b0c3e17dcb44428b9a161c7a12dc35b164d05860b081d580fa05cc0588075200e358c109407d80ea3d1c30387af0f7207541e48ccf00fa01d47a381c1194907560e880751e8e181c3d787c5016e3af48038161841e408205bc155184101d60e880b91d7a40840fe81f31e0a07fc80380b700ea3efc80d8e1f0592157c0ac8565184240343e487c70fce1ec4a5380591a96096c80a86252b1101d60278075189e058416080b701723af481081f31e0a043c0fe8e1f03a2406c0ac8565201a11dc80a8d4b211e529a0b0d01b204207cc78280b91d7a043c0e8815902c21f1c0a04161816e157c05c8ebd0aca40340b0902302b240840f98f05021e07fc0fe8e1f00ea07443d8820703aa11dc80a8d4b297a3e74118828a83ab043c0ff81d103aa0a2e55281410f86092e3e785e70b1a2b32103ce1f09ba13cc4288d4b20290756016826308b1058623c8e530c62376205bd02103e63c140e880b91d7a043c80d806d0f86058480a81fd1c3e1f1c3d880871a9602dc28c81d482c340840ff900703fa387c0b0824b009e081a125c24b00ea) (ReplayFast.packedGroup 6 0xe942df96cd138511a60098427926e109a1d2c06500c608ac0f980510d02176c2eb96cd0b6e018c03385bf136a269c006950110ee19f434281ef0c7a0c1437a439f82fe11043bf874b026211f40328063045607cc1cf83a5075611a425692f326ce282ca0189c2895b229c3f784ad009e4efc1e344ad803e019cb10897f048e24b400b8a0b2b5e256c150845688d30eac028868108d2227c865911923ca576402a849b863648b2234c3ab25e621f49b387550ea611a433086fd0e46319c4af898327fa26521cfc17f08821dfc098847d00ca018c11580510d02176c2eb849b095a27348f288b123820e7a256c0510d02012c2e183cf095a227c86591e52516278a256d2f310fa11a4480449b82fe019403184410efe04c411585d70bb6163423e81f300a21a04027804b009a28544f589d90876170c7eb8ed91c6a424c78b82c901c21b5c1f6447d80ca018c11581f3037617141d2c0510d020e94238c9370bcd11a600f80672c42091c70243a580a2012c8ed96991ada1a441d28461142a27cc01e805488c311644fe89a5138616f44f544598e4e1ac48f28c67132245844c141318096013409885d10b6e11643ba859f12711166028868100ca018c033806911e223948f288b1238221f4460413180a21a04ae08173030a060c0988a150d160152098c17300a2012c16589fd134a16ec64a895b03de07ecb4c813085971a2c8f282cb1321007695f897e8037007400d918c88af013c02586c305f1106e49b89e5009e4a844fb85c50a7a1744672818513aa5404457841b141d11060bf805100961e043bf86811436283c8f288b5116220d48ba893713ca109c4dd88af254227544a489f6884f17348ed85d12d9a179a1f7d1db11a10f16028804f13b22854363863a82ff1dfc0bf43938be238fa0bfc781078a0e4c0bf83ef0e22012c028804d126614cc2dd920d2e7e216c42e882f11524bcc2e689c30d3a1464aa7973928a642521f7c3ef14ba27aa1f7c781072605fc1e2893722fa0144025800d0b761734b9f417f878a05fc49b89e482ff286c244805125162ab429988b10b6e45d42e8859902e608741e4817f0d02283a1c9c9370f020f14028804b07de5cfc1e2804b00a201341ca89db12660e4c02580511c7d0fce1dd880687df012c028804d0b6e0e542e689fd13b626ac499928b0a3222dc84a878f0aca436a1e2c04b00a2142c4ea89d9072a271c1e2893713890f162dd87290a664b9c44f839f90fa24221cac5c529d606142e8415d803e008403483c50d5204f40ae883719c10e4e2b285f121290e361c0889486d317b48c485ea86b3014402786bd0c750d36028804b009a1dca1a5c04b009a1dfc6694331831e5a4a197c5d5253e150c3a3919f261e210422b929285ef1dec39742f19afa452416ec5cd0b090a3e2f8901c851730c438f425b8e1a0d42125c001046f06749cf421598be2ce2108c9790762257a103d3c90e5d0756353877f2aaa1d142f48d2f0a460e7c45f41c3876206b60ba8393113e4d542dd912282fb163c1ca417b901a22d405d416187aa0f345b4415dab325aa421a408f9cea3dca035c08f00d5055e07b822a828714ec72a413586be15fa05cd6fb0555029e17e829515690176053805d015f0744494405d814e0174715804d1bde06cca448dde814f017471581351c42014471b804f1c2e01346f794551c1605540538225015e377c1a581bd034e362c6fc817b016e00c405c87c71c2209ac8a340af809a52246f740a78442382a02ec1570762055c1de80a700ba382c0a181b11bbe067c0288e37009a37bc032806300ce01a4057890109464afc4878e011c6611f4730415780ba382c0a181b11bbe01346f780a703725c440cf80511c6e0194031806700d202bc251890f1c6611f40ab899f257e38047304157875e01747058143014e06e4b888924814f017470581430362377c0278e17009a37bc00f806702ae029c0ae415780ba382c0a181b11bbe0eac09a8e2100ca018c00f806700d2304c0578e110ebe0cd41de8978828701346f7805d1c16050c0ce8df9021e014471b817b1c821594a2c41439b160eac0288e37009e385c0268def003e377c0ab8e11028605844639579223e3924313863912ea0eec5074161809a37bc0278e171bbe055c708801f00ce09246ef804d1bde0c9426987bb10d2013c70b81571c22014471b860b0c323924138862708ce19020a1cd8b02860c940b04143809a37bc0278e1702ae38440a188c682c3014471b8e3308c201346f7815309a61efc42987a91c81055e15980a6828738cc0268def02a6041c0288e37017b182c5c9812880bb007c03380bd00ba057205cc067003e091a02ec04d1bde05540288e37009e385c0328067006a09ac0a18e3302c2055c6ef80b90f7611f402e8e3c82af06fc0ab4161828638cc0278e17009a37bc6c582b3014e377c2a981579c8a17cc7204143809e385c1358035009a37bc0aa80511c6e515423081431b1634dc15980a90f2a029c25787a31bbe3914a4881a91bf1050e0ab8ddf037e39140a185f51c79050e0ab8ddf034a0eac8d5804f1c2e09ac032806300ce01a4057821f009a334c0288e371bde055461f84a312ee03a40a1807082af01346f780511c6e0194031806700d202bc251890e817b014471b804d1bde0194031806700d204f46ef80bd1a6e))) (q (q (ReplayFast.packedGroup 6 0x492c028804b071a27641e9893b03de13b462d83cf130d008600e801b24960e540bf801b003a0084025805113b25a640f7895b093227f48ed89c30d3a1a4424186c10e761a0432d83c50412282c35a8721126e27ac39592b30a6649cc1d5885b10b22094448829b060e0e844d24021803600740108041027a3a22020c021064a006c00e907d00a241dc231804b00ba03840278fd5009a3b541ca817f00ca018c020806700d200cc0a984d321121ed43dd87ab107e015c8a394d70a42422c136826b1e2a16fc8d28071210e349c36a859f0cb627b2010c01b003a41f4028907700960174070804f1faa013476a839502fe010400f8067004250740b78e890066054c0d28c7904d6091c7d641a5809a3b54025805d01c242240d287af29ae3c542df91a5210e167c4f98ad312d9069602695111da905be00d801d20fa014483b8463009601740268ed502fe05bc1f990710aa634fa0b7c0e10a4220e441d87ab0f46535ca968f15034a3742010c05120ee012c02e80e1009e3f540268ed50082008403488c71f5a00d4135816f20e210d42518c7902b2420a0b7c04f1faa09ac028907708c6012c02e80e1009a3b5420983ef1d120fcc0b7852087e712a42559087037e37421f7c46301c21eca1cac17f00360074b6889d5009601441c6d69903de19bc36086f700c6019c182430d879e267a0bfc01b07de13b40f78c5b003a012c02e8051061a0fcc0f2838d072a23b44cf9637079e05fa1f7c051003a006c025805d061a0fbc164838d072a25521f9c04b00ba014402683f2871b006c00e80510096013402e830d071a07941f9d6e51db90e361c683ef00960174028830d05920fcc462889707cd0fceb1b83ef00960174028830d05925cf426e83f28837256c1e7893487e7179c0c283f312b60f3c61a893487e706140f79502871b0fbc025805d00a20c34164924b071a0f9e032806300ce01a447888c503de13b462d83cf119d0e3692583ef00960174028830d05925cf42eb838d0d8607bc276845718b6581c14983e713fa26944968a150b760ec434f96b7270d0f9e1f383cf13210f9e60e869f007a24021c6c95b128e00f48588934861b41f426f907685e7252c1f38994841317fc3008a008263013c026838c81230a54642401b803a006c04881312da22752098c131012205fc00e83952c6e0fcc476417f803a02e6b688a1a8123006c098801d00ca018c0338069012202e44ec830d11e102e6048801b003a012c02e83c90d7e196c0bf83ef04120ec41f988e10d2e1c8417989f506ee225c1e4804f009a23141b8830701710bce027804b05f60b0c17988c487e70194031830d84560c32104c6bf0cb60f24027804b04120f9c17988cf132a240417d830d0e420ef4690821f23450826025805d11325cea0bfc01d02fe22644c3417f91a6007435f865b1392012c02e806500c601341d8822b19a633446a2822102e603840d381ab2df21922048c01d2c6e006c09889d907d600741f7804b00a25cf40ff92d3197e08243408a15117a074402e8041009a256c12982c707c226941d8817f1dba425c78c8155016e02443e3417f80a21a0450a86b30096017402784df09c205fc4ff891b21590fbe025805d00a2013c7ed84df1fbd0c36025805125a601740268cd103b2137c76e401b803a04c41f9804b00a25a6424c84ef23b6195400d89c313fa282c49b8721252a27aa00dd1db0096014400e84ef0caa04c41f9874b2d321264360830d1bc2177cb6e801300360d2e1f788d711ba1abc470401b80ca218400e804b009a0d2c4a1932900350fce02580510d820c346f08065009a5b4450d85df2dba21844f288ed04424b1a1cac01d2da10e3e1ac8a0e82ff137c3138fde82630f2400e8051009e012c34081310a165cf41f989cd116234d48e0865513925b444ea804b00a2142c3b196d3072a271a098c763084e014434087630792007403280630096019c034813109de5a6432a84830d221264b688937071e0e7c45a88b1106a45d48e0817f002645841d2d2f313d90e7e8f287690e52278a1c7c9bb136a26ac4d8800d0e4e1ac48f287210d2e14cc45892df0c6a59348ba83ab060e0e3ca219373130504c602886810ec60f2400e83f3116a22c441a917502625b440bfc41b1375051602892f3213e277c4f78a0082631d8c23889370bde07fc1d2401d80a205fc220877f0d0204c41e4839f028a0e94234893904120074238805100965a646b684830d2211844f989ab08b22b4c95f896c88c31184982859088c31c1c299876922c2003200ec0510d02012c50a89fd138624dc2f389eb08c25a6419c869107760072234c145074a476c23843f3a3ca469c4e643a5874a171cb6685d0874b0e7c1e480510d0224dc2e2853d0ba233941049501090601441d283f3142a27644f5843b0a32424a1f9d35b009a1e3c41891fd07e627344f186b70a32436c71d942a87e71a748f28ad3116247049b383ab0392072c09e809f096625921d2c0510082270c4da89a7001a22ec8c7887708762c24a098f7d04e2146c28e977c873f0f2402886810e9616dc23485d10bb6175c0c281d12d9a540424185bf138626d44d3800d23161c9c43b843b1612504c45988b90c7a09c42f885f51086206c287856d0ae20bec29a840b07e61032098c4410e961dfc0bf806500c604c4115839f08d2) (ReplayFast.packedGroup 6 0x267c2df8982806b02bc0078173006a003c0b9868a806b0f3c49292fb23f622e48c5838e800f00d40c18185000e05cc00796df007e264434589f6807f00fc4cf82cb06b2015201fc3cf007e1d3c3fb885d13ca178405940af922a06bcb4f4035806a001c0b9800f0ec60194031804f00ce01a40578d1311ba0da447291e51162219c8ba88ed0b2a0f0c243959911a102be0b9800f0b3e063c467868b122a23b201ac06500c6074411581d1000e003c3b180510096013401a859f031e31ac1e483f12182003c00d851521ee088435b86b10bfa273443185d321960e7a01ac007006a07440078763003617b402783690a2a43dc11086b10bfa476c4f990df136900d61ea800e800f05cc007804b009a001c01a8d8d021a0f54026800f003614540288583015e1ca43b48b83116d02be007801b0a2a276cb828863235d00d6057800780ca018c00381a3006a42140f8822a806b001c0d0800f006a06140c183c90ec6014402783d3079e106c4c887e30ff2261c556898a806b0f4c1e788c52a7e233a003c00f0ec600d400383c907a60f9a003c03502e6003c3b18051009e012c02680b911ba063c467810d210a0fc486088e50d163f8c7738e43213a3e3c8c5862711da055400388b1216a407487386e126ee59c4465410d8036018c03485c70b4a144c29740b9806a05cc032806300ce01a42c68d13017206bc1ce90848173003c51d8707263e5a7c476403582e6003c028804d2b9606140c183c9006a26442c187f7131500d6ae5818502e600d42e7800f028a0f244fb83b107d6251c1f286fd0e124b6201ad5cb079202e401a40b3ae0602ca05cd1fb1172003c00d810d231627cc05c90b6821b47ec45c880f10ba164a01ad5cb0792003c00d804f009601340868145006a3f8c7738e431f1e055400384a6806b006cb8892cb118e0144027804b009a3f8c7738e43213a3e3c7db815501ba00d41178007297e407437690b4828b00fc1e48a3b07d620444aa410da5f62442059c03f13a9003e059800f021a27f40a289c30f02069450d4145a3b60512086c145021a4ac20a2c01b01660434007806300d214bc3c08a1b253e27644fe892d0d3e0ef449b890513d50436059892d028a018c00d8069001e02cc3c08a1b021a14bc28a806500ce1a7c1de8667044223c4b668470828b006c00780b30f02286c08685bb13fa010649b8040821b1454032806300ce01a48ed89c30b7e043443285fd044223c42ed85e102fe27f2086d1db138616fc8e0887d125902e6028804f0dd218e2059c77f001d0176108805d075a267a02ec3bb0421010600d806300d214bc010d6cd0c8d003e00d806300d20084020979f24ce006c02096d128b6148c028804b0d96532c2db874500ba14540318069239253cc451872f0c7a1bb40078071052602cc4f288d713be276c00697352616219494640b38096017406f805129961b2c059945b0b1202e408688ed13761e4c950410d8e7e0f24028804b0d961b141a5810d140226c495084870d3a4a5442f885d0cea1c0c8fd894d05e50436028804b009a1c849798d2719324a5444f88a904e646cc3c7897728d61d742fe40b980ca018c033806911ba27dc4f689ab0f162fea059c06500c6019c03480b30bf221948ba91c101724a841d289f6817326ec97989b0816727944ed96a700190106028804b01661b2ca65804100361454291945b2da2012c02e804d137627944fb801311da4a8477491b303b247aa059c04100960174b2d89d52c6e23b4059889712a9010649b80410036018c03480b90a5e00348e485e50b7e05bc46b40b98082006ca7994030792277c05c85bb13b64f9c8e9898b02e65be448640b9a806277c34b86c513c6148c4e286b30c021cec025805d00a2013c7f2909f1baa02e427086ed114e209414982c70d9a2502020c6c500361454031805100960134034855f00823ba484f85650bf221948e0810d0d9602e4297410d809a3ba4028909f0a2a15942fc886523824bcc85b855f00ca1b14025805d00c6013c0338069017214bc2f2810d13e627b432a8dd4821b17e443291752d4e51ac0ef88d08173148ca018144808316ec00d806500a201340208edd1dca17ccb948eb101721b1400d806500c601a429781ab2c664fea020c5bb0e961b14025805d0036018c03480410ad215ac2b290b31ae2043429786bf03564f9c95693f518360a4c0f7843b09c2138c91e89ff140107be4c389c912ca1a5c48c41ab93e610ec4e3410d8bb2476c009404180360194028804d213617cc85092c7008202e62f293fa8083157c00d806300d214bc057810d1a5e237411b9502804302e400d802113fa010450d81ab0b76014484f804d1dd214542af8565216e5a9c2f391db138506ae2e689c30082286c01089fd034b24dc0bfc9eb125a0ef419c40b9926e27aa020c02113fa01042e7801f00ce5c44965892d048e25fc505823d1f7101062dc92871385008605c801b0042148c4e1804100ca019c03180690bb623c42df85c502df012c00d8065009a4fec4a14041a562008600d806300d214bc2e384932d9a4a744ec804b00ba0194031806700d223c43f685ef0166256c4968b6d0d86063c4d2806500ce018c03488f10b8e1a9c00f804b009a08ac11083af142e3d9c16981ab0de612fc26c95791e5100760c18c348037007400d817f0042)) (q (ReplayFast.packedGroup 6 0x56146847b02020052213c2d92ae5106e3ce873287e74b548a2916287df150ca1685810bae1e721bdc37b0446102217cc6c904ca43041ca82f908a2031c08642978a9600ba0c8c1830321022604482972d7d0f9e1fc82b8830f2d9424882a126ea1b0c1ef8495030e599c017432f891612343c140118022525a12ac2550fce1e5a191c54106461c7a17bc48f13cd0b3e2ab94190ab907562dd82ce801f003c17b8af3065e0bdc57996df15f60fbc44f90cb2366075457e85bb21fa0f9a1f7c3ef15ee500c20d8aee87df0bdc579800f2da64bccb3d8af487cf47946e18af0865f597c57a42f785ee1e0457d83e7113e0fbc57a85c5151a0ef419743ef8b760fca1f3c2f70f022bec0ea8afd0e52003c8d990cb25161d9457886692db62bd42dd887e85ef2a340ea8afd2da22bec1de82f7065e2bd419c871115de4654578432f83aa2bf4394800f2d9a596457796d70b7e44ca17bc3bd03aa2bf439485b7226621f4334889f236621fc2e28af4801f28cc0ea82f704421e0400783ee85ef0bdc57881d515fa0f9c57d91a7116247041f8841b15de0cbc2f68afb28062bdc16b93f515290cbe2e6929f210a16ec57a42f783aa2bf451982f715e60cbc2138afb23ce22c48e0841b15de11062e68caa884f0cbc51981d515fa0fc40078dd6865f075457e82f715e60f9c19781d515fa1ca43b488b12382109c9008afa884f14f43a38ca315ce43b4546441b8b7e0fce43e8a8c865f07542f582f794660bdc2e98af503aa0fc457e83e70a765b7c57e822115f646942dd8aef0b9a35ea17bc1d507e22bf41f38d3303aa2bf41f3853b261e467c229843710822f3402a41d58e8a106c57881d52a12177c29d83f283ab0cbc57a841b15e22bcc3bf8adb15ee07548e682f7084e2bba0eacadb15ee0cbc57a8af308362bc431e81d515de4a8442d8d75086a2b9c9a68a8c886b1dfc99d44278d5e2bea0ead5550bca075220dc4dd065e2bd43a294f32aaa1dfc56d8af72db22bec34b87210836178c86b8af2883717a429d89d6865f1774aaa8a33044253cc20d876f0bb22bc41978af306920154103943688372b6c57b955529e61dc43b785d915e219dc57d821f09622bbc35388a0865f1d142ea8543065e2bc4b2883f39012467a197c4dd065d0fbe1f882591ee50f9e12c8db687cb1c1c2c843c580ca2d121e1c16923fd0ede4d993fa808301047a943b382d24fea1d2c3c102890e7e1db829915690e560a795f8871f1c0c37e83af28290e36343867f01ea26ba1b4c3b30c450d6618483ad0ed50a2e6b791f8800f001c145424b800e092a0cac00703290d36003844c8697001c5654319800e341a186c0071bcd0c060038cc285e7001c6d742d3800e255a165c0070cad0b1e003967e84db001c6204237800e322210ec00710e503e600380f88003001c0004211800e14aa104c007191d07ee003830083e3001c2da41ef800e264a0ecc00722dd06ae0038d68822b001c08a40bf800e02fa0d2c00711ed026600380988313001c9ef417f800e31420b7c007189d05760038996828b001c6254131800e311a086c007187902e60038c3a8167001ca6940af800e30aa03fc007031101a60038c2880cf001c6134065800e307a031c0070631017600388de80a3001c445404f800e302a026c007181100be003802e8097001c03f4041972e40da01fd0810bee41ea01ad46b0b2a121c006401f8b12088c2fd401b83ca3a6a009c5cd2625001eb6f8006801f24540dd969e800f001c00787630036018c034813100260d645078727003e00d4297803f03f608749688470807f25e41f583e112aa0174311899e806b003c00d8523006a26ea00fc01300360d645078065003d00d63938979006a2554b2788b121ce533c033899e806b0144027804b249a26fc4cf830d13ee374c492401fa7f600fc47640138262001c00f803512be004c9ba80671262232c5ba88fa806b1c8c00d8359003e00d4007876300a2013c025804d0776010403380af07920f4c0fd922d0836160418382ef131618d437785610ac502be1dd8ad31a1e260ca01899480cf0f8424d4041801e006c1ac801f006a1c9c003806527f600fc007804f009a233c18d937506e223141bb90bd118100fe003801b009e012c0268cd3069a08843748d230c4e3a7c6fd81df1ddd00d6003800f00aa4dd424d895107c2247c47282211b01007e1ac8131000e003c00f803f006a244c01e89e32cbe27ca01ac00f000e04c41ac803f06121c8c1c5805d006900fe009881f12e9007e098838b00ba003c003801b0a2a007c4658013079e25d435890f6803f1c8c184801f006b1c9cac8401f89aa2392009c5bb0b7e25b48e98962800f003c3b1801b00ca007c00385b7006a00fc0ae80130a460104033818f03060c541e093fb0bda02bc67086e923e902be65a8f9280cf267c2dd93f51321010600d8007006a16dc01f815d0026003c0b9806300a2013c03386ed0c720c140578b65008102be2db801b096e4bb2020c99f00aa4fd4165403f806a001c01f895f031e25b42dd85b912f2172c4b1403f815e001c01a801323b6003c3b1801b00ca007c025804d00ce091c01f818f03064fec2f688050082249450388ed047a30da020c7230776380c44f90cb0b761ab498089c6807f00d40078763133e261c02e8d9900822642009c013031e) (q (ReplayFast.packedGroup 6 0x1e6c052904f105204b207bd06308ca4154075c4f320d90206040906c814b11ec0804081a0c600a474280151d9634ac040845f08de161c82e845102390206040905501d6417493d8e7703fa068c0788f110372373407b80a500523a1400a8ecb0f660406134848b02e2012a07bc0f125e903ae83180151d961594695957f09f23c4407581fd1a7a30446e6847b08fe119a075c0291d0a005476580f71ecd02060148e85002a3b2c04080eb1ece49ecabf8f1101ef074c08e40eb8a0a34ac078951d03fa314cb3085011b9a4e14788809501d611dc60840eb802a3b2c0148e85020e054c0228d2b20ba39dc0528b5f0d26132417186150c3603dc3cd40a5802a3b2c0148e8502a6413c25580a48103141483180151d9600a4742810702a6157ca55904f02521eec3d3882301d6417493d951d03fa59846e680812a1d03ae07a84772a3e078c29740b382e2005476580291d0a041c0a9834b08f2417454080b31c5637340ef8cfb08c5034e0cf8dcc817f005476580292d4502f6091819a80d306e405f40579a8a522201bc029023a3a12014c0bd020a02f4075905d01fe05b4a7c80151d96043c0148057006e413a02bc0eb20ba034c00a8ecb20c653148368c5720a900de01480151d96043c836906301d6417405e81b11b9a06d483484af01fe034c0b680151d9601140ac94c508d6415423b84f3009611c46ae4029a0c60054765815900ae38ac034904f08d61f2c42980eb20ba00a423b87a920a900a600a8ecb02b2015c7158069209e11ac01b87c7017a03ac82e80ff02da0114025802904d2451a014c0bd005211c4836406981d6417405e8d2b08f611a48364057817a015c06d802880af021c00a8ecb02b21f1c3d887c3021e02f4075905d01fe05b402294a705820404800806920de52f47d48287009611ec23b904f20aa00dc209844d00ae1e143128fd1045a099a080c0151d9605643d880bd01d6417407f816d29b23f44126906f08e609ec26d802881d702f40da80ea81ef33fc83740eb8a2a39da069c0bd033a41b400a8ecb1e22043c069904f0abe02f40b680eb20aa04040d88dcd010a04240e880f6821341a483180151d9601b43e18e770f4611dc23894e2820306d405e40eb9e220054069904f08263b2c08790630abe02f40da81b120d2373408084af00da51d415a40d3a0da034c6e690630abe02f408480eb020a11ec05e80151d960564695810f010a01b43e187c70f461ec410681b5182241a471585792d35083605e816d03fa07fc715904b01b626b4a6e82c51fa2400407e828119be311423d905529b64172084c0bd020204160ce8f108203074405e816d002a3b2c07bc1df29fe38aa075c0bd036a39da06ec19f1e21034e0d880bda0c602f40758f66817b3d9c05e854f01a601c4202902d1a562fdc66740d381ee02f493d90630aa6413c2358f671b9a038c83680151d960554022810101a6159482a84f308ee1bb422a82c70a5e41bc208902d094609f42be40d381a63c447b380151d9602f48318553209e11ac0aa80dc81ef034c7888f67002a3b2c05e90630aa6413c23581550abe0376677843c81a706a405ecf6720d217cc831407daa7e5eaa01cc0e301a6373200ac01520d900a60d88dcc802b00540fc80290072373407383b320b900e600a81b91cee07e41d94029a0c600540148dcd036201f47888e85021200e4816816501ba415402484650f3609e413a848b20023ea482780bd1ab1037603e8f110212005407b8039205a05940b4951d082a51543cd826904fa2fd48374029807240b4831816500fa3c4400a816903f200a482a857b082a54d465d802b020a3a149cd905d014a12ac827847d09161e6a014c039205a418c0b284650062012401491470f7601f4788801503f24e8c74295bb0abe0372014c07d1e22021401c902d002a05a413c827d09164004837802900d2417206ed06308ca0124018902d02ca4dc203ec01503f2068c1d98e76807300540fc849480531df482740159ece0374248906324f617cc834848d00525c8c1b18f1120960054106946d1a1100560b581631c560ff4800801500d2413c837803705920fb43d7807d08b100a610780391e2240b47b3927b20c617cc834848d09220374add8e85038a51b4a2a840520021bb4837827d005100e67b390630be641a493d84911a56080c2cf86210bd217ac634836b09ee00e43738208892b34ac3ce42c985921162245d02d04ea122c7d444919a5612440a7879c81d706fc2f9906881bb03ac07180dd20ba3734a368e2a892315dc69589691012412a107c20f1a211056237841527364172246c46b08e6119420a904f20de415483684c105c62bfc376966c88cf413ca29804520de413c2b2815908ce123441388490b151236246900108ce00c4449812d0c4a189c31f84dd1fa24dc4a5480db1c551236233803101ca09ec9b840d381ba38ac61780dd1c56022c074900101d6417406c8d2b0976131c16a80d309f241b2245d02d04de09f47e88a5520dd11f6024945529564152238cd2b01ce036c82e8e2b08d307f460840bfa0ba37340b880fd104628448378291017e415482784ab2a4d118e834846183463c4222cc3651fa1115e30b970a882b11942359055082a413a0afc15f006611bcbd640a5814a4e8a229c2332e1511460e88c10889b531428885651125) (ReplayFast.packedGroup 6 0x33e40578eff1d6a3f3c7ca8fc91c2639bc56682770f9e057a057c0b5015d03be0778ec502a639fa077c1591a7502d6138826b1f4d02be073878704aa02d41178e0c8137410482490431b8e3e7c7e28d1d0201025604c81150efe0e24b2f86e50db21d1c24f809b0d260a8c04a974f1bea00042cd8c7517ee084a04cd6df022a1b9436c838501161dfc3a38cb1015e026454a81e91c7216742cd869318e21c7c18e8239021a0a8c04080ee8473009c0ed82390bde110cb4c41db83f60aa20ebd6df022a1b9436c877f0e8e074465880af01322a540eb877f0db21b940e880af013232c41c287470136076c1af810d04b21274638425983a232c4b8484cd04b2167c0fd80010473111405941db8e8e1c7c62e85a30001026618d89f921d60e8c2a48098815f32c43a3835b17ee317400085a10b46166c34980af1979075e0ed879d03ad054682290410be2410a08ac15d2dbe022c3968cfd2b4a2a540c68115033a068c9cf41158efe04540008c5d0166482408641158b3e38e207ac1ff224903be8208e4b2085022eb6f808b0dde1dfc3a3872d0706017407d80f50a5203bc62e965f0166150c62a835d06b62a5403082ef228a020430e86090cb103be045805d01fe1dfc2e2800081171dfc23b80b30116149c10785ee811711ec30e808b068a226a045c77f00ee01ec23b80b3011603bc2e285b10002061411540ef893a127c1c4408badbe1d1c1e38115031e0c6c4fc80af06c22ed411c802e8007525412e80ef0096098469e8003011605443ad804f078a0d320ebc1d7208d037659380dc83af3c3c0eb8f6288270c4c99f95bb2bd644f2017c41f0a9600ba1f7d6df2bad0fb618e9600832321ec95b83be81371b64372809a81b75b7c06d41878322061a1d7c22113510e6e1308bc48567340c25242ad87360acc6df82ad1b690ace15982b11f310e6e7cf8ff5055e371a1cad0b7173242aa1a4c53704ae1842176c3cd11050a3e14c83af079e23a4004870f051d05861e78161149505f6339817c851f43a4b7f427da1f61da2116d5c507fa08b2048c6a10121005600a82ec84eb1ddc13a827d07f610147fa420f830a0572091d013051e4062040c0810245081e9fc820f075107be1d890e723823674381875282bb171444d831f063a07ba05bd24b238e4264b1e87210d2e1c7418e835b02ba0d24398820700fe16a431e9427016d0bae11082ea871b1804bb64389821a226a1a5cc5d1b0a06340864323829e029409883f285f3053c1f942eb8b72445c94d4283831a169c4ee82a8809b013414142e5879e0f4c00742d1847a4374af982b685970f3c17542c987aa2112090ce1907ee386a05cc71d063a048405c42c7827a4c7415ac30b0ab90a1e3a288c284fb0ddc1d584010eed006e38d8d95003637da13ac7771e960fdc1fe8fe883bb401470e81dd1e8509be1b288d88213069c0844269897e320a133c6830d1d00be24f802e80d71b3c035424d87aa0022122c6d10dba1a4a01cc2450072012a121c74924e203d462d80be845b0fd47af420f854e00ba09bc389026e4c0a106d33b03c71ba439a41d38bce0fa4a794135883a106424040a5814a0e54860829f05460c7c619412d827a1734353843323ea4f9412186e92d0e0132095c39b113504a61518c63182a0bd2091c2592c52296208ec71d0269043e185871e821306a40004105aed25dac5d8403f807e3dba080c271045e095207bc3ab2a7e2a52051d6e301460af2075c7290a664b9c44f87550cc2198c96740df802e3234119958a81bb56ec9b281c481b70f1c54a800a81ab1adc21d8d1e81a717c4a0940bf81aa1b044d740b78a921082059c74707dd02961f582f880d7026c035408187aa36da03ac749064501b60e980b680d3488425e405b8d6238c202cc0930fe5015e59c8b670c462c0a01cc431059656d201bc53b023d00ce3a28b270efe53cc1ad873280530b648c2401589f60b941c684f08017002c00a80391ecd005683180151d9600cc836856520aa00a471581fd2a3a00da014d063002a3b2c019856520aa41b42af800b00b601640148e8502a6038406f905d200256243768625275a1ef4837403380160054765803300ae38ac06d81df01ba373202bc03303a241b401b81b91a7a13e473b4037801634ac6e680e701ca417436d90008067005401b8eca8017005476580291d0a041c0a9812920c6005476580570aca41542af800b20ba41b423780291d0a054c01980451a561eec8a38069205a2e6c137827904fa3ea47e8900120de08c43188e5300ea115c89782d10d2501a600a8ecb008a00a4742803302a6418c005905d08de1eec8a382690f6a1f0402b856520aa157c8368e7724f601a4038827b20de02cca4d4057a0c6002c73b927b010238ac00a8ecb00523a1408380bf0f6a1f0403681df08c1002e8368081002a3b2c0148e8500ae002c052905508ee418c00a8ecb00523a140838153008a34ac07f852f0946034c2af858725b61154ac49135209e104435e8d5d0afa1094025881302e21efc816812b04fa0c9487186ab20dd034e052905508ee002c07f852f0946020471580151d9600a4742810702a6047409481df0f763c443d3952d01a5029683180151d961594232802912a63a12005c081002a418c76580eb20aa159426e8e2b00523a1407b800b1a8a03fc0838153008a))))) (q (q (q (ReplayFast.packedGroup 6 0x4641dd83bd15362a5c5508a1f090e0f549b491610ed221741f24119872e0eac08c42698e8e0dfc134439789be0d0e1d593ec867f10dc340433b8b7645d48e096c7241907260e284c503910c06885854d0e3d0a0601480f305b20a0465394b681a35bac06842b99c9e4fc2111c3b10d72088c633889f0dfa1d4a02cd0ed114e229444f87ef0ffe446402c940485570eac3f28bf308060ffc72c8d16853b5ab4272429b92c222c41da80bb23e64392111c29b07b21ae43b340119002102414e8223002109668ba91c103a9035e06b92b7075104662e28144816f1c8c3908b2a806712fc53e85ee803f096400f8b6900660aac05b8a4b02c212fc08c416184b2007c5b480b714960aac0b08119801a04648f34161816e292c00f8b6902c20ae4980918b1b862d7215cc0b71496088412c8c5f003e2da40b088b11172470440d82d708122d8c1bb8126816f0aac00f8b69006602dc394965f00190aae019874704b21c8c6a48b24816f096400f8b69016e1d9408cc8b12382494c551403380662d8205bc01f16d21adc35c86b116ba31b40074033803e2da412c8119055600340198a4b02c24da4004885d1162470405b81d48557046400f8b6904b202dc07541198b76096205bc3ab27da317a019c01f16d20964b65828516ba317c6cc401f95b62d8c00f8b6102322d743bf8033001a096444d82ab0b6e02dc3988aa306860ef400540b795b62d8c08c8b5d0efe00cc00682590c7a193402a8d5310ea21b405b42aba5e6229c43c8bfd18861cba00fc2ab14960884019800d04b216ec3bf94f315b60f245b192f32de2229c44f88a9115635d443c91b30f1e206c43f801f242a19a42c3873317fa1cbc1bb80550c7a1024206872b0c5656dc1de83bb01da1f6a155c2ab0bba2d82155c2590ef20034299945b16ba16ec906885d11522b6c9798b6285131cd4043872e846b4b84215807e807700ec5a8862d00762d4409e8419046a2e041d88bdb0e421a5c16b88a71aea0a24211861304764952144c03b058e2d4211ac03b0d322d4201dc03b15b1049e32a87348077106411a88a7114a227c3f787ff223200ec5c09405049e2f6c21f805985321a7c1dd83e7067500ee11a88a70fde00ec1558b1a807754fc1e08b5115b208d445387ef2a7e0f045a8805915b20aac01d8b1a80b32b6411a88a50ffe227c88c88a70fde10645ed824f00b2049c5c0424f847a0eec14c940515860cea11ad0ed0831049e45387ef05562c6cadc9375014f062c180405995b22f6c11e841907761c8c192824f28a208d433883c900b22e041ef80a71635016620c87232c3900ee56c82b908321c8c1dd8d21114a1ffc19286a30caa005c39a823b28a20ddc144833b15562e043a489f923360f7c9ba803b249a047c02c81268573106439183bb1a4222943ff89fb26de2e041cb8bdb0caa005c39a823b06ee0cea155c4190d3e0eec17e95af052a2f6c21f82b8824f10645d3869d0a764c4c5a8872307760aac45287ff09ee4c34093975117020c2421f833e89ef2f6c20c853b26262d441dd8ba70d3a1c8c15589fb131a1ff45c04285829e5b3cb0883130702458c1b885e10cba456c731414d9dce4c24857402b8056008c0a6828486df0f241b744f39e3a3bb40ef8e4689e340141ff903089df1c8ca1c42978b7623fa06bc2a101ad001e3a38297000d0e961d284ca810f4fd404344bd897a11da10ad6df042903deb6f80f680af5b7c02b40a1adbe0282276d6df244d138eb6f8dea89c35b7c60644dfadbe2a5226dd6df1a991366b6f8d1a820b5b7c0824343adbe0d0a26ad6df1a09134eb6f8a5e89975b7c4b744c9adbe5e12263d6df11f9130eb6f978683135b7c0c444c1adbe193a25ed6df185912eeb6f922e896f5b7c93444b3adbe23aa258d6df11cd12beb6f89d2895b5b7c4e744a9adbe2862253d6df17cd127eb6f89b8893b5b7c58c449badbe2c8224ad6df15d51246b6f8a76891b5b7c588448badbe2dba23ed6df14d911eeb6f8b4088f35b7c51e4477adbe2dda238d6df165d11aeb6f899c88d35b7c4cc4467adbe29fa232d6df16fd118eb6f8bc888c35b7c5ee445fadbe2a2a22cd6df14ad115eb6f8a8688ab5b7c5e04451adbe2c8a226d6df17a110f6b6f8bd488775b7c5c64433adbe2fa2218d6df17851096b6f8bb088435b7c572441fadbe248a20ed6df17751066b6f8be0878f5b7c1e34415adbe2d6a208d6df148d0f16b6f8b4687475b7c5a7435badbe2a7a1a2d6df16ad0aa6b6f8b0284ef5b7c530426badbe2e9212ed6df16710966b6f8b6684af5b7c5d64255adbe26da11cd6df157908beb6f8a90840b5b7c56b41dbadbe2b3a0ebd6df15890636b6f8a2e830b5b7c557415fadbe2b820a9d6df17b10456b6f8a8282035b7c58e40efadbe2ea2070d6df16a502d6b6f8b8481375b7c5014099adbe2f8a04ac0e52475021e04385c5273e069c0ae408b831a0e22043c7470e5a1dfc0458385022a1b6437281d70132597c04a8549093a31d438f8bf70d260d7406f8d2d13f25b7c3a3849d0d261524208802d004e2a540ed80870002026c65c94ad015f110cb77409b91ea086a043c7470d26076c22f858d2a7a06140dc95a1036a32e46d68cf905520b0404d80b5015e367c6cd8d891b1e36ec04380e1040902d67858ec31cfa3e847e38e25010e041c12b40af81de) (ReplayFast.packedGroup 6 0xd94015814900060a0465394d1004605841a680cb193a02040028053200a40c46e78fab055e03a411f8d15036637a20b0c09706ca0a049ea88d882b70a040249075012e0d9481a83f9201501f603e9034824b0b6446c402380de4dd404b802306d6339c02380491fb213d408dc0471fba3cbc2fb8fe0804701bc04b80470046046c7e98f2f019f0ff41fd8fbd1f8203cc9d4402381e207d4067802700460c6c103411b823609bc04b411b81e6151a03ec3fb1efd01be95880971afe01bc03e812506c6024e1ce8bf080fb056c04b92b100de35fc0b0850700fa06bc055407d8126046c100944f069a4d94039807c82c3025c100806f008e01247ec8365084e242a0adc097040201bc023804909ea35547ec82d905ce09ba0acc045008e01240ac894f127e1ac42d94159808a011c02483d90d7201542d9898882ab129c210823d0829048612e85b90745045e78e81e11dd903a6278904681c70dbc69940dd879e02d206cc4ed001e0f4c21d40a985fa136204ac0ff07fd020e1f7846480e308541d6816080db01b40548095010609d40e280dd07ea01c43968f45045a11cc07180d91e85038e3968f4507023c8413894511e5503660718ea10eb2395c2cb80d917d9038e66a957f181d036675085651e76038c06c94b3181d038e75087b31cad03766d28f371d46396c072800b0e5a3d94116827b180d02a604a806d010609d41c080e31922369479b8ea300620394005872d010e3d94116811704f639e405387a51ec602a438280dd28a20dd2054c0a91a8637fc61c8ef081c709d41c084df014f513c05382d281bb0d1c18e84df18261c12054c1e50c6502861f4845e812b09d41c08275010602541fa80a100da322c26f944f0306062c657806513f1028604a808307ea01b464580dd04e9025613a808300da3cdc04a800b1b4a32443968f65045a11cc05080a91bfe080406ec1c50396153c63a40a984f6039401880430c660b144d682af0f5e3c8c40e87990c8a056c3058d40814301b413a8c9102d60d7c06e4095992207443ce8f6280db020c1fe83f704ea01b467b835f0e3e08b4a1785f30f3a3fec101854f038901b60ac808307ee0ff46de8eb907ee0ff47fc83f700160ff42fb85f31ffa3fdc7fd80951e021ba47ff847300d902561fe83f72afe06a40908b3f1ce101b60aa804501c600c41fe83f700da52f48a38f9704e251447dd406d8f8e01b2041c0a90142100c821827502b202a405084030562371c018800b01d2058c396904904f611cc04182ad2766182ca10408384f603a401881f70f4a11cc0b18403012a350c2fb80831e124104823957f1c450ac602380451f8a0d9476040a181523fd40ac8221014246e426f40a1823202842084159870209d2054c2751b4e3ce47ac83811ee61cb47b8827b1ed6021c07282b123aa324c64b8119083e137c1ad8205289e304c792833506520cdc72e80a91d4a056429d884082b346e4add40a98062056405493710ace1e7a1ffc0fd01e2397a1cfc69f02320e7c70a87031b421fa2125c5c50aae2dcc0d3824a821306740844379a6e2212c1bc833c87d30f8c22c8adb086a20b408a841108f21d440c6412b881a2634206847d02320ffca79877f2aaa002c09583e887ff11f408c8a6508561034537943914ce0ffc1e9941f146910ae206874908fa1bf4390872314d2290c18a8a25164e2b6ca0186552b6a29bc52d92db0b7e1a0453586b1023244ca206c40d14de293423e842b146a0f2c56d877f14d24cec34b9343148510ae206882d14dd1036526847d02320f3c01e8a6707fe1d1c14d88c314850ffe3b1847d14ca17bc394929f0ed2296c458869d12390cae8f293f106550f9e08c8259007a22c4b9b43e5910a088e3b18081077a29441118a38877b046412c8d96877728dc1938a7485430b5c0cb42618caa0a22126c1ad02320a2431e8655032e15d42119292823f4dd41ef953f034e062c08f8261061906b61bf80eb023208841dd85bb035a096443288b1242a09345588749077a0f241e88a9326ea4dbca9f937d054205cc0d08aa1111a3e3c4c08abe877b249c49585bb0232096443285fd08de075440d840908160ddc13c816501da5aec8a38aa1109e4c6c2c5889f067214cc8d9920d18dd0eee075837f023200ec1dd88b123820b5c0cb940319da13843aa43bb87aa469c8c591e715822b548fb8ac8876b22ac45c90e483ab217c45581d48753046419c40eb81d60dfc51840eb876a0ea45148a27023216ec07543b5875228a401e83bc87531d8c51881190752288c24983b5097e287c1dd8a2d0d7a306c14985c12a024bac0b98adf0f120ef64c68a2087771ac439384bf143e1c8c8f2943311622b7c8e0931b0b6e1a921dac3a9144628c408c83b5145a479445891c105ae500c0cb43b58752288c35e8c1b052628c4513872900c219344428251143a0f4c3b682fb1b46191a1d4ca3102321a74bbc889f21960ea451387292c9e479450e888514590ea608c869d2ef2229c41a83a90e4e28b48fb8681144a10dc1d8c6b728550ea625f8a1f0e46046434e9779113e432c5c8964f144a28748788b0f283e05cc5168ab314410e5e0b9815c86ff10d43bf83e301b50d0e2df84d482330d0c1cb83ab23720ea408c83bb077a2a8450f8a9b07aa16ec004837f1162500c8e096d3032d0ea61f1839686ff)) (q (ReplayFast.packedGroup 6 0x3b9a0b3c12b000e028418d898d1136059c5228a7b09de29ca0b3c00702321c8416b889f219647949f8832b28720eea095c0070066046452c87490636263444d89f914f200ec29880670672298ca018bff150a36c4095411581b602860198699086a296405080d31966293a069c0d3113e432c01987292c9e4794660800e81a7001c019811905ae5dec5299403003d028600381190142034c143811480df1ad403741158b6e00cc003811914b217145288d9907ce088c8d6812a81ab29441f283e681a717140198007023202845278a510672173400f40a18782002c18a87490efe043a04ec3cf053500ce07480d301420274003869f02320c4c01987010e422a1444d803b0b7650449c3812b113e4b248d9929b14c500ce06980a10626226c019809d01a6028401d813d06260e0406a83c9024e240a06ac6c1000e16ec92988a90f1e227c88c91b3114e1fbc6ba832511de23cc14c81192e02221c3878311061e05e494d811514c500ce0039253113e229c41a80d30142027414c869f025600cc01d86ff0a8a28fc4428a88806704ac29e84bf0c0a00cc53c8a89253e22bc53140d3800e04641e7808d1162034c929889f22325762069c6fd0ed1028604e80071492016411e823b002e2a1204ec007023202743bf800a813b0e2c21a83c6805f0a6408c82fd073e08ec455881b113e44641c88407060e2132003c0d5005e0e2c1e3800680ff0e5c665402fa7ea034a003c0d50716034c3a383e90142059c20884bf07020c4c651826906a64ce41b88549227a08ec1f6807f000e0f24017841307e2115c17482e705c2462c349809d116a1a5404f81bf0fde0e9463b818c82fb14f4125416781aa02840b3835908f1059e06a80a1110a115c16580e881ab116401180d381420fa40c680d308f20f4c35c93f1116a453490f825100c2115c39380d508b20fc41b493bf0821034e05080d3110a115c8f288b70f1e22c48739175116a1fbc6ba86b10c021b0c0c68467096612c404482770222116426583cf05320e3cb8f970125f61044387830706220c3c0bc8381196e483409581158a46123c2c88663065e5b843d087d92a16028c15d823b04e6090417d825b1341044635382f7030d022639e84870b724a6c350812f241620940888537011103564c680d387d2119c24880a101a62ab409585eb01aa09dc22080a108ce12441f480d3155a04ac06a82770bd6221417840d5831a034c2488467014204bc243835708b24b3c1e483d313f21ac401b847904ca115a069c4d3022a11644fc806701d20284248872908ce034c22b832708f230143c640d3ac4604ac06a848901a50456233849101421ca41e787691162439c0b3841107020c4c09e933718b2500c1d59139022a05f4030845701d20a6434d964c82cf0284b8f80e882c31d245ff80670e3d011e02383dc82b705cc1be41598a46368cb5a95dc82972c7c11e8aec824b1c8c0924149a1da2ba20a3c307133658545dc41379d763c0c0ef8e1c825f16e414741258232443a090c11910e1046e1a1812082270e0410640f38232136a075c1191a1d03a6075818c819f0f0409b40b9817207c2001c0031a0101260248e7a80fb16ec1de406f85165e02029c5f30811011e9c28190808b4abc0cd40418ff6187a01fc48709122e52015cc0107320a641174029862a0d42011c31b11350016ab482188007001404b8365000a000c0118029012e00ac9c2836b11b100ae0028003004600a404b82e719ce2362011c09703ea082c00296f304dd00160018097004600140fa9384800b008c02380971e5e001410580cf1fa500160238f2f0006008c8c28fbd07fa011c04b80051fa5008e02380491fb2000c01580970046082c7e981f51e5e030467483fb07fa3f047de816b05220b7c31b845d18e900ae04b814f004700ac02380231fa633a40018f2f07fa3f9c7de86e510a9008e023802b1e5e0b6c0118fbc8057339c04b4023808e025c002c40506c63f02001c0470006025c0248fd909ea339c08d4003812e0dac04b8003019a030c064800528b6008a002cc9d028e052c00240238046000c066804100564fcc62c803f0006025c0fa804920ea3dbc27a804520f501061b280968057025c1b280030192030c066809703ea008c95880490056010483a90311ede13d483d80450802411a022c1c10bea4212020c09702ce044c0a780050082056402283d9131214cc4c74045928a14cc49f4041896e011c02484a913f625f44f489a312b2284c39183090a661ad4395888e807f0b944d183cb12b100ae00180cd012e07d40118049005613d4020803f00a601147da8f270bee3eca029c3fb1cc9011619982e512f900ae03e9074800b097c131844f0096013c23f86028007008c03792b1012e0d94a6880032b76001462c804504ca00ac0744045812e56ec079804513f625f402989a2808b01140238049024a01544c4898f0d6214cc2d9412587b63c4c6f4817512d503ce25b80470092233425988d511b623cc46488e306121c8c29987290d62223a074c097000656ec1b2800518b2008c03780e9292a0f1c0e240e9812e0d94092405382ea1d32002c09700060d94118827f000a014c062826511b2025c024816912ba19ec6a794ed025d014e04b8003000a0d9446c802b81e22a64a1a400584fe03cc16c83048007025c0ad84f50a0e) (q (ReplayFast.packedGroup 6 0x44624c85d31b21042e2468359078903b608b823681bb5084a0d87348117007417240898b8e474c704808a80a70ddc44283b900a643b444f88ab2196446440d971f01ba5cda029c08706ee221407691fb2e3e0224230805300aa21748ae807f0e9d02264428377010e03b48fd971f10360ee41c283830e5a022406ed15d000e0f54110840881131ac430083b906ee11a4232846b23ca22d4458917501ba02241ea82211f5d037619283c707720ddc361800d2c76084437a82fb03f6103c203842f01ba508411e8fa30bee3e82076c85f11724794029c32508c2014c1e380a582224dd40ad800c80a70ee4a9f80552e3e215c00383eb2a7e47ec88c88ab1172205487691e500aa11841e7800900a6410a01cc039006a015eb6d817c807300d421d843d001a1064950885b10b2217c8fd80390a660034210805708a222141f584330e56028c20a85af0fd6005c25340a3858e04f4b088381151e316202bd4cf0122105433584328073003421e84192542217c8fd8419000e05d41e692fb084100d621e800d0862146401a800702fa106429982ea806b00d4107843d0862003428c8419020a179c48390a700be10cc18580610c9a1c7c1ae8734806b10f4218800d0a32083c20c81050bce4a8448391b30866218c34080610c9a17f43eb8735043e0d841b2821a80474a844578460803f1214243841c801b0034011837f08490036006801f006a063c9ba837f0046015c59d8723160a2afc87683af114e001c3f7803880af003400f8035031e0dfc08c802307820c54b129321257e045455f88f92c3e0f24149832d270d00d61bf8023020a0dfc0118ba70146229c3f78057006a00e4003403586fe008c051889f2366003400f874907a22c149ba831b02e62c9c01a405786fe008c05188ab103622a43c7889f2366229c3f78ba7137a270408c8039000e4854110840b081217f413c816501da11bc9b896b918dd00e61bf8023001a007c08c954b22ba2afc47c8cf5160a10fc70a400d801a0dfc01180570716046401c8d61160a02945d38105014607bc0ea889f0fea47ec8d98d9d10fe5ae455f961f0e0619a41669780814b015c038c20f000d00e602b800707d600341bf80230232083c5d381050a66028c0ea889f0fe246cc43f86730cc619b401f86cf10322ebc3958919167604f4329831307024cec62c8abf1206042c45680390a52441a006c37f0046015c003800d00e216dc05188a7113e20d48d9814f024a04c41f580a5172a2ebcb2f86b3174e0c2c01f91630b2a10dc8a2817309d635e4886412580e216dc0068057000e0e2c011837f1ac22c144c282851675028e1bf8023023223e43aa4071801a008c1bf8057000e597408281190a764c4c59d931b113e4464a6783231609015e1bf802303862e9c1bf8119004617149708289084618f42ba82611755008e0518007024a0f540388057049a04a40a0802316010496051800700e2015c9ba963f110a063c09480570146093434f8007166a04945d1414182320ed43c887f10d3e1ae49a282fd052a569c70a921f23f222c415d952d23821e9416b87dd2969028e00e807080ff0f540034071803e0f3c038862d00ae007c14d807100fe0034051803d1669028e2a1874713ba171411a815c80e301fc006801f014612fc02b8119076a47ecaec88b123820b5c0388c648147015c00f829b166e04641da82d723f65a4444f407f803e015c39487691162023403f8313113600f455b407f80ae007c14d87290ed222c40468a9680e316ec5d040578146097402b80070282007c038835910ae0aa4135888504ae1ac4393807e8283015c003876302820aa4a9f83df26ea507c0d08dd7131a17aa0a0c057000e0884051825d047203be1dc82b880af028c12e8141001a015c00f831b07c2457411c87e10551015e0a0800d0e52028c12e838b075a03bc02b414181460974858801f02821c9c12b888506b20aa20a0d0b1003e028c038825d0c460aa4077c88504ae0b2c11c40a38626226c11c849f04aa09ac9f683ab0782007c1e7829910ae05ec3a780070fde211c142800d0e5214cc3b488b11172439c40d970125f615bc187831102f2028c3e08783028215cc21b84390d02095a051c381062604f41aa823b0f42028c34d812701dd06360c582a72b45059e35384b90d25051e39982450e69042e3968655021504ce4fc83f082530f5403e40cb8a461734353888080d7032c03582a30dca0bd208bc133061903c61e3927a81c7001c0e78d3d099902fe003801b014302840a380f1022e08ac892807b02da059c37586550c9a1b4436e80e30e2a02fc09496610322063415a41918b0613fc0cc40e381e215fc07180bf025259846bc818da29214246be841682cf03c48928734828f03c408b912503c5045e003811721110516371824282570f1c26f904681ab035463e41158b6e051408240e98746054c9a6820481a707442f780d301ab24bc6f240d383a217bc63e40a1877e085c00340338a4e14a402e40158dbe0052003c00707c6001c3bf8114800f04ac003803302ce034c52780a10b6e131c2dd8e0906962942050c0070066059c095818d14a6028452080d51136051c07440d580660354003418d8066001c32a94030512131c06a41678e92059c35186550c3a500c18d898d11360c0460185eb09a61cd47478caf2912) (ReplayFast.packedGroup 6 0x83c0b7818104da0be40c44027800a0254268401b8f3a050c0be818680171cb439c838502fe197432a864d070207142e289d713f231d4005801b02f61884294916309be03c41718d7880371ce48cf8005017e1b0423680bc80171cb439c81c518ea275c1c2817f0cba0e0c0b7800b0436030c002400b870619740b7872d0e72071463a89f913ae0e140bf864d003615640d482132ac20304005808e80371cb439c81c50e3e0d7463a89f913ae171432e8655070a0b8c2a99163003606240fd964880370e0c1c2872d02fe01d4326865d00161ce432a82cf038a17144eb871f18ea156418f9417082e0b8c0139163003605bc844808f0a52062200dc0070c420114050801a80eb1a9c2e6821100ea02b49e384fc8017020406c820f02de01d400680e70232036c005814f2d960fcc0e08e6a81b7036403f811900760754053833923f61c3c0d28d9d033d01de113852902fe00ce0198734802f1734076400580ee183400b80db030645748ce83e10009036e03b860d0226036a049c37f012501ce1bf8072817f0dfc05f402186fe008201cc37f0071015e1bf8056806b0dfc01a40a186fe02820a5c37f029505f61bf817c83b30dfc12540d986fe0362020c37f008100fe1bf803e82ab0dfc0aa403b86fe00ea040c37f010104261bf810883af0dfc16341d386fe23e20e7c37f1ac9072e1bf8e5080030dfc000410586fe04120e4c37f06e507161bf830a83770dfc26441b986fe187a0dbc37f098506d61bf954283670dfc2f741af86fe2ac20d5c37f094d06961bf8b7883470dfc5db41a186fe2f4a0cfc37f1625066e1bf8b4883330dfc585419186fe2dc20c5c37f07e106261bf85e6830f0dfc2f5417b86fe17b20b6c37f15d905ae1bf845082d30dfc21e416786fe10ea0b2c37f086505861bf843082b70dfc210414786fe10620a2c37f082905061bf8b4282770dfc5ac413786fe2cc2099c37f154104c61bf8a92824f0dfc563412586fe2b6208ec37f15a1045e1bf8ae2821f0dfc5c340ff86fe2f3a07dc37f177d038e1bf8b1e81ab0dfc5aa40d186fe2f9203dc3132cf2316203bc0ff002f03ec07181a3000e005c279837f01c603ec0dd81b5034606e400b80bf19b627843b0401781f6173400b80fb0e7201dc0da83c30df239b456e40778c1a005e00b80fb0e720dfc399811d021d005e1bf8017000e03ec39c85cd06160edc4eb80d519ba02fa00bc3b3002e001c03b807b0cba03449b2873706c6208200bd5bb076603ec39c811702d60afc4d987370b8e005c32a86d3002a08240e4845324aa0f1a08bc3b30e72205c003936510420d8c39b86ed23d103ee26880fb072a2ecc399410784c6018207dc0fb0d4e041c2968114820f35ac114811481f703ec6b580ff844e08a410e40fba45614bc11484d081cf0dfc0068105079e0312071d237000d03761bf820f02f902368e0808d054101b61f5915d01b60f1c03687350cbe1bac0b7827480db0fac1c1872d070a01740b781fb018201b407d871681170dfc107888507d614ec0a78131064601048a294b11af2070409c81a9037e084c03680c703f60b6422281a480ff022c03f406fa29a024403740d78d82590c178852500c219342a38da281a704f448140cf8026028e1bf80a2818b16fc2dc8464814f4d9c8a89264812f41447638f0d18c2417a049c3f1078e0e6c1248c5880f3092489c829f2d1501d62968b32806f03fc01b406780ce0054aaa822b019e54c403a85b70376068c0dc93db048e1a241268421040a076c55681d680eb0054115816d00ea0a9c152830c80eb019c00a822b02da033c03d912500ea46dcaaa83a70742062c0cf83c90ab60c3439a86810c7a1954a0d86890642093403c82512e2e108203ac067006e00541158169012e05b489281b700ea42bc7738e8f207640748538ddb020e09e4073846f0e8501d600a822b02d255540d080bf079206dc1d58067006e05b4067807b224a001c3a492d70aae108c29885410a7e1cd40a393b50c7a1954a0d941724da076409b832104a201d4b8b855b0d0201e46bb8093068a11541c9875681272b7c2ba8bbd28222f5a03cc24d02bd01d601d81870b7601ce21082fd08a1019e00a9125027500de00a91250e6a312400a401782ce33643698736802b00dc00b81d313f25554003874900ce0c2c00083ab073a01cc07184a50aa206f403a8145002a1cba03ac0c5099e0032039c3632b76320c0a3855d038e01cc8a1403793f2005c0e99555000e1d2438e82f30616047c06b80d31456320c03c88d8802f0f8c049801713f20bcc18581090ab9005e4fc809300ea0f8c2f582f300ce588c1858551031644fc186853f006e514413180172292505c6d996f30a15024e03a83e30bd6001c3a4809300e6029c099844106360c2c0068c8300020e7406284a51806579a062c55d037a351a053c0c50606125a049c07507c617ac04986c10e920f7c39987350dd61b744d78496812701d41f185eb06360f7c4fc805d02c24ea4185865d001a045c24b407587c601d4377921680eb04942f58523000e029c03a84a50066024a03ac36706c65aec3a48809024e0dac399873500ea037403381ab0489029e2f580071042077473480a9014e06bc6b94125828a090c36f872e822f30bc6d98c191a8d02a605484e081c7001c071839d0565045639981890e5d)))) (q (q (ReplayFast.packedGroup 6 0x7440b7954b021e0a642a280fb0052038c6ce83cb0e0601ba014c31300f20fac12d897a8043004c01d86550cba008406a80050b7604640408753113e44648d981970052043c14b8059299e001c036814a80530014052801d01c60ebc0034021800a16ec32a864d0cba197c37586e90c7a32642118021027205fc014802d003a0932016c0050b76349c08c80810ea6227c8d9801d000e0ebc052814a8053001434b85bb023202043a9889f2232229c6ba83c700524d3409d8137052e0a64003854502de050408181bf03d100a60d78133000a0934a67806d026100862ac81c50ab9004e010872d0c9a197c32a86eb0dd218f4009802d040a01242328ceb078200a4ad881a9033a0aac0f440498c9a1184358865502a61a6c31e838f299a21ac30780358846075a016c1192d76075c211857517ae065c1c38b7a8027008432a80132e162222009c0210e5a0c5c64f80210caa44e400983c9277d004e1198021062e00b432a86eb0da21b7401a8013154e075a01ac74f10ba00d4010872d0cba197c32a86e90da214c438a81e7048a0034241848f0b2216642db8173266e0d3c593806900ea071c0b7895d012500d6010872d2d750086396864d0cba195437586e90da218f4010941b00e612ec01a86b10e4e479445a88b1116e453443c91750faa18a444e843704a201ec041832100ca02948f288b51aea4d3404d83b910f2227412886291172206c8a686b100fe04048fc837b04a603bc04880490442360c18d9219000d01963a4825100e602541d589f9063646e41b8818d00ca257400a4095812a0294117409584a20f4c18d836d06e20f8409f8007044207ac161827c8107479445a8879113a35d445987270d62137c04a934d0106188c0c24095816a0b2c0cb40838e4a4d340c283cf0612332c3f5958d02f205dc1a4407b86b6038434d807b014a137c238885700da001a03dc07f092a43548fc8483091202c4286847a806b01cc01a834480e701f4094804b07cd00d601a807300fa04a4025c04b00fd01ce0af809910de4d3424d886b2366029201ac3e700aa057c1a08098804300d40108460807301cc01c918b01d619944588b4b1c9a2dea039cb4d013a015201ac11915be00d401c8b4d17ae5c3c56a403587aa01fc01a804ba2ba001a01cc7270d62046496f80eb272500d603f806d05910086074942510d50016039804b007200d4a0181ab0042062400281b7028a059c0ad83c702aa0d047d2863d28421cd201cc0730096056c03d81ab280600e203dc005028a1c9402581690042051c299807302ce0c243a8816b110a0594395838d0e26003421182dc804300840b085c52cb214f402581d88043012c26e80210069013e2e2889b041e06cc05c4005809e0584189813d009605a403981670702495444d81470312056c0028299006a04b40d5913900f61a6c030813f14120592027c04f000e0c4c09e804b0702495405192c91242035a027c07302ce012c0ad8299009e0f34189813d02d2495444d823b028e14cc0ba8d2505da44dc3f4800d0cc6032c15e404b8a76033c02580832d96001a041c14500965cac0a3807302ce5034406880f1aea21740418b150019020e2e692c90b0a06ac21190dd02b5012e0b0853b00e6059c04a816b012e4c4c0a281b70612012c044965f001a020c003404b812a05ac03981670a76025c9898145299e203441a930d02724b540b086bb028e06e42448437228a11d4272942b0ca219340258515004f009c006409782c202540b586bb0a7601cc0b385cd0b8a003405181470372121c28c8145086e0a74a67409580e6059c0458007011e16dc2e685c5001a051c243891701460512047c885011614ec98692d507e6451498781b90e8e057405982891012106c0d3819d0dd609d2039c98d011e007400a89f9030e071408f8073165a00dc091408f866217140c78195039d023625f85d32cd6044426f8f6281070f5c27496a481031c8439180d480d7229439d8133035e04740928723061214ccaf28819022d008e0a081912cc6066200fc01f083a146435b8023067e1392028d1c104b20b5c01d977b001a47d45bd83cf0119013e08c81ba808b04640dd84bd06ae020a020c6ef0dca014402081350e2a011406680c709420b52022c0450452013438a86e50d8631fc0e28381001a05c4022822922ba013414686ef010e074416080f7078e05440738e271b92416425589ad209a1ebc8328c450f8a07cc0fc8096809b1b0cae382ef05ea099c151804c808b05c465893fb0e2e1cb46f9404180a205c48ff86ef00820114040805f0e3e0c745fb806b063e032402780af0219020602886ef00820114224817123fe07f407e80f50dde01ac54e91490aa901ae02886ef0db21c7c18e831f0632110c086806b2e9d0106028817123fe021c225814f0082111c1f94045808a5d3a03ac189039242142f89080808b002c397800b002e0e043618087031202ac022978d19621c5c67e9752808b062400e83eb078e137c09580e70395006e006810509b203141ac811a802f0e141c186a70b9a0844b43801b010e005c0838027009610b4240858525aa116a013c6a70b9a5a1c704810d015a58bc26b8d5f164e03f40c480aa8037173435381150de202b49e3400b870a0e0c396817f00ea1cb439c838502fe197432a864d0706002c16780270036) (ReplayFast.packedGroup 6 0x54001800507aa006432a864d016e015456f81208033002c00c80870e69006600180050016004c1ea8034802b000c002800100160f6c08c880b076a272c0b991fb113e02ecbbd88b1001a4f8c007c01300a1000e0e8800500160f5400184df1396205400780130e6a08849bf400f80025cac00740038006074400084650442137c046800f8016021c00085c50e6a226c0ae930d0dd202e42d4819d0031000e00283d500161634009873506ee005c00685b90012088445c881b09be1022000c00b000600044428033001a001400383d501ba004cb08803e800703740008187000e005401180050316000c00685cd1956003c00d849d008e1072007c007001e011c245401b81ba001401180150002001c1ea8003001a17340c38cab098246c445890e72806062c42b817507563c4c012812b19c20c1c0154003804600540028001000e0f5406e801d127a001406e8023002a000400383d5003a128c0c5818708c61274110936d06b222e41d1881b0006421427080451c1d000e06e8001030e001400383d51a6607146514001802a03740028023005e00042e6800d0006036400e801b02160d5c1ac849c80370e8c1ab83c4800700bc00a802300160374009800500061cd41e7818500a611c2001c0010b9a0034017801500460374002801d006e118c1d182052e424db2000c02f002a0374011800b0026006c160801f031200b400084df0396418483585f108e6416c3778ffd04f600ec6e5803101ca01040848f0f010a0bfc344945100c2000c7e68e2920a6189c22685890c8501060e68e8103da1ecc764403b83622aa200fc02f002a0f1c000802f002a137c00f81ff20ca418403b85f120b5007e000801b019a002c06e80130e6a005c020804c803700bc00a80dd0046002c06c801f005a000426f801b03fe00ec37781508037137c00d402d802a00bc1e3401f802a008c06c802f01ba00140058013098246c445a88b1106a45d4016800d003a042c1ab801e8037419406b801a807f005401180dd000a007401b83a3040a0b2c230403b802a03740058013078e137c09590450312368c00d40378e9e0d5c42e81db254204bc23b402f81ba002c013c0132c210076232835708ed0056017800501ba009c00587490046004c00e89f90e6a061c00a8531038a005c1c28caf17665d3cbc6800d02ae048cabe81e71a8e02a496d814d08c500be8ae936f023e27e2011c0dd004600bc0028037003a009c08c8007035a08841da8d8110362c34204936d06ee22c4b5d91c1029100de00280dd0046009c08c800b00264574003803584420ed440d960f0811009e1ea804a80470374019800d0b7e04649b3889f2196009c01180da804f00cc00685bf02324d9c44f90cb005e0374002936d004d00ce00580dd0026005c00580dd00261cd2017c00b01ba004c002802180fa008403f4027a7e247945868885178d008e00283cf110a5cda010d3bd00e500660f481a70369001600580210a76157c00c80050232008c013869f005e004c01d81b90e6a58442dd84890676504421b801710fa2c1c0ea883310ca1c043878539001a229c40184b5251214642d68db9105e139c0038163044a555c021808b06f205b2017c98d0e8e1714b2f8c5d0512057404780b90dba1b441418af8804700844c68019000a049c34f802f0b8a597c25f808f0046001a017c019024e0084005898d03220014009803b0e6a58440e183770282001c921808b0331009e01080050232009cb2f8089000e370400640278016008429d8019000a0464009803b03721cd42dd8259091210dc00b883310ca003434e93670a3216b4a1588a709ce1aec4178b168043008400c800b009e004c01d8027005b005c39a4027800a16ec08c800d03a600fc9b383a9014e229c44f81a3023a069438589f10e82067c44281a080430064005804f003a004c01d8189002a019c0108037004d0086002811904b221942dd83a9034604742d68b07000e45740cf4019800a0064006802100760ea40168035005e00740d2402f800a0ea400585bf02324d9c01080130d3a1b04019889f223222943ff88a70fde001408c811d0532441c07f824f033604f406983c907d600bc0cf4033801600840098032806b5b2c016c019001a001400585bf02324d9c010803b0752004c455881b113e46cc34e86c1000e08840e1929b0d1a14c428a802d0e6a0ddc207840905f60f241e886f519fa19ec593835d238a2634007402d93f20692010d72b00ad006635385cd0a461614b43842900320e2401d40198b9a1a9c291968700321d245ff82a501d9006600281190016500c56f85bb0eaa229c3f78d750b1a004c6d182fb0b9a1614216962f015a027c35385232d0e00640d7810f02b20adc1688295047604dc007806301f227440fd4019800a0464005940315be16ec3aa88a70fde163400985cd005a065c00285cd0b76161421181930476001408c85cd0016500c56f858d002616ec3aa88a70fde00b400c80071b461614214842d2c5e02b435385232d0e5b2c02e8021021a035c0358547243100b6353829902b1002e397800b0e6500a61d8800c80434fcc0de8c588027008400980050c7a00ec2dd8029006a3262014c021002600ec00285bb0e5a193432e865f0caa1bac0688029000e070cb5d810e8053001408c8adf0eaa227c88c88a7032e)) (q (ReplayFast.packedGroup 3 0xe8c1ac808b0939006e00180072d96000200cc00f002a001400c800f0006001c000808b01b1006600580130006001c000814f2d9611943a791fd0916016c39a91630912005c21b84e309c9003e00180070002597c0058013001e046400283cf007a006400d8b3d234e0144458401b800a00f400091f7169a0e1c54d4019800a0274007c0050016046400a8013004200645b586b7001e22c48f291b100aa221403f400f801e002a00cc015000a002c009802116520464001800700021b048fb85e100aa006400686a72c86148c6be914f00fe017c5fc80df0071006600286b10e4e1c8c34e9432802b01c4001c0030232) (q (ReplayFast.packedGroup 2 0x140a7801b003a1d3c8fe800908f61cd48b18017086e00a2004c005003a1d3c8fe885d002a003c00d8003000e00040a780190016004c184873522c60ddc00b8437001a16e40f3837d00121c0429c853702f222cc45888b90ffe439c40d83b1095a12bc0798011067900760028015001e006400180070002) (ReplayFast.packedGroup 1 0x1131a000c000800b097e009a001c00500320f3c00580150026003c00180070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32351 : (runProg 6 (evenMask 217) (s32351,get4 s32351 0) p32351).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5960 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h47 h48 h64 h78 h86 h91 h96 h106 h108 h112 h120 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32351 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3568,(R Z7651 u64 64),(R u1 Z5 1)⟩,⟨Z742,Z4676,Z742,Z742⟩,⟨(R u32 Z1618 32),Z5986,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6937,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z175,Z3801,(R (R Z7788 u47 47) u108 108),Z175⟩,⟨(R u68 Z1002 68),Z5035,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1865 u108 108),(R Z6284 u47 47),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u117 Z2742 117),(R Z7134 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4136 u86 86),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u120 Z1215 120),Z5250,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2018,Z6478,Z2018,Z2018⟩,⟨(R u57 Z2917 57),Z7333,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z627 78),Z4374,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u124 (R u91 Z1424 91) 124),Z5565,(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨(R (R Z2239 u108 108) u123 123),(R (R Z6706 u47 47) u64 64),(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨(R u124 (R u120 Z3301 120) 124),(R Z7473 u64 64),(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3633,(R (R Z7686 u47 47) u64 64),(R u65 Z27 65)⟩,⟨(R u48 (R u32 Z768 32) 48),(R Z4907 u86 86),(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨Z1706,Z6044,Z1706,Z1706⟩,⟨(R Z2610 u122 122),(R Z6991 u64 64),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R Z249 u14 14),Z3874,(R (R Z7831 u47 47) u64 64),(R Z249 u14 14)⟩,⟨(R u117 Z1064 117),(R Z5087 u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1919,Z6328,Z1919,Z1919⟩,⟨(R u53 Z2763 53),Z7190,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4182 u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),Z5305,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2053 u56 56),Z6554,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2951 57),Z7399,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4418,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1495,Z5681,Z1495,Z1495⟩,⟨Z2326,Z6779,Z2326,Z2326⟩,⟨Z3372,Z7525,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z88,Z3694,Z7735,Z88⟩,⟨Z888,Z4938,Z888,Z888⟩,⟨Z1789,Z6106,Z1789,Z1789⟩,⟨(R Z2689 u56 56),(R (R Z7030 u64 64) u108 108),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z315,(R Z4052 u86 86),Z315,Z315⟩,⟨Z1129,(R Z5140 u86 86),Z1129,Z1129⟩,⟨Z1961,Z6366,Z1961,Z1961⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7248,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R Z514 u27 27),Z4220,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1314,Z5371,Z1314,Z1314⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6618 u47 47),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7430,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z697 78),Z4511,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u78 Z1532 78),Z5745,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u106 Z2379 106),Z6823,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3422,(R Z7585 u47 47),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3756,(R (R Z7760 u47 47) u108 108),(R u68 Z159 68)⟩,⟨(R u91 Z954 91),Z5000,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1822 4),Z6202,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2721 53),(R Z7077 u108 108),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4100,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1166,(R Z5185 u86 86),Z1166,Z1166⟩,⟨Z1990,Z6428,Z1990,Z1990⟩,⟨(R u120 Z2898 120),(R Z7280 u47 47),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u4 Z563 4),Z4266,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1372 91),Z5524,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2191,Z6668,Z2191,Z2191⟩,⟨(R Z3209 u122 122),Z7449,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z717,Z4602,Z717,Z717⟩,⟨(R u91 Z1591 91),Z5837,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2445,Z6901,Z2445,Z2445⟩,⟨Z3498,(R (R Z7624 u47 47) u108 108),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3589,(R Z7666 u64 64),(R u1 Z13 1)⟩,⟨Z747,Z4690,Z747,Z747⟩,⟨(R (R u32 Z1629 32) u64 64),Z6002,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6944,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z192 1),Z3823,(R (R Z7795 u47 47) u64 64),(R u1 Z192 1)⟩,⟨(R u68 Z1010 68),Z5050,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1885 53),Z6302,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2747 117),(R Z7144 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4148 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),Z5266,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2024,(R Z6490 u64 64),Z2024,Z2024⟩,⟨(R u57 Z2922 57),Z7353,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4387,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u124 Z1436 124),Z5579,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u48 Z2249 48),Z6721,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3325,(R Z7478 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,Z7693,(R u65 Z31 65)⟩,⟨(R u78 Z786 78),(R Z4913 u86 86),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u106 Z1743 106),Z6070,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2634,(R Z6998 u47 47),Z2634,Z2634⟩⟩,⟨⟨(R Z254 u14 14),Z3878,(R Z7839 u64 64),(R Z254 u14 14)⟩,⟨(R Z1070 u86 86),(R Z5107 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1935,Z6336,Z1935,Z1935⟩,⟨(R u117 Z2784 117),Z7195,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4186 u86 86),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1293,Z5332,Z1293,Z1293⟩,⟨(R u120 Z2066 120),(R Z6566 u64 64),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z3011 57),(R Z7410 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z685 78),Z4480,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1499,Z5696,Z1499,Z1499⟩,⟨Z2336,Z6785,Z2336,Z2336⟩,⟨Z3380,(R Z7530 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3725,Z7739,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z913 u86 86),Z4951,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1797,Z6126,Z1797,Z1797⟩,⟨(R u124 Z2694 124),(R Z7036 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z322,Z4059,Z322,Z322⟩,⟨Z1146,(R Z5157 u86 86),Z1146,Z1146⟩,⟨Z1967,Z6386,Z1967,Z1967⟩,⟨(R u117 Z2845 117),(R Z7254 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u91 Z529 91),Z4230,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1325,Z5389,Z1325,Z1325⟩,⟨(R u121 Z2126 121),(R Z6634 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7434,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z701 78),Z4532,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1553,Z5794,Z1553,Z1553⟩,⟨(R u78 Z2384 78),Z6844,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3428,(R Z7592 u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3763,(R Z7765 u64 64),(R u68 Z163 68)⟩,⟨Z970,Z5006,Z970,Z970⟩,⟨(R u4 Z1831 4),(R Z6216 u108 108),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2728 53),(R Z7081 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4114,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1173,Z5200,Z1173,Z1173⟩,⟨(R Z2001 u47 47),(R Z6440 u47 47),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u120 Z2902 120),(R Z7289 u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u68 Z577 68),Z4282,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1381 91),Z5531,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2204,(R (R Z6678 u47 47) u108 108),Z2204,Z2204⟩,⟨(R (R Z3234 u47 47) u64 64),Z7455,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R Z729 u47 47),Z4619,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1595,Z5868,Z1595,Z1595⟩,⟨(R Z2449 u112 112),Z6910,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3527,Z7633,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,Z7674,(R u1 Z18 1)⟩,⟨Z751,Z4706,Z751,Z751⟩,⟨Z1659,Z6014,Z1659,Z1659⟩,⟨Z2582,(R Z6958 u64 64),Z2582,Z2582⟩⟩,⟨⟨(R u65 Z208 65),Z3837,(R Z7812 u47 47),(R u65 Z208 65)⟩,⟨(R u68 Z1016 68),(R Z5071 u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1903 117),Z6312,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2751 117),(R (R Z7171 u47 47) u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4160 u86 86),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1254 57),Z5283,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2028,Z6510,Z2028,Z2028⟩,⟨(R u57 Z2929 57),(R Z7361 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z637,Z4392,Z637,Z637⟩,⟨Z1469,Z5655,Z1469,Z1469⟩,⟨(R Z2316 u47 47),Z6740,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3339,(R Z7485 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3677,(R Z7702 u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z840 65),(R Z4920 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1752 106),(R Z6082 u108 108),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2649,(R Z7008 u64 64),Z2649,Z2649⟩⟩,⟨⟨Z281,Z3882,(R (R Z7845 u64 64) u108 108),Z281⟩,⟨Z1090,(R Z5114 u86 86),Z1090,Z1090⟩,⟨Z1945,Z6344,Z1945,Z1945⟩,⟨(R u53 Z2817 53),(R Z7201 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z472 78),Z4192,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1300,Z5339,Z1300,Z1300⟩,⟨Z2083,(R Z6582 u108 108),Z2083,Z2083⟩,⟨(R u124 (R (R Z3100 u122 122) u123 123) 124),Z7421,(R u124 (R (R Z3100 u122 122) u123 123) 124),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u78 Z689 78),Z4492,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1504 32),Z5707,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2345,(R Z6790 u47 47),Z2345,Z2345⟩,⟨Z3386,(R Z7549 u47 47),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3730,Z7750,(R u68 (R u65 Z118 65) 68)⟩,⟨Z917,Z4971,Z917,Z917⟩,⟨Z1805,Z6146,Z1805,Z1805⟩,⟨(R u120 Z2699 120),(R Z7065 u47 47),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z329,Z4076,Z329,Z329⟩,⟨Z1156,(R Z5164 u86 86),Z1156,Z1156⟩,⟨Z1971,Z6402,Z1971,Z1971⟩,⟨(R u120 Z2890 120),Z7261,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z541,Z4236,Z541,Z541⟩,⟨(R Z1336 u122 122),Z5396,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u106 Z2171 106),Z6646,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3180 u64 64),Z7440,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z705,Z4546,Z705,Z705⟩,⟨(R u32 Z1561 32),Z5809,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u78 Z2394 78),(R Z6855 u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3445,(R Z7596 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3780,(R Z7775 u64 64),(R u68 Z167 68)⟩,⟨(R u4 Z980 4),Z5021,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1837 4),Z6234,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2734 53),Z7108,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4118,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1177,Z5224,Z1177,Z1177⟩,⟨Z2007,Z6450,Z2007,Z2007⟩,⟨(R u120 Z2906 120),Z7297,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u68 Z589 68),Z4292,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5541,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R Z2214 u47 47),(R (R Z6685 u64 64) u108 108),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3257,Z7459,Z3257,Z3257⟩⟩,⟨⟨Z734,Z4630,Z734,Z734⟩,⟨(R Z1603 u96 96),Z5960,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u48 Z2465 48),Z6917,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3534,(R Z7640 u47 47),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R (R Z7679 u47 47) u108 108),(R u65 Z23 65)⟩,⟨Z755,Z4731,Z755,Z755⟩,⟨(R u65 Z1694 65),Z6022,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2602,Z6972,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z218 65),Z3861,(R (R Z7824 u47 47) u108 108),(R u65 Z218 65)⟩,⟨(R u53 Z1032 53),(R Z5077 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1911 117),Z6318,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2759 53),Z7181,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4168 u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),Z5290,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u48 Z2032 48),Z6538,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u121 Z2942 121),(R Z7382 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z645,Z4413,Z645,Z645⟩,⟨Z1473,Z5674,Z1473,Z1473⟩,⟨(R Z2321 u47 47),(R Z6747 u64 64),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3353,Z7503,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3689,(R (R Z7724 u47 47) u108 108),(R u68 (R u65 Z62 65) 68)⟩,⟨Z859,Z4929,Z859,Z859⟩,⟨Z1779,(R Z6092 u47 47),Z1779,Z1779⟩,⟨(R Z2663 u123 123),Z7023,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z304,Z3886,(R Z7851 u64 64),Z304⟩,⟨Z1098,(R Z5132 u86 86),Z1098,Z1098⟩,⟨Z1952,Z6354,Z1952,Z1952⟩,⟨(R u53 Z2821 53),Z7228,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4210,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1307,Z5361,Z1307,Z1307⟩,⟨(R u57 Z2102 57),Z6608,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3105,Z7425,Z3105,Z3105⟩⟩,⟨⟨(R u78 Z693 78),Z4507,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 Z1511 32),Z5726,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u48 Z2350 48),(R Z6805 u64 64),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3415,(R Z7563 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3737,Z7755,(R u4 Z153 4)⟩,⟨(R Z941 u27 27),Z4978,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1815,(R Z6160 u47 47),Z1815,Z1815⟩,⟨(R u120 Z2705 120),Z7071,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z334,Z4090,Z334,Z334⟩,⟨Z1161,(R Z5171 u86 86),Z1161,Z1161⟩,⟨Z1975,Z6410,Z1975,Z1975⟩,⟨(R u120 Z2894 120),Z7274,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u4 Z555 4),Z4251,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1340 u122 122),Z5411,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z6658,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨(R Z3205 u122 122),Z7444,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨Z710,Z4552,Z710,Z710⟩,⟨Z1568,Z5826,Z1568,Z1568⟩,⟨Z2441,(R Z6871 u47 47),Z2441,Z2441⟩,⟨Z3488,(R Z7615 u47 47),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3789,Z7783,(R u68 Z171 68)⟩,⟨(R u4 Z987 4),Z5028,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1854 68),Z6266,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2738 117),(R Z7123 u108 108),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4126 u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1181,Z5230,Z1181,Z1181⟩,⟨Z2012,Z6458,Z2012,Z2012⟩,⟨(R u120 Z2910 120),Z7305,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z619,Z4308,Z619,Z619⟩,⟨(R u32 Z1405 32),Z5558,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2230,(R Z6698 u64 64),Z2230,Z2230⟩,⟨(R Z3263 u123 123),Z7464,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z738,Z4646,Z738,Z738⟩,⟨(R u32 Z1611 32),Z5972,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R u48 (R Z2475 u47 47) 48) u64 64),(R Z6931 u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64)⟩,⟨Z3543,(R Z7647 u108 108),Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3570,Z7656,(R u1 Z7 1)⟩,⟨Z744,Z4685,Z744,Z744⟩,⟨(R u32 Z1620 32),Z5990,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6939,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u1 Z176 1),Z3803,(R (R Z7790 u64 64) u108 108),(R u1 Z176 1)⟩,⟨(R u68 Z1004 68),Z5045,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1871,Z6294,Z1871,Z1871⟩,⟨(R u117 Z2743 117),Z7135,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z384,(R Z4142 u86 86),Z384,Z384⟩,⟨(R u120 Z1218 120),Z5256,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2020,(R Z6484 u47 47),Z2020,Z2020⟩,⟨(R u57 Z2918 57),(R Z7340 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z628 78),Z4376,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u124 (R u91 Z1429 91) 124),Z5572,(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨(R (R Z2240 u108 108) u123 123),(R (R Z6708 u47 47) u64 64),(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨Z3317,(R Z7474 u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3637,(R Z7687 u64 64),(R u65 Z28 65)⟩,⟨(R u48 (R u32 Z777 32) 48),(R Z4909 u86 86),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1712,Z6050,Z1712,Z1712⟩,⟨(R Z2611 u122 122),Z6992,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R Z250 u14 14),Z3875,(R (R Z7834 u47 47) u108 108),(R Z250 u14 14)⟩,⟨(R u117 Z1065 117),(R Z5103 u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1924,(R Z6330 u108 108),Z1924,Z1924⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7192,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4183 u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),Z5312,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u120 Z2059 120),(R Z6560 u47 47),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2953 57),Z7401,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z682 78),Z4419,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1496,Z5682,Z1496,Z1496⟩,⟨Z2328,Z6781,Z2328,Z2328⟩,⟨Z3373,(R Z7526 u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3719,(R Z7736 u108 108),(R u4 (R u1 Z89 1) 4)⟩,⟨Z899,Z4941,Z899,Z899⟩,⟨Z1792,Z6110,Z1792,Z1792⟩,⟨(R (R Z2691 u56 56) u60 60),(R Z7031 u47 47),(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩⟩,⟨⟨Z316,Z4054,Z316,Z316⟩,⟨Z1135,(R Z5142 u86 86),Z1135,Z1135⟩,⟨Z1963,Z6370,Z1963,Z1963⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7251,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z515,Z4222,Z515,Z515⟩,⟨Z1315,Z5372,Z1315,Z1315⟩,⟨(R u121 Z2121 121),Z6622,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7431 u47 47),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z698 78),Z4512,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u78 Z1536 78),Z5752,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u106 Z2380 106),(R Z6826 u47 47),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3424,(R Z7587 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3758,(R (R Z7762 u64 64) u108 108),(R u68 Z160 68)⟩,⟨(R u91 Z958 91),Z5001,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1825 4),Z6206,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2724 53),Z7078,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4103,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1167,(R Z5186 u86 86),Z1167,Z1167⟩,⟨Z1996,(R Z6430 u108 108),Z1996,Z1996⟩,⟨(R u120 Z2899 120),(R Z7282 u64 64),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u4 Z564 4),Z4268,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1373 91),Z5526,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2193,(R Z6670 u64 64),Z2193,Z2193⟩,⟨Z3211,(R Z7450 u47 47),Z3211,Z3211⟩⟩,⟨⟨Z719,Z4604,Z719,Z719⟩,⟨(R u91 Z1592 91),Z5855,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2446,Z6902,Z2446,Z2446⟩,⟨Z3501,(R Z7627 u47 47),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3591,(R Z7670 u47 47),(R u1 Z14 1)⟩,⟨Z748,Z4692,Z748,Z748⟩,⟨(R (R u32 Z1630 32) u64 64),Z6006,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2560,(R Z6945 u64 64),Z2560,Z2560⟩⟩,⟨⟨(R u65 Z202 65),Z3830,(R Z7796 u64 64),(R u65 Z202 65)⟩,⟨(R u68 Z1012 68),Z5056,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1888 53),Z6304,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2748 117),(R Z7147 u108 108),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4154 u86 86),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1244 57),Z5267,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2025,(R Z6492 u64 64),Z2025,Z2025⟩,⟨(R u57 Z2926 57),Z7356,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4388,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1447,Z5580,Z1447,Z1447⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z6730 u64 64),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3331,(R (R Z7480 u47 47) u108 108),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3647,(R Z7694 u47 47),(R u65 Z32 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z4915 u86 86),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u106 Z1746 106),Z6074,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2635,(R Z7000 u64 64),Z2635,Z2635⟩⟩,⟨⟨(R u78 Z263 78),Z3879,(R (R Z7841 u47 47) u64 64),(R u78 Z263 78)⟩,⟨Z1079,(R Z5109 u86 86),Z1079,Z1079⟩,⟨Z1937,(R Z6338 u47 47),Z1937,Z1937⟩,⟨(R u117 Z2785 117),Z7198,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4187 u86 86),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1294,Z5334,Z1294,Z1294⟩,⟨(R u120 Z2068 120),(R Z6568 u64 64),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z3013 57),Z7411,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4484,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1500,Z5697,Z1500,Z1500⟩,⟨Z2339,Z6787,Z2339,Z2339⟩,⟨Z3382,(R Z7536 u47 47),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3726,(R Z7740 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z914,Z4967,Z914,Z914⟩,⟨Z1799,Z6130,Z1799,Z1799⟩,⟨Z2696,Z7043,Z2696,Z2696⟩⟩,⟨⟨Z323,Z4060,Z323,Z323⟩,⟨Z1151,(R Z5159 u86 86),Z1151,Z1151⟩,⟨Z1968,(R Z6390 u47 47),Z1968,Z1968⟩,⟨(R u117 Z2846 117),(R Z7256 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u91 Z531 91),Z4232,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1326,Z5391,Z1326,Z1326⟩,⟨(R u121 Z2128 121),Z6638,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3158,Z7435,Z3158,Z3158⟩⟩,⟨⟨(R u78 Z702 78),Z4534,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u32 Z1555 32),Z5795,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u106 Z2391 106),(R Z6845 u47 47),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3430,Z7593,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3775,(R Z7766 u47 47),(R u68 Z164 68)⟩,⟨(R u4 Z973 4),Z5007,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1833 4),(R Z6222 u47 47),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2729 53),Z7085,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4115,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1174,Z5206,Z1174,Z1174⟩,⟨(R Z2003 u47 47),Z6442,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u120 Z2903 120),(R Z7290 u47 47),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u68 Z580 68),Z4283,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1384 91),Z5534,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2209,(R (R Z6680 u47 47) u108 108),Z2209,Z2209⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7456 u108 108),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z730 u47 47),Z4620,(R Z730 u47 47),(R Z730 u47 47)⟩,⟨(R u91 Z1596 91),Z5895,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2450 u112 112),Z6913,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3528,Z7634,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R Z7675 u47 47),(R u65 Z20 65)⟩,⟨Z752,Z4707,Z752,Z752⟩,⟨(R u1 Z1663 1),Z6016,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,Z6961,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z212 65),Z3840,Z7819,(R u65 Z212 65)⟩,⟨Z1023,(R Z5072 u86 86),Z1023,Z1023⟩,⟨(R u117 Z1905 117),Z6313,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2752 117),Z7173,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4165 u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5284,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2029,(R Z6514 u108 108),Z2029,Z2029⟩,⟨(R u121 Z2939 121),(R Z7367 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z639,Z4398,Z639,Z639⟩,⟨Z1470,Z5661,Z1470,Z1470⟩,⟨(R Z2318 u47 47),(R Z6743 u108 108),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3341,(R (R Z7487 u47 47) u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3682,(R Z7704 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u65 Z843 65),Z4923,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1755 106),(R Z6084 u108 108),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2658,(R Z7015 u64 64),Z2658,Z2658⟩⟩,⟨⟨Z301,Z3883,(R (R (R Z7847 u47 47) u64 64) u108 108),Z301⟩,⟨Z1093,(R Z5127 u86 86),Z1093,Z1093⟩,⟨Z1948,(R Z6346 u64 64),Z1948,Z1948⟩,⟨(R u53 Z2818 53),(R Z7212 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4198,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1302,Z5354,Z1302,Z1302⟩,⟨(R u57 Z2095 57),(R Z6592 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124),(R Z7422 u64 64),(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124),(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124)⟩⟩,⟨⟨(R u78 Z690 78),Z4494,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1505,Z5719,Z1505,Z1505⟩,⟨Z2346,(R Z6792 u64 64),Z2346,Z2346⟩,⟨Z3388,(R Z7554 u47 47),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3732,(R Z7751 u47 47),(R u4 Z145 4)⟩,⟨Z924,Z4973,Z924,Z924⟩,⟨Z1808,(R Z6150 u108 108),Z1808,Z1808⟩,⟨(R u124 Z2700 124),Z7066,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨Z330,Z4080,Z330,Z330⟩,⟨Z1157,(R Z5166 u86 86),Z1157,Z1157⟩,⟨Z1972,Z6404,Z1972,Z1972⟩,⟨(R u120 Z2891 120),(R Z7262 u47 47),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u4 Z548 4),Z4246,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1337 u122 122),Z5406,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u106 Z2180 106),(R Z6652 u64 64),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z3181 u64 64),(R Z7441 u47 47),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z706,Z4547,Z706,Z706⟩,⟨(R u32 Z1562 32),Z5810,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2438,(R Z6858 u108 108),Z2438,Z2438⟩,⟨Z3446,(R Z7602 u47 47),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3783,Z7778,(R u68 Z168 68)⟩,⟨(R u4 Z982 4),Z5023,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1838 4),Z6238,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2735 53),(R Z7117 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4119,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1178,Z5226,Z1178,Z1178⟩,⟨Z2008,Z6452,Z2008,Z2008⟩,⟨(R u120 Z2907 120),Z7298,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z599,Z4294,Z599,Z599⟩,⟨(R (R u91 Z1392 91) u123 123),Z5551,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R Z2215 u47 47),(R (R Z6686 u64 64) u108 108),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3258 u123 123),(R Z7460 u64 64),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z735,Z4632,Z735,Z735⟩,⟨(R u32 Z1607 32),Z5962,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u48 Z2467 48),Z6923,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3536,(R Z7642 u64 64),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R (R Z7681 u64 64) u108 108),(R u65 Z24 65)⟩,⟨Z756,Z4732,Z756,Z756⟩,⟨(R u65 Z1698 65),(R Z6026 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2605,Z6973,Z2605,Z2605⟩⟩,⟨⟨(R u65 Z219 65),Z3866,(R (R Z7826 u64 64) u108 108),(R u65 Z219 65)⟩,⟨(R u53 Z1038 53),(R Z5080 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1913 117),Z6320,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2760 53),(R Z7185 u47 47),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4170 u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5291,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u48 Z2035 48),Z6544,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u121 Z2943 121),(R Z7392 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z651,Z4414,Z651,Z651⟩,⟨Z1474,Z5675,Z1474,Z1474⟩,⟨Z2322,Z6754,Z2322,Z2322⟩,⟨Z3355,(R Z7509 u47 47),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3690,(R Z7727 u47 47),(R u68 (R u65 Z63 65) 68)⟩,⟨Z864,Z4932,Z864,Z864⟩,⟨Z1782,Z6094,Z1782,Z1782⟩,⟨(R Z2665 u123 123),(R Z7024 u47 47),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z306,Z3926,(R (R Z7852 u47 47) u64 64),Z306⟩,⟨Z1100,(R Z5133 u86 86),Z1100,Z1100⟩,⟨Z1954,Z6358,Z1954,Z1954⟩,⟨(R u53 Z2822 53),(R Z7235 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u106 Z482 106),Z4212,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1310,Z5362,Z1310,Z1310⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6610 u108 108),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7427,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z694 78),Z4508,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u32 Z1513 32),Z5730,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u48 Z2351 48),Z6808,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3417,Z7568,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3738,(R Z7756 u47 47),(R u4 Z154 4)⟩,⟨(R Z942 u27 27),Z4991,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1816,Z6174,Z1816,Z1816⟩,⟨(R u124 Z2706 124),Z7072,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u4 Z335 4),Z4091,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1163,(R Z5178 u86 86),Z1163,Z1163⟩,⟨Z1976,Z6412,Z1976,Z1976⟩,⟨(R u120 Z2895 120),(R Z7275 u47 47),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u4 Z557 4),Z4252,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1368 91),Z5417,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z6662 u47 47),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R Z3206 u122 122),Z7446,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z711,Z4592,Z711,Z711⟩,⟨Z1569,Z5827,Z1569,Z1569⟩,⟨Z2442,(R Z6878 u47 47),Z2442,Z2442⟩,⟨Z3489,(R Z7617 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3795,(R Z7784 u47 47),(R u68 Z172 68)⟩,⟨(R u4 Z989 4),Z5030,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1857 68),Z6270,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2739 117),Z7129,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4128 u86 86),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1182,Z5233,Z1182,Z1182⟩,⟨Z2013,Z6462,Z2013,Z2013⟩,⟨(R u120 Z2911 120),(R Z7306 u64 64),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R Z620 u14 14),Z4310,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u32 Z1406 32),Z5560,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2233,(R Z6700 u64 64),Z2233,Z2233⟩,⟨(R u124 Z3291 124),(R Z7465 u47 47),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z739,Z4647,Z739,Z739⟩,⟨(R u32 Z1612 32),Z5974,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R (R u48 (R Z2477 u47 47) 48) u64 64),Z6933,(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64)⟩,⟨Z3546,Z7648,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3585,(R Z7657 u47 47),(R u1 Z10 1)⟩,⟨Z745,Z4686,Z745,Z745⟩,⟨(R u32 Z1623 32),Z5994,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6942,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z180 1),Z3806,(R Z7791 u47 47),(R u1 Z180 1)⟩,⟨(R u68 Z1006 68),Z5046,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1874 53),Z6298,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2744 117),(R Z7136 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z387,(R Z4143 u86 86),Z387,Z387⟩,⟨(R (R Z1229 u86 86) u96 96),Z5257,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2021,Z6486,Z2021,Z2021⟩,⟨(R u57 Z2920 57),(R Z7342 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z629 78),Z4378,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u124 (R u91 Z1430 91) 124),Z5575,(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨(R Z2241 u123 123),Z6716,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3319,Z7475,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,Z7688,(R u65 Z29 65)⟩,⟨(R u48 (R u32 Z778 32) 48),(R Z4910 u86 86),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R Z1734 u42 42),Z6058,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2613,Z6995,Z2613,Z2613⟩⟩,⟨⟨Z251,Z3876,(R (R Z7836 u64 64) u108 108),Z251⟩,⟨(R u117 Z1067 117),(R Z5104 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1925,(R Z6332 u108 108),Z1925,Z1925⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7193,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z436,(R Z4184 u86 86),Z436,Z436⟩,⟨Z1288,Z5328,Z1288,Z1288⟩,⟨Z2060,Z6562,Z2060,Z2060⟩,⟨(R u57 Z2955 57),Z7402,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4420,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1497,Z5685,Z1497,Z1497⟩,⟨Z2330,Z6783,Z2330,Z2330⟩,⟨Z3375,(R Z7528 u47 47),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3721,Z7737,(R u4 (R u1 Z90 1) 4)⟩,⟨Z905,Z4946,Z905,Z905⟩,⟨Z1793,Z6112,Z1793,Z1793⟩,⟨(R (R Z2692 u56 56) u60 60),(R Z7033 u64 64),(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩⟩,⟨⟨Z317,Z4056,Z317,Z317⟩,⟨Z1137,(R Z5146 u86 86),Z1137,Z1137⟩,⟨Z1965,Z6378,Z1965,Z1965⟩,⟨(R u117 Z2843 117),(R Z7252 u108 108),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z517 u27 27),Z4223,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1316,Z5382,Z1316,Z1316⟩,⟨(R u121 Z2123 121),(R Z6626 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7432,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z699 78),Z4520,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u78 Z1545 78),Z5790,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z6828 u64 64),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3425,Z7588,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3759,(R Z7763 u47 47),(R u68 Z161 68)⟩,⟨(R u91 Z961 91),Z5003,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1827 4),Z6210,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2725 53),(R Z7079 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4104,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1169,(R Z5192 u86 86),Z1169,Z1169⟩,⟨(R Z1998 u47 47),(R Z6432 u108 108),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u120 Z2900 120),(R (R Z7286 u64 64) u108 108),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u4 Z566 4),Z4272,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1375 91),Z5527,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2198,(R Z6672 u64 64),Z2198,Z2198⟩,⟨(R (R Z3232 u47 47) u64 64),Z7451,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z722,Z4616,Z722,Z722⟩,⟨Z1593,Z5856,Z1593,Z1593⟩,⟨Z2447,Z6904,Z2447,Z2447⟩,⟨Z3503,(R Z7629 u64 64),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3594,(R Z7672 u64 64),(R u1 Z15 1)⟩,⟨Z749,Z4702,Z749,Z749⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z6010 u108 108),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2576,Z6949,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z206 65),Z3833,(R Z7805 u47 47),(R u65 Z206 65)⟩,⟨(R u68 Z1013 68),(R Z5059 u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1891 53),Z6306,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2749 117),(R Z7157 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4156 u86 86),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1245 57),Z5277,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2026,Z6494,Z2026,Z2026⟩,⟨(R u57 Z2927 57),Z7358,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4390,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1450,Z5586,Z1450,Z1450⟩,⟨Z2295,Z6733,Z2295,Z2295⟩,⟨Z3335,(R (R Z7482 u64 64) u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3651,(R Z7696 u64 64),(R u65 Z33 65)⟩,⟨Z811,(R Z4916 u86 86),Z811,Z811⟩,⟨(R u106 Z1749 106),Z6078,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2639,Z7005,Z2639,Z2639⟩⟩,⟨⟨(R u78 Z269 78),Z3880,(R Z7842 u64 64),(R u78 Z269 78)⟩,⟨Z1087,(R Z5110 u86 86),Z1087,Z1087⟩,⟨Z1939,(R Z6340 u47 47),Z1939,Z1939⟩,⟨(R u117 Z2787 117),(R Z7199 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4188 u86 86),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1296,Z5335,Z1296,Z1296⟩,⟨(R u120 Z2072 120),Z6570,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u124 Z3096 124),Z7412,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u78 Z687 78),Z4490,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 Z1501 32),Z5700,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2342,(R Z6788 u108 108),Z2342,Z2342⟩,⟨Z3384,(R Z7538 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3727,Z7744,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z915 u86 86),Z4968,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1802,Z6138,Z1802,Z1802⟩,⟨(R u124 (R u120 Z2697 120) 124),Z7044,(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩⟩,⟨⟨Z327,Z4067,Z327,Z327⟩,⟨Z1153,(R Z5160 u86 86),Z1153,Z1153⟩,⟨Z1969,(R Z6392 u47 47),Z1969,Z1969⟩,⟨(R u117 Z2847 117),Z7257,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u91 Z535 91),Z4234,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1328,Z5392,Z1328,Z1328⟩,⟨(R u106 Z2167 106),(R Z6642 u47 47),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3175,Z7438,Z3175,Z3175⟩⟩,⟨⟨(R u78 Z703 78),Z4536,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u32 Z1556 32),Z5805,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z6847 u64 64),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3441,(R Z7594 u47 47),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3776,(R (R Z7767 u47 47) u64 64),(R u68 Z165 68)⟩,⟨(R u4 Z976 4),Z5010,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1834 4),(R Z6224 u47 47),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2731 53),(R Z7092 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4116,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1175,Z5207,Z1175,Z1175⟩,⟨Z2004,(R Z6446 u64 64),Z2004,Z2004⟩,⟨(R u120 Z2904 120),(R (R Z7291 u47 47) u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u68 Z583 68),Z4284,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5537,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R Z2210 u47 47),(R Z6682 u108 108),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3237 u47 47),Z7457,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z732,Z4626,Z732,Z732⟩,⟨(R u91 Z1597 91),Z5954,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2451 u112 112),(R Z6914 u47 47),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3530,Z7637,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R Z7677 u64 64),(R u65 Z21 65)⟩,⟨Z753,Z4708,Z753,Z753⟩,⟨(R u65 Z1689 65),(R Z6018 u47 47),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2598,(R Z6968 u47 47),Z2598,Z2598⟩⟩,⟨⟨(R u65 Z213 65),Z3841,(R Z7820 u47 47),(R u65 Z213 65)⟩,⟨(R u53 Z1027 53),(R Z5074 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1907 117),Z6314,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2753,Z7178,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z418 65),(R Z4166 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1268 121),Z5286,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2030,Z6518,Z2030,Z2030⟩,⟨(R u121 Z2940 121),(R Z7369 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z641,Z4400,Z641,Z641⟩,⟨Z1471,Z5662,Z1471,Z1471⟩,⟨(R Z2319 u47 47),(R Z6745 u47 47),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3351,Z7491,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3684,(R Z7715 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u65 Z845 65),Z4926,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1761,Z6086,Z1761,Z1761⟩,⟨(R Z2660 u123 123),Z7018,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z302,Z3884,(R Z7849 u47 47),Z302⟩,⟨Z1095,(R Z5129 u86 86),Z1095,Z1095⟩,⟨Z1949,(R Z6348 u64 64),Z1949,Z1949⟩,⟨(R u53 Z2819 53),Z7217,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u106 Z476 106),Z4200,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1305,Z5355,Z1305,Z1305⟩,⟨(R u57 Z2099 57),Z6602,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u124 (R (R (R Z3102 u108 108) u122 122) u123 123) 124),Z7423,(R u124 (R (R (R Z3102 u108 108) u122 122) u123 123) 124),(R u124 (R (R (R Z3102 u108 108) u122 122) u123 123) 124)⟩⟩,⟨⟨(R u78 Z691 78),Z4496,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1507,Z5720,Z1507,Z1507⟩,⟨Z2347,Z6797,Z2347,Z2347⟩,⟨Z3412,(R (R Z7558 u47 47) u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3733,(R Z7753 u64 64),(R u4 Z148 4)⟩,⟨(R Z938 u27 27),Z4974,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1813,Z6154,Z1813,Z1813⟩,⟨(R u124 (R u120 Z2703 120) 124),(R Z7067 u64 64),(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩⟩,⟨⟨Z332,Z4087,Z332,Z332⟩,⟨Z1158,(R Z5167 u86 86),Z1158,Z1158⟩,⟨Z1973,Z6406,Z1973,Z1973⟩,⟨(R u120 Z2892 120),(R Z7264 u64 64),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u4 Z551 4),Z4248,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1338 u122 122),Z5407,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u122 122),(R Z6654 u108 108),(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R (R u106 Z2183 106) u108 108) u122 122)⟩,⟨(R Z3182 u64 64),Z7442,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z707,Z4548,Z707,Z707⟩,⟨(R u32 Z1563 32),Z5816,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2439,Z6859,Z2439,Z2439⟩,⟨Z3465,(R Z7604 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3786,(R Z7779 u47 47),(R u68 Z169 68)⟩,⟨(R u4 Z984 4),Z5024,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1848 68),Z6254,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2736 53),Z7118,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4120,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1179,Z5227,Z1179,Z1179⟩,⟨Z2010,Z6454,Z2010,Z2010⟩,⟨(R u120 Z2908 120),Z7300,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z615,Z4296,Z615,Z615⟩,⟨(R (R u91 Z1393 91) u123 123),Z5554,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2226,(R (R Z6688 u64 64) u108 108),Z2226,Z2226⟩,⟨(R Z3259 u123 123),Z7462,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z736,Z4642,Z736,Z736⟩,⟨(R u32 Z1608 32),Z5966,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u48 Z2469 48),Z6925,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3538,Z7643,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R Z7682 u47 47),(R u65 Z25 65)⟩,⟨Z757,(R Z4904 u86 86),Z757,Z757⟩,⟨(R u65 Z1700 65),(R Z6028 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2607 u122 122),(R Z6979 u47 47),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z225,Z3868,(R Z7827 u47 47),Z225⟩,⟨(R u53 Z1041 53),(R Z5082 u86 86),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1914 117),Z6322,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2761 53),(R Z7187 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4171 u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5301,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u48 Z2039 48),Z6546,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u121 Z2944 121),(R (R Z7396 u47 47) u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4415,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1476,Z5678,Z1476,Z1476⟩,⟨Z2323,(R Z6761 u47 47),Z2323,Z2323⟩,⟨Z3357,(R Z7511 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3691,(R (R Z7731 u47 47) u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z882,Z4935,Z882,Z882⟩,⟨Z1787,(R Z6098 u64 64),Z1787,Z1787⟩,⟨Z2666,(R Z7026 u64 64),Z2666,Z2666⟩⟩,⟨⟨Z307,Z3970,Z307,Z307⟩,⟨Z1101,(R Z5136 u86 86),Z1101,Z1101⟩,⟨Z1957,Z6362,Z1957,Z1957⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7237 u64 64),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4218,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1311,Z5365,Z1311,Z1311⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6612 u108 108),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7428,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4509,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1515 32),Z5738,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2356,Z6819,Z2356,Z2356⟩,⟨Z3418,(R Z7575 u47 47),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3739,(R Z7758 u64 64),(R u4 Z155 4)⟩,⟨(R u91 Z948 91),Z4993,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1817,Z6176,Z1817,Z1817⟩,⟨(R u124 (R u120 Z2709 120) 124),Z7073,(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩⟩,⟨⟨(R u4 Z339 4),Z4092,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1164,(R Z5181 u86 86),Z1164,Z1164⟩,⟨Z1977,Z6422,Z1977,Z1977⟩,⟨(R u120 Z2896 120),(R Z7277 u64 64),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u4 Z560 4),Z4258,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1369 91),Z5521,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u122 122),(R Z6664 u47 47),(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R (R u106 Z2188 106) u108 108) u122 122)⟩,⟨(R Z3207 u122 122),Z7447,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z713,Z4598,Z713,Z713⟩,⟨Z1573,Z5830,Z1573,Z1573⟩,⟨Z2443,(R (R Z6882 u47 47) u64 64),Z2443,Z2443⟩,⟨Z3491,(R Z7620 u47 47),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3797,(R Z7786 u64 64),(R u68 Z173 68)⟩,⟨(R u4 Z990 4),Z5031,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1860 68),(R Z6274 u108 108),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2740 117),Z7131,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4134 u86 86),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1184 32),Z5234,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2014,Z6470,Z2014,Z2014⟩,⟨(R u57 Z2914 57),(R Z7317 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z621 u14 14),Z4311,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R Z1418 u27 27) u60 60),Z5561,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R (R Z2236 u108 108) u123 123),(R Z6702 u47 47),(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,⟨(R u120 Z3292 120),Z7470,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z740,Z4648,Z740,Z740⟩,⟨(R u32 Z1614 32),Z5978,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R u48 (R Z2478 u47 47) 48) u64 64),Z6934,(R (R u48 (R Z2478 u47 47) 48) u64 64),(R (R u48 (R Z2478 u47 47) 48) u64 64)⟩,⟨Z3563,(R Z7649 u47 47),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3586,(R Z7659 u64 64),(R u1 Z12 1)⟩,⟨Z746,Z4688,Z746,Z746⟩,⟨(R (R u32 Z1628 32) u64 64),Z5998,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6943 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z186 1),Z3808,(R Z7793 u64 64),(R u1 Z186 1)⟩,⟨(R u68 Z1008 68),Z5049,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1879 53),Z6300,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2745 117),(R Z7142 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4146 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,Z5263,Z1235,Z1235⟩,⟨Z2022,(R Z6489 u64 64),Z2022,Z2022⟩,⟨(R u57 Z2921 57),(R Z7350 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4380,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u124 Z1435 124),Z5576,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u48 Z2247 48),Z6719,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3323,(R Z7476 u47 47),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,Z7691,(R u65 Z30 65)⟩,⟨(R u78 Z785 78),(R Z4912 u86 86),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R Z1736 u42 42),Z6062,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2623,Z6997,Z2623,Z2623⟩⟩,⟨⟨(R Z253 u14 14),Z3877,(R Z7837 u47 47),(R Z253 u14 14)⟩,⟨(R u117 Z1069 117),(R Z5106 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1931,Z6334,Z1931,Z1931⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7194,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z440,(R Z4185 u86 86),Z440,Z440⟩,⟨Z1290,Z5329,Z1290,Z1290⟩,⟨(R u120 Z2062 120),Z6564,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3010 57),(R Z7408 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4472,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1498,Z5686,Z1498,Z1498⟩,⟨Z2334,Z6784,Z2334,Z2334⟩,⟨Z3376,Z7529,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3722,(R Z7738 u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z911 u86 86),Z4950,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1796,Z6114,Z1796,Z1796⟩,⟨(R u120 Z2693 120),(R (R Z7035 u47 47) u64 64),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z321,Z4058,Z321,Z321⟩,⟨Z1141,(R Z5147 u86 86),Z1141,Z1141⟩,⟨Z1966,(R Z6382 u108 108),Z1966,Z1966⟩,⟨(R u117 Z2844 117),Z7253,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u91 Z525 91),Z4224,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1317,Z5388,Z1317,Z1317⟩,⟨(R u121 Z2125 121),Z6630,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7433 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z700 78),Z4524,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5791,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u78 Z2383 78),Z6839,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3427,Z7591,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3762,Z7764,(R u68 Z162 68)⟩,⟨Z966,Z5004,Z966,Z966⟩,⟨(R u4 Z1828 4),(R Z6214 u108 108),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2726 53),Z7080,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4113,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1172,Z5194,Z1172,Z1172⟩,⟨(R Z1999 u47 47),(R Z6438 u47 47),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u120 Z2901 120),(R Z7287 u47 47),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u68 Z574 68),Z4280,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1379 91),Z5530,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2199,(R Z6674 u108 108),Z2199,Z2199⟩,⟨(R Z3233 u64 64),(R Z7452 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z728 u47 47),Z4618,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1594,Z5862,Z1594,Z1594⟩,⟨(R Z2448 u112 112),Z6908,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3505,(R (R Z7631 u47 47) u64 64),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3595,(R Z7673 u108 108),(R u1 Z16 1)⟩,⟨Z750,Z4704,Z750,Z750⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z6012 u108 108),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2581,(R Z6956 u47 47),Z2581,Z2581⟩⟩,⟨⟨(R u65 Z207 65),Z3835,Z7806,(R u65 Z207 65)⟩,⟨(R u68 Z1015 68),(R Z5067 u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1900 117),Z6310,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2750 117),(R Z7167 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4158 u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1253 57),Z5280,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2027,Z6502,Z2027,Z2027⟩,⟨(R u57 Z2928 57),(R Z7359 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4391,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1452,Z5654,Z1452,Z1452⟩,⟨Z2304,Z6738,Z2304,Z2304⟩,⟨Z3337,(R Z7483 u47 47),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,Z7701,(R u65 Z34 65)⟩,⟨(R u1 Z814 1),(R Z4919 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1750,Z6080,Z1750,Z1750⟩,⟨Z2645,(R Z7006 u47 47),Z2645,Z2645⟩⟩,⟨⟨(R Z277 u86 86),Z3881,(R (R Z7843 u47 47) u108 108),(R Z277 u86 86)⟩,⟨Z1088,(R Z5113 u86 86),Z1088,Z1088⟩,⟨Z1942,Z6342,Z1942,Z1942⟩,⟨Z2806,Z7200,Z2806,Z2806⟩⟩,⟨⟨(R u106 Z470 106),Z4190,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1299,Z5338,Z1299,Z1299⟩,⟨(R Z2078 u112 112),Z6578,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124),(R Z7420 u47 47),(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124),(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124)⟩⟩,⟨⟨(R u78 Z688 78),Z4491,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u32 Z1502 32),Z5701,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2344,Z6789,Z2344,Z2344⟩,⟨Z3385,(R Z7545 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3729,(R Z7747 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z916 u86 86),Z4970,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1803,Z6142,Z1803,Z1803⟩,⟨(R u120 Z2698 120),Z7060,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z328,Z4068,Z328,Z328⟩,⟨Z1155,(R Z5163 u86 86),Z1155,Z1155⟩,⟨Z1970,Z6394,Z1970,Z1970⟩,⟨(R u117 Z2848 117),Z7259,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u91 Z538 91),Z4235,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1331,Z5395,Z1331,Z1331⟩,⟨(R u106 Z2169 106),(R Z6644 u47 47),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z3179 u64 64),(R Z7439 u108 108),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z704 78),Z4545,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u32 Z1557 32),Z5806,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z6853 u47 47),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3443,Z7595,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3778,(R Z7768 u64 64),(R u68 Z166 68)⟩,⟨(R u4 Z978 4),Z5011,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1836 4),(R Z6232 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2732 53),Z7097,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4117,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1176,Z5223,Z1176,Z1176⟩,⟨Z2005,(R Z6448 u64 64),Z2005,Z2005⟩,⟨(R u120 Z2905 120),Z7294,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u68 Z586 68),Z4290,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5540,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R Z2212 u47 47),(R Z6684 u108 108),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3247,(R Z7458 u47 47),Z3247,Z3247⟩⟩,⟨⟨Z733,Z4628,Z733,Z733⟩,⟨(R u91 Z1598 91),Z5958,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2452 u112 112),(R Z6916 u64 64),(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3531,Z7639,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R Z7678 u108 108),(R u65 Z22 65)⟩,⟨Z754,Z4730,Z754,Z754⟩,⟨(R u65 Z1692 65),(R Z6020 u47 47),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2599,(R Z6970 u64 64),Z2599,Z2599⟩⟩,⟨⟨(R u65 Z214 65),Z3854,(R Z7822 u64 64),(R u65 Z214 65)⟩,⟨(R u53 Z1030 53),(R Z5076 u86 86),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u117 Z1909 117),Z6316,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2758 53),Z7179,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4167 u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),Z5287,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2031,(R Z6524 u47 47),Z2031,Z2031⟩,⟨(R u121 Z2941 121),Z7379,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z644,Z4404,Z644,Z644⟩,⟨Z1472,Z5672,Z1472,Z1472⟩,⟨Z2320,Z6746,Z2320,Z2320⟩,⟨Z3352,Z7502,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3686,(R Z7720 u47 47),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u65 Z849 65),Z4928,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,(R Z6090 u47 47),Z1765,Z1765⟩,⟨(R Z2661 u123 123),(R Z7021 u64 64),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z303,Z3885,(R (R Z7850 u47 47) u64 64),Z303⟩,⟨Z1097,(R Z5130 u86 86),Z1097,Z1097⟩,⟨Z1951,Z6350,Z1951,Z1951⟩,⟨(R u53 Z2820 53),(R Z7224 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z478 78),Z4206,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1306,Z5357,Z1306,Z1306⟩,⟨(R u57 Z2100 57),Z6606,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u124 (R (R Z3103 u108 108) u123 123) 124),Z7424,(R u124 (R (R Z3103 u108 108) u123 123) 124),(R u124 (R (R Z3103 u108 108) u123 123) 124)⟩⟩,⟨⟨(R u78 Z692 78),Z4505,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1509,Z5724,Z1509,Z1509⟩,⟨Z2348,(R Z6803 u47 47),Z2348,Z2348⟩,⟨Z3413,(R Z7561 u47 47),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3735,(R Z7754 u108 108),(R u4 Z152 4)⟩,⟨Z940,Z4977,Z940,Z940⟩,⟨Z1814,(R Z6158 u47 47),Z1814,Z1814⟩,⟨(R u120 Z2704 120),Z7070,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z333,Z4088,Z333,Z333⟩,⟨Z1160,(R Z5170 u86 86),Z1160,Z1160⟩,⟨Z1974,Z6408,Z1974,Z1974⟩,⟨(R u120 Z2893 120),(R Z7269 u47 47),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u4 Z554 4),Z4250,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1339 u122 122),Z5410,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),(R Z6656 u108 108),(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩,⟨Z3183,(R Z7443 u64 64),Z3183,Z3183⟩⟩,⟨⟨Z708,Z4550,Z708,Z708⟩,⟨Z1567,Z5823,Z1567,Z1567⟩,⟨Z2440,(R Z6860 u47 47),Z2440,Z2440⟩,⟨Z3467,Z7614,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3787,(R Z7781 u64 64),(R u68 Z170 68)⟩,⟨(R u4 Z986 4),Z5027,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1851 68),Z6262,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2737 117),Z7122,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4122 u86 86),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1180,Z5229,Z1180,Z1180⟩,⟨Z2011,Z6456,Z2011,Z2011⟩,⟨(R u120 Z2909 120),(R Z7304 u47 47),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z618,Z4306,Z618,Z618⟩,⟨Z1394,Z5557,Z1394,Z1394⟩,⟨Z2228,(R Z6692 u47 47),Z2228,Z2228⟩,⟨(R Z3260 u123 123),(R Z7463 u108 108),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z737,Z4644,Z737,Z737⟩,⟨(R u32 Z1609 32),Z5970,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u48 Z2472 48),(R Z6929 u47 47),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3540,Z7646,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R Z7684 u64 64),(R u65 Z26 65)⟩,⟨Z758,(R Z4905 u86 86),Z758,Z758⟩,⟨(R u65 Z1703 65),Z6042,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2608 u122 122),(R Z6981 u64 64),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z228,Z3873,(R Z7829 u64 64),Z228⟩,⟨(R u117 Z1062 117),(R Z5086 u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1917 117),Z6326,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2762 53),Z7189,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4172 u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5302,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u48 Z2041 48),(R Z6550 u108 108),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7398,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u78 Z680 78),Z4416,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1484,Z5679,Z1484,Z1484⟩,⟨Z2325,Z6769,Z2325,Z2325⟩,⟨Z3359,Z7522,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3692,Z7733,(R u68 (R u65 Z65 65) 68)⟩,⟨Z885,Z4936,Z885,Z885⟩,⟨Z1788,(R Z6100 u64 64),Z1788,Z1788⟩,⟨Z2670,(R (R Z7028 u47 47) u108 108),Z2670,Z2670⟩⟩,⟨⟨Z310,(R Z4050 u86 86),Z310,Z310⟩,⟨Z1102,(R Z5137 u86 86),Z1102,Z1102⟩,⟨Z1959,Z6364,Z1959,Z1959⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7245 u47 47),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z493,Z4219,Z493,Z493⟩,⟨Z1313,Z5368,Z1313,Z1313⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6614,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7429 u108 108),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4510,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1518,Z5742,Z1518,Z1518⟩,⟨(R u48 Z2362 48),Z6820,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3420,(R Z7577 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3741,(R Z7759 u108 108),(R u4 Z158 4)⟩,⟨(R u91 Z952 91),Z4994,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1818,Z6190,Z1818,Z1818⟩,⟨(R u124 (R u120 Z2710 120) 124),Z7074,(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩⟩,⟨⟨(R u4 Z340 4),Z4098,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1165,(R Z5182 u86 86),Z1165,Z1165⟩,⟨Z1984,Z6426,Z1984,Z1984⟩,⟨(R u120 Z2897 120),Z7279,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u4 Z561 4),Z4260,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1370 91),Z5523,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2189,Z6666,Z2189,Z2189⟩,⟨Z3208,(R Z7448 u108 108),Z3208,Z3208⟩⟩,⟨⟨Z716,Z4600,Z716,Z716⟩,⟨(R u91 Z1590 91),Z5831,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2444,(R Z6900 u64 64),Z2444,Z2444⟩,⟨Z3493,(R Z7622 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3799,(R Z7787 u108 108),(R u68 Z174 68)⟩,⟨(R u68 Z999 68),Z5034,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1863 68),(R Z6276 u108 108),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2741 117),(R Z7132 u108 108),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4135 u86 86),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1205 u56 56),Z5249,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2016,(R Z6474 u108 108),Z2016,Z2016⟩,⟨(R u57 Z2916 57),Z7322,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z626 78),Z4312,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u91 Z1423 91),Z5564,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2238 u108 108) u123 123),(R Z6704 u47 47),(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,⟨(R u124 (R u120 Z3295 120) 124),(R Z7471 u47 47),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨Z741,Z4674,Z741,Z741⟩,⟨(R u32 Z1617 32),Z5982,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6936,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3566,Z7650,Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32351 ok32351)
