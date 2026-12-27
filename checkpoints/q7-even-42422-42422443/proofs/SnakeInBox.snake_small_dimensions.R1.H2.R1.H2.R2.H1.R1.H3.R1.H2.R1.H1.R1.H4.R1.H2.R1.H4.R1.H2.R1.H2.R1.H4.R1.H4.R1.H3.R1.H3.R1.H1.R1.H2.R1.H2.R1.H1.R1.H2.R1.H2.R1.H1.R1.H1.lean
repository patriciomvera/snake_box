import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s34571 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473761) (lf 6125057710773940551712) (lf 90117)) (node (lf 8486285992611741450374) (lf 1144040758250029158) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663115) (lf 8855473082258443518004) (lf 1663115) (lf 1663115)) (node (lf 8389533805) (lf 15235317828) (lf 8389533805) (lf 8389533805))) (node (node (lf 1646745) (lf 95668115922990) (lf 8560081975002093977638) (lf 1646745)) (node (lf 1071953480082866318) (lf 1135020366399242318) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 5839151123) (lf 16643981388) (lf 5839151123) (lf 5839151123)) (node (lf 2007219) (lf 7674593209172499939340) (lf 2007219) (lf 2007219))) (node (node (lf 10134659219) (lf 1080959577006932014) (lf 12617236540) (lf 10134659219)) (node (lf 11437512784544570687526) (lf 1135020364117164076) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 8389402717) (lf 139653412798566) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050675216444) (lf 8560136005003482988558) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 4093861901) (lf 963883579015348302) (lf 4093861901) (lf 4093861901)) (node (lf 13356277955) (lf 8486466139891008454702) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288167) (lf 1022418280415428628) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408175) (lf 118757188632596) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1597575) (lf 3260777) (lf 936836688792502304) (lf 1597575)) (node (lf 11879653543) (lf 117658348077100) (lf 11879653543) (lf 11879653543)) (node (lf 44535523106831) (lf 1116994970222952506) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211023) (lf 15571116136) (lf 7584211023) (lf 7584211023))) (node (node (lf 5167521805) (lf 139648581017726) (lf 11140841510) (lf 5167521805)) (node (lf 132503030849681) (lf 1144031963700510806) (lf 132503030849681) (lf 132503030849681)) (node (lf 52232641372183) (lf 1144046255204073548) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712114405) (lf 891789696731430924) (lf 16712114405) (lf 16712114405))) (node (node (lf 1237015) (lf 12080685108) (lf 127556503011396) (lf 1237015)) (node (lf 1531963) (lf 1144037459110920236) (lf 1531963) (lf 1531963)) (node (lf 53332555800657) (lf 8486529217773582450784) (lf 53332555800657) (lf 53332555800657)) (node (lf 115457101795695841518534718) (lf 82473304375316) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88521357615255) (lf 14362402902) (lf 88521357615255) (lf 88521357615255)) (node (lf 56630687899719) (lf 9298276001523035996206) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642313) (lf 1022413882771505178) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473719) (lf 7674593214670058078230) (lf 3473719) (lf 3473719)))) (node (node (node (lf 122887) (lf 3424627) (lf 6936723459416915230756) (lf 122887)) (node (lf 11745452171) (lf 1135002774213197870) (lf 11745452171) (lf 11745452171)) (node (lf 8781587041621250719886) (lf 139650460008506) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114718383) (lf 8117234002149041668108) (lf 17114718383) (lf 17114718383))) (node (node (lf 113811198697611) (lf 360453) (lf 120958090969136) (lf 113811198697611)) (node (lf 33538930286613) (lf 1008901980485435436) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332287348809) (lf 8412724217184495861838) (lf 53332287348809) (lf 53332287348809)) (node (lf 974935) (lf 9396011020) (lf 974935) (lf 974935))) (node (node (lf 3825410069) (lf 1144013270459334708) (lf 14496284760) (lf 3825410069)) (node (lf 4094124085) (lf 8855247898978539700270) (lf 4094124085) (lf 4094124085)) (node (lf 123709823778976) (lf 9372026979807314968678) (lf 123709823778976) (lf 123709823778976)) (node (lf 3293449) (lf 87970862596116) (lf 3293449) (lf 3293449))) (node (node (lf 10805829777) (lf 16912449541) (lf 10805829777) (lf 10805829777)) (node (lf 8486466154191170060422) (lf 1026919677798481972) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899561) (lf 1022413883442593828) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260741) (lf 936831192174034966) (lf 3260741) (lf 3260741)))) (node (node (node (lf 335889) (lf 3473789) (lf 882795691482005540) (lf 335889)) (node (lf 26941189349391) (lf 1144016570537721914) (lf 26941189349391) (lf 26941189349391)) (node (lf 101553901350691461164236816) (lf 9372062984415078187066) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1085498367919390896) (lf 84671790792716) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5436088337) (lf 138547525812268) (lf 127555697705016) (lf 5436088337)) (node (lf 134702591025317) (lf 963872580610506796) (lf 134702591025317) (lf 134702591025317)) (node (lf 1117015867454570696) (lf 138552827412566) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905641238745) (lf 87970459942926) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1269787) (lf 1135009369605242938) (lf 1269787) (lf 1269787)) (node (lf 69823216705583) (lf 1116988373153185838) (lf 69823216705583) (lf 69823216705583)) (node (lf 134706081112293) (lf 1022431474018287628) (lf 134706081112293) (lf 134706081112293)) (node (lf 3326231) (lf 103364025614356) (lf 3326231) (lf 3326231))) (node (node (lf 55528894341157) (lf 1135030259721961477) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564270279) (lf 125356405981236) (lf 14564270279) (lf 14564270279)) (node (lf 811051) (lf 1022431476434206768) (lf 811051) (lf 811051)) (node (lf 3178833) (lf 96767358402586) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286731) (lf 3391845) (lf 91270202834976) (lf 286731)) (node (lf 1384489) (lf 1144046255673950320) (lf 1384489) (lf 1384489)) (node (lf 51132727140421) (lf 9150666023434607001652) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315693645) (lf 1022435876628267088) (lf 7315693645) (lf 7315693645))) (node (node (lf 1812062219) (lf 113260301967438) (lf 7674674288259443916838) (lf 1812062219)) (node (lf 26941189365801) (lf 15302115428) (lf 26941189365801) (lf 26941189365801)) (node (lf 1728707) (lf 1035945568885194828) (lf 1728707) (lf 1728707)) (node (lf 1859795) (lf 7674638245168773726220) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 1135002772535476270) (lf 13288128574) (lf 10403111059)) (node (lf 1515577) (lf 15435874348) (lf 1515577) (lf 1515577)) (node (lf 53332690001999) (lf 138555109113976) (lf 53332690001999) (lf 53332690001999)) (node (lf 139104127525053) (lf 9529966606) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 4093911061) (lf 1035941172919189582) (lf 4093911061) (lf 4093911061)) (node (lf 14161600707) (lf 9371909855430677545006) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394310) (lf 1022405086409916438) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178801) (lf 127553281785876) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335443) (lf 3457387) (lf 10737926176) (lf 1335443)) (node (lf 12416524453) (lf 138549069316140) (lf 12416524453) (lf 12416524453)) (node (lf 52232104501263) (lf 7896134307331279798330) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449927727) (lf 639588117061419020) (lf 7449927727) (lf 7449927727))) (node (node (lf 9463480452) (lf 98959536521221) (lf 8560118009296671146032) (lf 9463480452)) (node (lf 1466419) (lf 1117018062517633124) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 117661569302606) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443547829) (lf 76972122685452) (lf 16443547829) (lf 16443547829))) (node (node (lf 118208171532435) (lf 1026919677798285317) (lf 118760544075846) (lf 118208171532435)) (node (lf 94905178124558541550600218) (lf 1144040757645852716) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12986944728738600517712) (lf 9371981940512506298464) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2089198) (lf 693635710636474388) (lf 2089198) (lf 2089198))) (node (node (lf 720663361889681550) (lf 15301640197) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 98531217821732469624815622) (lf 7600896326860307644468) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835916005) (lf 1022413883174158368) (lf 136904835916005) (lf 136904835916005)) (node (lf 3277113) (lf 6936804516513626652694) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1171591) (lf 3375481) (lf 91270471270436) (lf 1171591)) (node (lf 26941055131685) (lf 12080889908) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 9298122885732774887482) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992464) (lf 6051207673089068548108) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7600842263877932630150) (lf 123151745122309) (lf 103366441533496) (lf 7600842263877932630150)) (node (lf 93091568025198314593337380) (lf 1144009971319816236) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526963769417) (lf 9298185947122674466894) (lf 66526963769417) (lf 66526963769417)) (node (lf 17114783975) (lf 666610816484802574) (lf 17114783975) (lf 17114783975))) (node (node (lf 5973155865) (lf 927843786880041018) (lf 15570108510) (lf 5973155865)) (node (lf 8389107771) (lf 7600896323561772761134) (lf 8389107771) (lf 8389107771)) (node (lf 843875) (lf 9298276037806919712880) (lf 843875) (lf 843875)) (node (lf 3211535) (lf 747678906165018644) (lf 3211535) (lf 3211535))) (node (node (lf 15100813457) (lf 17046683653) (lf 15100813457) (lf 15100813457)) (node (lf 4899528773) (lf 1135006070465986612) (lf 4899528773) (lf 4899528773)) (node (lf 9150666052579048063144) (lf 936838889090973732) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3227975) (lf 10067099670) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1187975) (lf 3383707) (lf 990882084149510180) (lf 1187975)) (node (lf 34637770743823) (lf 123155906297932) (lf 34637770743823) (lf 34637770743823)) (node (lf 123709085573265) (lf 1008919572671742028) (lf 123709085573265) (lf 123709085573265)) (node (lf 958563) (lf 720652910354235404) (lf 958563) (lf 958563))) (node (node (lf 11879456911) (lf 810743599364210734) (lf 990895278289043516) (lf 11879456911)) (node (lf 6936804533563976614036) (lf 1135009369000722476) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9150593986187843141784) (lf 131956428636256) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1121531563521933528) (lf 90169483231246) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10671579275) (lf 622597) (lf 10671579275) (lf 10671579275)) (node (lf 12685025441) (lf 7896134300734210031662) (lf 12685025441) (lf 12685025441)) (node (lf 9003074085041039229124) (lf 1022405085873045518) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277089) (lf 990873288056487956) (lf 3277089) (lf 3277089))) (node (node (lf 125906229436579) (lf 1080989263820882020) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638012101) (lf 138550545711156) (lf 15638012101) (lf 15638012101)) (node (lf 1941731) (lf 1022420481854636088) (lf 1941731) (lf 1941731)) (node (lf 3342673) (lf 7674692296060883664922) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539301) (lf 828750298675085344) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 1144050653854679160) (lf 7046766631) (lf 7046766631)) (node (lf 100344827939109294114947140) (lf 9372062981116543303732) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315497005) (lf 15235416144) (lf 7315497005) (lf 7315497005))) (node (node (lf 11476770955) (lf 117658348077061) (lf 103365233573926) (lf 11476770955)) (node (lf 62125695672337) (lf 16912728188) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106587207) (lf 1144031961552699468) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007157) (lf 828739303558807564) (lf 2007157) (lf 2007157))) (node (node (lf 14161240211) (lf 1144009971924451374) (lf 14764703806) (lf 14161240211)) (node (lf 12416622761) (lf 17046683692) (lf 12416622761) (lf 12416622761)) (node (lf 1576312652513853518) (lf 9371954913417183887446) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 139104060407996) (lf 972855591146553358) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 6241624097) (lf 1117005966212005966) (lf 6241624097) (lf 6241624097)) (node (lf 11953832472922519257092) (lf 9371954891426951331886) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076870067985174806694) (lf 1022425977131155478) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309873) (lf 6125039690877872898070) (lf 3309873) (lf 3309873)))) (node (node (node (lf 106501) (lf 3408241) (lf 936836689732173856) (lf 106501)) (node (lf 15637881001) (lf 95668115439662) (lf 15637881001) (lf 15637881001)) (node (lf 100949364644900102929432590) (lf 9298086856935755857978) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194343) (lf 5682263784414951669772) (lf 16175194343) (lf 16175194343))) (node (node (lf 9961593089371192508422) (lf 102263507337260) (lf 103365904662576) (lf 9961593089371192508422)) (node (lf 12550840499) (lf 1144046257351671920) (lf 12550840499) (lf 12550840499)) (node (lf 135804116066455) (lf 131955220676686) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147495) (lf 891789698342109196) (lf 8121147495) (lf 8121147495))) (node (node (lf 963857191877664902) (lf 1035926879402246196) (lf 972891875030270032) (lf 963857191877664902)) (node (lf 103916399583387) (lf 1144050653250650156) (lf 103916399583387) (lf 103916399583387)) (node (lf 12986944727638820388896) (lf 9298194966416557129828) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3482023) (lf 8559982885914686996500) (lf 3482023) (lf 3482023))) (node (node (lf 87971601760398) (lf 15436128358) (lf 87971601760398) (lf 87971601760398)) (node (lf 127007486189767) (lf 8855274923874838855732) (lf 127007486189767) (lf 127007486189767)) (node (lf 132506789404873) (lf 1022425977802244128) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440955) (lf 8117414151631694954518) (lf 3440955) (lf 3440955)))) (node (node (node (lf 139271) (lf 3473785) (lf 8560081973902582349860) (lf 139271)) (node (lf 33538124849165) (lf 1144013272002838580) (lf 33538124849165) (lf 33538124849165)) (node (lf 53331750395977) (lf 9298167921729048674362) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312604388730732592) (lf 82472767504396) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1140973581) (lf 126452763508780) (lf 990893079265787960) (lf 1140973581)) (node (lf 101716973740181) (lf 12080021548) (lf 101716973740181) (lf 101716973740181)) (node (lf 12691900407449987383320) (lf 9298276019115222040654) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2039929) (lf 675618015739559950) (lf 2039929) (lf 2039929))) (node (node (lf 14563877015) (lf 1008908577555300357) (lf 14563877015) (lf 14563877015)) (node (lf 8389107757) (lf 8412553062806469427246) (lf 8389107757) (lf 8389107757)) (node (lf 1859779) (lf 1022399588180606988) (lf 1859779) (lf 1859779)) (node (lf 3195157) (lf 7674638249566820237332) (lf 3195157) (lf 3195157))) (node (node (lf 11208532131) (lf 1008923973335646294) (lf 11208532131) (lf 11208532131)) (node (lf 5436416069) (lf 8265069185507607035956) (lf 5436416069) (lf 5436416069)) (node (lf 9150666052578913616040) (lf 1022420480646676518) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3375437) (lf 720660606935629850) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1187973) (lf 3506559) (lf 107763145932836) (lf 1187973)) (node (lf 97318524510375) (lf 136350046027852) (lf 97318524510375) (lf 97318524510375)) (node (lf 1080987069898670280) (lf 1117005965339246668) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 974931) (lf 87970325725196) (lf 974931) (lf 974931))) (node (node (lf 14026940557) (lf 927837189810274350) (lf 108864268189756) (lf 14026940557)) (node (lf 9002857884217955877012) (lf 117653516156972) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14765670602) (lf 126459138850916) (lf 14765670602) (lf 14765670602)) (node (lf 1121531562716496056) (lf 8560036925811680657422) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 837756402512576650) (lf 131948912148485) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12617973920) (lf 117659421818926) (lf 12617973920) (lf 12617973920)) (node (lf 9003074083391570215076) (lf 936826794463068174) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326247) (lf 7305793440084505690132) (lf 3326247) (lf 3326247))) (node (node (lf 1026919682161262724) (lf 1144039658134208517) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663051) (lf 9371909858729212428340) (lf 1663051) (lf 1663051)) (node (lf 1958091) (lf 124807186726972) (lf 1958091) (lf 1958091)) (node (lf 3277145) (lf 10335272986) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1597573) (lf 3457383) (lf 846764697184600096) (lf 1597573)) (node (lf 3825606697) (lf 102265185058860) (lf 3825606697) (lf 3825606697)) (node (lf 100344827939107644646129676) (lf 963872580610654266) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 138554573168868) (lf 15235481688) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 13624270987) (lf 126454441500774) (lf 1044926379994890278) (lf 13624270987)) (node (lf 11879702697) (lf 1035945572643422294) (lf 11879702697) (lf 11879702697)) (node (lf 52232775720983) (lf 1135032458745249868) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389566565) (lf 8117414146134136815628) (lf 8389566565) (lf 8389566565))) (node (node (lf 83572884127876) (lf 98965106819124) (lf 8560226106682844512324) (lf 83572884127876)) (node (lf 136901614280857) (lf 1135024762163740716) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332690051105) (lf 9298239994716249522262) (lf 53332690051105) (lf 53332690051105)) (node (lf 14093884496544902529118) (lf 127552879132686) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6241624077) (lf 1144027564110495822) (lf 6241624077) (lf 6241624077)) (node (lf 1026930679425286276) (lf 9298194936729743179822) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642343) (lf 124804636852246) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473717) (lf 6125057705276382412822) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1155205) (lf 3506545) (lf 120957017227296) (lf 1155205)) (node (lf 3959791659) (lf 1008901984646594606) (lf 3959791659) (lf 3959791659)) (node (lf 113813078204559) (lf 126456320278586) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718439) (lf 6936642381429482881036) (lf 17114718439) (lf 17114718439))) (node (node (lf 113810124972175) (lf 5100634119) (lf 107763951239216) (lf 113810124972175)) (node (lf 12550824083) (lf 837765192095219756) (lf 12550824083) (lf 12550824083)) (node (lf 9076770979996205891734) (lf 8855401038958056620110) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800663) (lf 8117540246923703418892) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214797335) (lf 1135006071070359604) (lf 13959413840) (lf 2214797335)) (node (lf 846779546229620890) (lf 7600869301964008489006) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123709622460577) (lf 9298276031209849946212) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178761) (lf 720657308400746516) (lf 3178761) (lf 3178761))) (node (node (lf 6509830161) (lf 16643981317) (lf 6509830161) (lf 6509830161)) (node (lf 127008023044291) (lf 927840484519936052) (lf 127008023044291) (lf 127008023044291)) (node (lf 136905372803301) (lf 124805307940896) (lf 136905372803301) (lf 136905372803301)) (node (lf 3350935) (lf 10066837526) (lf 3350935) (lf 3350935)))) (node (node (node (lf 204805) (lf 3375485) (lf 101166076067876) (lf 204805)) (node (lf 90673421238057828838834188) (lf 963872585442574394) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62128917192777) (lf 9371972912422530613306) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057660081) (lf 693631312589963276) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2214731789) (lf 136348368306220) (lf 114361557975096) (lf 2214731789)) (node (lf 103916265447589) (lf 1144013269854748716) (lf 103916265447589) (lf 103916265447589)) (node (lf 136903762043081) (lf 125358687682646) (lf 136903762043081) (lf 136903762043081)) (node (lf 13872496543863466033208) (lf 84671925010446) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12416458905) (lf 1035930177802911802) (lf 12416458905) (lf 12416458905)) (node (lf 16980091061) (lf 927837185985052718) (lf 16980091061) (lf 16980091061)) (node (lf 107598678076773038304280644) (lf 1022408384273760268) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211543) (lf 101165002326036) (lf 3211543) (lf 3211543))) (node (node (lf 12013854883) (lf 1135024762902249558) (lf 12013854883) (lf 12013854883)) (node (lf 7047094345) (lf 9298086853637220974644) (lf 7047094345) (lf 7047094345)) (node (lf 892971) (lf 1044959919260631078) (lf 892971) (lf 892971)) (node (lf 3490125) (lf 6125057707475405668378) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1253521) (lf 1089543) (lf 6789194543922755797030) (lf 1253521)) (node (lf 131403384938639) (lf 1008919576832639054) (lf 131403384938639) (lf 131403384938639)) (node (lf 8855446076609906933904) (lf 15033172044) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 111830139851395718072385586) (lf 7231862344203410636812) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7674638256168252850316) (lf 963865986829303854) (lf 118759872987196) (lf 7674638256168252850316)) (node (lf 4228325415) (lf 138546787221548) (lf 4228325415) (lf 4228325415)) (node (lf 14094516378) (lf 139653278580836) (lf 14094516378) (lf 14094516378)) (node (lf 1007675) (lf 96766553096206) (lf 1007675) (lf 1007675))) (node (node (lf 6241394715) (lf 139646903238732) (lf 6241394715) (lf 6241394715)) (node (lf 1597507) (lf 131953073193006) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 1022401787740766228) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457325) (lf 891794096388620308) (lf 3457325) (lf 3457325))) (node (node (lf 88859811084653856798556166) (lf 1117019160351539302) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893198019) (lf 8486529193584326639668) (lf 13893198019) (lf 13893198019)) (node (lf 1663147) (lf 1022435875286089788) (lf 1663147) (lf 1663147)) (node (lf 3277151) (lf 990876586725834778) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 738678303980027936) (lf 155653)) (node (lf 1035920284480454790) (lf 1135039055815114757) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535388921925) (lf 9150620987438333214772) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584194637) (lf 1022435875957178438) (lf 7584194637) (lf 7584194637))) (node (node (lf 1646761) (lf 102265185673274) (lf 96768163708966) (lf 1646761)) (node (lf 1071953480082833550) (lf 1144027565653999694) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1761491) (lf 16912449612) (lf 1761491) (lf 1761491)) (node (lf 2023651) (lf 8560036924712169029644) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 1116988373152940037) (lf 127555966140476) (lf 10403094675)) (node (lf 11437512784544570687510) (lf 14362001452) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 8389369933) (lf 136355548954736) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050138345532) (lf 103363622961166) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 6241345549) (lf 1008919575289135182) (lf 6241345549) (lf 6241345549)) (node (lf 13624713411) (lf 8855401021365870575662) (lf 13624713411) (lf 13624713411)) (node (lf 128108608413863) (lf 1022420479438716948) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440943) (lf 990873288190951444) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1204363) (lf 3309929) (lf 990879885126254624) (lf 1204363)) (node (lf 12416524455) (lf 125354929586220) (lf 12416524455) (lf 12416524455)) (node (lf 52232238784527) (lf 1135009369000869946) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584210991) (lf 5903597691702104670220) (lf 7584210991) (lf 7584210991))) (node (node (lf 5167751181) (lf 139648581034110) (lf 127554489745446) (lf 5167751181)) (node (lf 16174686377) (lf 1080987066475348064) (lf 16174686377) (lf 16174686377)) (node (lf 103367511432038939215052822) (lf 1135043453861691468) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712114357) (lf 936825693676224524) (lf 16712114357) (lf 16712114357))) (node (node (lf 10256777027746147745798) (lf 12080021511) (lf 936857580453101638) (lf 10256777027746147745798)) (node (lf 34638710399003) (lf 1080989262411497516) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332555800609) (lf 8855464099248444571744) (lf 53332555800609) (lf 53332555800609)) (node (lf 17114775790) (lf 5903651739295679725588) (lf 17114775790) (lf 17114775790))) (node (node (lf 88521357615247) (lf 15033171973) (lf 88521357615247) (lf 88521357615247)) (node (lf 56630687948871) (lf 9372062977818008420398) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642281) (lf 1022431474957811738) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522871) (lf 747680007824130070) (lf 3522871) (lf 3522871)))) (node (node (node (lf 188423) (lf 3473779) (lf 747687702258040868) (lf 188423)) (node (lf 12550758563) (lf 1144009973467955246) (lf 12550758563) (lf 12550758563)) (node (lf 1071971074416656526) (lf 8265105217603160948794) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16040714415) (lf 666609716973174796) (lf 16040714415) (lf 16040714415))) (node (node (lf 113811198828687) (lf 1089580) (lf 11811930160) (lf 113811198828687)) (node (lf 31339638464533) (lf 1080959575597105196) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769431) (lf 9298167932724164952142) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114800375) (lf 127552744914956) (lf 17114800375) (lf 17114800375))) (node (node (lf 5972893717) (lf 102259682131973) (lf 127557845188696) (lf 5972893717)) (node (lf 68723570860085) (lf 9297969756748374245422) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709555343520) (lf 9298276032309361573990) (lf 123709555343520) (lf 123709555343520)) (node (lf 3326217) (lf 6125057704176870785044) (lf 3326217) (lf 3326217))) (node (node (lf 123705863954577) (lf 16912523388) (lf 123705863954577) (lf 123705863954577)) (node (lf 8486466157489772093574) (lf 1035926877187440692) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136905372803273) (lf 1022418281489170468) (lf 136905372803273) (lf 136905372803273)) (node (lf 3342661) (lf 114359276273686) (lf 3342661) (lf 3342661)))) (node (node (node (lf 598033) (lf 3506557) (lf 891802890870964260) (lf 598033)) (node (lf 34637904994343) (lf 113260301500492) (lf 34637904994343) (lf 34637904994343)) (node (lf 123709085573321) (lf 9372080998813587701818) (lf 123709085573321) (lf 123709085573321)) (node (lf 1085498367650955440) (lf 6493974566855176880140) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5436219409) (lf 139646903238700) (lf 882808885621538876) (lf 5436219409)) (node (lf 134702591025301) (lf 1008908577555300396) (lf 134702591025301) (lf 134702591025301)) (node (lf 1008925627905540248) (lf 139652339056726) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 136905641238713) (lf 738668408375377934) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 102815008776339) (lf 1135009369739460666) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523341871) (lf 1135002771931103278) (lf 8523341871) (lf 8523341871)) (node (lf 130307766132933) (lf 124803965763596) (lf 130307766132933) (lf 130307766132933)) (node (lf 3490077) (lf 882786895388983316) (lf 3490077) (lf 3490077))) (node (node (lf 88253503491431971867082756) (lf 1135030260460388448) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638012103) (lf 126455917625396) (lf 15638012103) (lf 15638012103)) (node (lf 614443) (lf 936845487771353136) (lf 614443) (lf 614443)) (node (lf 3211601) (lf 828746997992718362) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548875) (lf 3424613) (lf 7674638256163890004000) (lf 548875)) (node (lf 2751782949) (lf 1144046255808168048) (lf 2751782949) (lf 2751782949)) (node (lf 44535388872717) (lf 9298239976024551850036) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693613) (lf 124808529166416) (lf 7315693613) (lf 7315693613))) (node (node (lf 5033385995) (lf 1294341) (lf 8560118003799113007142) (lf 5033385995)) (node (lf 26941189365777) (lf 15436333158) (lf 26941189365777) (lf 26941189365777)) (node (lf 1728659) (lf 1080981565829988428) (lf 1728659) (lf 1728659)) (node (lf 1859763) (lf 96766418878476) (lf 1859763) (lf 1859763))) (node (node (lf 12013723795) (lf 1135002771930857479) (lf 114355518177342) (lf 12013723795)) (node (lf 8120639541) (lf 16107044908) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701911) (lf 139654620758136) (lf 69825498701911) (lf 69825498701911)) (node (lf 139104597410012) (lf 107761669537806) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 6241394709) (lf 1035941173053407310) (lf 6241394709) (lf 6241394709)) (node (lf 8338874188302428700867) (lf 8412724199592309817390) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 1022408384944848918) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211569) (lf 6125012669280108625942) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597587) (lf 3506539) (lf 107762877497376) (lf 1597587)) (node (lf 15637749925) (lf 139648580960300) (lf 15637749925) (lf 15637749925)) (node (lf 100949364644900102929465414) (lf 8265069188806141919290) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735119) (lf 7674485122781442850828) (lf 8523735119) (lf 8523735119))) (node (node (lf 9664831620) (lf 98964972404780) (lf 101166881374256) (lf 9664831620)) (node (lf 434227) (lf 1117019162029260902) (lf 434227) (lf 434227)) (node (lf 119311441649815) (lf 123159127523406) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135043461982748852) (lf 1044912086343729164) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 711652314142883974) (lf 1026919680013271092) (lf 120959567364166) (lf 711652314142883974)) (node (lf 94905178115550791936065562) (lf 1135039055815114796) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 106389051217826615441096736) (lf 9298240000213807661152) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 17114775790) (lf 7674539170375017906196) (lf 17114775790) (lf 17114775790))) (node (node (lf 720663361889681550) (lf 15301910628) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 98531217821735768226848774) (lf 102266661453876) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608659657) (lf 1022418281220735008) (lf 128108608659657) (lf 128108608659657)) (node (lf 3309881) (lf 7674674279463350894614) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1237127) (lf 3408249) (lf 6789194542823244169252) (lf 1237127)) (node (lf 33538393350181) (lf 1035926880945750068) (lf 33538393350181) (lf 33538393350181)) (node (lf 53331750412365) (lf 9371909862027747311674) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510992432) (lf 6124994649384040972300) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7600842271574581174406) (lf 123154362794028) (lf 882806686598283320) (lf 7600842271574581174406)) (node (lf 93091568025198314593337364) (lf 837768490630152236) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12691792317210438467608) (lf 9371981930616901648462) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17114783959) (lf 8559955861018387841038) (lf 17114783959) (lf 17114783959))) (node (node (lf 10268893333) (lf 12482723845) (lf 10268893333) (lf 10268893333)) (node (lf 4094074925) (lf 102266258800686) (lf 4094074925) (lf 4094074925)) (node (lf 811075) (lf 9372081028500401651824) (lf 811075) (lf 811075)) (node (lf 3244303) (lf 7231871355800711905300) (lf 3244303) (lf 3244303))) (node (node (lf 1008894837821472912) (lf 17046741118) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5436416071) (lf 1144013269854945332) (lf 5436416071) (lf 5436416071)) (node (lf 8855486620552901755048) (lf 1044959919126413348) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3260743) (lf 127553416003606) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1253511) (lf 3408255) (lf 1044925280483262500) (lf 1253511)) (node (lf 34637770711055) (lf 125354929586252) (lf 34637770711055) (lf 34637770711055)) (node (lf 132505178595473) (lf 1026933971449659468) (lf 132505178595473) (lf 132505178595473)) (node (lf 958547) (lf 7674566187574735667212) (lf 958547) (lf 958547))) (node (node (lf 14026940559) (lf 810743599498428462) (lf 1044938474622795836) (lf 14026940559)) (node (lf 9002857885867424759972) (lf 1144016568389681196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1117015867454455960) (lf 136354475212896) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1121531563521933496) (lf 6936723447322287325198) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12550660251) (lf 1089612) (lf 12550660251) (lf 12550660251)) (node (lf 12416589985) (lf 9150512897748741242926) (lf 12416589985) (lf 12416589985)) (node (lf 9003074085041039229092) (lf 1022413881966198798) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293473) (lf 81370169196564) (lf 3293473) (lf 3293473))) (node (node (lf 810740302977712260) (lf 1117018060839911524) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14564335817) (lf 139650057355316) (lf 14564335817) (lf 14564335817)) (node (lf 1941707) (lf 124806918291512) (lf 1941707) (lf 1941707)) (node (lf 3424599) (lf 846761398649716762) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138821) (lf 3359079) (lf 101165807632416) (lf 1138821)) (node (lf 3288670245) (lf 1144052852743716988) (lf 3288670245) (lf 3288670245)) (node (lf 100344237589254090412032012) (lf 9372080995515052818484) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175177957) (lf 1022438076188426328) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624254603) (lf 117658348077063) (lf 882796790993633318) (lf 13624254603)) (node (lf 11215841098488869093392) (lf 17046945918) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106587159) (lf 1144037459110920268) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389599349) (lf 101164465455116) (lf 8389599349) (lf 8389599349))) (node (node (lf 1220629) (lf 837768495663366196) (lf 770110) (lf 1220629)) (node (lf 12416622745) (lf 1008923970718318636) (lf 12416622745) (lf 12416622745)) (node (lf 1843297) (lf 9371972927815693402198) (lf 1843297) (lf 1843297)) (node (lf 2089087) (lf 118756785979406) (lf 2089087) (lf 2089087))) (node (node (lf 4093812749) (lf 1117005966346223694) (lf 4093812749) (lf 4093812749)) (node (lf 11953940559313576148996) (lf 8486529190285791756334) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908841) (lf 1022431474689376278) (lf 1908841) (lf 1908841)) (node (lf 3375413) (lf 6789122477532624715798) (lf 3375413) (lf 3375413)))) (node (node (node (lf 172037) (lf 3441009) (lf 114359947362336) (lf 172037)) (node (lf 8560118009301034123428) (lf 927837191353778222) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912858300615) (lf 117660227125306) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114734831) (lf 5903624713299868942348) (lf 17114734831) (lf 17114734831))) (node (node (lf 81605370723237347941498886) (lf 102263641554988) (lf 936845484885524528) (lf 81605370723237347941498886)) (node (lf 12148170915) (lf 1135043456143425656) (lf 12148170915) (lf 12148170915)) (node (lf 1108004270019068102) (lf 136353267253326) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8121147479) (lf 108861046964236) (lf 8121147479) (lf 8121147479))) (node (node (lf 963857191810515078) (lf 1080962874132037637) (lf 8560262142076933308496) (lf 963857191810515078)) (node (lf 103366643826858) (lf 1144052852273938476) (lf 103366643826858) (lf 103366643826858)) (node (lf 123709890961617) (lf 9371981942711529554020) (lf 123709890961617) (lf 123709890961617)) (node (lf 3514795) (lf 84672327663636) (lf 3514795) (lf 3514795))) (node (node (lf 87421510402190) (lf 16107044869) (lf 87421510402190) (lf 87421510402190)) (node (lf 127008023060679) (lf 9150422829054728552500) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404841) (lf 1022431475360464928) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473723) (lf 103364159832086) (lf 3473723) (lf 3473723)))) (node (node (node (lf 204807) (lf 3506553) (lf 96768029491236) (lf 204807)) (node (lf 90671650296583557193433100) (lf 102265185206330) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 62128917192781) (lf 9371954898024021098554) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192074417) (lf 5903651734897633214476) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2214731791) (lf 126452897726508) (lf 1044936275599540280) (lf 2214731791)) (node (lf 103915996995749) (lf 963869282075574316) (lf 103915996995749) (lf 103915996995749)) (node (lf 123709622509769) (lf 9372062995410194464846) (lf 123709622509769) (lf 123709622509769)) (node (lf 66527500640313) (lf 82472901722126) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805780629) (lf 1008908580172857402) (lf 10805780629) (lf 10805780629)) (node (lf 12685107381) (lf 8855274920576303972398) (lf 12685107381) (lf 12685107381)) (node (lf 1859747) (lf 1022401787203895308) (lf 1859747) (lf 1859747)) (node (lf 3277077) (lf 96766955749396) (lf 3277077) (lf 3277077))) (node (node (lf 11476967587) (lf 1026938371845161046) (lf 11476967587) (lf 11476967587)) (node (lf 5973286981) (lf 8486430114392524308532) (lf 5973286981) (lf 5973286981)) (node (lf 909421) (lf 1022425978204897318) (lf 909421) (lf 909421)) (node (lf 3391821) (lf 7674566195271317061658) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1253509) (lf 3539327) (lf 114360215797796) (lf 1253509)) (node (lf 97318524510351) (lf 138549069316172) (lf 97318524510351) (lf 97318524510351)) (node (lf 1008921229322158224) (lf 1135020364117164108) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 974899) (lf 6125057699778824273932) (lf 974899) (lf 974899))) (node (node (lf 11879587985) (lf 11677319173) (lf 936852082894962748) (lf 11879587985)) (node (lf 9002857885867424645268) (lf 123151745384492) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14765670554) (lf 131956697071716) (lf 14765670554) (lf 14765670554)) (node (lf 1121530463204868280) (lf 91268994875406) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 2214813717) (lf 131950321729612) (lf 2214813717) (lf 2214813717)) (node (lf 12617908384) (lf 123156980039726) (lf 12617908384) (lf 12617908384)) (node (lf 1892455) (lf 1022431474152505358) (lf 1892455) (lf 1892455)) (node (lf 3375405) (lf 7674728321559367811092) (lf 3375405) (lf 3375405))) (node (node (lf 1026919682362613892) (lf 1144039658604183652) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5302231115) (lf 8412724202890844700724) (lf 5302231115) (lf 5302231115)) (node (lf 1958059) (lf 1022424880169648188) (lf 1958059) (lf 1958059)) (node (lf 3342681) (lf 108861986488346) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1138823) (lf 3539303) (lf 103364830920736) (lf 1138823)) (node (lf 7046832169) (lf 10603823148) (lf 7046832169) (lf 7046832169)) (node (lf 100344827939109294114897932) (lf 1008908577555447866) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 15235514460) (lf 1957999) (lf 1957999))) (node (node (lf 11476885643) (lf 131951999451141) (lf 11140579366) (lf 11476885643)) (node (lf 132503030849705) (lf 1080981568917209174) (lf 132503030849705) (lf 132503030849705)) (node (lf 48934106488855) (lf 1117019159478976588) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566517) (lf 846753702068322316) (lf 8389566517) (lf 8389566517))) (node (node (lf 810731505810817156) (lf 927840484519739397) (lf 114362363281476) (lf 810731505810817156)) (node (lf 16711622825) (lf 1144031961552699436) (lf 16711622825) (lf 16711622825)) (node (lf 53332690018385) (lf 9298276023513268551766) (lf 53332690018385) (lf 53332690018385)) (node (lf 14093884496544902529086) (lf 5903633724897170210836) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10478164998020239933452) (lf 14362001413) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 125357547602052) (lf 9371981913024715604014) (lf 125357547602052) (lf 125357547602052)) (node (lf 66528037642341) (lf 10067140630) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522869) (lf 738672806421889046) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1220741) (lf 3539313) (lf 10738188320) (lf 1220741)) (node (lf 3959808043) (lf 1035923582410866734) (lf 3959808043) (lf 3959808043)) (node (lf 131405532684431) (lf 131953878499386) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911055) (lf 666609714825691148) (lf 16040911055) (lf 16040911055))) (node (node (lf 113811198713999) (lf 9060319276) (lf 108863462883376) (lf 113811198713999)) (node (lf 837768498751226002) (lf 95662612267052) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1108004270018969750) (lf 9150548944137946316878) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1040503) (lf 118756651761676) (lf 1040503) (lf 1040503))) (node (node (lf 3825410071) (lf 1135006071204577332) (lf 127557308317776) (lf 3825410071)) (node (lf 102816283967642) (lf 98967723868206) (lf 102816283967642) (lf 102816283967642)) (node (lf 123709823844560) (lf 9372063007504822370404) (lf 123709823844560) (lf 123709823844560)) (node (lf 3211529) (lf 7674566191972782178324) (lf 3211529) (lf 3211529))) (node (node (lf 1297089471455625232) (lf 16644087928) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 127008023109831) (lf 12080218164) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789388489) (lf 1044959918857977888) (lf 132506789388489) (lf 132506789388489)) (node (lf 3547567) (lf 107762206408726) (lf 3547567) (lf 3547567)))) (node (node (node (lf 335877) (lf 3391869) (lf 846766894060372004) (lf 335877)) (node (lf 90673421238059478307602444) (lf 1080966175754420282) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 101553310987325458780586000) (lf 9298239979323086733370) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132506789224625) (lf 7674539165976971395084) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3288473613) (lf 136348502523948) (lf 118759604551736) (lf 3288473613)) (node (lf 103916265447573) (lf 102259682132012) (lf 103916265447573) (lf 103916265447573)) (node (lf 136903762043033) (lf 126458199326806) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905775456473) (lf 6493974567954688507918) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14563942553) (lf 1080966172666970117) (lf 14563942553) (lf 14563942553)) (node (lf 138551150198964) (lf 11677564974) (lf 138551150198964) (lf 138551150198964)) (node (lf 107598678076773038304280612) (lf 1022420478901846028) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227927) (lf 846758097967349780) (lf 3227927) (lf 3227927))) (node (node (lf 12013887651) (lf 1144031962157006934) (lf 12013887651) (lf 12013887651)) (node (lf 7047159881) (lf 9371873829932193398836) (lf 7047159881) (lf 7047159881)) (node (lf 909411) (lf 15235072038) (lf 909411) (lf 909411)) (node (lf 3408207) (lf 747682204699901978) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1384593) (lf 136348368306183) (lf 6936768496512700645414) (lf 1384593)) (node (lf 792729753094504590) (lf 1035941174596911182) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1080987069898621072) (lf 15301640268) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2023669) (lf 7674584201973245181964) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 1008901983103090734) (lf 990895278423507004) (lf 1204243)) (node (lf 4228325399) (lf 139646433067052) (lf 4228325399) (lf 4228325399)) (node (lf 1810525) (lf 131956831289446) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 828740400922951694) (lf 2072701) (lf 2072701))) (node (node (lf 1812111373) (lf 13825064965) (lf 1812111373) (lf 1812111373)) (node (lf 4765294659) (lf 136351119769646) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563297027211302) (lf 1022405086275698708) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3506477) (lf 108861583835156) (lf 3506477) (lf 3506477))) (node (node (lf 127004935774371) (lf 1135033558861054054) (lf 127004935774371) (lf 127004935774371)) (node (lf 1695947) (lf 8855464075059188760628) (lf 1695947) (lf 1695947)) (node (lf 1071986468854513834) (lf 12617277500) (lf 1071986468854513834) (lf 1071986468854513834)) (node (lf 3318163) (lf 120956614574106) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155655) (lf 3514795) (lf 90170691190816) (lf 155655)) (node (lf 1035923583082487942) (lf 1135039056419192944) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 51132458688581) (lf 9298194940028278063156) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584194605) (lf 124807858077766) (lf 7584194605) (lf 7584194605))) (node (node (lf 7379454317793767374980) (lf 102265185689658) (lf 6936804525309719674918) (lf 7379454317793767374980)) (node (lf 1071952929991475342) (lf 14362591318) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430134467) (lf 17046683724) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 91268860657676) (lf 2023635) (lf 2023635))) (node (node (lf 12013707411) (lf 1116988374025961518) (lf 13153894462) (lf 12013707411)) (node (lf 11437512781245633052694) (lf 15033172012) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 16980386013) (lf 138554572243056) (lf 16980386013) (lf 16980386013)) (node (lf 114852565098911132447113276) (lf 78071634313230) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6241624091) (lf 1026933971449659397) (lf 6241624091) (lf 6241624091)) (node (lf 14161584323) (lf 9150548926545760272430) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 124804502634516) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457327) (lf 120956211920916) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335435) (lf 3359083) (lf 87967238963232) (lf 1335435)) (node (lf 15637749927) (lf 126454441230380) (lf 15637749927) (lf 15637749927)) (node (lf 52232104534087) (lf 1144016568389828666) (lf 52232104534087) (lf 52232104534087)) (node (lf 8523735143) (lf 6124958620587021942796) (lf 8523735143) (lf 8523735143))) (node (node (lf 81000834017446539126980612) (lf 95666437472300) (lf 828759092620623920) (lf 81000834017446539126980612)) (node (lf 16174686353) (lf 1144037461258649696) (lf 16174686353) (lf 16174686353)) (node (lf 119311441748167) (lf 1144050653250650188) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549861) (lf 972854491232059404) (lf 16980549861) (lf 16980549861))) (node (node (lf 118207768879251) (lf 1008905279020367877) (lf 114362497499206) (lf 118207768879251)) (node (lf 94905178124558541550665770) (lf 1117019159478976556) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555735073) (lf 9371972933313251541088) (lf 53332555735073) (lf 53332555735073)) (node (lf 17114775790) (lf 6789095454835348815892) (lf 17114775790) (lf 17114775790))) (node (node (lf 88521357582479) (lf 15033475168) (lf 88521357582479) (lf 88521357582479)) (node (lf 98530627489893313900199942) (lf 9372080992216517935150) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751488355205353373736) (lf 15234973722) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3178809) (lf 91269531746326) (lf 3178809) (lf 3178809)))) (node (node (node (lf 319495) (lf 3539315) (lf 7969741127546529169444) (lf 319495)) (node (lf 12550758539) (lf 837768497341087796) (lf 12550758539) (lf 12550758539)) (node (lf 1071971074416623758) (lf 8855401027962940342330) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1974385) (lf 8559955859918876213260) (lf 1974385) (lf 1974385))) (node (node (lf 6420178585566483398790) (lf 1105964) (lf 127555160834096) (lf 6420178585566483398790)) (node (lf 33538661720085) (lf 1116988373152940076) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332287348761) (lf 9371954909019137376334) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712130791) (lf 6124985643284297842702) (lf 16712130791) (lf 16712130791))) (node (node (lf 3825475609) (lf 102263507484730) (lf 14764720220) (lf 3825475609)) (node (lf 4094124077) (lf 9371756733043346669614) (lf 4094124077) (lf 4094124077)) (node (lf 1013430876934635680) (lf 9372063008604333998182) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3195149) (lf 738671706910261268) (lf 3195149) (lf 3195149))) (node (node (lf 15100813471) (lf 16912449543) (lf 15100813471) (lf 15100813471)) (node (lf 8486466157489704943750) (lf 1080962874132234292) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803241) (lf 1022420480512458788) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162439) (lf 118757322850326) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79791760605869320014184452) (lf 3539325) (lf 936838887815757860) (lf 79791760605869320014184452)) (node (lf 26941189316623) (lf 1294412) (lf 26941189316623) (lf 26941189316623)) (node (lf 132505178595529) (lf 13825065036) (lf 132505178595529) (lf 132505178595529)) (node (lf 1085497268139327664) (lf 6789122472035066576908) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 9731956877) (lf 139647037456428) (lf 936852081955291196) (lf 9731956877)) (node (lf 103915996881045) (lf 1080966172666970156) (lf 103915996881045) (lf 103915996881045)) (node (lf 1117015867454570648) (lf 125359358771296) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136905641107641) (lf 7674584203072756809742) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10671579283) (lf 1144016568860000314) (lf 10671579283) (lf 10671579283)) (node (lf 12685090993) (lf 1144009971320061998) (lf 12685090993) (lf 12685090993)) (node (lf 134705812644037) (lf 1044959917515800588) (lf 134705812644037) (lf 134705812644037)) (node (lf 3178785) (lf 891794094777942036) (lf 3178785) (lf 3178785))) (node (node (lf 99517145063587) (lf 1144037459715145824) (lf 99517145063587) (lf 99517145063587)) (node (lf 14027399365) (lf 131953475846196) (lf 14027399365) (lf 14027399365)) (node (lf 109412288176133264657432618) (lf 1022435874480783408) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3244369) (lf 101165404979226) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548883) (lf 3457381) (lf 96767761055776) (lf 548883)) (node (lf 3288670247) (lf 1135043454465704056) (lf 3288670247) (lf 3288670247)) (node (lf 51132727140365) (lf 9372026952319524274228) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389501005) (lf 1044959922079203408) (lf 8389501005) (lf 8389501005))) (node (node (lf 9597722763) (lf 1294469) (lf 101166210285606) (lf 9597722763)) (node (lf 62125695688749) (lf 16107421808) (lf 62125695688749) (lf 62125695688749)) (node (lf 1761367) (lf 1117010363385823308) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 828739301411323916) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 1135002772669693998) (lf 13959299134) (lf 14161207443)) (node (lf 66524279119913) (lf 16643981356) (lf 66524279119913) (lf 66524279119913)) (node (lf 69825498701903) (lf 139654889193596) (lf 69825498701903) (lf 69825498701903)) (node (lf 139104597409980) (lf 108861181181966) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 4093911053) (lf 1080977169192976462) (lf 4093911053) (lf 4093911053)) (node (lf 1613893) (lf 8855446057362144362542) (lf 1613893) (lf 1613893)) (node (lf 8781695141208057757862) (lf 1022413882503069718) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3244337) (lf 693636810148102166) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597603) (lf 3285391) (lf 891800693458386976) (lf 1597603)) (node (lf 12416589993) (lf 810743601041932334) (lf 12416589993) (lf 12416589993)) (node (lf 100949364581849158054887438) (lf 8855364999165921312826) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523735087) (lf 639588119208902668) (lf 8523735087) (lf 8523735087))) (node (node (lf 1171471) (lf 98965106622508) (lf 846773491130138672) (lf 1171471)) (node (lf 3959857203) (lf 1144040759793533030) (lf 3959857203) (lf 3959857203)) (node (lf 135804250415255) (lf 125358150811726) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 9395748876) (lf 2023543) (lf 2023543))) (node (node (lf 7895918115861830975622) (lf 1026919677798285319) (lf 13288325190) (lf 7895918115861830975622)) (node (lf 94905178124557991190806554) (lf 1144046255204073516) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12986944728738600517664) (lf 9372026976508780085344) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3195139) (lf 8117261028144852451348) (lf 3195139) (lf 3195139))) (node (node (lf 87971601793174) (lf 15301640199) (lf 87971601793174) (lf 87971601793174)) (node (lf 118210990497987) (lf 7896044232040197341236) (lf 118210990497987) (lf 118210990497987)) (node (lf 128108608659625) (lf 1022420480244023328) (lf 128108608659625) (lf 128108608659625)) (node (lf 3359035) (lf 101165136543766) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1368199) (lf 3424633) (lf 792723698531827748) (lf 1368199)) (node (lf 26941055082509) (lf 1116991674238566452) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843434573) (lf 8412724206189379584058) (lf 62127843434573) (lf 62127843434573)) (node (lf 111225344864161882050265136) (lf 675616914080448524) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 7600842271574514024582) (lf 125351036813317) (lf 891813885987242040) (lf 7600842271574514024582)) (node (lf 93091568025196665124454420) (lf 98961147199532) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12691900403601495359512) (lf 9298239990318203011150) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16577781975) (lf 81373390077966) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805780631) (lf 12483338298) (lf 10805780631) (lf 10805780631)) (node (lf 68723570810925) (lf 7896044228741662457902) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876195) (lf 1022395190134030348) (lf 1876195) (lf 1876195)) (node (lf 3260687) (lf 91269397528596) (lf 3260687) (lf 3260687))) (node (node (lf 1335331) (lf 17046683655) (lf 1335331) (lf 1335331)) (node (lf 5973286983) (lf 113261777895476) (lf 5973286983) (lf 5973286983)) (node (lf 9150634525732254580904) (lf 15235055652) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3342663) (lf 6789122479731647971354) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1384583) (lf 3441023) (lf 11006361636) (lf 1384583)) (node (lf 91277957943850287122169894) (lf 126454441230412) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132506252353737) (lf 1035941170838618188) (lf 132506252353737) (lf 132506252353737)) (node (lf 958515) (lf 8117288045344570212364) (lf 958515) (lf 958515))) (node (node (lf 10805715085) (lf 837765197128482862) (lf 12616974396) (lf 10805715085)) (node (lf 9002857885867424759956) (lf 113254932774956) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832787611) (lf 138553498501216) (lf 14832787611) (lf 14832787611)) (node (lf 1121531563521802424) (lf 747675607630135310) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12550627475) (lf 1105996) (lf 12550627475) (lf 12550627475)) (node (lf 103366442483872) (lf 9298086850338686091310) (lf 103366442483872) (lf 103366442483872)) (node (lf 8707908163813707907236) (lf 1022420479036063758) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3178789) (lf 1044916484390240276) (lf 3178789) (lf 3178789))) (node (node (lf 1026913085091496068) (lf 1117018059967332359) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15638077641) (lf 9150548929844295155764) (lf 15638077641) (lf 15638077641)) (node (lf 1941675) (lf 1022435875017654328) (lf 1941675) (lf 1941675)) (node (lf 3178841) (lf 103364428267546) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1204357) (lf 3408231) (lf 846764695037116448) (lf 1204357)) (node (lf 3825541157) (lf 1144052852877934716) (lf 3825541157) (lf 3825541157)) (node (lf 100344827885064449117683724) (lf 927843783054819386) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16980517101) (lf 124809066037336) (lf 16980517101) (lf 16980517101))) (node (node (lf 10403045515) (lf 117658348478550) (lf 936839987327385638) (lf 10403045515)) (node (lf 11216124826914795094032) (lf 1008923974879150166) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 52232775721031) (lf 1035953265466703948) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121131109) (lf 846753699920838668) (lf 8121131109) (lf 8121131109))) (node (node (lf 10182836929063844724740) (lf 98961147199493) (lf 15570108478) (lf 10182836929063844724740)) (node (lf 16711622837) (lf 1080981565829988396) (lf 16711622837) (lf 16711622837)) (node (lf 53332690051161) (lf 9150621006130030886998) (lf 53332690051161) (lf 53332690051161)) (node (lf 69826975096895) (lf 120955809267726) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 6241296397) (lf 1135020364855738446) (lf 6241296397) (lf 6241296397)) (node (lf 109964384813188) (lf 9150611976940543574062) (lf 109964384813188) (lf 109964384813188)) (node (lf 62129454243941) (lf 1022435872735952918) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391797) (lf 720658407912374294) (lf 3391797) (lf 3391797)))) (node (node (node (lf 303109) (lf 3457393) (lf 118757993938976) (lf 303109)) (node (lf 1400875) (lf 11678236718) (lf 1400875) (lf 1400875)) (node (lf 131405666967751) (lf 123157785346106) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194319) (lf 6493920523659648335884) (lf 16175194319) (lf 16175194319))) (node (node (lf 9961593105863934074886) (lf 5100634117) (lf 972874282441359408) (lf 9961593105863934074886)) (node (lf 12148170899) (lf 1144050655398183032) (lf 12148170899) (lf 12148170899)) (node (lf 972895731106496662) (lf 138552290541646) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 991351) (lf 936825694615896076) (lf 991351) (lf 991351))) (node (node (lf 1253401) (lf 1080962875541815348) (lf 118761215164496) (lf 1253401)) (node (lf 103366643826842) (lf 6862999539014284247086) (lf 103366643826842) (lf 103366643826842)) (node (lf 123709890961569) (lf 9298240002412830916708) (lf 123709890961569) (lf 123709890961569)) (node (lf 3547567) (lf 6789122476433113088020) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 16107217008) (lf 1318945) (lf 1318945)) (node (lf 118211393151171) (lf 9297996781644673400884) (lf 118211393151171) (lf 118211393151171)) (node (lf 136904835915977) (lf 1022435873407041568) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506491) (lf 882787994900611094) (lf 3506491) (lf 3506491)))) (node (node (node (lf 598023) (lf 3187075) (lf 828752495550857252) (lf 598023)) (node (lf 90673421238059478307651620) (lf 927843788423544890) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 53331750395921) (lf 9150611983537613340730) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507191877809) (lf 6789095450437302304780) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288473615) (lf 131948911886341) (lf 12348538936) (lf 3288473615)) (node (lf 103915996995733) (lf 1080962874132037676) (lf 103915996995733) (lf 103915996995733)) (node (lf 136904298930391) (lf 9372081009808703979598) (lf 136904298930391) (lf 136904298930391)) (node (lf 13872496543863466164312) (lf 6125012664882062114830) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12416393365) (lf 1026922976333217797) (lf 12416393365) (lf 12416393365)) (node (lf 16980091067) (lf 9150422825756193669166) (lf 16980091067) (lf 16980091067)) (node (lf 1876069) (lf 1022405085738827788) (lf 1876069) (lf 1876069)) (node (lf 3326229) (lf 828743699457835028) (lf 3326229) (lf 3326229))) (node (node (lf 12013838499) (lf 1035945571099918422) (lf 12013838499) (lf 12013838499)) (node (lf 7047028805) (lf 8855364995867386429492) (lf 7047028805) (lf 7047028805)) (node (lf 893027) (lf 936839988602601510) (lf 893027) (lf 893027)) (node (lf 3440973) (lf 720660609083113498) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1384581) (lf 98965106622469) (lf 120957285662756) (lf 1384581)) (node (lf 97318524477583) (lf 13825720398) (lf 97318524477583) (lf 97318524477583)) (node (lf 1080978823360086160) (lf 1144027563506122828) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 811091) (lf 6936714439023520940044) (lf 811091) (lf 811091))) (node (node (lf 14027071633) (lf 11678031918) (lf 114361826410556) (lf 14027071633)) (node (lf 4228325427) (lf 126450682921004) (lf 4228325427) (lf 4228325427)) (node (lf 14765605018) (lf 136354743648356) (lf 14765605018) (lf 14765605018)) (node (lf 1024123) (lf 6936768483318561112078) (lf 1024123) (lf 1024123))) (node (node (lf 2214813709) (lf 138546787221509) (lf 2214813709) (lf 2214813709)) (node (lf 12349472928) (lf 125356003328046) (lf 12349472928) (lf 12349472928)) (node (lf 57731273252903) (lf 1022435872199081998) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391789) (lf 8560172037099036901396) (lf 3391789) (lf 3391789))) (node (node (lf 1368103) (lf 1144039658738401380) (lf 1368103) (lf 1368103)) (node (lf 5302214667) (lf 8855446060660679245876) (lf 5302214667) (lf 5302214667)) (node (lf 1859787) (lf 1022425979681292348) (lf 1859787) (lf 1859787)) (node (lf 3162463) (lf 114359544709146) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 882793492458749984) (lf 1204359)) (node (lf 7046897705) (lf 113260301500460) (lf 7046897705) (lf 7046897705)) (node (lf 1695823) (lf 1026922976333365306) (lf 1695823) (lf 1695823)) (node (lf 7584211047) (lf 127558583386206) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624369291) (lf 136350046150776) (lf 118758396592166) (lf 13624369291)) (node (lf 11879702673) (lf 1117010365936238678) (lf 11879702673) (lf 11879702673)) (node (lf 52232641470487) (lf 1135033558256894028) (lf 52232641470487) (lf 52232641470487)) (node (lf 7852564533) (lf 103363488743436) (lf 7852564533) (lf 7852564533))) (node (node (lf 98966046916740) (lf 927840484519739399) (lf 8560262135479863541828) (lf 98966046916740)) (node (lf 16711622809) (lf 1080987063388209196) (lf 16711622809) (lf 16711622809)) (node (lf 53332690018337) (lf 9372062999808240975958) (lf 53332690018337) (lf 53332690018337)) (node (lf 14093884496544902398014) (lf 6789077440436839301140) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10478164998019837231116) (lf 14362386518) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 125357748953220) (lf 9298239972726016966702) (lf 125357748953220) (lf 125357748953220)) (node (lf 66527500738633) (lf 15234940950) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408183) (lf 90170020102166) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1351813) (lf 3359091) (lf 127554087092256) (lf 1351813)) (node (lf 11745452195) (lf 1080959578684653614) (lf 11745452195) (lf 11745452195)) (node (lf 1071971074416656582) (lf 136351925076026) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16040911023) (lf 7231790286609372577804) (lf 16040911023) (lf 16040911023))) (node (node (lf 96217938911371) (lf 113254932512773) (lf 114361021104176) (lf 96217938911371)) (node (lf 1482805) (lf 11677319212) (lf 1482805) (lf 1482805)) (node (lf 1108003719927611542) (lf 9298122896727891165262) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986798679) (lf 990868890144440332) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972893719) (lf 1144013269854748677) (lf 120960775323736) (lf 5972893719)) (node (lf 1548349) (lf 7896017207143898185774) (lf 1548349) (lf 1548349)) (node (lf 1013430876934635680) (lf 9372081021903331885156) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3227913) (lf 8117288049742616723476) (lf 3227913) (lf 3227913))) (node (node (lf 10805829785) (lf 16643981319) (lf 10805829785) (lf 10805829785)) (node (lf 7896134315035445444742) (lf 963869282075770932) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789388457) (lf 15235022880) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195205) (lf 891795195900248086) (lf 3195205) (lf 3195205)))) (node (node (node (lf 598021) (lf 3416479) (lf 7674692301558441803812) (lf 598021)) (node (lf 1433647) (lf 1116994972773449786) (lf 1433647) (lf 1433647)) (node (lf 101553901283135817486237712) (lf 9372026955618059157562) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1085498367919587536) (lf 8117261023746805940236) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5435957261) (lf 138546786959365) (lf 120958627840056) (lf 5435957261)) (node (lf 134702859493557) (lf 927843783054671916) (lf 134702859493557) (lf 134702859493557)) (node (lf 136904298930377) (lf 131955757547606) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905775456441) (lf 7674566188674247294990) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14564139161) (lf 1116994971095728186) (lf 14564139161) (lf 14564139161)) (node (lf 4228341807) (lf 963865983540887598) (lf 4228341807) (lf 4228341807)) (node (lf 107598382910851810972958756) (lf 124803965501452) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3277079) (lf 7674692292762348781588) (lf 3277079) (lf 3277079))) (node (node (lf 8338730055520019054755) (lf 1026943867054456837) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490512069) (lf 117659824472116) (lf 13490512069) (lf 13490512069)) (node (lf 909387) (lf 1022425978875985968) (lf 909387) (lf 909387)) (node (lf 3440975) (lf 91269800181786) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1646737) (lf 138547525812229) (lf 792724798043455526) (lf 1646737)) (node (lf 1071953480082866342) (lf 1080977170870698062) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1728595) (lf 15435874380) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 90169349013516) (lf 2007267) (lf 2007267))) (node (node (lf 1543675923) (lf 1026916381478387758) (lf 120958896275516) (lf 1543675923)) (node (lf 3825524759) (lf 13825065004) (lf 3825524759) (lf 3825524759)) (node (lf 68725987057741) (lf 136354877866086) (lf 68725987057741) (lf 68725987057741)) (node (lf 14020088513050675347548) (lf 8560117990604973473806) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 4093861909) (lf 13825515598) (lf 4093861909) (lf 4093861909)) (node (lf 5570601027) (lf 138550143057966) (lf 5570601027) (lf 5570601027)) (node (lf 131407277777095) (lf 1022407285298987028) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522861) (lf 936830092662407188) (lf 3522861) (lf 3522861))) (node (node (lf 127005338427555) (lf 1135033558995271782) (lf 127005338427555) (lf 127005338427555)) (node (lf 13893197963) (lf 9150611980239078457396) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 15235252284) (lf 1941613) (lf 1941613)) (node (lf 3375457) (lf 10335535130) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 548871) (lf 3375461) (lf 747685503234785312) (lf 548871)) (node (lf 1035923583015338118) (lf 1144046255204073477) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 9371981916323250487348) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389501029) (lf 15235334214) (lf 8389501029) (lf 8389501029))) (node (node (lf 1006739467) (lf 10604306508) (lf 828753595062485030) (lf 1006739467)) (node (lf 1450033) (lf 15033679968) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 1008923970718318668) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 792710504392294412) (lf 2023603) (lf 2023603))) (node (node (lf 14161191059) (lf 1116988374160179246) (lf 108857959956542) (lf 14161191059)) (node (lf 11437512784544167936022) (lf 15301640236) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 16913268957) (lf 139654083887216) (lf 16913268957) (lf 16913268957)) (node (lf 139104664395965) (lf 1044913185855356942) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2214764557) (lf 1026933973664432206) (lf 2214764557) (lf 2214764557)) (node (lf 13624729795) (lf 9298122879135705120814) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 15234924564) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522863) (lf 9932881940) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1597579) (lf 3391851) (lf 1044923081460006944) (lf 1597579)) (node (lf 11879653541) (lf 136350046027820) (lf 11879653541) (lf 11879653541)) (node (lf 43435743043599) (lf 113262180548666) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449927759) (lf 6493893502061884063756) (lf 7449927759) (lf 7449927759))) (node (node (lf 79174300680324) (lf 95666571690028) (lf 7674674293757002055728) (lf 79174300680324)) (node (lf 1080961229026295952) (lf 1035953269224816740) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 119311441748119) (lf 1144052852273938508) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549813) (lf 990868890009976844) (lf 16980549813) (lf 16980549813))) (node (node (lf 118208171548823) (lf 1008905281637974068) (lf 972886377472131142) (lf 118208171548823)) (node (lf 94905178124558541550665754) (lf 1135033558256893996) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332287299617) (lf 8855473106447699329120) (lf 53332287299617) (lf 53332287299617)) (node (lf 2089206) (lf 6936669407425293664276) (lf 2089206) (lf 2089206))) (node (node (lf 87421577519247) (lf 15033171975) (lf 87421577519247) (lf 87421577519247)) (node (lf 98531217785703672605851654) (lf 837768491838160948) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404901) (lf 1022408385615937568) (lf 132506789404901) (lf 132506789404901)) (node (lf 3227961) (lf 96767089967126) (lf 3227961) (lf 3227961)))) (node (node (node (lf 581639) (lf 3252619) (lf 8560036937906308562980) (lf 581639)) (node (lf 837765199679471754) (lf 927840489888661556) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1071970524325265550) (lf 9150548933142830039098) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 62129454063665) (lf 81373255860236) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7600770206283894702214) (lf 117656804573228) (lf 846777889176649784) (lf 7600770206283894702214)) (node (lf 64324987297813) (lf 1135002771930857516) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526426882073) (lf 9150611994532729618510) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130775) (lf 666610814337318926) (lf 16712130775) (lf 16712130775))) (node (node (lf 5972959257) (lf 927843786745823290) (lf 127558113624156) (lf 5972959257)) (node (lf 68723570860077) (lf 837765193303277614) (lf 68723570860077) (lf 68723570860077)) (node (lf 827491) (lf 9372081023002843512934) (lf 827491) (lf 827491)) (node (lf 3162383) (lf 90169885884436) (lf 3162383) (lf 3162383))) (node (node (lf 15100813465) (lf 16912539772) (lf 15100813465) (lf 15100813465)) (node (lf 1646665) (lf 1116991671688069172) (lf 1646665) (lf 1646665)) (node (lf 9150666052579048063176) (lf 1022424878559035428) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3211591) (lf 120956346138646) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1106053) (lf 3359103) (lf 972867685371592740) (lf 1106053)) (node (lf 34637904994319) (lf 117658348077132) (lf 34637904994319) (lf 34637904994319)) (node (lf 132506252353743) (lf 963883575726948428) (lf 132506252353743) (lf 132506252353743)) (node (lf 974965) (lf 6936696424625011425292) (lf 974965) (lf 974965))) (node (node (lf 10805715087) (lf 810743593928343557) (lf 972880879511126076) (lf 10805715087)) (node (lf 134702322458773) (lf 1116994970222805036) (lf 134702322458773) (lf 134702322458773)) (node (lf 1117012018962432152) (lf 126458870415456) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136904835801273) (lf 8560027918612425900046) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 102815008776331) (lf 1144016568994218042) (lf 102815008776331) (lf 102815008776331)) (node (lf 12685090977) (lf 113261375242286) (lf 12685090977) (lf 12685090977)) (node (lf 128108474179749) (lf 15234859020) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244321) (lf 936830091722735636) (lf 3244321) (lf 3244321))) (node (node (lf 125905424130211) (lf 1035953267547095140) (lf 125905424130211) (lf 125905424130211)) (node (lf 14564270277) (lf 136351522422836) (lf 14564270277) (lf 14564270277)) (node (lf 1958125) (lf 15235153968) (lf 1958125) (lf 1958125)) (node (lf 3260753) (lf 846761396502233114) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548899) (lf 3506533) (lf 828750296527601696) (lf 548899)) (node (lf 3825541159) (lf 1135043454599921784) (lf 3825541159) (lf 3825541159)) (node (lf 51132458639373) (lf 9298276004821570879540) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389500973) (lf 13959454800) (lf 8389500973) (lf 8389500973))) (node (node (lf 10403029131) (lf 1294471) (lf 846767993571999782) (lf 10403029131)) (node (lf 62125695672361) (lf 16644292728) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232775721043) (lf 1135024762163740748) (lf 52232775721043) (lf 52232775721043)) (node (lf 1108019663920054450) (lf 7674674273965792755724) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12013756563) (lf 1144009971790233646) (lf 14496235582) (lf 12013756563)) (node (lf 11511308765289616048152) (lf 16912449580) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 69825364418639) (lf 9298167937122211463254) (lf 69825364418639) (lf 69825364418639)) (node (lf 139104597278908) (lf 114358739402766) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 6241394701) (lf 1080977169327194190) (lf 6241394701) (lf 6241394701)) (node (lf 55530505183301) (lf 9298167915131978907694) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076843046387410583718) (lf 1022418280549646358) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260721) (lf 84672461881366) (lf 3260721) (lf 3260721)))) (node (node (node (lf 7158066364012550996100) (lf 3375473) (lf 108862389141536) (lf 7158066364012550996100)) (node (lf 15637815465) (lf 837765198806204462) (lf 15637815465) (lf 15637815465)) (node (lf 100949364644900102929465358) (lf 9150512904345811009594) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 78074720927756) (lf 7449731119) (lf 7449731119))) (node (node (lf 9961448974183116652550) (lf 102258474057733) (lf 846773493277622320) (lf 9961448974183116652550)) (node (lf 483379) (lf 1135039058096914544) (lf 483379) (lf 483379)) (node (lf 118211661586583) (lf 126457662455886) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523817079) (lf 107761535320076) (lf 8523817079) (lf 8523817079))) (node (node (lf 963853893275631750) (lf 1035926879268028468) (lf 127556637229126) (lf 963853893275631750)) (node (lf 103916399648923) (lf 1135043453861691436) (lf 103916399648923) (lf 103916399648923)) (node (lf 12986944728738600452128) (lf 9372081019704308629600) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3416479) (lf 693635712783958036) (lf 3416479) (lf 3416479))) (node (node (lf 87971601793166) (lf 15435874309) (lf 87971601793166) (lf 87971601793166)) (node (lf 118211393167559) (lf 8412553066105004310580) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803303) (lf 124805307678752) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391803) (lf 846759197478977558) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1630343) (lf 3449251) (lf 7674638258362913259556) (lf 1630343)) (node (lf 33538393350157) (lf 1135006072748081204) (lf 33538393350157) (lf 33538393350157)) (node (lf 62128917192783) (lf 8855446063959214129210) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510795824) (lf 675616916227932172) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1187857) (lf 125353251864620) (lf 936849882932035640) (lf 1187857)) (node (lf 103916265447603) (lf 927840484519739436) (lf 103916265447603) (lf 103916265447603)) (node (lf 103972048137830297584074776) (lf 9372026966613175435342) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1144050661371723990) (lf 7305586271203111387150) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 12416393367) (lf 12483354682) (lf 12416393367) (lf 12416393367)) (node (lf 8389107765) (lf 8264979110216524578862) (lf 8389107765) (lf 8389107765)) (node (lf 1892579) (lf 1022398488668962828) (lf 1892579) (lf 1892579)) (node (lf 3326223) (lf 792714902438805524) (lf 3326223) (lf 3326223))) (node (node (lf 2885984291) (lf 17046757502) (lf 2885984291) (lf 2885984291)) (node (lf 7047028807) (lf 7896134304032744914996) (lf 7047028807) (lf 7047028807)) (node (lf 9150666052579047833768) (lf 1022418281623388198) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3342667) (lf 6936696432321592819738) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1646727) (lf 3473791) (lf 7674728330355460833316) (lf 1646727)) (node (lf 91277957943849737030778894) (lf 131951999451212) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132506252353681) (lf 1080977167783411788) (lf 132506252353681) (lf 132506252353681)) (node (lf 974947) (lf 720652912501719052) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 837765197262700590) (lf 107764756545596) (lf 11879456909)) (node (lf 9002839869819446395028) (lf 622636) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832722075) (lf 139653010145376) (lf 14832722075) (lf 14832722075)) (node (lf 9187586568371679461560) (lf 7674593210272011567118) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12550627467) (lf 125351037075461) (lf 12550627467) (lf 12550627467)) (node (lf 12617973936) (lf 9371873826633658515502) (lf 12617973936) (lf 12617973936)) (node (lf 9003056068993060733092) (lf 1022425976594284558) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195173) (lf 9932619796) (lf 3195173) (lf 3195173))) (node (node (lf 8412526037914533249156) (lf 1135032459349426276) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638143177) (lf 9298122882434240004148) (lf 15638143177) (lf 15638143177)) (node (lf 1958115) (lf 15235219512) (lf 1958115) (lf 1958115)) (node (lf 3227993) (lf 990876586591371290) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1335429) (lf 3424615) (lf 8117414157129253093408) (lf 1335429)) (node (lf 7046766629) (lf 98966650126380) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939109294114947084) (lf 12482871354) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980484325) (lf 1044959922616074328) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476787339) (lf 125354929872996) (lf 91265773846566) (lf 11476787339)) (node (lf 11216124826914660876304) (lf 1026938373388664918) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 65427317923927) (lf 1117018059967332428) (lf 65427317923927) (lf 65427317923927)) (node (lf 8121131061) (lf 7674692288364302270476) (lf 8121131061) (lf 8121131061))) (node (node (lf 810731505810817156) (lf 98964972601396) (lf 7969930296323065118788) (lf 810731505810817156)) (node (lf 136901614280873) (lf 1117010363385823276) (lf 136901614280873) (lf 136901614280873)) (node (lf 53332690051153) (lf 9298194958719975735382) (lf 53332690051153) (lf 53332690051153)) (node (lf 69826438225983) (lf 9530228750) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6241624085) (lf 1144027563976278094) (lf 6241624085) (lf 6241624085)) (node (lf 1026930679425286276) (lf 9371972905825460846638) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500755045) (lf 1022438071759241238) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424565) (lf 87970996813846) (lf 3424565) (lf 3424565)))) (node (node (node (lf 565253) (lf 3482023) (lf 990879885260718112) (lf 565253)) (node (lf 3154485291) (lf 963865988372807726) (lf 3154485291) (lf 3154485291)) (node (lf 114912858267791) (lf 125356808634426) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194287) (lf 6789068428839538032652) (lf 16175194287) (lf 16175194287))) (node (node (lf 96217938927759) (lf 8926101548) (lf 11811668016) (lf 96217938927759)) (node (lf 12550824099) (lf 1144052854421438588) (lf 12550824099) (lf 12550824099)) (node (lf 1108004270019068054) (lf 139651802185806) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8523800679) (lf 114358605185036) (lf 8523800679) (lf 8523800679))) (node (node (lf 1677910037) (lf 1116991672560844852) (lf 120960238452816) (lf 1677910037)) (node (lf 103366643761306) (lf 810743595539005486) (lf 103366643761306) (lf 103366643761306)) (node (lf 123709890896033) (lf 9372026978707803340900) (lf 123709890896033) (lf 123709890896033)) (node (lf 3383707) (lf 6936696429023057936404) (lf 3383707) (lf 3383707))) (node (node (lf 6509830169) (lf 16107233392) (lf 6509830169) (lf 6509830169)) (node (lf 127007486173379) (lf 9371783757939645825076) (lf 127007486173379) (lf 127007486173379)) (node (lf 136904835915945) (lf 1022438072430329888) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522875) (lf 936831191234363414) (lf 3522875) (lf 3522875)))) (node (node (node (lf 139269) (lf 3219847) (lf 8560118002699601379364) (lf 139269)) (node (lf 90673421238059478307651596) (lf 12483543098) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62127843418129) (lf 9298185936127558189114) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057856689) (lf 6936669403027247153164) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5435957263) (lf 131950321729580) (lf 108863999754296) (lf 5435957263)) (node (lf 99517816152213) (lf 1135006070465789996) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622509721) (lf 123159664394326) (lf 123709622509721) (lf 123709622509721)) (node (lf 13872496543863466164280) (lf 693632412101591054) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14563877013) (lf 1026922978548154426) (lf 14563877013) (lf 14563877013)) (node (lf 139100906021045) (lf 9297996778346138517550) (lf 139100906021045) (lf 139100906021045)) (node (lf 57731139018789) (lf 1022407284762116108) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162391) (lf 828743701605318676) (lf 3162391) (lf 3162391))) (node (node (lf 11476983971) (lf 1117010364392734806) (lf 11476983971) (lf 11476983971)) (node (lf 5973352521) (lf 9150512901047276126260) (lf 5973352521) (lf 5973352521)) (node (lf 893003) (lf 1022435873809694758) (lf 893003) (lf 893003)) (node (lf 3457357) (lf 87971265249306) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1646725) (lf 1105925) (lf 127554355527716) (lf 1646725)) (node (lf 131403519221903) (lf 963883580558852174) (lf 131403519221903) (lf 131403519221903)) (node (lf 1080987069898670224) (lf 14362001484) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 811059) (lf 738667308863750156) (lf 811059) (lf 811059))) (node (node (lf 14027202705) (lf 11678048302) (lf 8117540273311982485564) (lf 14027202705)) (node (lf 3825623079) (lf 131948912148524) (lf 3825623079) (lf 3825623079)) (node (lf 120960373571738) (lf 138553766936676) (lf 120960373571738) (lf 120960373571738)) (node (lf 1040507) (lf 8560081961807954444302) (lf 1040507) (lf 1040507))) (node (node (lf 4093911067) (lf 138547391594572) (lf 4093911067) (lf 4093911067)) (node (lf 103366442483872) (lf 126455514972206) (lf 103366442483872) (lf 103366442483872)) (node (lf 108203214782563847118798918) (lf 15234875406) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440941) (lf 107762072190996) (lf 3440941) (lf 3440941))) (node (node (lf 6912598055) (lf 1080990363332509798) (lf 6912598055) (lf 6912598055)) (node (lf 12175202411205714526218) (lf 9371954894725486215220) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1859755) (lf 1022431477239513148) (lf 1859755) (lf 1859755)) (node (lf 3244383) (lf 118757591285786) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1335431) (lf 3228009) (lf 891800691847708704) (lf 1335431)) (node (lf 11342766245) (lf 1294380) (lf 11342766245) (lf 11342766245)) (node (lf 52232238784583) (lf 1080966172667117626) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523751535) (lf 1859678) (lf 8523751535) (lf 8523751535))) (node (node (lf 1155085) (lf 138549069406332) (lf 120957419880486) (lf 1155085)) (node (lf 16174686383) (lf 1135024764445753430) (lf 16174686383) (lf 16174686383)) (node (lf 47834326425623) (lf 1135039055815114828) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980582645) (lf 882782497342472204) (lf 16980582645) (lf 16980582645))) (node (node (lf 98966248267908) (lf 12080021509) (lf 120959433146436) (lf 98966248267908)) (node (lf 1116994424494424216) (lf 1135030259721961516) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332689952801) (lf 9372081014206750490710) (lf 53332689952801) (lf 53332689952801)) (node (lf 14093884496544365527102) (lf 675621312126959636) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10478164998020239884300) (lf 14362001415) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 1630279) (lf 9372026949020989390894) (lf 1630279) (lf 1630279)) (node (lf 66527500738601) (lf 1022405086678351898) (lf 66527500738601) (lf 66527500738601)) (node (lf 3424567) (lf 6936723451720333836310) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1613957) (lf 3391859) (lf 6789149506826970382372) (lf 1613957)) (node (lf 12550791339) (lf 1116988375703683118) (lf 12550791339) (lf 12550791339)) (node (lf 936862535504150670) (lf 138550948364346) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 17114718415) (lf 7674512144379207122956) (lf 17114718415) (lf 17114718415))) (node (node (lf 113810124955787) (lf 113258757996588) (lf 118759067680816) (lf 113810124955787)) (node (lf 33538930286629) (lf 963865983540641836) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777753) (lf 9371909873022863589454) (lf 1777753) (lf 1777753)) (node (lf 974951) (lf 120955675049996) (lf 974951) (lf 974951))) (node (node (lf 2214797333) (lf 1144013270325116980) (lf 1044953867785846872) (lf 2214797333)) (node (lf 33539064504365) (lf 8412526041208705155118) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709823844512) (lf 9298240003512342544486) (lf 123709823844512) (lf 123709823844512)) (node (lf 3260681) (lf 720657310548230164) (lf 3260681) (lf 3260681))) (node (node (lf 123705863954585) (lf 16644104312) (lf 123705863954585) (lf 123705863954585)) (node (lf 8486430125394151096454) (lf 1008905279020564532) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899593) (lf 1022408385884373028) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227973) (lf 108861718052886) (lf 3227973) (lf 3227973)))) (node (node (node (lf 204817) (lf 3441021) (lf 103365099356196) (lf 204817)) (node (lf 26941189349415) (lf 1135009371282964538) (lf 26941189349415) (lf 26941189349415)) (node (lf 101553901350691461298454544) (lf 9298276008120105762874) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1085498367919587504) (lf 8559982881516640485388) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3288604689) (lf 138547391594540) (lf 12348801080) (lf 3288604689)) (node (lf 101716973625493) (lf 12482723884) (lf 101716973625493) (lf 101716973625493)) (node (lf 136904298930329) (lf 136353804124246) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905775325369) (lf 720654012013346830) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7969822190145161576596) (lf 1135009369000722437) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8523341883) (lf 1026916379263598638) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076771388835266596) (lf 1022425976460066828) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293463) (lf 8117414150532183326740) (lf 3293463) (lf 3293463))) (node (node (lf 1351717) (lf 1035951068658057312) (lf 1351717) (lf 1351717)) (node (lf 14027399367) (lf 123157382692916) (lf 14027399367) (lf 14027399367)) (node (lf 909355) (lf 936845486160740400) (lf 909355) (lf 909355)) (node (lf 3457359) (lf 792718200973688858) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1384601) (lf 10604306476) (lf 7305703377987562766374) (lf 1384601)) (node (lf 8781442908838841073806) (lf 1117005967889727566) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5839151171) (lf 16107044940) (lf 5839151171) (lf 5839151171)) (node (lf 2007251) (lf 747674508118507532) (lf 2007251) (lf 2007251))) (node (node (lf 1812127763) (lf 1035923580733145134) (lf 1044938474623057980) (lf 1812127763)) (node (lf 4228177943) (lf 1117005965339246636) (lf 4228177943) (lf 4228177943)) (node (lf 6510321741) (lf 138553901154406) (lf 6510321741) (lf 6510321741)) (node (lf 14020088513050675347516) (lf 101164599672846) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6241345557) (lf 13825531982) (lf 6241345557) (lf 6241345557)) (node (lf 5033746499) (lf 139649654702126) (lf 5033746499) (lf 5033746499)) (node (lf 135805324288199) (lf 1022413882368851988) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359023) (lf 114359142055956) (lf 3359023) (lf 3359023))) (node (node (lf 783718705347707014) (lf 1144040758115811430) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1663171) (lf 9371972909123995729972) (lf 1663171) (lf 1663171)) (node (lf 7584194661) (lf 1859646) (lf 7584194661) (lf 7584194661)) (node (lf 3408225) (lf 127553684439066) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p34571 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x198296dc7850f6546be7b182c321953dd68d786788eff21a43bf4dd9841637627b8c63508ce19727a5c03b007e3d2c7b885751ee94b6643487ad06494b5e318858aa5ab141c8ba52d38d8e135437452d18c6e0a7c32f52cf8a9a4b3a40bc817109e1f72967c6a10b7215a2966d1050aae41b2965c31505dd4b2641b880c8163010405852c78ed206ea962c6250aed1cf6423873d00c94a5622f929500c94b0e405884f10bd4b060a78084a57f12ac0d852a583764a9426752bda5424a7c37652bb8fda1d5e42a8756a573137c042529f82b24a7a41fc85d107e19e23a8c8570ea14ade56c834315d54ad607e8122a567054409552b18782111a957c4df255b11bc04252ab86c62d5a954c84f0f3d4a9e34e8841909e210433c479590ba1e523f7c8470fdd1d1e42a8746a54b1fbc4238766a54749e43d947e38fc61d1642b8744a543056c94fc0f301094a761a3834311554a6e1f586e8a53303d4042479da2d61e7239fc0650e7e1fc294ad2950e794a5e3f79295908e1f92949c3650cbd27d64f989f501094a460758084a51f0574042528d854a0a8c042528b8c6e0a02944c48307120ef2943c72b0d0a13c2936c4f509e617c493652858d9218e439252838df20d7c4015255a4aa1c923f5c84f0fd54966310844d0bca4964215528182ba08b493fc0f7010949f63dd87b6a4f71e8493cc837103147ae37c835f23d52ece1af8bb2a4ef219c3d6871b8dee1c6c3398324a4eb112425d5273a33e2162938c64b050e09f2937c4f924db1a14395526b8fa649a642e87fea4cf0e8c70351ed8a9247b2932c6b70c4a1c62931c0e9018d49862fa868909ed497e1d18576a31f463c199525d8c2a1c32909c4ff0c22028c8cb515187d202128a7d14f0672454415b9212a3071c3c38886812305496e39f8064a29f17e41218245229d1e9e42387a6a4b3209c42e87da8f571fec3d552578b06173239bc7370ee549563438332a4a7187c38c52518c6e1982414c8290bc9493e3198722a497141492585eb0e21493631b827ca497141438792498cfe13c2923c6cb0e45483634682b70572483427c472f8e5e216a922c44d0c9d490e39b88590dfd490611f8336a47f08fc2fd523d8186110a91dc16f231b10048c6923a8e3f1bdc38f523b848a05bc19c523980fa02040e552378c6a197291ac62b0e3d48ce319872890071aec38e47338e66200a8edc06523b60c3a918c1090265487e35d871889cb183c90f871889c3138404084e4a45f1b2c393522d82d6457225dc2870c9d12d625d8685096948ae31686f70d760d8c38d522987fa0fe401752278dee1bf4912c73124471bdc35b86250e3548862a4857aa43f1cc4381521d844a087c2b5521b8a9e154c10052198e6e20942f252178e0a179442c8869104948563ec88050ef5484e15c921188024832907c09d02da48361ff802ea41747c443652098aa2154c01752078d72143c38c47d7906e1f5a902c16b066d480e302844d24030fcc0518416a3ff216c42e8830a3fb454c41751fb8c3e47e637b871aa3ef153435286170ad547d68148f6f030e3ab28f9c1d9040d1ebe0618787847e0a023c0c28d0c9d1cc68f08866884f15243d787b30e5e1cc43c08815105209bc2bd84270bc91cd639a87868f071e0c8f8c84f102d47be11d826ca2b7456c2f251ed874615ea8efd1df04d947ae1578324a3d317642f1864f04c210ba8f3c23b055e0cb28f2c48309e11c6637b8718a3c7112432451e190d221623c2c8370f09477e3c2883710dd47760ff863d0405476e3d4873f905a1cfa8ecc381077d0bce01e821f03a207ba174c2e90d020bca8ebc48309e5041608381050d1d47561588332a3a71a1c34684b2a3a300ec0aa8084a39f160c1f191c6a39b07440f643978a9a15441cb51c7809a471a8e5c04d0446021208bc103022d1e2e0818155022d002610980090002092c0f1878b0525472603e807b00d2471e101802d0781471602783e30109470e81e86472065029e01c80a68f171e2c3b7c8570edd46fe02691bea383087c8e050ad86d60d9c85651c1809a074410151bf8406005c04251bd809a088410247c590aa1f128ddc6c32373190439251b78c2e1a9438651b586360c7404251b387da02128d8d1b10e0a216439b87ad107a0c942f08678a36317542ec8679064a46be420884f0f6146b6080811c8fab1ddc3ea91aba2d2178c20c51a980f2138a8d3c643088d46960b28169005d468e241915f09f246861ff83bea33f21a43d6519d86c218b411d919b8dee0abc35d832d22da1c6a8ccc50d227111de8bb852888e311c403e8476a32f112c1f98416a32b1b1c3765193866e0cd48c8c5ed231f1a04386518d8d1a13e28c5c33b231317e41218245229b453427c5187889614ba8c2c0a31d5945a63089168a2cb151c34e860b22c9460e2f68332a3030ac4178517f8a9a15a28bec75b108e1d2a8bdc31505d945e61f386e8a2ef454c3fe5175890645ce1fd84f0a2e30fec27c516f8d36183c1a686fea2db21ac8b5c85d0f5d45a60518258a2cf0ab4192516583c2157a8b1c44b0a5145861f485cea2bf0fec8aec48309f1456e42e8826a2b31a4c30686fea2af0abc195515587020f743508398a2a721a4433515189ee1a3419c514f89ee4536244848b005d452e1c383c48b9314241f983a30855171e2e380830b91) (ReplayFast.packedGroup 6 0x153c2c851ad807646b2096c04b025904be025812e8267012c0994131809604c2065c0490195031602480c4818f012406340ab807202aa08dc03b023504ae025812a823f00ec08f456b8a9a15aa2b7c54d0add163e2a7858e8b1b153c2c6458b8a9e162a2c4c54f0b1107ae01e81ea83e700f40f941ef807a07ba0f8c03d03e10e5601f8394873700fc1cd4399807e0e621cec03f073945be37a916e8adb15342b645718a9a15c2441c03d11054b3e30992cea437013490d4397807e0e5a8aac03f22a9093e127824b1cf94b7e1fd85faa5b3038c1e59294a573031404b8099813217ea958c1f70b32428a934c3c10aa20e2434752438bee0914121868f244b1214243802ea3c3406c87a852721f146863128578886710cc8d0510b8132031a843c6a10b721ba283ec60b03c20952379c6f32083013c25a50238a8e1524698442f87e6112c2174d178d6e1ae468b4d0f9e12099484d4cc3998614342858cbc9987330c2878d0e8ad31a848bc85689fb33f840ba8e8a9f333d640b98fe49e0b1b1c25b867f0dd93af609384db1d793b26316862517310ff601383fd25611bce36384b50de612da75ec6c7096a12dc1ef86f387120efa378c6f10cf61bca72ecea71ed2061c8114e4387c20f9c1c549ff89ba4ae24f9c173030e39724acc151029e1bb24a3c4df0a852346468818b031e390a468cf83030e3af2441c06d003e07ba433ce691e72065481148259d8e3d9c2108f6490333df476484211ef12036782910b0842441a2bdc63508d61982212c6350b86119432e440580ee01d401e803b00e201cc4e1840525a216bc2bd8425067a3e643cfc31505d11096202829f0c6e198496885af084a1a8c18a92cb0d0e1a343cf86ec8f6f1edc3dd92e88f3f01c403a807300ee46fc3cf47ad8dea490a3cfc07100e60a7c31b828304fa0dd42fc853903961e660d184f8884b01dc03a807100e6101496885af0af646ec4e1803f259e1e7c307842512ae24ac4f389f304721a6c1af8fd8884b01c403a807325a216bc03b91bf053e18dc2bd859323760a0c13e82350bf210943cc835f10311e6634c85470c1e1bd449f89ff05561afc0f0855b260e202c434884f0f5a20f442f91570cf21c140b0847d09f613da212c6990a8e183c31b86f5122625644b2888303c21adc31282ab0186156c9838947101a21a441b8813104a219c3cc92c50af21794164842505f21c8240cc60f0dea1a6440c823911a224fc4978fd98c4a3d0a468c23903c20ab496c9306903300f483e89128f3f01dc03a807100e6101496885af0af646ec4e188ab11a222c4471869b06be489401f92cf261a233a2bdc29f0c6e08fc8df827c880b270c01f92cf0076019c00b803d00ea15ec3cf86a3062a4b2c17482a90d0e07fc19e86eb25f6164c40c930b1e9610141ae835f121d3d2e452835d1161206637a8e73080a08e419287b3106e206447a8f4b13ce209e2a488269e97151c4d888278c521afc7ec44058c1e1bd44ab88ed12b2151c34c823703ee18a435f857910262054434885d100e216441384050ab139ce46888a51162152431486bf03ee08ec96f479f938615ec01f92cf1f324c2c3cf88e91256244c49f86070d3208ec7a5479fa616270c2bd8f99007e4b3c34d8e730c1e1e7c47e895713e608dc7a5c3611e951e7e4e1857b1f3239cc98581e1208223b4487835f0f3d41068209086880b1c142f284051289421e01e907d83c241b2739d30b114a15ec739904186ba0d8c4b2503f8a62216e934885aa00307141ba4e738af639ca7ecc1f70af13e6694e8913069a22c27a5c62d1e871bd48f047378e6e1eb2739c69b0dea00fc96788a51162233c8b3860724851e0e33f84a70dd915ee2bd86a305624b2a2bdc06700ea005c0ff92fb007a00e401f92cf261615ec3c1834d11d224fc497836303ee410c1288e7e8f0700ec01e88a511c622ac468836303ee410c1628f488af7019c03a801703fe00e401e803f0af639cc35d8f4311d224ac497862d046e0d8c2a381f72126410c73f8557049a15e43c1826c9e87019c03a801703fe00ec01c803d1e8623f44f3836303ee410c8478e7f1e920934161907d06ca421a7a1c1e10f3e0d8c47a4e73807600e401e890f127e27cc4ff81e103ee410c8208f431ce622840bd81871fb240040d083671f320bec81f457b8dea00ec01c803d114a238c45588cf11a218b41b186bb0d36181c0fb90431cfe3d242bd81950e091e7e01e906c8f27151c40387930ab60b242c983090dd515ee155854710c2217c41b884f10321e7c2bd857906020e7c2c9855705863d2a987c699261b181c37fc6f50dfd4bee2a792faa6171b0c92753098f62213c3cf8302a60f151c40387730ab609542c99305850e197a981c7990ef320dc3bc5301a0be3d8416190c89b3f05ec6cf52ff807600f43519180a5fb18d423384448e031bd438051678476459a97dc5af0d8a4b5a97ccf4125ef39c40bd8fd6a5eb18d42338660a5e716bc978c6310cbd49de0f09052a3c31bfc8f09276a1c7438c87547df906e1f7a871c55721c54bbe7b68eab030e409a7e7ce571cce05ec7e74e5782e6061c72b5243a4861eb2976c4a50d1d4b2e01d803d25954bae37c823b06ba0c92974c87324454b9e11c833f23d54b9616492e3901a20dc3cc52e19016213c3bb52df8af24a8c19252dd8be6)) (q (ReplayFast.packedGroup 6 0x462a00c63b0d9a0eec2c453ff83c21a742ad53fd8a8e2102339c6730e414fee1a18834a74b1a9c38653a386aa4e8c9d2870ca7f31ac442053f781e6072a9fac6a706b21c329f9c1e105914f3e30693ce9647181c3078b22a7e32f142258bd4a4870ac492191d4a7df0c2418153ed865e1a3a9f5c6fd0e621c729f4c4d527b54e8639387290d0e4e829f3c6cd0d1d4e0631d9380a7cb1aa48bf53718d424dc29e4c69b0c1e4f229f1c6c30e4d4f8630786fca7bf0d4c39485f323a94f7636293d4a7b71b1c9ea535d8d364d729e3c2ab0d364f1a9ecc6c327a94ec615793b0a7af183c1a88254a7ab1a8c18a86eca7a7052c09553d185620ce29e7c60f15ed4f369058826a7971b342c5527b8d7e07dc413927b06014f261a68704a78f152435f8840a78b0ac419a51a18c5e46829e1c5930b154f061578349064d4dfe11f937ea77f0d3c34d8700a77b175437e53bb8d26340a9dcc74110b14ede04193b580fe13aa9d9c69326414ec61558bb0a2f71a8c8bd53af855e0c9a9d6c15102614eae9d58c0b0682316a9d5c34f06922ec29d4c22304094e9e03d807f03954e962f385ed24a94e8e33d86810e4a4e862f98332a73f4e7c1a7834b16554e7e605835115a94e762ed871890a71ccc429539b80f211ea9ccc2b105d94e5e0a6812aa72b08e49c9c2ad06554e4611c8328a71f190c2fd538d85621a3a9c5c86b0e5e1bf29c4c6070d321bf29c3c091014d4e160ac8084a6e31b149b853838ec6066a9c0c3bb08794dfe1a991d4a6fb1a3c9bdc38507294de618a86eaa6ef1eec3f247ff8ffe1ff4397915326eb1bf42e98718a6e7164c37453718b524d9e2c4858f0bce18f490e936703fd4dbe2c984bf0da94db639886fea6d718f42c4536983aa07aa9b3c1d10ad54d961c083bca62713f4990844b2626218a9b1c2250ba14d8626e85b50dd14d7e11281fea6bb0d3c38247c387221f0c032535b8c2e1a94385535987c20f8c3745357909a1b54424c813109115a62df8568a65f185c9975355812a03129a9c69f258a0fbc37653518e5e212a90bc3f3242d4d3e084934d829e04aa9a5c4690a854d2601583bea68f07248da53458462172a9a1c6950b2e1b5a9a0c281050608f4101533f8f221cea99ec15502354cee11f8332a67307843c95337812a033299ad03d206a1b4c80953338e761e4414a5331a2ce4522997c6a522fd4abe363807f09b61bc495786eca65b14143855263812a498a995c095018d4ca62f5870aa64f1b0c3915325853a0a640425323897e1bc2990c4fd263f183437e531d8d9646e22e4c44b0b914c6e1fd850509e14c6631f9246a62f130c8a0531581ea072a989c7330a51485e37a823b0692485a96cc22703e54b1634f86eaa57308bc2e552b5821204aa243c4b50966121c09552af8d42172a94fc6070e09497e26186d4a4b308ec19651e9844e07aa8f3c22f0b9d46c63618ebca34703a406551a1846e208a21fc5f1087d466e84e85752251459e86f86d32281455e1c083c09d7b18fc39147938d3a1e4a739cf4b1ce5109e31784269caf011c96c49f387e64962434c62f23d1139637a84e490bb1bd48d8485780924ae242ac06b1d790ff600d83fc909f11b495745698a9a15a2426c6bd24bd211e02791a2908b0d7c8cd45c98c4e1722421c54923411e0e3428782907b062c4f948378312395a41ac6f922cd20b602192b4905715249624829845a4a7a410c35d23cd200e37b880286531be419445598a8e15622bbc5490aed078e01a81e2872300dc1c84393806e0e4a052c0310149048e0218122822b00cc08a40af808202ba059c041016502d602080b483f301140fc481f8df2455a1d3c047074d0ea602383a8874b011c1d243ab808e0eaa38ec6f70e3915e62a485788eeb21743ba47d390ba1f4a404c85d10111d064348740902721a440947c1905a1f02402c82d10411e3e416878e8e9b20b43a647e7905a1f9a3e5c82d0f951f26423881e8f7f211c3df475b908e1d6a3ddc8470f911e8e3dd87a28f371eec3cd477d8f761df23ecc8050fb11d8e4028762904720dc414480b906e20d23fdc84f10991e5e42787968f73213c40543f78f720fda3e1c7b90f851fce3dc87f28fd31ee43f447cd8f721f323fac7fb10451e463fd87908023215c00847bd90ae1ef23e7c8550fe919e642286788e87210c33c4741907a19e22f2c82b0bc90fde3e783f680cb1d0c032473b8e82019239cc73b00c91cb639c806480231cb400852358dee48d2192c6f906490cb637c832c864f1be4193432b8df20caa37ec6f50df91c1637a87048e071bd438151598dea4562390c6f70e41156e2a3855a8abb151c2ae455f8a8e157a219c04f0865442e024910a9c87154472152b380964aca965c6a32595498e0249262a5af153c96b5289809e4a22988c6410e5147ce02691f2a3bb01348ee530d81de029a90ec54d2439476602791d88f5f190c3d75231809648c2903c62b240d473610f91cc8f1700ec3c551cf844a473a08bc03b022d4c1e07880a6a5d3023c05341ff809a07fa100c04d0401080e0268202840f013410343c1809e0f021e2c04f07890efe02783be877b013c1de43c3809e0f0a8a5c04f22950816026820483db00f40f640a9807202a20eec55303b90e2e2a8838a823b00ec08e411980760462064c0490191033602480cc8b23) (q (ReplayFast.packedGroup 6 0x267e1129256925b1b4c2ab89ec90f70e041cc4585808e3c3417084ab1e263c5c24680451de60ecc1f183df07ba470478c8f0f1e163ba428d85570727001c029805509960e4c257c7c10fe10b8602880451de6011c78691cf1e3212bc78982e10102020c098812f0052042408082031db23b342c289bd133e130c4d381c502e63b82170c4af1e26011c78680451de6473c78c82e1025e053c77f86f12a5d0b8602880471e1a00ac01483c10b0a161c35483991e1626f44d686d30aae3bfc1708ee88b0f011477987712a6116160238f0d008a3bcc2c2867b0d464554350951d1e1654a477444af808e3c340228ef3239e3c64028815107c204bc27381010d46455437286a11d9a3c2c77f82f31dd20b0c2ab892c80a3011477980471e1a35dc028815109560f84097802b292e161c1e04051808a3bcc0288223044a1bc477f8f132a5e3c62028cd77008e3c340228ef300a23b840a6887b1dfe12bc0978029292e161c10144af808a3bcc0a680471e1a35dc25884af292e076409582030342548c76c877106ce0b44781817d1d9921ee0288ee1029a011477980471e1a35dc43d91c90962525c0e0812aa39304bc8e48587292d4a961fd844290f70144770814d008a3bcc0238f0d1aee21ec101802903b212bc097487b9e26011477980471e1a012c6bb85830b0e548c78c94970da604bc43d83b3010912be25784b10d1d01460da80451de6011c7868d772a5612bc258868f03b20144101822104460dd2028c0471e1a35dc25884af0d1e12347899521008a3bcc2c195231e3201443698eff0ee20b3c1688f0303123b32028c05100a60154952552b9e26011477980471e1a54ac2c185872a4654b478c55338ece06eaa96cd77008a3bcca9695319dfe54be36989bcaa5b053c3b8812f056a0434347552b808a3bcc0238f0d22ae3c2c8e091cf1dd215bc78c95298aae26b2a93c22304055496080814b025d548e2c185870dd1548628e8f16aa3f07440f5507b84d641eaa8ec1ef05e608ac2c5551b856e090c199551982a6046a9afc59126be1622a8bc571045645faa8ac157022d544e07a80f706e5544655e8b7503c22ceaa87c0e726a9543632c86550bf5542e519850d1471542602580490365462e0b5920d02d6462a906c68d2419541e2a181c70392540c2e195058cc60dac3785503a36a02142e286f0aa031aec8fc54ff8d9a490a9d2c357274953f69b687188ccb4a34331c6650bce198a426c549109953ee34f925ca9f3053409654f78dfa53d69a886d4a9e700a40ff54f1873e112421e53578c4215242cc9356a9df053c09854ed90262162a75c86110161922a74c4712271483627c84012419539e24184b2a9cb0eec36684b2a9c748b40b585f9067553862cd86d4a9bf05ac19a54dda4fa21cc8fc54db82d645c2a6cc3fb0879535ea57855aa9ab1b544248576a9a747e42ef8324a9a31b342c454cf8b4e18c432e54cd837e135c2a154cba86a47e2a64c1c32695531e3ec880ea2f30e741f49178a98b08ac0f954c38b521bbaa60c3590e1d52fe30f860308a61922a5ec239064952ee2c982870c95528630f86af0b365282a5cc61f294352848fc54b78d0e0baaa58d4b10a062d6aa59c2b1296552d60b694b3a3020bac0aa8118a963180438183511579510ea21886ca95f202442554ada2a647e241dc77d107552ae28083490e0552a634286eea94f1a6c1a186fea94b120c34754a386be2d2aa50d1fd0c91527e41381f710361e8c183549d8b8a1014042543981ea14e40e541258052008c0929438a9370414a475499825e525e086810b0d1d52561d2874f8f9a1d3aa49c17126fe0312a48c0fd0229523e0a981188ee3053c111831e83f315d40fc83ab0f9a1dc2a46c03101ba1cb2a45c5630731522637383ef0b9a15c4a36c6e728da521e30985cca90b14cc33054838d5215c2222c7cd0ec110fe21f8444a903149c8a0547f80fe13a2a3ec0f708f551ee03c84e8a337466c8a1474981121d24a1f547987c60f0aa3bcb0d09862c0aa3ac4a11f8951ce0ad84e8a8e3191c8a4546f810601ec23c546d8dce173aa35c109256551a6a17811909d61a8c082436d86220db2a33c215006a010c09d925aa8cb08c41f786e70ba1518e21b80c88e8749e43a15461821e1a3aa2fc1d503dd517610f81fea8b712ac097545982060462a2bc6e7063d1d2605287450e91031e04680e5018d1c6e8a9919f0e35515637c945310461ecc437871aa8a719bc33b9451a3f2513e8b68324a89b089c0f75423a452508aa25c22903d9512609c943f01fe1d2c3ad8122a2a300fc8a854478ace0e72a22c483096d510e3fd86d6a883174c8fc543f811202c2a1ece031bae15d470b47f58e761fd42d2543ba6a21c02a1cd225096d50de343868d096d455e1ee9156a86b1fec436543386a250c63078702a85f055c08f542d82b6138c03e81caa8571cc4381542981da02aaa13c14d0261032e07380caa84b1d443ac54238c7617eaa10c57103be45a2a0fc0e501555076316872085971e5c165541b8d4e0d5c158870d283317b419c4c8b8896322aa0bc21724b550563498700a8270cd419b86870be61c925c6c62d1719504666e84c31a05503e34f86e88fc71f8c052540d8c1a1c0aa05c10902595026616844b183d501e2f9833aa80b077c1c68570a7d71abc9f5540380f2) (ReplayFast.packedGroup 6 0xe52aacc5392ab12136313884ca99f184ca675615844e07b29e7c601279d2c8e3008b2290871adc421482d826e20b2415c6b71055208637c8820a537035414a8789a5361e22a24c15328b121ee0749448800b010400243dd87ba21eaa99c0e52a65584e1f38396a6cb0f749b2443387be10ca8ecc3dd23b1473601e91ccac23190c0618284a9bb0d7ca6e91eaac1f08e41af8324a7174e2ca8055d7856a575ab06d36d2a01582e582861118f117662e985d928a158260b59240ac0f0fbc27555238852548ab02cc5b06ba2e72947c22d251d580e1f6865b045e1742b00c4ad025d57e60aa95f8abff03c405555fd87d6139aafdd28d0b9d57e670b955eabef190c9aa55f5834e4caa9f2c1eb27ca07b2af9c6a10ad502ce00580b284f3090413c8098abe317ac22155ef89aa12d2a23c3e9288d57b610e81490e7957ae92b8118abd303bc97455e781d24d52af2c5f30bf2111aaf1c0f125d157863c78768abbf1b1c25e55dd81d603228d9c22f2365027604e809b0bf5576e07b822f0cb60a9aaecc0f508f515f62be8435077d575e159802ea8bb0744a2e55d5870238c2ae9c0eb08e557468a6929982da00ba3cec14d25310c1e15783070f3a0c92257c4af0721573e13980e910ad57361f98410ab9747fc32755c98cfe1a143764783896a1b1c3c184b2ab8f15442a786890d0612cca3dc3df077d0a0e03e947a84f70a0c2f9827aab8b152430e9218ab6f56a4adb8a86ab8721cc38f55c1a2d64ebaadfc5af0de156f643092c90abd56ee073932aab6f1404adb55b9853e4a2a083c1530232516408384f6ab6f56a454855b5804e00ac244817109ed56b607692e8ab5356a40e295af2b5956ce30094a6ab631a4ca7e55af8a0631e2ad6c1c519d956ae6618d2e9e233c448988421224d56a627f85011905569e342867f0dd156961e8837b083e55aaad1d25b0fe2133aad0c3952afe0e0c21e559f8c2615aaa30c3bd2aa20f02088c11128c156761bd957aab37107cabd55998a2e1442acbc03707a2496aacac3e10109552e044954aab271b7c3728104ab231914238558f8a6a56360ad84eaab1711141d444af895e132aa2bc15d28ad56262c18202ab0f0f8c1e0558582ba1b9c1f784e6ab07108422e558181da029aabfc38107ba0e52abec3e709c555ee1e583a4aaf308c404255778bd6111aa05c1a1281555d604380d1016155ce2dc95718c26197aab7c3e1077955b6084812eaad712841d2556984564712451d17d287d228645188a10109559e31f8728aacb0fac29c84e8aac7040caa15561802a0074042555f820a0462aaec3cb083e116aaadc07900fa13aaaacc3eb01ea11caaabc6c70d8a0f02aaac2310b990b4608d82d105c61a3aaa9c46913fd554631d858aaa9f0b6c3c540918122024c2fd554d843e547aaa5c4210161552613280ae8fc700e4076808488bb0f4406b840b010e1f8c22e47bd87920dec1d283910f7a1f1a7b8c6930dfd0e161c2839a8877184c7b84277887210ec2fd427384e609dc2fd55478936048aaa2c093014d096e03f80810b06173a129c2530bb2096aa0bc035027a010c1ed9416aa87055c08c51a980fa46a2aa0c231045215aa4d6c0df1359512604b8273019146ce07b91b29c630f941ca4e1d811202ba70bc2e313d920de41b8e3102ee38e2404c55b101220526f4ce170a3a38726e1c0952411360606994489afb35f46e18de9058a3602a9fc0d31ae554f62cc8cf0aa73165464d4dd98a9a153c5fecbf917fa16645fd4dcbaa7237646e5544d8a9a154ca264d8382ae13aa604c14b02020462601cc09180535f6a9e8d83057e35f2a9ec2c105863712a9dc0eb011a029aa9cc217042236fa6e3c037006a371a6b0c0d901c23582a98d5311ab6061c6c15531831254c2a9bc01b00d2029aa9ac2df0ea554ce04680c8aa6306346a7552f87c213aaa96c75d024554ae32d9344aa53208c3d9832aa94317fca505523892a32a2a90c153023d547667a859519f9516e09192bb09954d66081811c98131654604533f81a2496a94dc747015d1d4e2a685530ea5349e94d8d210b36349a94dc5970b32348a92bc023014d472609c81229e1715342a78cdb0b2e3362774c6830d1212da76cce211c321b4c6f74ecd8172110a70ac54f0aa6080a702c54d0aa608ac0f74d999c3238442938dbc87330f941cc49ed82aa047a4e2c54d0a9e01bc03685ca937b03c423d49ad8e7a54ca4d3d33f0525267e0788472925b1a0c33e83ed2535248e341867d26b121e61f086e88f83143c53c475582d205949044753845207ba39fc69d0aae0b222c3ce051c2a126c6cc45858a9a153c040807f0b9515961f6865b072703dc23c42f38c3e1abc8fc42e787c6267a002c043000a3b4a170c73f099501562f385ed0501014e0a8945a80a30544255800787c2139a002c051008e3c3417084ab1e2616140028f0b22aa21ec35485650b0e3c62002c2e71d9a16140238f0d05c212ac7898f17091a01440228ef310f200144918007072615541798ee90aae0b0c78c8eff0dc61dc2003c04b0a3a146c7708f0f029a03d404291cb043e3bfc1618ee8800b1234003800500a6015415e86a7022a27143a987550f821fcc1c884cb09fa144c2838f1485cf16140238f0d05c212ac7898051008a3bcc8d682e705c61a8c3548ee91dfe21ec785892d1e32)))) (q (q (ReplayFast.packedGroup 6 0xa7ca3e5753ad660be42bc54bb847a52eaba8c6cd090612f42598589024e581aba7c16123ad5d3628391d6ae970d24a6e5749a5a25d1e13d822526815c8e3099722ae8b0fb4239538b8c3e4e2a9d2c35723aa17b49d257438df208e4b43c3f32d0d5d0636683bb29ca51ac25e573f844a0812a71c1f70af148360b5920d29c5510637a883f108221ac42f9440ae7b16642bb573b8d5e494ab9cc60b0bc95cde2a785c71c414b862ff828d27fe4b8483e573586120dd2b99c3df08f55cc60f093ff25c74b8c166572f853e4942a28c3610c5a08eca28572d813a05c2b95c0c30c8648f42fc8280ae5318543885727a33e201ab92c86b22d652f2b91c5a70cbd5c8631783f324315c7e14f827aae3b030c0d8571b8c2645faa20d4410df95c66a9981aeac875904b2184f0ae2f165c421536fa8024dbca7257158c4a4882b89d3b7096d34862cd8d20ae230ab49dc94a6ae1f17fc4114bd184420a9a1c2cbd1177d0e0e1c1838509f15c368f285f1248d5c2e352856aae1317c48ae570781463a2a5e8cbf5089a2f42b82d5ff2cfa1982b81c16b23ad5c06365868ead531b2c8f291d70bea1004b5456ff8c2a1c2ab3ad68d2ce95bf6169868eadf7454c3b956f9807a00ec17856f78c560fcca2a412d829604b2b7ac62d26d95bce061827aade307dc91045e18dee1782b66c6f922d65b32b77c62d23f12a568a982f28f831f0454a54ad8c3e18049b65453a95a216233cc7b128a517862f08679108249f4a29c86d29a517862f094529093165c9a1884910855bb60d881ad012a032291fc637247d029604380d101495bae1f384eaadd30f8c25a56e782de05b490456e5a0723e140c38ebea4df05ac93756e3891605c2b70c3310bf55b36b66883eadbf0f941ce4e538326394a9afd66d26bd5a76b0383ef2d395b7631c8588adb70f9c1ce56d98c2e15c2b46c03f007a15c2b3ad6752d195a6e11b969b10c14fe62a493f88f371e6c43256d7812202a2b6ac449082d5b4e90896d18bea1a3aad1c3db2b4548461599210ad9f575c34756cd8bc219dc19256cb89aa5b263639444ad8f020423a4497892e2102a5dc1fd2975594e3509652a95319fca5456c587b21cf2b61c64308855b062c9838d22fd5afe1e995a2ad7b1b142c456bb87e6208a90bc60d0c5e485ab5cc04d009e16428c4c61d231115e630e85990d6215e2b5bc5dd082d5ad601b803108355ace2cc86b10dad5ac6b33864aad5f188432556ad820a0472b55c3fb09e9573622695ccad5304440b856a787f648f2b52c6b10aed5a8e2a4862710455a860b0832aa5bf190c96f569f8c8610f241dc83b0c9d5a7603f85d0ad371de412b56998bfe5a5e2cd8648ad2b11343245693981206b29e1c785101609b432581f527855a4631c86c90b155a36a41968d0ad55a3e013802b02e15a361f48394ad171b3496b5689a83e06ba80bc0a30c22095a7efc3f308313a1e7a78fdf02f63a1a7afcf5f1d32061c80b56878c22208ab42c193032a405a72bc41f1cad5a0e0aa9458a48b188492251898b32192a19cd189241a0ce26a4c4f309ea1a342fc83389a6b352469a85971a7d5a062cd8d42a4df0cec2f985f924dd59fe04880a6acfb03bc055438387060e6ab3dc6230c9559e62d496778d8a162ab3ac1e9005d5966b299659072959ce1c18394ace30244986566f8d4216a49b88e5daafe15ba433ce5d10ce062c0c78e3aacdb013c1dc802eacd717c427c56698b2a351ab33c813105d599613e827b0c864caab31c5991a65598602580490361597eabf917f2cbb0f8cb2d51d3a3a64acc25e565baa2e173c8bf5659aca6020c1f481eb0ad548763028256a2c348742b591610ae1595e8c4920d0675595606181aeaca715c4a8b81eaa47b190c91e5651847e0ceab27ce9d1fda52ce04780a8a8970ac4a5981032302512c17654b3856252cc0f6807f04520464176564d84760abc3d0c1f7060209b43c287a0ac9741b41288eaca96f19eca5b54bb8c7a09f4a5d858aa66f164c32540cd847e475204bd337019a025c19c412d820204b2b24cc8101462c32b23c6070d32156a908c68d056a484427c564589e613d42459643880200bab20c48907fe13c2b1fc635088558f62cd944305e554a637c9528ac77185458556398c12151c0f08237069648643b99168ac6f165c413563587c60ef2b19c69d0b365882b18c6230c5a341ab17c5e70e4b19ec392562d8c1217fc63f54af8c161a742cd9621295e4ffab15c0a3069639d2404c5ff0b2a2024b1356298efa21929b6d36d23f14ab623692aca7f7529c93993faac4f16544135625838a0dcaa5ec2ad067e52f2b11c30906dd54f62cd953cac430c2c35a86d6abf708bcafd549d8b865272a11c54f28454e2e300938aac1b1804b0644af87a612ba168c15505a107e61e781f8a6af1af49ab5269809e49a24f9c60313e5537635d94dcac3f01e4a2c55ed87b657b2ad8c6af2b61587604495488e9303443a4412580e604929e9c10127a552261189488a93f1afca4f54538bb6514a957c081255d583e157960eaa03187ca80479d80961e72aa5c0d72a95551e09e9546ac371404ad755b587fe56d2a1cc1532871586609e9490a8db0fbca3653618d8a4d829a1c6b1268558060a89600a9170fb4a45457d87c615f2ab2c15b2ac9515e1189456ab130894ac4561787ce) (ReplayFast.packedGroup 6 0x4a1e2f385eb250d5fce097802301915fc60978023021203240d757ef87d611cab6ec6c92db95fb611582e8afd70cfc59957e986924baabd5c0812f555f9e0eb8206afcb0d1458c57e3844e0ddabf0c35924955f7e143901697f716642cb8bfaafbb484c58d57db82f63aeaa60c6a729815f661ae8a3cafaf185cb46526ba4d614a2beac5a70ad95f4e39b9168afa352cc054840122b95f3e06191a6af9b49cc97557cb8c42113c32457c98c3a1922be3c35d16895f1630b93f4af870e342c9932ea87750ec36c57c1a99a198a975c2af25d55ef611d8324a48b180c92256998c42113cb4c57b58d9a5ed2bd8c4c319c15c9628396aaadef113c32756c18c3e1922b5dc60315f154463159686a30f14348c3545b827a516a20ac6492d821052196d511065a0d7c179886b22d65aec34983492c195aeebb58b0ead171834b5d564f8a8e1824bb25511ac9e5444b92832d2f62320aa88c54d065a5a2c30996f72a2208e41a280a329ba3a7430d96d6ac9f593cb92568bad163412b92c32d2def2c3cb45c3492e49593ebd8832d19ee1a543058c832f620cb4a88835f0d6a0abc11c834501461784b7b964f08fa5a2c65a57b1868e5c92bb2c6f90c5a08ec41156218d2e5882a02d40522d15a2e0b09170a9c31a54a70563b889e114c635563388a62ee2a50c50d24690cb6a8891b72f7a0d7c19693f52c6658ec5828aef29422c1ab19d5112d150cb6a88832d236e0d7cb458b0b05e621b43fd9632adab51445bc568b86be0d148764b3982c2593a196d51106be18549fa832d2a4250a42eed0ed0ba73ab40c98f6e865b5444b9484fb24ba1a4433f867d0cf618549fa97bd06be1ad41578b3907f618d48b885fb02c208d4422832d0ba6177431687b124fa4aa43fd887325065a2c28596d50616588418186d90b26048425f97ad096e2dc2b6acad117760d14b6a568b89f61854bdb8c79160a0d04b6a4b39aa224974348861527ea5ca48db835f0d6a0abcbb297b106162ce4941886d10d64aa43fd916b06021b64b1094bd03ea164cb454b398c2a4fd4bd895110a1a2ce41a0851d20355ec6bd8834515a15d96bde97b719562c143159764af7f06247c34b39aa224974348835f0d6a0abcbe086d916720c2cbdf9450af831fec33c83412f7f0d145674b398d6a1b6436a830b0b265eb459c57bdaa22492ab19cb072c662b42bddc4670a815d66025812725594e06233854306ee4bd433185eb270251b6118946c8ab71a54304855a95ab0d141a08ad4aea3130c2945511aea20cf4b929511161d5d46a889759067a5c9411c94dd0c4a18acb07927d10e64a0c65a850b0c36144c3688cff19c22a441dd9750acab0714b2a57b9853e4002bacd511067a5c9467697591a0a187ca6e8239161d5e262268cb4aeb3544419e86b5055e5144b928b7d06be19e43fd829f161e08e4b0794dd24fa1894315887319fe32d494185db08ce4bd467b86630bd61a542c993810bc21b542478ce0ae4b1ad43499786ae171664426568b8da22c1ca3b93432d162c22b6ad60f0f661f5cbc480a3050e105c2248660aa230cf435a82af28a20d64a8886950d2e2f845688b3b0472537430f862517ca5d645f154a188a65282a88c33d0d6a0d7c15785e108fa5b541ac833d06be0abc35a86790ff61e5ca28830b2c420b242c981df2a2247dc1af970b160e58cc585570bae4a0784679551183be1854bd6970b2a215b561ac833d055e0d7c2ec94512f622b4459d83fb0472583ca6e84f10f66177430f84fb0e121f5c5f28bbb2e5e028cb6a57b1979a5ec456857b78a0a2f7a8b1c50d22c55ed61dd84bcaf67141c8b957b1847218aca6e57af8a1a113c29457ad8c2a4b42bd2c2392f494ca627984f50cfe4ca2bd5c07908e95e7e315850f0e415e2611c979f2ed55e1e157835f0bb21bfcbc39788af533d847a08177031a3ccc9748e46af4f5e640ae853eaf4b187ca6e53838bd617c432f47b5a7061ed2bd1c6cd0c7a162abd0c07b00f20c7abbfc07f2efd5e7e39b9016af3b198cbcdd5850a855e6629f95fd0a815e5e39b8256af2b0604738576d84725db23a1c5490e86209aa66d4cd0a86134c94657938b621b3431883b30b11589614f9624af231b3425b522d82d648b42fc8336aedf120c36693e72ede12cabb0c0792ec15e3e2cc882aaf1b0d2cbc5c237051a405ab84d709248d59d630986a92ce9487611d834501460a34192873724395e262ec936caf0f21642ef9723a33e47aaa68c23b28814f9e2a793e6a8a718f4a685249a4921c2aa20c32524e61c122edc6312e451756a2085d50bb6514c37e560d8c3e5832bc2c79705915e0e30086fcaf0308b48e8577f80f20a9aa5ac2b129695df62c684b50d9d4ee62a393b927115dee1da838a85970b2c9ae4a3986c628e2bbcc15903950b2e165885eaeef13ac25c577589065dce28384f0a6cf45fcabf9366aee31c9c33d870d0bce1ca2b92d72505e55dbe1599211077246929f3c48327cd5db61a294dcaed70d14b07576984725372bb3c1f70f624aa4180576584720cfca6e57638b264b42bb0c127037a5bb2bafc02902e15d762cc86b523e21fec2bc82f90dad50060619400aeb701ec05b9340ae83120cba0915eaeb3184c2d392d0aea7218442f92790ff65d4ababd49702655d5698f8731240d500632194010776579421f828107da)) (q (ReplayFast.packedGroup 6 0x60f459c859705ba34041ee8725307a5a5c303859305ba1a4433f86a9196e45cc23384fb0cc62c440518351050e0a7c382969b16fd1aa639283f305ba60f4b4b86070dea164c2a386911622140c05183510e0a21843eb91a1082e61945bf43ddad2e1c9416e8cef09fa1aa433d86310b2616241ee92d7307a1a9c283911f0aae473483a55bb8cba56ec32f5717a172155c829569785ba1a9c68655bb81ee11ca9a8c1a32b753dc69a88f708e4b0b7464286390e495a5631d83bb2f6a069c2235343865a30e2913d343244d478e8f1923c94830d84520534390c2217c93c87fb2e2e0be49a15647a45628daa6ac59729a91c5e3078716ac5b0d8c9b6471786c60d449b642dd85ba1c5c2868513307a1a9c34097232c5a60fc353867f2f66309ab16d78714ae21649bf9435a2a6459e9158a348e2f459c38b8b390d0258b4a1a983d0cfe48ac303854710de21ac397938909f613cc278816b07e25d942818c16ac5b459c38b983d146a2994915886b0e5e140c9c4516796721a9c340832d187e60fc548471796721a9c38b937f30c11c5e38b8b3926fe459cb01c32d1869459e9bf86910cfe5c8c8b38c2722e613ec9c58c3b3086295a8b3d37f182e18ac8b34717a6fe0d7c16e8717186a305c8b3ca57307a181c59c8503271221844059167184e510cc218c3aa887166cb4a5167ad4e112423396971875452633f91728b3f167c10a96468e3b028c75f42dd85ba1c748a4984316721a04a1a862d0e3a2ce4357983d0d4e1a4434091670c0e53f438c886b0e5e4e248a4871d038a064481d5435865a60fc5a551498e3a2ce435386812292459ec1f9860a29360f438e86a70d0219fcc1f97b3229221ac397961b2711452659c86af0e3218ac351c32d184d0b8e1968c3085bb0b8c16e8b390d5e1a9c63f8d0519d24ecc42c91530e3261549bf832d18750b8e35382dd0e3a2ce4357983d0d2219fcb9d85ff0c3e166ca21886f10d60c24405872f0c92192c14397b305c653f49c4833d2b520dda2cec32d18b50b8ebc48c8285bb1c740e2851316721abcc1e86910cfe58b4303903b286a0b7425f82e30a8244e427d80e12712217c42c87fb22a61b6438c81450c5606ec3b487e70daa167422f42e38a660fac8b984f308ea01e4078945911a10b76c1e8b390e3a0714b16903b0d5e1aa435186910a8614fc27d938910be1fec8a4916705ba0b8cbdf9100a2931b5c8a483092c060dd2a1ad73b0c3e166ca1a562d8e3a071459c983d0d521a8c353962d1a0a60ecb9d861f286b50d443784bf1016478c2a158698c164682c33d37f1475618e1da843cb0bf19fc33d84b2aff70fecbfd471db07a2ce4357986330be0d2438e585fb0be295a38ed30f10b2454c1af871cb0c71a9c59c985f30c30cb461f585fb0be1a9c548585f943e4dfc59c983d0c0e28d431683512b61615630f862d16f150d6357973b286a5382c25ca5f26fe2902bc3ca910a024e22b91c32d16732ce4c255511868e5e1a59cd83d30aa181c351869116720cf41a98c3d161a618c11c87052e46216259cc6a3161a3204c1e98550c0e1a44c3198612c921c144308b390d46615437a983d0a8e1a0433f985f047254448b88cb296ab0d7c5aa586588920a7c33158638a063202c30c3511619617e61e94df151d61761438280b0b7173433150e3a1c6416ac2cc67f0cf612f2c2bd76b165d19ce37b862b07e6208c3d9886f0ce60c92c2ac6a30d4e34227bac6f7055e3dd48f558538b2a2aaac28c35f2445487e315921e8e3f187c38f52178a06485ac27c0f708e961361a49440b0971a8c68598498cf61c9ac1ec6a3307a1aa467a58478d765e1ac1ec6a90d0260f467c832d186e0d4ca6f8a88b07b1aa4c248cf30d52611c5ba983d0d2219fc33d872b250a17c467884f103ee13eca7658498cf6493ac23c6a9308e19ec8dc584799f20cb49bf8c36a6df1a4433f936eb08b0d4c19a5843ac4a0b74bdc58418d6218042cc94f6a9db18042bc94ed0df960fe1a994deb07b1aa43538cf6a8871abca21973a908b08e4422553d99e6340c2cb8cfaaa3b54f4a8e583b9a0a34242cd8cf69a7316642ca8d38b073020403f85cb0de160d63509834b06f454cbcf58358c661b0c940532d8d3e4cb2c19d73b08a611dac18c63f087960be21e982d87c20f02940c6130b7255cc84385690cba4a04375557987da55e2c15c3fb2f9d50863eb87790836105c1c685e3284160a62709140b04f142cc12c6b924a5608e22786010a52216c37e5821818648f48d384630781607e3578718b03b08f496f581b88ce150ac0cc15b010a0f841f5843eb02f0fb49a2581590b2454c915581381860fec8d283b5234d604611081d704e207fac07c087015d6036276868eb01704c409586c7292d602634f870a822f054c08b5807895210fa3eac0a30c221f52c02c34b25c93a0e2cb81f71d05600e2619312b0034f241a681e12f0b5e1442f538f847e4e3ab5bd6b70c915ffe2c99620affb47dcaa6858aae6f1534b9b5685830e5a12bfdc4672c7d587606a961c824b01ac092579f8d725e7ab8ac6b72e294ffe30593feaff318549fa57f7a38a0214024843eafdb0c44bf652e58c164ffc0f092e4afeb165c69b4e6fadda03a40d848d191a240dc79f81951cdd4a8e97592a329c55d9e157976725d54a1e28292870e16492433d85f10e45) (q (ReplayFast.packedGroup 6 0x17a4330876f06d63664199820b0fd31fa45998d6d86922baa3f4c34506a2318a105cdc71b5a37e46fb8dc51ba237d40a380e1008a082c03292950fd210842308d6d283e356ab93d3ff2e4e52f2c51c9412606259a6cfcd9f1af3061c0ba8d78b14308c4c3c589f845e3d0ac4ec5ef0bd20d94330589b8bde17a49495891a56e624460952b7a56e62661a68347176d625e2a6854f0462625a6f9c5ef0bd219826adcd5b1be6102c6fb589787d217327b8cf710dad367e6cf8d7a852f086406f8296a94f45bca538aea942328042cb8a10b12b34042cb8d0aacd359a469e5893b1222ccc19f8dc4b12334f40f08b32b11f15342a78bff0b2a301ac46c61d0c42332ac45cdcd1bce09346b356639b9a37bc1618d869a8b15342a7807d00f6172a124c54f0aa2092269dc54f1a76166c2ca8d449a7715342a796631a7562263238de6b10f15342a99614b10b0784596588383c23732981c2ad0d3a08e40f0907d26060b22c40c6ed07de4ae26e1c1091b8561fe1f785cab0fb556cc3dc3eb08f14b8611b92e0b0f30fb47a1587798222ffc2cb8c06b0eb17b42f9865ea487073cb7c9242b0e7341c685859b19f161c6c388fd7030639c2c38c179031e3982c35d86b1e82063c723586b831661aac37c3eb255a13aa948c3eb25215c56932920b2e2961b68028e71049a4032c35c1951ce161a681c913730cb147c8a25861a07244f42939136b0ab42f4839824d1d6d57c62f395f0b09b359c6c381871b79612601d8039007a3d1c73e8187200961160e296ecb08714942919134902f172440b884cb0831834349859929d64c7ac1fc5c30b8a0212c1ec67b0cfe5c3aabbc5e72aed44967878429224960ee3499840b03f164cb8d4f17a27244b42108f16afbf1b1c27557bf80d601bc27157b58d96120cb8757899d6e3fd40bd8f7eaf0f18acc0f57738b2a30e2bb3c6390d925ae2ba0c3e107d610f291ed23d27725f3ab22d641234a5912b9cc5af2d7955a61a790748f370d3c9df879b05993a3e01e956880a70f8402984ab00560ef2740ce811d1e088c0ff572386aa492ab87c04b009e12f2b69c98f131a00ba54dca9b0a162a8ab68d6d1151929f654d850f14f9474e34391d2ada330ec0b59509136a462ab67cc5b06a22b92b5bd55b08f549be2f1825887bb05ac93786870d1a0f72b52c49509363f22acac04f2b295a6e1b18a3ead2f0ac4c2247b5868a028c3da9390a263144c20e8509089611c4898563589060fecb4a9740a7230d149c852e790d645ac97340b380ca1cf43e6874b01660e9a425c629109558c61a3823906c2588e3168666a9ff0f7c23a54d584725f7aa69c1871d29513ea138374a3df0d7415791ef25d60c04143833d2c45510e3d9866d2f7920ee3018623051a20ec80b49cd8fb227329dcc3df07811ce635e8738a6df467c9755321839e17d420096cea5b75b4427c525f839e120c36596d322b9217635b87208f5b1afcbb34677a97a45b4bcf46758a8e5c3a337c8590e05175e3d6832a883719d4334866f0cee2172209c41b0bae104a7a1c54f0a9a1732333cf430cce19b4a274667a3f2199c7a15255868e583a8f6c35f2a01452623e9170a0eb180437f4b398d76534a4e6c5470df208e4b9c45e58a8e18241f985e4870f16442c583872c69212e1ae92eb03ee4b6c136476f845607b23b6c2b704860cea39dc1f71cfd1ce631391ec8d4f0ac4c1f465187fe0e2a2cfc63324a9156e281860d26b913f60d680950361131e0e7803d00760bba240c1cf05625be4a7f44578c72491a1eed66b0e550e3e939930e839f61240e742dd8d660e8c31394d4839f0b7464282dd0d4e343434881cf26de212a0e7c1cf071e0b741ee8b390d221ad436a86d7097e0c2422b8b7f30862a4a22bc2dd307a1a9c68686070d222a4c0e286a90a7e310427d82af06ba08ecc26438f85ba1a9c68683dd16721a44677932110be1fec1c7844b196e100c96a8ce288071acc92f438fb07a1a4416e86a71a1a33bc99088610fae13f4303867f071e105c1f89772871f0b743538d0d07ba33bc27e81cf071e141c86091470cb644da1c7cb3907ba60f434882dd0d4e3434677932110c24b242ad824d1621073e16e86a71a1a341cc1e860707ba452427d938910c21f5c40581cf08ae194406d96b6839f60f459c82dd0d4e3434683914909f64e2443092c910be1fec1ee86910c0e202ca218cb7039e1874680907519c61acc36b859f098e58c42ac838f0ab61f5c4e689c90e761e4420186512d6e09341494403b07a0b743538d0d0c0e0f743488b391a0e452427d938910c24b242ac838f139a217c3fd880b288632dc0e7861d1a0241d467186b30dae167c4e484c70e721d44b188b7f081660f459c82dd0d4e343427d938910be1fec1ee86910d66131c43187630dea0af433f937f18820abc9dc848122e204540b083490339073e16e983d16721a9c68686071016510c65b83dd0d224b242ac838f0ab649e437a89cd1392151c15e864b0c92038c10984031046073c3b6876f0f8a1ce42638ce32b3a41d4b528d00898f1acc26386d4a8871884a21514985ba1a9c6868b391a0e60f43038691229232dc310944310624dbe39791a18a064c7a83acb390d6a4dba124c3e3077d078e2a39868839f084c12481cf03c51c960e982468d530d4c1b843dd967260f42cd82dd1a0e) (ReplayFast.packedGroup 6 0x34406e872b0bde17d46d98d931ae638243cc8e0b087a35426abc40f18ed1e662fa86890f31354603180cf1a6e4cac6d14d4d9ace03742a785511bfe561c6c98e091c1a382c24c8dec9a6f1264b344b9382a6072a395c0631b2203640698e151a6e35846a692971b8a35946ac953f1abe0dec2ba872b1aa22e4c6a980ff1aae0ea422291c89aaf54fc6af84a11ac52e4e6c8953f1abe0dec5cd8d4f1ac61284ac5882c8e57036469b8e151ac24a5c6b280d31a9a37146ac953f1abe15d45c980491b861caa5c9cd910a9a153c01e89e70aae355a395d773007637ac69b80d91c2a034c6a68dc51ab2358494b8d652a7e357c2ba8d91310e355c2ab86830bde17dc345854d0a9e357419d8c39154e02f43958d9517255dce06c8d371aa634dc06c81731a9d34de69b80d32a7635daa9fc4372a57153c2a8947aa52f0fb4a954f0b86f60e9270ac0df1bcd3706104821b042e37026f0c3cf24b537062a6855303da370269bc0e101be34dc0468de09bdb1a0c33e8f0b0dd2337a6f5c04b1c29376634e97309ba70f5c22d92970995373e02380451ba534ee0a28dec9a6f0384a9f4c039b9e34dc6f54c018a9e37646018d3b0b363002b34c0ff28b55936c448e209807153c6018dd89a4f349c67555bd810e4a6a6e3cdc713a954ae2a6854f2a55558629c9440aa57196c95c549d9db2340ca26ce2131123842703d17d1059380e34186890d1619f496d4e018bde15342f4854f0b8e627c3304d9586c207ba6c8ce071c01161e2c38d95092a12646c84d959c0612846ca540b829a502aa20c15b03954ee607681caa607020408c52bd8342072a95bc6830d124a56025804f0971499e1f58d82a437055c1f584e8a4132ca43864d278a9a153c6934e1582024822702c5e90cfa1c2a5cdc049173537fe2a7855127712c4e58980a3190d37462f785f70a9e154c70a93a703460a041034dc5844209d490d4dbf8a9a154c3b74d8f834e4d52046c08d261935061428c07050134ee2cb85951a0511062c986ea84170124026828483df07bc6f78dff05f2153c2a9844104152cb632591ff20e911060f78b2d1c4217bc2fb854d0a9e110413e829f1a66171a69bc2ff1b1d34ce341854d0a9e19f4c4086ea980f153c2a9822104052e6e01d85530aa20254081802e968b18043038d36965b07bc34185e90cfa164c96886eb1c092846157875384725102165c17902e60b2a220c54f0aa608941014405a56e318cbf58c128417081c6ed41ef841638846fb820b0bde15342f4854f168a07bc202865f1c0a350418a81f70ea634cc6df440583de2d145cd83090bee1a2c2a78287066611042028d4118ba1afc314835d2c9910161168dd102ba0c7c3458b9b0bee0ccc143867d0bd21c3410583090bde153432e82a5080a0fac94689f5142a2394c4c98a2888308b45cd8dd102ba082c2f7868b0a9a17a42a7867d062a5be4702865d054a0fac9468a1113e907be5a28b9b1ba2057410585ef0d1617a433e81ef045a110418a96f91c0a197496882a507d6244404244418d162e6c2fb8333045a0a1c33e85e90e1a37440ae83090a9a5134220831f180e34dc62e8c0d06864c0c5964c078cfa17a45cd870d1ba2082c2f7865d25a20a9420283eb122246d20f7cb450cfa17a45cd870d1bee082c2f7854d0aa6197c70292bd173e0c6c18a929503de303462e83431a6637125a2cd3b062a623c2a6867d0bd22e6c3868b450bee1a2c2a78333180e0d0cbb98c58980f37f45cdc20b1c4237dc93383650416626c5cd8ddb180e37fa95ecb451a952e6e2a6854f17362e7c2ca8b96a4cf17bc2fb9266a52b17bc2fb868b2676499e1b2827c9ba3082c33e86830dd237447104e078a9a15441cd4d259a4a16546964dbb9b7636c2702cd3b0a9a153c68197f51a8136ee6d385751b75371e6e38e209bf3181c34c95bd271137de2a785532a4d37d66778dd78a0234326e8c54d0a9e625467c4dc79bb615d47034d8baac204625a2c54d0a9e59a2594c2db13d928067108e010aae3732124c16302ce4822105c54f1402082c373854d04924d141f68b2906ce150a500c20b062a38142f4867d0e1a28045a28dfc9a6734dcc428c0c968b15346e34a018bee1a2c19949dbaf8e2eda220c54d1826624c631424984161b9c2f4867d04923744220831d054a62745a244418d0617bc2fa86890a9e012c024804f1402110425c899924ce276a5fbc1f71a0109261058b290dce153c2a98231040617a497a824917ee34cc2a7804b1402244477481f713b6375c6c5849b1ba534ce10585c3165217bc2f4866108de272c8da4bf78bde153c2a98231040617dc13e4b298bde2ca42fb854f0aa608c4101827d1a661534692820b0b260c2434585e90cfa0c541b28bf70e1a0ccc59082ab0d3a34bc95b92e49ba315342a78dd09a6734cc5944dd187da54aa699c54f0aa608c410185ef0bee153413e8dd1053e605a603c2631bcd2d16386949c9653082c18a8e051652082c18a8e050a9e154c11882030a9a376c6e681f7168a2e5a594c54d0a9e34cc6039883165137ce11886830a9a153c33e9345257a37ca6e8c20b062a381437385f70d1615342f4867d1b320d9c38683331bfa371ec488dcc968b2d140f08ac88417153c2a685c7046261e42e68081313a0c7cbfc83ef07c60f1c32298970aa6080c2f785f70d16))))) (q (q (q (ReplayFast.packedGroup 6 0x230c11b86450032255c44689450f5e27bc70987a113f524e615694508f43006450686af127218b46ae836305561e824a2c019111a255c49c88c3007a07844a2905306d261224a2c03d20bd22364ab88c3007a3544446905f13560784490488d91fa18b4461823712ae354400c8355128a24ac6b08361297a0ab43d994510f0a1abc35b826d13d622344f349458dee23f431688c3046e255c1aa8039007a00fc30589450e3607846ac8e7d080e41c238dc8fd046e18b4489871b202d251647e82370c5a245c4a2907d0e370d8438d877292af5fe447e88c3046e18b400c8e1529ba2582458c23b29b9006647e8363116238544b5850312421a6c9c5801891fb0c1447a48b1860a23d44a680190c02199e1a4806786c23ae200cc9b512d61834182803f00ce3dd400c92cf124226ec47a88c3069a1abc316962c80330c1447a80670cce233c455834f0031199e0338921302a45ba033c305002a385403388fd1149019e4b580151c2a18343168067119e255c11b83470ccd019e00a88b106a20066c0a930e802b019c00a8013003259d27bac69b12413dc6318973891630c1470a88b1067a38346af88a51e963ae611d9622916300ec01e82e9062a22c2333c3610ccd23f647e88ed1b271a646c94e49868e199a709c6131c251e7e01d803d067a1e7c94e4e15807600f40e783532301384e01e803f2fa922c60e7803b007a23641968e0d230222c2706c3531161382639897829bcb454c8f64ddd839e4de26c9c6bb2a2135d630f864a94231854c0449b186be0d1c50849a585f639224cec03b007a364a4bec0a31cf922360fa92fa8f5f00fc4f792cf14090c163d783051aea01cc038803d007e01d403b89ab1aa24b3c350966f138626d42b78571237e180430f85930bce17b4461888d124245bc430880b24e122366ba937f129a21161a897688f5f26743d7884513864c3c1a888c2908b25ac6ba8305301218544da861f118600ec01c803d01463afc73e8e4703c205fc4228ddc8f5f26743d784fb271214144e147af9aea1ebc446886f0fae26944d8897d1186484c4b549b190d645ac6ba89b12ed6230a4d8c86f2592267400b8075129a08fcb088203060a1b14039807726fe5004461892109c645bc9ff89c30b26503a4cecd7510b2454c6f287af8d762674941871924a62534446862b136a1ebc4be499d934a1434285897d133a22341fd848322be05acb4a894d30a226c26f2c85922a635d435d8de523f20d7c446894d038a4dfc461892103c261226f2c3051aea186c30f862b0c4a26d44be89b125f616bc233865d0cc617ac13a84429bbb24844a68de525fd0c166ba8ddd13761a4c4618305065a25349bf892122de0d340f0830b05565e12182c9ab1c1a384c42c915310be1fec9548e091aea37744dd8693007a00fc70a856f0ada19ec33f85e70c261abc4d88921136a162c18582ab2e7607d436c8305097e048424c84b7133938567068e1310be1fec4dd85932c422482706cd7513764dfc705c32d129938266ee88c30c1e35d44dd86930d5e00ec01e8e0910da21ac3fd872f22de1bfc19e83471c1a382c36b830905d22482704ce091c2737744dd86931186183c1a886fe9c1b24ac9bf89569c1326ec70489ab1c1700f401f85930b3215b430989b49c13217c3fd886124f235d46ee89bb24461a4c35786d705f2210a6f6c61f0c0253f26f5c6bb1ee937964908357129937764e18d7513760cb44a6937f124235d4196894d1aa226ac1aa88c3267652bc340925d136936de2838eb885930c2c15582c89b6700e401f8db19d864484205913a9b5f58d48af4da9a2c645dcbc347af853e1eba39fc73f22c9369e28697869b47143431594fc9b4316644f34d978d260b141618f709b2b184c2b84d9386b21e7a6c6c547254d36260f0962a9aff18043814d75a622272a6b9ce391e6e05d47934d6b81865794b084d698d9651126b2cff72fb63e026b0c9571aa225826afc6070c1e233a6aec939061628323a9c60f0ea535662a392190ee641f26abc3bf0979354635297d68f6f1edca5e4d4d809a01242fc85f10509322644a850f11112f460748bd09807058c15c96508fdb00c4020933e8f7b035cacb4799a85e073caaf47438d7e1d0a395c4490a75017e3cc942900bd02862f4867d06d21c3202fcd6701b6017c3f68ee91bfe300c6ee8d8d01b6379424d80d11ad61a0c344868b0cfa02845cd92da8143036c0688d6b0e5636a40678d911afe05ec0508da10f7a068c20e932a98071cac6018c0706d636246d382ff1b5d300e6038c031b3a0bf46ed4c03980e300a3f6c7ed1acd017e6b380dd1c2232246b380db01a235aca9f879902b60fac02f86830d1212f42714c898f32017c6b380d1191254fc6bb4c8986d64a5c1f586830d1219f437584bd28e51e663958dbc80bf359c06d80d101ba1cac6c8854f00be1e643f685391bfe14cc6c48d691b5236c46db8db9252e3714250840f1b7632223f6c0dd1c211e6670886830d1214e46b48063aa7e12f202fc6830d1212dc6b380db01a21cac6c88d4d0f32018c02f8d890a6e161c6ab8d9680c736442a78db51aea379429b92971b8a161c709943d081e322202fc51301b60344395805f00c636446a88d691b5236c494b8dc506f6126c6dd83a90f8a1fb42654d519b2214dc2c38d571c351e666a685131ace) (ReplayFast.packedGroup 6 0x383461c859703ee3a0c823824d210100560388015069201c401f8015261e21648cf807310be1fec01d830900ea0c1400b81ff0d324bac35a88c30dad01ce47a830525d6241201dc03b00e30b1c4a6403b802600f401d82e9067a005401f899d00e2004c2638687007a00ec174833d00ea0c1400b81ff11ea005401f86990aaa006403b835d121e241492789010ba25a44987975311fd01c61c78324807f0b1c4a688fd002a01c446788b7007e23641a492eb24e6456201fc013055e00f401f81cf0ade164c16380150dea0c143cf85a91ce501c62b688fd04760054009834700e24b2c15480730c460a34216883122d61cbc3ba832b0e06060c12b442d80264b2c3438315039e11043254073802a0d1c47e835d25d649f443286ff085a26aa038c015068e23f4182801700ea07fc3d7883100e20d74975927d10ca1bfc349842d13d501c600981cf003201cc038807500ee1914311828d0c9625142c989f513d65a4445547afa2d64baa2b6c015002600f401f85fd2906357a216c03d007e004c0e7856f0b26520c30980150cda1a4cbde8d030f6616a493c882713ed0b1e70a801284d31de44308702802b004c70a87af12ee0c144848961047609a497587b30ef2237c80b87af11be0c14484896104d24bac3d992790032284c009828d140a00544f782c70d921b0c4fd963714190b1e3d7801914260c1448488df051a493c50242698f5e25841a288de84bf08dc1a290170e6e4baa009c8e311d21ebc182803b007a097c94282690ada10b4009890911fe180416389050d623e246cb90768adb00f401f856f2c5e15b2009c269002e01d418288e3250a0804452801284d3238c9428921002e00fc03a80770b9609a42e748a5a22a09ac851442d91c64a1412f892111560b1c4fc859513d50b1e9f188e28027004c0388305126a0324783801700ea0c1447192850402004c0388935019223a401d803d1de23b9c7658263058a0b0c77b8f0106ca3bf2130c69b0686534212fc25f124225ca12fc93504be24844c6807100ee11d44718075250a262413082c71322173c2cc8db2858f238c00b803f04d31b0c4f4965284c324d412f898912422634038807708ea01d42e589870b2a36ca12fc07100ee248449a8475060a00e401e807504be240422682a730aa229212fc25f0c2208dc1f988e311d224843d78261089a281437a916f10c25a8c94289f684c301c4490830500ea0a9c03b893508ea004c06488e900720b1c1468261049a09a471542c78c2208dc0388921060a01d4153862f07e601dc49a847511d21ebc01d803d1bc63d448278ddf058e0b148ad96871062218432786ff1409097e49087af11ae097c46f4269860a00ec01c8017007a38fc73d8e8905860994740426192421ebc50288e90d361bd4317807100ee24d423a8013060a032401c803d007e37248378ee51cf6103c98f88612d1609a4832425f889a180c0388077124224d423a88e9007600f401f86f50d36097c37f86fd04c2103c83782c51ee5098601d8039007a38fc1628e7a84bf1134301862f07e601c403b8921126a11d44718013060a032400b807510c221643ef880b0c9e19242c98261085a35c41cf97212dba097c1008eee84c311343018305002e01d413082652e4207fc6ea48e3803224845048935132e24dc430880b12f20064182890f11c6491249bc019124228243d78a1311d21a6cab4493580322484ab38a09126a0064182890f11c70a3447149358032559c4bc89212ace00641828071007201d4153970711c524be300835d27f523a647480190e4e24fa474c921126a0c144748019127e005c03a80770d921b0c100892f126e173c9584921803248cc4e548c380320c1448785930b2e5a4447f47af8f5e230c4ab81cf2df2223634389e927e91ebe49088c300e600f403a82bd1aa21ebc446905f05860c7c864488d9aa20af444647af9aa20af44618073007601d43d78f609aa3255c36188c30d3e1c344f4c5e70e45279e8588e8b04a2414a461c359118526ee11d884a915722ac6d049b58d3a4fca461c8c311eb4f8c4ab48c3924226ec4ab833d1aa20c1447a89ab118626d42cd92e0936b48cc4da497d83c225f24cec305047608e445249578032272a495c6152659245e0fb87389157166c2cb89f68f4318d423394d88e370d140f097d32979006646188fd0f42267438d88ab003224ac0f08956915724d414688aa8e371e8400c899d00e20c1403a82a7007200f44f388ab20a63a2c12890b106aa1c6c48b49e780e21e841828075054e006401d803d13ce414c7a982c521620d547a590b693cf23f43d08019133a24ac038830500ea0a9c01e9276925701c41828075054e354401d8039007a27a4467892b051a414c7a98e8b13ce0b0c85890ab06ce061c80649e7807600e412882c51c69270e1a08938933b385470580191c2a267447e862d11b25db44ae496b82f63f824a2c03d007e5a342b785fd266d244e1618e8c8f431e8400cc01913851e863d088c311fa006401c97f9128a25ac1268e9d06aa244c0f08d6106c23ab2489c8fd0c5a5da4489496b91861e844abc945007a417c1aa803d11fa41b41b0894c928b00e401e824e911b01cc03a87af911a0c7c3d7488d807600f415f82c11e8d1ebe01d803d20b20b147ac47a18f4223f44618039007a0d8cb2547a191fa)) (q (ReplayFast.packedGroup 6 0x41f440787d9006200dc281841308925a9c445480791e61a64304907d135e1af44038813006a18a40fb880924420e7c4bd87a1136526164b789c092e312fc29f496f93721a7c0198505250e4d6ca608a1130121c3c2fe833d06aa22bc4c28943122a25bc8a78970915f00d401988a9119a22bc34e82ad25c6157a4c2c033130a252c49e8a0713e2453e2ca82ad13ed261631286f70a9200d44a5823922d21ddc3b987b9233e48641f989850abe157449949859252261415696a12d55157601a80370b2a15728a6c4530825157e01a80370d3a157a89dd2c320f93f7e01880371fbd41f601a80370d32157a83bc205040e020c01683be8027004c9484dc38026370a124c013049137ce0098df2a0e3004cc37506f802660fa82ec01324bd414e0099320a09f004caca50478026595a7e0c0132c893ef600997c09eeb004cc1a4f738026604a7a8c0132501199600986649e97004cc0c4f4780265fda788c0132eb13c2e009935e9e0f004cbb74f018026533219cc01306713bf600991a49def004cb214ef180264832777c0132cd93b9e009918a9dcb004c9084edf80264ab23cec0130f393b2e00995d69d73004cae84e8380264a3a740c0132bf539ee00995529ceb004ca834e73802646ca71ac0132a051d5600987549c2b004ca114e1380264892706c0132649382e009934693ff004c4ff4de380264a82414c0131051213e009884e9bbf004c9464dd98026453a6eac01324513726009920e9b67004c8a64da18026472a6cbc013238900be009802e810b004c0424d5983ee35626b8cadd06922c026b0ce9d049a417a5aac36316a9357e34c929e9abb181c34a92272711356639c920b2f3d354610293a9044a1bc25fbc4d50a7520fe2a3869d055620fa5e8c6890d0a19fcbab4947837e251a509c48909060f12506c01307d649fa4b0c3d712c123f647e945c91af056c46b49b18c1e26c238dc2390e350986156826094130ac49214a058d1a474a16ec69505b927ee34d980093f31a74c0249f78c16376247fc09b11fd174622685d08f7b01043de49f5829a4af21c3c5f1070d27be34994ec8f5b0d743d649878d2a261a4f5c3c91e1527a613a8bd0890b1214bbd49cb81a2603a4d5c1cf273126760e7938c85d7073c17542f1839e0bc2176c1cf05d91aae0e786aa932f068ca874991839e512a4c6c69d25c926260e794b4930f1abcb1e41f9842207e24bcc6032b9925de00983ef045e4a824b9c2191359259609b80fd0942230ca9649618a3600f24aed4491edd253649f90ed236e25144a681e120da07cc1148957844e0dba4a6cba701460054756494586962eba49fd0ed236e546c0f8906d2c96092c85b95e9232524dec0a931e926b1a7c035804f009601bc33d867f2eed2486027804b09061b1c25c490f89363c42484c04f0096120caef49059f7a10847e04901809e01248188edf084240b247fc01304864a6247ec0130c6e4704362954d239a073c94048f582ae360c47a86c709c523d60ab946885df073c17748ed950e2a14474c4c3151d238e2d992f091bf004c8da48d9802655e246bd23909d1233e7498ec30da63aea461c74d0f9602c400583a4916f053c6fb81af301522ae38491e0914b01f403d85ce90cb004c34286e92b9208c49c2479f8d261a6c5f34799806600c4719477582ae1e6236bc0132dce52922e8c3f30c4210aa2d8c605046e0a3412a444199f2078434e860b055a08e419f844127fe5cc4403856d9022467c3be832b02f60962220c44119f2182c6868321294e0cfc11c82ad03c21a74305886110be21643bc8797233e0964166817b065511062c9833f04720ab467c81e10d3a0af40f7844130e6625430a86310cbe0a1c151907d03e61ddc3b98797233e59c4166832b02f639f2220c593067e08e415686f919f20784305869f088215b435686c70d8a338c68085951a0e5eb45bf92eb06ba2fdc31487b30f620c1c93c8d8d093e48822b6c2ad0df21a742a381ef0f261ba4347919f08fa4bac3a08b7f0d7e1b046808ce30c7a12942c44441867e0ab467c81e10c161a1c2208793098f4dbc5bf44418026164c19f8239064233e40f0860b057a1a1c154868108825eb468398730b2a34043c986eb0dd218f42c58589233e0c741f081fd0656472c15d8a9302c2070405b810b035111061908c850b2633e434e82bd0d0e0aa434081ef1a1a11046859873312a4b5c0fe830b05762a4cc008111021656a40d644418b261a7434382a90d021bac1848503300110b627d82b1056e1104686842d098e341a216c2b117d64f2442f879710c24b241a6869b0d0e0aa4340861319f260049ff842d0612164c3758d0a898f0ac45f584fb1a1a4f2443087d7190a1a349018cb722e205ac5494441990a2fac28286170c2a1c246778cf903e2341c1a580a303c2114c73a95ff20b910b6155830b13690e3e7b081871d390c160759462858f04f4091425788a6113461540778d3e164c2ca86e900eb1b1461c407380260214947822f0dd501c631e96792a9a59ba01fc6130b7257ca01ec1430932132c95d882c8077004c02592c0807308e4bcb92ea80335fe45f540178b62197200ad4292cfa0dca009c019058e005400982af12c9004e00980150552131c0e796f906ca01d4182801703fe23d401f8555058e00e401e8077250a173415788ed12ba) (q (ReplayFast.packedGroup 6 0x1ee461c89dd142213ec19e826d007e16e499781df071a1dcc56f8c1704b221bc9114773a61653ec3a1c355188109b6a7d8355261631043a1861525a253ec1aa87b91872277419e97f90dee18945d58adf186e2d2c0fb8c17046e0784b1c916907e61dcc613877f0c6a4c1413649e185562eda3a1c74329f60d54bfc89c985562eaa3a1c59329f60d543dc8c3913ba0cf4bfc869f139227843a186ed061227c493d8b35131a2d424f8d27b15711d0e4e487b913c23544a7d835518722774bfc86c30d8e53142c98c4117562b7c61b8b4b18661bdc34e81e1293e07dc3a184932089278614f863729f60d543dc89dd2e8e507c56f9185182d27264f0825d13912786a7d83550db6164c3dc8c39067a5fe434f8bab15be30dc5a588270c160784409c8130f2527764ee835f13ba0d8c4e4d4fb06aa1ee45a5894f1392295a4eed30b29f60d54620930b0c2a1ee41ae89dd0b862dfc31b829f2e5e5d1c02480eb20de237c1ba81bd152527761ae930b0c2a4b445bf49db86ba2b224e4c6372f5a0a7c2e189a92eb6237c1ba49c18c2a18dcbd6829f2e5e170cae98280937318d495249b390e21ccc8c349af847618b4ba549a9837a070483749a386aa1f224cdd4d31eb525ee15981ec92eb07240e3897520de137429c866492eb07240e38e3520de11b4a82496f88de11b446f86f112d3196c1ba495f89065c024adc23b06c20ca24aac3ff20a5216e297885b0e0525462ca93fe92971acc8f887fb27f215dc24886d4928707b418897e2927b062473841638572058c19a46298c525bc2429c8530a5124ce79c818d1c75249618586b50db11f263e4836e8eef1c3c3888681283110b61aa9183124a4e8c1aa8c85236e2c442168b7f0eee497434094df152510b69d18355047e4cec216918e8eef341c1a58cf92f1a4b843bb85930b2a61cc3cb8d010d3e1b143758309055626d2494c237107524969d193a517d5247e74e8915abfe43d2479ca232f4a0d1451148e7860e128491048dd81024e6a46acfc308163942466ce4708163dfa464c22b04620bba460c60308a65f22130c35d04c1092e70498268013092c004478993b60d7c1b18b34801303541098267052600243c448bd85d60acc0ff48af8062036c92d44cf827a133c95d82c6915314346d4489b8a920e8c4f940918bd617c4048958091171534350868e90ef0c244da487586a6282205ac423016921761b0941c903b0dbc407c22705d50a163628309063a0c6c18081f50b22162c142827d01d2365a404c6c50b521a84375480787be10dcae94805853a237c3e447d586962ec23e4c69f258a1bb44bb83708f7353ec30a86c50b5e4bcc1b292c48f37189442e477b8c6a185432e4581817207040d8455f88d63b322aed17d2ae913461f6847a882716048e042698c1a0d44281826922d10b3605187d70ef2501420942a9838206f404242598c221de43eb80a32355070e146967a833f02a40558023280506764d78001033e0cf40e18353138200d401984d1033a183c2af88a8833b067415482cd0d3600d4019825926b90b3643a89331eea16e4309893d25a2239cc0a8702855300d401988cd12524f2434d825990be1e5c15582cc833b19142ae870310c61d8c4308779006200d401988b5122a096434d879b033a08d415481610675157e34d82ab0f351066300942b304d070e4d7819f067a00c401a841912ea22d44a1860f038510660188035006e157c4e0860d1bf21c0c43087d70ef2104c7ef84190892178c12c88cd117a16e430992368abf1574018803513c2257c50188dd0472180c3f8921504b115760188035006e183438188610fae1de420c85e304b223243f888d4838708e42ae8702833f0cf4018803500660d641aa855f142260249ad85fd115e070c11c82590eee1dec3dc87630fb2067c3ea87c912d11f5601b892522ca27723e4c0370062619420941c3928625444ad81c312a9157e19e8709006200d401b89a312d2230448f894b0faa184411c87b90abe45a44d4877b0fb21fc42099213136611243e4897a8387070ca6387f1806200dc8a647c98b7248da35bc0f108e916967288ebb09363aca047c08f02e114f6bd5853c8abb58a412c44d18c0e44ec6af41c38bfe15720dfc1bf03860212000c9af12de00044e040af838a5324057854280bb0a1c8004001937200049f189c8800326e44038001135225ec02c89b3111621dc02e40af88c6237a02ecee7129647b4435916b24aa230202dc6a109aa1b1c37486ed0b7e170418e805d009e016c6cb405d8d8e1354af78487299200ea02dce0b269501662dc843a8003201c00089a880af13544044001935e26e447983a30c4a1adc903886f24f215dc43687eb0fbe143cb8a880f100e261400080570ba225a202bc51300ae016402e805b0b4a1f2440287670fe2134417f889b037607148144001937226bc1d186250d6e481c43792790aee164c20e88070002015c02e805b00621914967861325a216948ab881d1d661d1ca9980af1e19134602c805d09a2128a4c2c3631ab123ce4cd880f89aa248426a86c727d21a8437686e90b7e0c7418d80851c1600dc6c880310066150c0788e47020a4cf2403c8071371202636394e6900f25a44d78985100e182483e87b910be266c9f4855b123d201e304907d101e1f6440385031fbd201e403897b0c12) (ReplayFast.packedGroup 6 0x2ae23a4c35f13b51cfe01b8035006239e22c4c58918a60d745c8458986be0d8c5a744598ada0d7422c456d945e15661af8a4288b30d8c530437d840a368436285b510f21622181c239067e07843c993ff0ada27da180c34b20bd01d630281e10f26254403a426daa9a07cc14c827c84b3096456d842d06aa0d8c50d9609157509661af835d04b106760ce886b22d609b4a5e8aee84db0aac0ce886f24f221b400c826d15e62bdc56d842d06aa1bdc8db8b070d761a746c683010d0e1b1499d8af52c4e2aea180c42d0d761a7c1aa870d0bfa179c8db801915ee2c1c30f886d255221bc40592c90e7e0c24181830103ea0df42c58af50b2a44521becb07116a2bdc45c859328ca1564325864906fa08340718459221e04f43e1473f9176268a136c2bd04da305a192c6c50d3e185c2d4936686031aec180419d864a06748d88c848b631654b93457b83aa15c222ec60b26711096362845c864b0064a808c7e833b31e400c8471033a0af434f8325055a0cfc11c94bd0f66467c3bc842518de18142bd8c7523761b0c5ac9339051a16c463581df23ee16a44258c6c8af70064bd28c6e884b067415e801908e20c94a508019084a4f8c6504425884a321222ec5a92ff91096227862123762d6c30294bd0f66202c3c0432580320c94a50842d183e113c8864325982a09b61aa894c833b0674579425995f646ec55d419d80322bdc0ce8aed27c62bec286871e833b06748d88afa833b609c9118af11b5e2bd200cc69f0f7253ec30a97f9067a277412c826d033a24ac00c930b08ba1cfc57a88bb15e62bec192879b0a1a142c576842515e10c963dc801929f60cf44ee825904da067434f86152ff224ac22e873f15ea1afc15686f910da21ac6c6916b08fa20d41928327157608d40b0917113811176985833d159a2f0c5df8bcb2c1e45b448c879b0a1a142c5dc8bbd084b10948ca401984b211743a489dd29f65fe43dc930b00322f8c19e857a8ce71434339457ba44621ac8b5960e88bb1d2422e4425884a0d942bd88de8e9353ec19e89dd04b209b40ce873f0d3a0ab449586150f721a7c5828b0926161afc58887490f3621ac8b5832702c21ec48a496cc8f632bf41f989dd0f722c24495930b16221a7c30a819d160a1d243cd886f0c4a09b4304854704b21be4b278823157a08d44e04749918a14342858afd1606287c31a842507f61b1c2af88df0dd91cfe1569727297a164c3d987b10de24b243cb83090e7d1cee157832488bb5fe4568439d84765a8a0cec39d2ff253ec30a8a110e760d5434f87c106d2056caac86610bde23acc05869f0f7253ec30a97f914220d544ee825904da1cec1ce87c106d214d40ad94292ab219842f788eb0396033c073972f0db61554a6285c30b8a164c0ce8645040a1174b4784ed077e12f48d4445d8aaa5b6ca1786d108ba211c1e1445d88ba244c41287492196424c17e8fb48e931d243de8931a12a0bf47db4825904a38ec7a7824d159d1d268528e8d049a1d223dec3d1042a050418787a92b2e1ef4a3380471d9d244e821905505fa3e6a22ed72708ba41848328e7720c6560c771445da35e11744898e3a88bb1d2416188251ece11747634749a19a433c7f18efb0842102c3a448eb8db626a400f801d05766034a8447c1873a1b6c2e187b929f61854bfc8a1113ba09b40ce873b0d3e0dd414f82a50f825984b7689591bbd1f06a7d87b90c2a5fe450889dd04da06741ba967d261650bc3e08813a04a3dac0c38ea88f830e742e18a110a0a1f0448484db1bbd1f0639d877f15062a942848aa08eff1f04286850b14ed0e761ce826d0aaa5fe415181f329f659f41b489dd2db650bc409906c8ee714ccbf7439d8f7253ec30a97f914222774136819d258a1b1c331853323521dca0cec5552db650bc36884fb033a191418d945706ce0d940f992d10cc64ea4aff85330ee6033c075839d0efe204e4758813204e155c80e48eb9eda155c7b148139026155c0c38e9e9027061c755477f808a41ac8018f45209a418477183d5043604fc13293328e775fe430a94fb0c6a1ceca2b92928e771854a7d86352e0a09b42aa96db2ff250bc4ee873b0cbe0a8c1b481f31026220c3bf8f45030e244c73b4883a01e400c1618f389027204c39d86350c2a197c14392d104b25fe4568825f16751cee2c988830cb623ac39d81b506e923ae136825913ba204cb938aee90275fe45dd473b8e76220c23585c50c2a1094bfc942f13ba204c0ad879d1eaa41bc78f804d05fa3d22409c73b2ff250bc7a0473b910609b4bfc861529f609644ee87b9067a1a7c304846b0cb61b6c2c986352e0a0dd40ad906f00920134ba388132e4e23ac49880a30e75204e45388d3115a0abc413927b0586204a441d7f90c2a53ec31a9705285e2774330836923e91fd6015802d05751ede041807f09c509b63db85b904da00fa3dbc7b7261633e23dbc7b913ba096458397f919e21edc5f0477f8efe155c8d7477f9eda0b0c86947738cc6197c31a97ee84db185434f826d22fe284428297f9110607cc041807b00fe0c6c71a84e30d8e4b121ced043200e42648498f491dda085c2ab83d5027e01043fa426d94221414bfc861529f609b48fb96db073a1bc41f283650cc509b6136836523d21bc4016961684db198c32f83e50c6a0e54239802d00f607aa12cd4fb06aa)))) (q (q (ReplayFast.packedGroup 6 0x244cbb88b1092271b0437b91fb0a1611dc43684bf25522104378849327dd23ce01c869f0e1e2c0c36082570a0a21e400c8b0b08a6005438685fd0b265dc4a5c8b1084af00e434f870f0a0a2c1201cc69f0e1e141400a803904ae23cc0ce89130e3630d2489c019002a00e412b88f30d3e1c3c282819d0e36028c1a58913187523ce12b81d5003223cc5d38bc5068a5dc4bd28bca91e723cc12b869f0e1e07545d580a3068a5edc489c453123d23ce0ea801917c9110619096d0867f1b1496240398072095e00a81d5127d00e68db801919e61a7c387850503aa00548db870d0072187c2208257067e0672203c14512e50cfe8db833f128a244a19fc5fd236e0cfc11c945521ea247c20396df21dd095e5e08baf04ae244a220c69f0e1e14140ea91b708822f042298bf28883112401c869f0e1e141400a91b7033a114c2268c4d19820ab490e88f32d4e2e2a01cc69f03aa1c342fe91b708822f045d78bff04ae028c8dd8b3f051a00e2220d1b712322dd48dd844118b124668db8c37002a1a7c3878505033a0ab490e49138146247a475c3af2f9d2316b5689ed023e1b14c1c471f83e6531418d86f088ef11dc38f48b5885a208a455c33f2f4921e60ea8015033a2b32425c1a306e52016234846301092006146825e8f931f24734901503263ce23e4c99b031224ca39bd481227113460c08ec083ab0c5434f870d0bd246dc387801903aa1cdc17684d127ba1bc43b7822b0b9600a498147378d0e0acc3b792c489a30754aa1877502ae00a436381ed1286020c29a84e283ab0c54a5b82e90eea4f5200ac69f0e1a17a40ea8015062a52dc17487750dd90fa639b881e86030d7c5d842bf86be2b7a00ac69f0e1e141400a4257868a2c1a05ec2510aae2c1a00ac69f0e1a00542f39327236e0c841af882280ef06347304015817a1a7c38685ed0bd60c0410580152a360ccc343868d0572201412b83e307d20e2c03b4257aa361ba47218077a47600ba00ac0bd06020a7414c869f0e1a082c0ea80150bce4c9c8db8019057e0c2418e836b11be095c22484d1141a0f9403b87c920be39f40c690048f9346dc3e48e9d1d5e3b0c2ab8945160d1f2634f86e90d8a30e436391b710962b8c57087c90a162002425c25121de440c2ab80a318391f265838ae50b2a06348814257817a0afc1b5801510f202f4180829d0d3e1c3410582bf11be179c2f5801904ae5d043e44825a07a3b0c0ba8ffe8f93006434f870d0bce4c9c05e8287057e0c0414e820b11be1f241b5830903aa00542fe91b70e1e1ba403b86ad0d8a30e4312882510960e7c45585952d6215da455cae51762362460f484b8d3e1c342f385eb087920965838c4d128a22aa3e4c69f0e1a17ac2f383e308790afe05e8301053a0a6434f870d0416075400a85eb236e00641b887c90d8a209437892b909a248e415f96a704ad0afe75b907321ea436412882bf159520963428de307d648e41f0982b1172095c7e182fb21b10c0634f81d5002a1c342f393270bda46dc42583330d0e0c04036831b13450c0600c869f236e1c342f39327002a075405e884b085a0a9c079882506020d8c5af8b3f01460d2c74e482580321a7c8db870d0bce4c9c00a81d5017a2094425842d04b20d8c5618ac108a621e675b90f5031a40ca180c69f0e1a17b419b842d03aa0c040b5879290971e244258c2518b23624575484b8f02212c180c1e10601212e1b18b5086fb01f41be4825aa2651f41bec083054d02f60ea869f0e1a179c2f685eb0e1e00641b7837306360c7405e95130a6e134446281cb08e201bc1f583df07ca212c37495a707160df434381dd1dfa13e203bcc5d176e316457589e100ee27e2400c69f0e1e13ec8db852f10021ff4405915324ca31746128c5900ee230205ec0bd06e6075434f80150e1a179c99385eb0032209447581c5034622d40b5887904ae6152475c69f0e1e141434f870d0032179c993837306de0c74475951b085a17a4c05831b0bd6072c073805503fe22d448983632a15244e85082ff1f9123ae92581cb01ce015422c4825817a075434f870d0bda006419b88eb1049133e24c84ce91d717b419b8373002a179c99381c510f20dcc0e285ed066e0dbc2f385eb30aa095c45a81c10092237c21e974107c622eead384f884af095ca048c4e84af095c60d844f182921e656d8aeb15ca1e0457180550186114c8cc8adc904b295c05ec69f0e1e141405e43839fc23fd43238ffe817b0dbc1b981d50d3e005438685e7264e17b42f5801910f2082c13e805501ce5de406180bd0346457427c8db3091207f41e2838306462b547f08323003211c445d88251fe522ee7fa8453049e09621c1c69f0e1a21e402a836f06e6039cbbc80c3034646dc1c1801908e2548400a90b111763a5c7ae817b1fd122ee0ea80151d3a43bc6b0840b04b121e634f870d0bce4c9c43c88bb21612316a89847a91771a7c00a81d50e1a179c993874910f2358245cc07d13ea13e245ac443088e544cb994879868a1d22425c0c300a907568db81d503e60c6c4ab41d5a36e0c541b78371044e07b401481d5291e0bb2412c82510960e8c1af8d1090970d7c662482586be34a2411cbeb1622110462047bd8d8e1ef23e1cf0f13963ada3e0c51f0a3a44d23ded6e90dd11ec628f8fc2841717b42f3820a8f270d8c516478186c6) (ReplayFast.packedGroup 6 0x25404d8280859b03dc32d83ed08e90afe2b391cc84db159426b8e7284a7525ca7c41f382b6138a0edc6f52e2106760148023048d01d60ed85fa80732c0c66e8b71127e336a00ad3e3002900660ee802e802b07cc00a835900322fac00a835906aa2eac48c8ad08033067400a835906aa0cf400c869f059a151c2aa869d116a01d456f82bf00722c14282870b0bce17a42f585ed04a60c0c6f5823b04da2af2181c47d09e109b6577826d060659041cd83251ec610242078f672bfe38ea192c18b1106071450f4303a0d243441618f6884a750bc4624039802a0d5415f80390e862c0a03ac01506b20b342aa88b503e60c0c00a8355033a0c94408877d007230cc0f08359067a1a7c4e48075304e30d452b8c17014601741294325a7fe25442c9833f187101d64379153259201d2181c19d03e60b3400a83590aaa22d418186c50472078419e832512a216c440889570efa45a2192c71b18f90c0e2ff869f258a164c18142cd83e600e400a8355067a1a7c1928c3315be310461b935b09f6185c30f86050a0a305c61a80a308a6609c43787d710160b342f18414864b07cc0ce8039002a0d641aa833d0d3e1be41568477047214c44118ce30c2e4d6c40484fb1a0214146428cef04b20c945bf87b315260cac0b088ab11361fd2455cce30a121fd665b83fb305645c41c4923c8a6300e40ce81f3115611de5838b0316224d6c1af84fb0a0a2bbc582850b0a62114c2c9932308ed1e0626f85699c1a400222ec361243907ce00a8355003230ec00a835900322f9400a835506b200649d8819d00720cf434f8cdd1616341c11c960f06be1ecc93e919f0cee49e44398cb103e633ec362880908ba33ca0f9c35f19ba1b042b986250f36142c4738a8d19d207dc98d8b7907f61224c10419d8ad2006400a833d00721e040ce93e319ba2c2c683960f06be49f4439850503e633a467d850b0f3515ee321857a833b15a400a8309067a1fd40ce8b1123764a1455e87ad161109661ae921c833b1fd400a8359033a4f8c5f5419d8d3e1e04282856904721fd400a870909f60d641aa833d055a09640ce94bd243a1ecc3eb9203064a46ec3618ebd16cd0c964118cef08a60b3212cc0150ad21fd434f87810a0a08e437c870909f60d9c1b2803906b20d5419e835d27c62a4c4118ce316fe3214677832508a6340416687b30656058412c8cb70a12226a3fac56906be1fd42b4891900291fd601c87811606141458287438a16444a212cf291fa2061c72c41f3863600541ac80390f021c2421281f30d8a15a419e80190d3e14143a1819c884b1a7c2124569802a1e04384836500720d641aa833d00321a7c61d8adf0ad231043fa86c5129a30dc212c5a9084a4dc48bf863b26c925363028c331756272434f933922a6609c2828c348feb30ec3028c33175613ec184869f129a141461a8c17304e114c051942110dd096606182588ad330cc5d58c3b061246ec3619327250a2d2c9d4863f187225340fb828d184e15a41d187f520fd1e063c0935b0d3e1c2c4ac868508fa00542f3932706b217f401c8355067a270441189a313360afa4e0d35b0d3e1c2c00a85e7264e0d641aa882306be1e024d1c01506b20d5445a835f186d266e37b854713922eac61993390d3a1ae43a04781802a2ca41b3886729664ca23a4c7490f0126360ec820292b31a7c4ac870a92e752cc07c49598bd613c24abc01506b20d5445a835f182d253661c89c9186e30ec2ca898c833b00541ac819d17751fd693487f507811ec63d88f96928b05e40b98f82907708dc229883a9287149c7fa47818f022baa49fc28d137524ce0bd81751e7124a60de815e923f03a404249139e823ccc0ba8e4691e73fd441cc1731efd095e2b394c48073247c499803883ab0abc35d9309275d00e601c922f04ae1b1c00a835906aa0cf400c869f03aa244c45a87438e862c145ef871b19c91d0e8bc874310720d7c966853090735e94583474396162f94679871b86be1c6a181c2ad060514c6a5f8de5105d00e612b86c7002a0d5419e80190d3e1d0c56f8c3b129e23cc61a84ff08a624a45a58039258a4d4c3768593097e136ca5f8e0d10720dd439981b50a6100e648f801506aa0cf456f80191876095c4798c3508a624a45a580a3129e1b1c1ac869f06120d941b389c9127e164c37484d911be02dc12c92bf29664dac01c8eb6927f2eac56f898d186e075630b81d48e8748bc3a18014923f00541aa8a5700322a3400a833d245e2a4cbd28a1e84af00541aa833d0032247c917893f04ae305c63f97a5190924fe532893389aa0714445492b81ce03a41ba42bbaa1206cc0d680e70109076e0ed824700460aea48fc01506b22eea48cc33d2f49244e00a835903e6531418d92c491e71b1c00a869f09aa1bb41b3888b8a0a14fa0eac4830d8e1a7c2b481d5111522de0268225010921e67c38173207515ee061934084b309ec45b81a884af09640ce41d58fea59641ca857a807311c423d947d0c865d6a00ac1d500722b4412b869f0e1e141401c8879236e2c1c00a870d0bfa17ac2f384fb00322c2c22988f3248e2c4448985932d8220bc8a995009227120c36386e9097e1aec23b91fb0a1a21bc27c8a1f15fa202cb4a96c10b2a2c22479c2ab04ae1a7c3878505007221e400c8b0b08a646dc583869d0a8e005427d8b0311e6)) (q (ReplayFast.packedGroup 6 0x4a149f1864509c233c459d8f231e4a37e47444f25af325b1c2a04f23a7c6138432292851676559429a8f1f9c4637ac0ca8de49e3b0f3c45749f993f22c1a06ec0db01ba42f2776ceed0e4d3c6e9f1931109c233c4ab381c52dda0544bf8438f871e406a786c8d51f753bee59f8df987d614cc6fc4e899d12354a776c7290d0e501a771ce51030e3c8276ec215041e4122192c41f06493b6e2838e7894ef00541ad49f393e629da767c18d0312391a766c53308e13b162818a649c7f04fc09c8f209c6f14d42784cc1998205d40b98e369a833fec7c2817b1d7d307660e8f2b1a823f4a60ecc1d1a8205d471f4c1d983a3cea755c22d11893a8e76582f09d3f37946a98e97831637aa746cec3207a061c7c44e899c46061c6f54e2f81a603647174e7daefe0dd273cd86b2dc939de56381f7164d39b60c38e8a9cd70adc0174e67abd20dd2731cd531c46063c6f24d4f9a9e408272fd0331cb73adc0c38f7e9c93404c7cb82fd20111d0e72487431f0a05e47994e2782e606247f64d79942e0d1c52248399aa60e0c41c81731af127ce06f89f29aa31d0c6a88e269c931d0c0b9818b1ff51d0e3a18fd69227244c72492f69cab05ec0be8e9c9ca73cc40c98e5e9c93244c0b981871cc139067e58fa70c8e3f0a71ec647222938e685382fb216538d617f82fd21a938ce7dc8fa505f23eb2715c31505d5389e87e81771ff501ce07780729c473a2c76186471d6d382e037806b09d1382646283749bd737ac7a94df991ba13a26f5cf890c8e3dfa6f3c1cf05b61baa6f2d1372182191c8a34de194ea11345324da9ae2e43126cfc6450a9e1534c3f944c9b1b00542834d8981d201ca41ed86b107935e67a986471f1135ce40491c091e723cc8194d619ab2403241ec83d207120e61c188391aa535667a981731fc1354e8e1900c9aa3062c0c881791e4d0b4e169936890af215c06285eb004e60ba6a7cea3030e3d9a4c6d1c1131a0bba64acc95118935060b981871cb525ee4bd82ec92b3546c0b1895892f725ec1744d398bee3502690cecb05d929a6349935694c7298c534844d14f134461f396729613020c5844cf385660bba678c07d00f2139a59dc3ef0b9e2c2603f84e692332c2459d904b042e42a241ec83d1e5a05d472048c582ba0c7a41bc837118a24647298f22998339540c38f24992b020ca3f4c7997222ae4300903f0e0531be6cf8d551af2353c0b98d5298db08bc48f4c6b828a476a62cc07b2655314e6358c5318b238cc0cc8f3c98d731ac0c6818903223902635cf5f0316063c71c4c59832e5a147364c539cce5a1479b4af38b36166464a4abb95762bca626c3e1078530760bd8e6a983755b40d84c15847254a234ac5ff0d2a535ca704bfb8c3e62325fccfa9218e0bfc8424bbf8c8a2fec2cd8bf8976f0544ab64baf8c021814b5d4b8b8c0253ac5c54b919a725a046984b8b8d3641d25acc033006e00c471e4b3583d6517c59a4ad195a22d62579caf31e3604ec79a4a6994c629a25afc645070a113cb1949b3841208144d94b0996762c22568c0df15a12d6656880e301b639aa59fc43f07c22cfa554cb5915521664553493196be24c48674b5f96be3eac17c8fa096bf0bec17f908896b3166cc294b4f8b9e171c11596d8967f18fc221843f07f20f0259ed2850c824d0255dc13f15752cee10d821304322cb482b4b3983d600b40e8946096132cb45844b358aa61a3a596c2092a3e26ca584c215043a41423e0c04d0442021239bc7c10e6d2c0e06e80d11e1d2bde06e80e11ce12bd65038e0c929b19144a68ab9957233aa579c141027e04dc7c94aed9bce1a3a48fc049123d2bae026808495b7089c11682e895a32b4406c80e11d112b4673180dd201529de53b8edb01a2398a560cac115b62b42531c453089e298a56dc0dd01ae388a568ce6b01a23b72560c0d901c2034c71541e583ca0bba55dc14502723c72072c04901ca021255cc5991a4125364a6859b2c752a86113822d05dd29de06c80d31c4d290e1f784e8944718043498b2c94230acc15a8ecb1dde0e2a504c0bb01f1281e31e96b88133090404c827e9407008c09749f98b36165459249f7849a2c1a4f9c0d501b6388a4f8c14f2ad9279e0238de093c3098c1338ec493bb4b4414f805493b7054427449c982b655f240ec3111039155e2ab8d1293831084aa5874f13d50b5e0e782d70d1d26ce4d989c10436083484549c1936641e410890a89367083c10e82192101268e10e96c49337413c1f7936a92d708840ff4965975a2fc41b08b3c92b3463401746178d4a185cb2e932e92af0d8c51849518146289a41bc8c5031a20da4a6cd0308a6113c638491982fa060471948c59f9e35ca45ac42912c910361e5841f12c9102645a840d1d7e1024757440d8816103488f48b5a2363adc207913691573c5c211841f1e19226e4f3824f849e3582441c96b1d15213e34984c3304520fe2e383e323b2596a408c12f03511fd618a83708ca31944017477da07206647384743a07205fc7a0471b89aa150a2f1c9b31b4d16c63508f508acf20fc435456592de11b4237884f11be0a8c1ba44118c06202c3eb84112f8619222aac15901ea2362298c2391c9111de8cf9153055e0d7c59c4415839e5bf219fc60f2c610cae9e6922a802701240094325879655aa0e9c1d303d50c0e1eb96688137) (q (ReplayFast.packedGroup 6 0x12340d892bf0e8a59840a8868f010a581cb758f83133622ac72f894d0e9d355e0248d8898f331e473c4c93876a00ba2c5c58b1aad31d67028c93089e31d26f3c5251cb5351617d8f5898f357a43a14a2fa5aa28ba556c37d2efe13aa517c0a506d20d94b3e8a2f12562ab4931910b0a0e13d2556cedb02ae3024a2c81ac945f02941b489bd145e141c28b8a86945f02941b481af2cfa141c7b349f9a02640a417d8f968a4b147c7c381871d81145ec3485172066146489c45178a2e149481d49c58c02572c6bf469f8d3e13aa4dec645014a0faca3e45858c3e187455645718ab20d8c51740a58ae202943228585289a0fac4de854d0a9e154c00a835903e23884c4589f8814b02942b886830b0a51341f589c50c8a26f4b26854d0a9e19f427d833d097e38846b38d4518f23b0c6de4d45830e361a4e2cde71b05161632285712c2619f42f4854f1e2e16141f78d45138a0214341868b002a3c64ab188c90dae0d6a78cc6450ae2584c33e85e90a9e3c6478b4ef39a1e3d7a703c5eb22b938162298c929a1f343c13182671de51f0e7bf87c31c0e3f0a6a9cf6f1d5a05ec7f8488391063d4a508ca1127cd15c60528e051aa60fbc32296072d3a01fc0a885cf0d9a141c7c984830e0e1c247bd85709fc745748af8fdf880203221d4c37b07920ea27eac1871d253ea681589c1205d3deea52841526d13c6600a974c9aa738146a983eb0c8a5ada71cc09122b9354e702955b1e3239b47118d53181237ac74481a11ee9354e0528e410086123471185071aa6563c1b383c706b22464a178deb026e20b43ae8757115e523471c4f199c0a556c78c8e6da5d239b27bac17b07053c8ea0f92e90365354e6a98e229e33388caad94411aa7354cab18e889d870d9c375474f9d8644bc8908f1913d6021c3a780b09d3f3abc0c38f769d2f3dec0c38eb29cdb029c049915c9c3739b47a94e059b1a02926f3cde7285d354e7918d52872f4afc21f40a58c8a02947d4944d1a8a381470d926125d2558cadb8e78814b02941cb8e9707de563274bce97014a3a7caad92e89d3f0e5c052960702ae1d0a74bc397014a581c0ab8e789cc703b4a204397814a3dd4aad9441072e398c0528d531bca3a7c0ab8e969d3f354c6f2955b2bd63a5a731c397014a556c7ba94411cc50e5e052864522ea61f2052c0a51d3e1b8426d8f753015029674f86e706ea1b8400a8fa909b61b1c26c8f75091a56dc0e580ed01ce1dd46a08483072e10247e98ebf2182029478a4e9f9f52379400a86c72b6e0dd4afc8e9e9fa73e144168fc69ee73dcc8af455986ba15622afc6350abd02d606b80b4838718140e148fd809a23f27e8c6012f953f3e09b94909e3703b478d4d398bde34e27ddc15327713ede34287749b875ed482e44858092370a1fcc3f909093ed631193c285971a6c1654f0b8c3a6102783c6cd1e1533160e78f06992733142268c929c7b38f48864397872e585c9f695b49f57021476588c89eeb3dd47d5954f23ad3eae7ba83671eea05747d5960709d60fac74f4fab9f523dd43738e9e9f5319148ba84709f4310742ae4f759eea475a2e0c6a10b821baa7cdc22b03b93e4e9bd957f09793e261f395a09f074cbc8fb83e7276a4da27bacf752b5a0dd27bad17523ca17ac24195631eea3e0c3858f670cf606840ad952f09793e0e32284711cf2056cad496071bc93dd68f285eb2c825c0c24189090d8e6024829835a9edb33acb018cee9ecf558c73c455d9d7e3e1478a855d1f8d3d8e86e8fc705fa427a2aec55d10593d7e85b8fa71ebb0bec8554b2d887e4bb42fa85ef0885246659689188e8b12b40d8432f865e0924347400380064722052c7590eba1d143a680a5051a272a7adc2651cfd3d569748e789ea30fbc36d84e69e9f43747e382fb22213d1689c947121853cfe7e490df05f6444a79ecec515212cee5aa8b3b06ba318259dcb5517452bce5798b3a9e7747ec8fe8d749e6f46b40d64f318aa2153c2fa85ef305d3cbeaf081ba84fb179c2f6827c9e5b3cb47978fd503223fe2797c177030a40da796d0191fd605e487d4f2ba15e43fc32390f2928b3cac4a28fd502fe3cfa4a2c94503163cba795cff91f0605cc81b4f298bfe18145834f27804a029a792c0eb26a93af6c3890391d7e05d47fd4c979ce2103c8154b3baa72325a141c6451d7a3c9475e828302ae2cec67895ea9e37495ca474b3b9d7a0a0c0ab95fd0c8a4a1459d8e231e36354cab18f2382ea0e0a78dcebd0506055c3229285167657f4a2684e10a6a51243ba868509e53c5e1f78efbacb6171a539cde51c46060c1c14a1b943628c45368a5314e60d1c4dd4ebda64e17bc3618775050538de18a83768c7f03d429c987a8507559c31f82831c6e4c449d68bb72e3138de141863f01da054492b812e90af1edc15342838c7e59f49f1863f250a19141418857283e3bea42bd3e30c7e215c67892e890af215c9f182830c8a3b349428b3b10710a0e31f93e310ae0a0c97488570e8537e64558a7490af4f8c42b88d70e4e1a1439485f11c6d22ae45591251e2d215e31f88572622559ca9981b090af4f8c42b4b3f81ae038c77c4283850603c42a04857838a138231fd3e31e463af434286450c7e37e48b9463fa50a4f8c78d93111e463af4341863f167e33c442b4f23a7c63c8c3228f25a6222c2467882a69e47) (ReplayFast.packedGroup 6 0x321c2878c689f27073c1768e878d0e1baa4e4c1f307c200544e4904b02b65164bdf81611d0e05940b490430ca200b46908f9298871a347214c2bb08e310c2878c2a9d0f3a1c1b495a919d2141c6f25033809a09ec819504b9d0e1384824d043208b141c27950438cfe1a14375503f9f72435417e909a9a5301549284d259a4a34a281ec3eb03e538f671e90b6a06f0fbc0f94f759bd63dd4711503393be27444f28983130a23ea743c01509c127864f08e86a04f17ac2f8967e9bb340d46ec8ff69c5f38bc0688ee0a04735fc546425b87c6096c45b5021af62342280eccb3098632a280cc22903d5403e345988705e1402e57384c315c13a6674c8c76a007020403c84789fff30f42618c329d8f2f742618be68e6f1cdc7ff494392863f5a39bc7371d8d3ffe39b903493ef438c82d89f71d2916f62de85bb01093fe61f296729fd73f5c28e8ffc9fd310f4afb843e9f6318d4ab883989e5b036c06a8e2884e3075c13882468dbb1b8c36e868e9d8f40ec28d90329d33130c6404dd982ea3aea6a8c635053e0a949aa92a4962714545898015150e37647b64b13962614547f44b138a2a2c4c74c8ec72d263542763d6ab1ff13a667968b138a2a3ffc7e08b1f1d8e0acc7f58c0916250c666fa831918692c4e7ea94b321f643dc74c8fb109322c4a7ffc515150d3fe63bf8aa4964300547b64b1f963e0d441a48ae2963f2c7c1a28c508b6b2c841af8ae2876316d436283b126d53fd60c7901a9fd745ec7b64fe99bb22a1a7ead5af19d93f4e0fe96109f2730d458282392c1630d46768bdf06861a6c15685d6868733b461a834317bd3e0e89e8fc7093644aa235c46508d647420e9d54d03a65842572c36124b12b562808a908efb1df40c681911d7d1f5656a87d515c93da67b48ab09ef70fec23843878d8a0e1a7b4c35f14b529861ae857114c13d9e1468b7e9eb72dec2618b709e931a6434d8be09e5f0df4a3e4f19847e56e278bd3d50d0e45ea778c3e507be0e2a76bc1fd04fd3b5632d837699470d445654b9798460cb46514a419482297a5cac69327d52d462f6827e8d3b2e5c5a8832d1729178634e85e09d8f4d64a598c529bb305ac6ec4ec399c62ae62618d0a8a431484c3045158a2a38d218cd60b15710c5e18c83169cb741bc3744e35a07244f428e91448a47086c92d4521b08640d429090328a2b145481d85232281145628a851920693896677960b186a2ae467641e586220792508c1cf09062842702c32d1a0d38062f585f10cc136fe6939736849317dc3458249067536265d2835d18c5357ea0f80a92bfe024c221494591a24ba44a24d3d9f0e3b040c3903a83cb0acc0f24ccf9ffa3b040bd8f86852f0a5c06f8f2e99433da47f7817b1d4d3096650844b199d27864f08c2504c6099c7124c259eb638a24f0c9e102f6309413182671da9309676b82651fb527864f08f4904ca3b1a5b2cb6506ba3092596d807165934e64db985a99ef17bc2f48e010cb92ae60338b72945f18dcba449bd8c6a111a4dbc3ef07d6198a4d8cd470bb634f201fc015007d1b5e2fa875522b900fe01f868b0cfa26c436389090dae5d324d8c35b062a00fc345867d0d8e5d34ab182ef1b7e1baa450d27d2b850a86024804f087d00fe150803f09b613644848dde8543005415088a100c62a32450c5072e050a869178015136200fc26d84d9136e0a846ef829f129e227c43f833f11010a864db89b1007e136c26c82a50546228214dc29b054202124dbc9b1007e136c26c83692cc2377a4d8c015007e136c26c80631a0e341461d89b71c1a2de419f8b0a8ce714049df460b8d362f7a18bc317010900fe01f80150a0e5c3201fc015137a141c305803f09b61b8437380150a0e5c0cc0583752b6e3d3a305d38323c9105e13395bc807f105c36389bd0eea005426c833d0a0e29dc18a803f0c1619cc5828c352b5e33943d2c699136119ceb6d82bd0da2123428090c1223e3e1486e821902820c3c3d287c50eae3f4c2559145145e44aa305c6c7039e0c5437585af002a141c6768c83161e30fc67b90230472182c1af867322ea32d2517c50d13d517068b6885c882f1b1c4de801509b20cf46fa8a2f06a6343455c8663089200fc5888beb190a33e430793c90146078443087d70ef249bc20b403f8d42184c01f95410b812ae600a8df516222fac9e492c30b2616e49ff8cf8945f00546fa86c7137a0cf45178a77039e0c5437585b90a0e2c446778c8519f2357c43087d7242645d465b4aad804a5d7a517c9bd002a29dc55b80150d8e073c18a86eb142a26a41ba49bd80c626f45174a63a8523afa517c0150a0e018c53b82d32b6e50a463f871d161526f64db8ef11519149623b885885a70c541ba403f807e1a8496782d326f902961af8c5a80c70294292864506ca0da469980630a9a153c3228dbd2e6e384455c851f1c3d018e3228d3307d61a0c34484eb02a22ab40318d38929b3b8c7cb45258a4a28bc4de80a50c8a005455691750e12190c1fd827325491ec67ea8f588e9f507c0d44525945e02941b48359285e31e451780152ab61d3c0528645283e27a41ac942f245e0d541b48365137a3db472f852525f240ec80495f51c6a1ec23a7ca2f06b250bc0528369137a59f43a78a631cbd1d3e24180a506d226f4b3e8ac1145e1c1c3228015155a0a641ac942f2ab6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fa22b3cc630dee159a591c6c10bc23434325c50f06be444a0edc1c503b61b140e787f5062a4f749b0833d10120dd437584df16462bd414385930c96309c59c867910c2216440591532d5e481c62e4b398d3230da325cb3917ea341c310864b106245ac5ffd2eb16fd2fd6033860b16f12ce65fa86991959076e2d48b3903b62b2e1a8834f06922b2a0edc1db18823d24360862b0a1e53f43038c3683b73d2437a86c1055e611c683907503b6217c9fe8bfe83b718040ed835b1bf52ce67a48b39184e2fd6c238cb68acf1b046318c570ace2ed22f0ccd518622f64664835f055e0d042f04b39869e0d245d445678ace481a305c35f08ee349442c8d7e8b531b1435093710b5259bc404936104522ce20e9c1cf062a4f749b08780817f074c05f93a303a648cc30580bf03a62fd46758c3526225dc419e8ce916e64a8c6734bf5802a02fa305d28503a502fe0e9923303a60f7405f454ba9c6599c0e142f7ad660bdc4a540bf83a602fc6758c3519d2335c67683490d2641d44309279101633ac359960b19d24a14673861d0b325c2c2bb864919560e7c22483fb306111fe2a5847f108102fe30581d3017e4f625f9d6670c912e3e3d986391f69182e0e9834319da2f7c674860b20ea217c9f1928519d6339c3fd85992c41288e0b58a22964318ecb3b483d86c220f258ec6870dd9288e1aa83350d024972458c69b126d213620083ff1a9a00ba0e9c1d30fc705ac81b46dba1f23ecc24c910083a72c840e945b5853e3dc42d789dd0577201c331424f853e1ce442681f50b2609f496841d3986a33b467781d3017e16d41278f6d05764f747b642bb853e18dc18a86f106ea170c2e29747037a06940d182ba849f0d241274679a61e1bfc3078b068b6b0d2471243b18b32288a0e9c1d31ed90c66056827a83b71a6c0ed42858636030c2bd836b1485074e58f8cef03a60a146278cfb0c4a5da458e4285986a187cbb48b04849f182cc2341d386322e3c18a834303a634b46958c4f17ea1a6cc2341d3862a0d0c31e81d31a5e314435d861f055e0d7ca6e8679046a4aa414241d399de0c54038861f0d76180418a834306360c743628a07017e1b6c458936d29fa2fcc2c98c2b26d6030c1d881d322aa0d6c2da8a430fc63834672824f1b512fce9b988b0971f2c7c05f8cc1171e34b46958c4f1a461a64c234b8f863233b405f8cc117e62e3c6774bf38d3233925c7c61f0d7618043628a0720ea22c4a7e88610b2630ac405936b295252ec1db8ae59dfa45c2458c61f0d76180483a94fd185621844058d750c920a1c224972a8db71a6c34c8bf286332c7c67483191a5e31445c78ae511610c662c483190db5330636286a1298521ee660887a9b0b106c90b4d638d2653d4a0a40bf817e1382692d02921da05e40c5818f1fe23dbc756954f1ccd24f60c9893c98d316e40f648359ec2406c0b98fec8b830d842e0883498373f648064b8d8d0e5262572c61f171927de09c81ba93c73a747fa90fc92b721748b68ae48dbf1b7c1ba40bfa7c602fa499cdb91b0a061c6b14425884a24cc73481731c7525168168f79030e3ac243cc8791ff91d5634486830ea921ee79a8e6502f63f3242bceb51efa061c818483dadde45b44ad480d8a0e3d5236dcd7f10b2454ca808cee817f02fc37380150db605440ab880d035a399c76d46db817e20344f183ef0db61b846ab8255983606ba05fc9e3101a598400a8255017e20f40ae90432f651f2612182b703b916061ad87c8817f2034b308ee704aa278c40680bf02a25c74bbf40bf84aa278c4069661002a16040d681af025e549407480c3017e042c1be8085014e2a841ad88368b0309544f1880d176e5c742c08856907b0a8c5068c4284ab203412a815d0dbe1b944fb880d13c6095418a8a4313da03a41b2801513e23c8c406850718a50956406801504aa06b40d79525283e141c41e4255901a0dc419e904313c62edc0d880e91cde09d414c829f10f613f41439661002a3b9c0b2835b039e1bac34386ad0d8a349448f815705de077c2838ef7128a07a463482549a4b00541ad81cf0dd61b1462686ad0d0e0cf48218bb707ce19440ee81e903be3f5479f825599d256ac7948bfb1afe218442c87791016454c3258d2523f216d412a82391869278e40689e3062a3cae1b980151b3f5984773835a948706bc4f881b093ef06b4097810d02164b6a4f1c80d06e9249e5db96ec901b203427047558d161d5496d480d901a1b9c0ad81c106ce00541b5831b062a413c9f18a43136e198cc3a8f7111be004c94590330042007c4f189e5124e23ec31a8fb1069e0d8cab980ab203227dc8564a4382b60704406831b209e0c541b5801506ce1b9437386df03e60facbdf8ee7068633a47958d9f19ae526472084a121e1203681e880c939317bc6ff8446901b056c0e089c9246620346218a4307de17147a34c438c6a0a844c197410cc920364e4880d02d6056ca848c431352290a621c15b0cc6260c332836912b2310c19a480d901a13824c1c5eb0be21972406c9c9038241240d1940b209626a402789d113ca260c4a9835f0a1e2032825c01502b6198c4ee836905462c7c8278f71040a16247d7d0c71f5e0bf48475049939200540e0815b2a1241bc8245037aa12411a4e4d0371391321e82191709393412c0b589c909c131a6ad58cef0a06) (ReplayFast.packedGroup 6 0x176072805d187633740ed86431abe31fc585835f2309076e35c8349055e5b5202ec1db017e039461982850b520b8c0e2861f0c0241d4430880b09765954b53971d2ada11240a7805d0c9d12ee17186b90af252b2142c61f0c020a1434d8c171756140c18a8adf06a250c4430877910165e2c5a596a724ea4002142c1c50d7212ec19e834f0dfe21648a991fb06e21fd433c82850f111bfe8d08c168cf318ec36296b9038a0dc41b980af063a1b9452184dd1aad12ee35c81c50c3e180483a94ad10c2202c2bc80c32d4e290c25d457986c62d2a0edc1db017d12ee22483c389760dd21c3c6af0d72311a171c6931879063e30e85990af215dc0fa839f1ad50396072923301ca063c05f41e3a5ce2c620e9c32d1975063e1c3818f03a6258c0e29625053e5ee41ad831306223b7cbce41d3870e34340c783870786074c1c3818f0786078c1714641865a34220f1c1c52c4a5ee419e8b290c81063e1c38679174a33546318ca71b120abc0f187b3031e5ef20f1c3f30df208ec599861104be078cb518287136119e61c38c3f0cf20b8c2ff85470dfe0d141968b2e8a8f0cb45d043878a8e0e1c0e296252f720f0c19e97a709f631046198c270a1e106c61e4547870e31042a38c170a061cc23a7d83710b11cc661e8b4b0d2624da2a3cc1718661bd461383f30a8d19e60e296610aca39d44a384dd1bbe1994ac290008a8f2d2c4a78363130a5e7c61c886f0c621b142d88adf03c630da1c3c3870a8e338c1e185fe8a8f0e1c1a481c52c4a5ee41e186792cc232dc642860d2f4e13ec0f7829f0dea342c3598693055e1c14430885f24f2093c68085db0d5633e42a3884108fa208c1888313059e3b7c34785431ea2198a33cc3c306920714b1297b91652109c320c50f06be5e7c8128f6b10d605ccae04427865a32ca20dd7870e6250521e1d6252f720c541ad4387870e2dc41c38ce306920d846548c770c1a140c1f9864108365d94a214387884e0e1c5bf8b670c56143c1a48b5b0c1a56c45bd4387884e07145b38b7f16b619e41c3850f07862dda33cc5030c621b14b5c85b1157a1e945ba4427884e19e44d78c851a161a4c3d746798cf232da395c999065a264a371c0851bbe238a213c3490dc61d3c39584268f5f0d74320442784761bd46808c850d820d7497581f70c1a109a3a7ccb706920d8431686b9047632bc0fb91eb0f6649f493c887311ce2172371c6310d8a5ae42d886e30e56321467c835d0d321902395c3490dff0d84bcf87af10d51b8e65b8c6515fa32b428187a48cf30d24033860d18c919c65b7832d16d519061a485031b090f1627d872a81cb02fc07293e3038a1ca439383c50be219043428cf1124e13e21e2c1c50e521c9c2a185f10c821a14165c4f902d257740d897ab2ad903960728ce301ca0b2c62497e5189232f4315976916310b2e0728c3319ba0d2423b88591afe140c63b40e5878a0394686418f868a2cca072c0bf01ca0f146838c41031e34041a482cb0ce2218493c970b1a1519c61a490750c971a4c68542cb8c022fec37a8ccb19a61a4c2cc86ff10be0abc4a5418f996e34040e2838706920e8c0e2902f0c020abc1658739102a1cbc6bf84fb02f2063c2a08ff32bc63aca165d10905f20bfc86b8fbf062a27c45f582cb1fe50f1607283c50c9602fc66686711a7d192e1e280e5187e192c33c83451ae119e65fd976916010f1605f80e5078a30e461386718a1e0e8c0e2838722590f1607283c5017d182e14c829d13fe4f541ad43c583b632c40e283870a1e33ec1e1c35f0746441a1c3cc4d078a452c1e18a131de2150a0edc1c50692182a072c0bf03b603920e9c32d1a3503966718387189234641968d1b06be276407281d3170d11762db904283a7117464740e583a6039222ec2af08ba2c621c3ccdd18660e1c2ffc32d19bd0e1e619835f0d760e1a0edc1db017d0b8e1718cd0870f0d2423b8859055e176438184fb0d8a47ec193886b140e45ac7e093af03fa05841c384f48acf24bc5bf4327869218048fd806710d61cbca5841db83b60c9c6868c3f065a0d7c668979f10d645acc2b4327864e31041938d0b1a0e1a4c1a4907510c21f5c65b8b110ace32122e0d20316610c9e36081c5064e30f434985c1185a481c435872f2342307a2e0c6010c3e309c28795b10b530d4456f4327865a0abc1a4835f08ee340ca8085d910b221ac381916b064e05840bf817903063ce473495250e9d159e2819202884b0d042e040e581ca0714b3086c50b52150c16689ed0dc6290c075941f11be10941ef816926d65772072c6c50a9e4d84b5685ff038a137c2b38d5706ea0c6cac2801301ca19ae7448d04859b0dd416686f08bff07142a186c526c21bb423a80eb148516a6372835b06e1159ea4c81b083b7076c2b38d0d187e192c65a45678cd61b140e28567039e1fd418a93dd26c20cf4404837509be19e457a885922a6467c2d48c41240e309a2d4d84717fd159e2d48acb0acd17861a48baa8acf19c43358567186e310461386070c56143ca7e45678cd6611c41141db83b6159c40483150b51159e36086c5038a159c0e787f5062a4f749b086eb067a0dd426f8593050e2bd42f08c6318ae316c5ab85ff06c63cea2f0c2af0bc23434157862b06be5144bb485d91e762b0a2f0ccd528a22db22b3c6c10bc22c8c2b34b398682)) (q (ReplayFast.packedGroup 6 0xc623d7c8610fae484a3d2d7dd19211cc65bf862f1a0e1cc4b7b47818b26100a2adc55b0b911bfe62f8b2f1a062e8449f8d4280cf559c03345a9898660ea2b3c6971249019e03385670b521f8c2ff8c328b532c6c0f7845d0a26138476185a91921159e033845d0ace1bfa3a9c61509865eb4b9785930892214c20145678a16144c3f184e10ace1d4c1a58341201645022b3c51309c2142c2b387539d8e45022b3c51309c2142c2b384ff262e32022b3c51309c2142c98b87e30a16159c32696491d81159e2858d030ace609cb53886b10e21124aff916b0e6614bc7608c3d161a05d49ca46ff80ce1bfa398cd071ece2c4237fc45d0a26138437f45a9814616a237fcab903de16a464280a3162116a62d494b31d7516a61fd84f90cfe1a14b568ebb1fee3e04a1481732069151e2a38b568acf1ae461e89c316f5157e27f8c8486fb130c492406788ba0df42af8066815352cca1480a88abf00542af86ff082b16a420a455f802a142c1fd855f0a265c940b292e90ace1bfa2bbc33f16722ed22b3cec1031a064c81d95191f0d0cfe1a58341069e2ba2033c37d002a1174289972502c205aca5985670e620cfc30f8baf00ce2b4c5f78bad12ca14c219fcb151706346419f8c4480cf2ebc0338b19082a323c41d8b8680cf14041a7869b0aee21843bc8753055a019c2eb8239157d1d4e5708c192f162d32398c7310ea64eac60585010f011d4e5d7982710de1de43a98ad717922d0c5da83452f151d4ec13886b0e5e140420c94ab19451cc628586b90e621d4cc1396fb0f49159e061856730551e961ad87a5167224e474d8ac701462d8a3d2cc2315d25e345ab47818d7210645d8883d16811d4e62d8b9d055a256a398c50b0d7214041a7869b277e092c42c9153233e1c642ef862d27262d4a221c44306a20d3c56c437d88ba00543f1840506fa1bfe00a87e306b6193431a801507f6144cb9286ff08ca5d044dc81a323c11bfe28983fb0f020054b9285072f664d643988c5286fb0df4c15845d0a26030c2b3d6a707be1e921bec7e3002a1bfc22e85132e4a52cc1ad87530a0e5ecc9ac856700fa020c1be85bf0cfe1a14629884b1e961ba23d2c8dd2bb209523c0c049009e26f23a9c45d0a26375c28393592f661cc471a91a91ea91cc633f81c103e6219237fc967142a282c4a0892f1221159e2898df50dfe3104686856717d51bfe6a58b4518ba352c6068261173d1a5603e80a68cf34ba4af18cf10a8519ae9ac8c528a9716642a5464d8c6a357a305c6932f0516a61a7835115a5156e3ed872f0ab515de2ad93c915e10e261c4956e8a4b029c1f4445d8fc60002221cc1306962cca054c0a90156507c0118079102110565f7834b1631104631e8280880f4d6497483e887fb39e4a8a8ebc81cb039405f43b78b361a52000c0bf01ca00020eac44d0821039628281c52fc24ca49ac94b31cf1014621f83e3130500060288c3f01ca559c000414f83063f9a02ed01b1d3a05d47f6400180a2039405f8001038a017468696a708ce118c234864301860fecc1589c92afe0edc36783fd3042029c24480c32e3a0954604814f00fe0dc42e7835b082a073c2b781d506be4bba11ec23d1dad0edec1583b7009e595477e823d1fa50fa6bd4893d071d0a160e7828483b73024489405db056013c1cf96a708c6030c0e2965503b6290c0b090010f020dc43788287067a182c2c991cf0d5a584411a805d07d218942bb881522d647aa1f4cc9d07d22c9a1d0cebf21fa064c7c243879d5a44440ca8f6e8003000402886411a1907565c88d34800302fc0e28051017e03941c384bb08ce112436881db0002110c29f84fb0a4a1bc4ae4859322e20754194d5db06ed07560b0833d06522e945c3890b16c62e745cc8ec91a2e4ebc30187b324fa49e440588731056193439083a10942075456384070f690ca619e816104760ca43d9877924f2209c22e8d3e8a4b0c240578315121a27f449d83410f5912ee1af8d88888714cc26f91730886410c18d80131485110e29996ab09be5164af18c5302d259042318469138e3eac1ad4387817e071407280bf00a2110c18d8387045e0dd21c3c07b09760c6c4a3904322e251649748387039e1bac3438aa10cd50e1ea2c835b070d117664e978b164d110e05f80e50a860a844ff80b9128e09521c3cb39071d076e31d86c52d72076c234846311be0e1c9ee835b0cf10e1e31d86c52d7214cc73d845d22e5076e1fd81c50c761b14b5c84430a8610f405c89ff09ba0edc46f85b7208655440fd8ae480bb329c1f48b3280a30394ab380511882014407280bf00ba119c0e285432f7613ecbfd87a12d4e02e41f084bb09ce32140ae860d0692342c349870510c21de40ed874929aa40020edc349055e1d4c588405181ca02fc02e81db0c6a119c0e285431abe5fec3d080b907c212ec273805102ba055cb5380b909760b8c1c38467038a150c31a8f892f7613ec25f91f506e22d5419e941510be21643fd91530db248ac17d8f0d168d131e34986d483b7039402e80bf08ce0714bdd84fb2d4e076a25dc467038a150c150894720de310a0edc9af06922d6c292940c80bb01740ed8d06850b0c5c37641db80ba02fc0728c4103b659540b0828519090fa611c83e9202d0a162818349281a21648cf881f04722c420edcc850a060d246bf84c710b1) (q (ReplayFast.packedGroup 6 0x32e2132c44f1915063617a80a9002a2f9c05480e5031a019c13282f5246600542848d03089e005428987270e521a142f8847109f252ccb248eb485eb02a4072818d09860054284851330510996054801501ca09940c682f51a06342c00a840319010bd6054801501ca144c2708265031a019c17a84c30a2611c41fa91348807142435c925310de202c3ef86f7089e188427f83f3085e0754434867519e90fd62278c2485eb0394261818d1b4e21b43fd856684cb02a451180a9002a03940c6851300ce09941d383f5002a208c37b862b05ea30f46408b0d19ea08e490987d90bc90bd628484c30b620bd460b43f58c6218542d394cf0d4a56ec1f2917e85eb1a5c359875305e90e9e27f855f19020c661968c1684cb02a400a80e5031a099467e8d0118fa130c2d842658152185400a80e5031a142435e826506322ae47ff8e99084a205cbb18f5a8633005418c8c3d188216c460b43198d7a142430a80150632342c6408425102e5d8c5bd43198d7a14242a48697063214243a94319855a0d0417a88a916222dfc308831885eb32142128b5a84cb13ec27f935b1d32320416e8c7a84c314242279750831b02a40c6801501ca144c03384e1203a2f3400a8cb324665dc40f1c51308e21cdc1b3830b21b506360c680a900ce078c00a8bdb17ae0cb45d4424b884e309a0f1c06718ca019c05480e5002a13fc0f18015196e309c65986b90a16109434b875316cd078e28984711962144c2708453203a44d20c6c0a906aa537c8c8920481cb0394054c18d01522f720dcc5992f0647fc7e840a9831a02a4033845d03724a145ec8c050746142491993e31816303c14184c30b32449ca3c913e83730634054845d03724f8c0f1923317c9078e2848501109e2f9a0dcc06708ba14040c680a9250a2f4c91993e317aa16a45eb418d831a33840548067031a32a422e81b903c648cc339885f0ff6340c34d94111249078e9428cdb069e18842278b8b0b32337a0dcd3e301510636054818d03724f8c94281e3246634120f1c45d1a121a5c261935719fd06e622e80a9031a19cc42f88630e661fec430834f0d3648cc9f18261250a202c28085090c4218042278fd13046193cba8885b0982131410d81b919fa0a1c93c87df07461ce40f18431008a07d43a580ad04ca1cf413d890283c749e43ef83a30e7210ac21883f52a9106360338cb50152019c22e93e30ce6217c3fd869b06fa32ca054c1e300ce02a45e78bf10c5611742868bef0a02105456986bb09c902a60f18be900ce117428081e30152092c17a920710de21ac43887d70e5e1ccc0c68bc70d264f8456642f58a122f2c60886933005092e28086f517b6246c48e8bb917ae1ae4285860d27661a4c2618b9510be21643ff85290a5a1fac3fd915308aa11440db84030db2499410e872d05ea0bec3e2847f074e128a054c45d0a02092c2ad920710de21ac43887d70e5e1ccc9c4818d178202a430992cf0b724d949688f71166e26145e140a988ba092c2ad920710de1f5c435872f10e21ccc0c6880b0a021424289847101522f145d3834908310636280860d031902a6280816b01524f3c37e87030d220cf49cf94df02c61a1c297455b9796092c22e850115b2110c3d79430849711745dc85010a2602a438e8ace831b465ca06818d230d078e03381e30496156c22e8cbd1a3e346c6d3886d0ff6346c34b90211249156e03381e304961f8c2da845d0ce621648a9855b03a7074c61445b588ba19cc65f88610fae1e92295c35b06dd09a63208c3e8497019c22e82690496078c2958d090d2e481c43687fb06f916c627f88a88a57117466884c308ba144c63984ff160202a405184e11b6d0c661f9844b0df218bc11d97212a521f443fe919702ea14aa134c24b1a19093e225926b2425092e0f1806708ba140434d834f049e1ae4285824b0ce6217c42c87fb22a6481c38c85df0c5a09a41be9847185d09a634d867310be1fec130837d13262dac124816b18062bfc3b6884d18e209a40f0923f0c26331a130c37d1a05093e22e81e30ce6217c3fd869b06fa342a0f1c06708ba144c3f18261049e0c646618cbd18920d7c0f1923486c30d8445097bc8633093c13087e300ce1174339885922a60c642adc50d243d0c661a7869b308e30a2127c06708ba1f8c13083190a161ae42ad8c3f084a16c42da845d0a161ae42128341055a0c642e48c9d16c6093c14f8637102a55cc1ad8af90f2a326443b836e8b9318ac1f985c9053e18dcab987b50e622c9c4e68d308b93142c5cc85c90fbe21bc25d879a8b6b117428985b516f916c62d88c3f1656029433b45b188ba16c461f442fb04e21c4399886f10161f7c3eb862b0a1613fc3f894bf12f21744217924522c6484c1ea80470436035426289a68b63609c9738b0e8ab7019c22e87e304c232d418cc34f0ce621648a992070d36611c613426199c634343f1845d0fa6098418c8d010ab6321218cc6c50c625ae42d8882284c31f4c22e87e3080a098428485011882341cad988610fbe49e4405831884c311743f18c41104601c42808d0716fe180413047d380ce32da3dac5c90fba1f6c8f887d30e72093c9098e768e632c9c9098c9c8a5f18ac2278baf2f5e192429784bf0b2606d4377933d18391c76283871c8633340468383a30c4e1ce4300844f03ea1cc44e28431050e) (ReplayFast.packedGroup 6 0x457c8ba8daf0342068c3838709096a001402783af2afe02a42978b4f16b226cc21382c28c2f00e4295836f2fa2120c1ba81c5245e00541aa8f6d0872006424684710d4a191c0d081a3096a12dc002957f0d9a2d6430b85c7084e2464161c6b31c8237ac1618e23026e1d74581925a8d67340c70296d08c8f191cbc446a5a226437c66781a105f63f22323c51b1ac91906703870c8a5719040b5852a8c8300e48eb8375038a141a2e4c51b09fb191c8a144a5ab5211467c28ffb02fa43f221cd52106e91096aff873687773d4c0c5d00d03164302161cdeb105a390203acfd71f523b8200cc01900ea06841b88039245e399c1ba82a3053e012c0938ddf05ce0eec1aa8015235a3db42128a0d2c0e0f9c99792d923ea379c7a0900520260b0c3c444258e6e196c1f2932f0b910eee0b5835a85cf0a8c359407580720b9c21282a3054a01d40de836924ba123c827985880eb109414f82a305ce006401c8371036213f4737835526b211443208635002a185425484a507c20c1421c83bb19ee1dec03a85cd0d4a1a3a320c2e7007248bc00c8425053e39bc1b8835526b218d427e96612bd21854c2c870b09de1b5c21e85fb0cb61c948fb85c88bcb2b9c56289bb164917268fa882306c6528a228c4b512521142212c2e7002a185401c8375200206f4320870b084a26dcac7442580320dbc1738615007240041ba81bd0c821c2c1aa8483245e068c25a84b72afe1a1c34186cd145e0cbca8b84250c2a5f9c37c85c8884b1854517903f1de6528c411432f809e07040de8d9705520f7c33142e7803200e41738731009e12a425283e10bca0a8c14f82a51bbe378c212976106e206c431a843708720d6c67b96e1065e184c35547318bca0a7c15287310f426112398c5e500320a9417395150e62068c406473183620b9c2f28369003257a4a8a81bd0072120c3f184bd067e1b1c8808f031f663d8474e90f109d603441e388b48ce319c45a445e586ea00e41b785e505ce40040de89b709d51c7668790b7210609ac77c42e7803200e425a935912521c740e295a92b5a141c173836907410b9e01c8f0500324d6449484b50e3a07140e081a32afe141cad695a9091e12342958f190e6251746ca82e70cc60f7c7d084728e63006401c84b526b224a438e81c50a0e56a47b1471d809e0dd414f8e6f075e377a37cc6150e0e13bc9f385fb040a18d4041807b08e51af6aad87368d232424212467789aa3c122dac03f1e09006601c8677053e0a947f1801889cb05d499a40198cee0a9414f80390b6a06f434886770b6a07141b482a5053e00e435e91b724ba4b64340893509ca45741ff81290bf2100400c46bd8cee59f401c85b506d20a9414f922d00721af48d684e48d7b0cfc0e946b380963c447804691a37a5e4c3e045b58cee59f42da81a88cef00e41ba81c50382174233ad0bb1df242e44e08fe08c83123c4db869e8c2317b496e43f58c620fd49e545e5838a1b1c01f95c909721bc402789a88bc318d4af886608bbf3a9485a824d20cd17468ae915f1c025d149c145c98cc2198c318973e8b6b46b448945b18e6e3db22d4ce5302fa0604722457797f20bec17c8f9e8abf1d6c1634079823e047403c9256882f086420b45478a8e2e922adc0f12cfd049636381248a5f1b5cc0e8f728a5b120c25a84b70d9a211a294d1ad285e54649a484b486c30d847ab44e5a2be45747ef81b287eb1b34bc996b90b660aa2131c26307e9131617c8fa28983457436b9026894712d425b86cd077d125e1508c93087d123e33d867f096d0ab607581a7055911fe25492ec8007010c3b287670eae000c39e42ad855a12d222ac0eb055910ae9db88c4884f10ac213913307aa445a12dc25b0b062292215c3d70855081e1038205004a01ec0644451875e247a19fc577067e1782225c3eb2b1d078e1c281e2886310c43a442ad886e0ab2218c34b0f1110be064824704ed10ae1e883d92239109e1e983db2231109626d84d901090c06c3b8301177e2eca201c06d00d60c7a1c2c34106960e121fac2671dd50e1657187d5089e2b721b0d011030e3a42092c11f023a50bc09241e383c60e12156c3df08f109969db904e84b32d6c5bc844d16cd093e83d8ef483c7144c5af93f083ab3d647f2817b1d25074e0728fec831b0534a4c40e59caa3d82054c3df2bb1019e24784968073117401c923300720634054801501ca019c5118c4680cf02a400a818d01ca34740548015031a2fb41a08067197618acbb48b1681cb02a401c8a23031a019c054801501ca074c65f40e5831a02a41fa801501ca2fc476388a9177903960c680e50a1a338a072c18d015200e400a861507ea078c6d3886f10e21f5c39980e5089214a474c921328ed0396b9780e503aa112c1a08c1883c70fd46488ec3049e2c6a0eac62b01ca112c60c8b5d055a0d82072cda710de18ac28984e1226a383c74c94772e863ffa01cc0e500720634054801517da340c0ea93a32622311c5c282ad162e096464641d581ca00e40c680a9002a019c65d8d03089e3474286851329d100e60c68bdd0da2144c270818d0152019c0ea93a3250a5dc419e931103c61b4401c8ffe83ab06340338ca9031a09940c680a900ce1b4428984e108e20fd489a8ec328223a643158da707e621bc40581d52d3233621fac4ff18ed0bd61328c6708a6)))) (q (q (ReplayFast.packedGroup 6 0x24cc34185ef0e4607bc26a85331e6217a4637866b0a26117464488071022197453e87df2899204626e84df0dce20446ef8d32902317bc345854d0bd2153ca4285cb11920d6a403c5f50aa615440b78eb88bef201c00a85f50a6e19f434186ed0dd21a2427c85f7256e015c406c9231be517de2f7932703de36441c687fd0bea19f434186ed0dd2144c2fb854f0aa2502cac3845d087a161c9a8836b1bee4f541b3827f082a356c4ab8df0900f150c01dc6830a9a17a42a7867d0dd21bb4496929704624d1497a846f2b8e54ac01d85870cfa1a0c37689a111bd1ffeab192da8ffb52cc70147f580de01a423d47dd803a1f723d7c7af14fd05560aa83111b151fc6500988b160d1f662f785e90fb2197a3f5c06f00da3d0a3efcdbd1b0e05cc0c38da52bd2359a3eec06b02311f6e2f785e90cbe0dd43ecd8a10cc11f4ea2e8cf303fd1f4602a8a2e8f8b18cc2d8457f8afe171a3e1d3d3122505d67f8902902ea3ab2293d10d0a4e443a3ded0091e9a061c74247b5a84a3f3a0dcc69303711ec671982fb02ed1ebe52a832d15051e960e78b8c8f370a942f985ed1bbe16f432e83e52e351e56bec8a5a8e4b1c94679824686970d2c527479180f21d0a3c6ce511f1e05ec790478b8f160bec17c8e4b1f1605d47c8478b8f160bf473f900702ea3f6a3c5cf951c9a05d47c647898d6a1aec55a466baa6235546d681931af50e861d0866a8f070d3c1a88a168efb1df44f1477b95aa2a1a3b5d37708bd1d4e4a18ff68e630f7c4cf461795522092132c83504ca185c7a0470b8102020c18f4709a0523dbc0b98ff08bbb504467445cdab5a065a2d8c663290e19822bbd55b288114ae1a78d788a532e5c65344d98c621732260c063050501de0798b9280bb01dc02e442b92a229c2180ca1914560cb4513427d83e20c02131c32d14a5074e51a83631525049603180739a062ac41968a5a80731b1c25a848f096e013c3de8864803300e40e98125003201cc1b38015038a141c385819683a7074c3f1803900e600641b3836b02b20c7c041822304c627b411483fd245e226c3a485dc84c709f413d81a50aed074e3f181d282cf25640b3802e849f098c12741d3803201cc0ac831f0452088c11883fd01060dac1b38039245e0cfc44d90ed0e925bccbd1827b0a52068c0e94403a09e12da1fec073003203b401c840325d21302057c6af29961b62039c073015e0ff4a0f94b3035d01ce039850500e602bc00c8015085501ce29580190072049405784d5007e136437286c702ba24243a9807303c514ae05785b10e120ff2149c2930f1a1e443ad876b0a5638fc0dd46f991aa20b446645b18e1202bc01c80191d5616c429984fb13da48bc25f830928ae198c7448373067a1be2384d41f0f111be66818d071a0a1abc3cf943a8b63006421580af803200e42d885430df21b1c18d96cb00963c440578709309e0f7ca7347099e561be600c877b0f161c2c38485b111161be43bd878310951be62d8888b0f1116c63bd80390df2069cb6487e300721dec37c81a7096a48bc40385b08df31dec0b5873114ee1dec00c870b0df11cc600c870b007248bc3bd878b0362049c18f822d0ee209ec1b982290f120d547b68d3d23ea1cc4c3687488f13006401c81b1024e0c7c11687528f071f8c1ad477b8e163cdc48947538fc61c461ad83728e175f4401c44fd89fa44d2384c36503c51c1e10889e68df31e2c0f1429b8c6e0a6ca42464181d653fa2bbc7110e1a563c24744a59d3e40aa228c51b21b1112e01980371eed10e68d69359285e047c040852c82ef0bfc846407780ee5e547eb407782ee01da1c2c3852bd20eba1d0c117032f0e8421c8199032e391a218c43108a206140cb8f3288733a740ca8f6088633fb47b0817f21f90ebe3d89012870b3e6480942c3abc6078a050c5771f5d02363c18d970de100661618019038a028404693592bd2141473c4301ae6e598c60042adacfa244a132ce2702fa3f5a050c019058602849ac8265038a367a132c1c5041757a40f1c739071d028600c81c50586023679b808c80331f8c156952105860da40e081bd003200e4917848d014206840d18301002a0994386870f2bd2177437c843104ba0a6410582a9070a12d4abb844b03c50e1601c848d01520ebc0f1c1e30f850c0615680a10342548416183690602177419f86f886030b0caf480a1855a00e40de81c105860da4a908439002a190413281a50cfe19ec8db9509003202840e98d5306024edc27583eb1e96078cbc44301807248bc2598431053238346cb83b3075e0f7c2d49789070a0c02050c03905860ab41b495210872028471c4265891e0994c2c44398a0e1292156c019007248bc383870b06e205ac1ad8015087200e491782c300321c1c38582ad06e2399c73c816b0096049c8fa835b002a3db43848d3d0e6e39cc3989335167614bc23847318a3a191a156c7070e1605ac01c80190e0e1cc439c838f036216d4385922f1eda10e415687368e733b3c73881931e811cc616187072bd21c2eb4489128e0f46b49ac81ac8df3432417d8fb28daf444c887851b22191a961ef8736811b244c04681ae8c8f3aec0c38f808c2f05dc799452b9f2e20b47a042c38a560dbc00a8375038a006401c922f058610e603186b285870dd40e28039245e14ac00a836f0872006424697d10c2e) (ReplayFast.packedGroup 6 0x543241dc03b292d20d601d949a820b00ec08245fb807617ea347c03b0d1d0a16363828486531bc41a9937f0651209e307860d15f5209618883131dbd207e188831310091c063808d7f2775205e5428a8f151a0bdc545480d830e3a82403c1cf03d2365232ec5ed0be619723ffc8a51d111e0ebc191a114dd0ffe1a4835115cd0d2e1ff834b14510ffe00c8782823b009c01683ff1b65020608e811f0056020222fc7e708bd1ff61fd969e810302041ca47f186a626aa3efc3510fbd059ea8d81668fd71fac2878a748fd729d420d8a908fbf0d2450c47db951e106c53a474f956a5a6c55a8ab3149a289c54e8a7f0e9e4f223eccc5f068a2cba3bfc3511ad9097e50f8a3504be295a3aad3431a8d0cae1958c6285ef1a4cbc1885f0ff61bd430e859905ee27ba391c6b10d711c36289845c8dd3381461d46b98c3a5cf2345ca8f0d265e0c430885f10b249e48a9978f23f629b4335893730cd1a0e04a94928cfb1a0c9bf8a8f0d265e0c42c867d22a6591a344c32d14ad1a0e2c38a850cfb21648a9920714e9161e6bf85872f0519de00c8a8c8cd747b4bae8c388beb1b34a5d8eef28a517be435872f152217a63cf97828a631de493c85312f1e292c5128a6d2f1a28ea2e0c8610fae12ec2b28a748b6b0fecb6145978f3e5e0c42c9153090a47ea156c2ad1071161e1a482e28acb143c9018a668aa7074c3c491fa8a9f32942e08cd28a9b0d7c52e453194e2293451f978d144d12ee510850f1439121635786b915390ff601d84ed27d90f563408b1c871b00ecb6b415582aa27b2173c6770b6909f60e282e684930c8425d423d92ea159204fc09f1c5d01de0408076816718f411e4041808202ca0f7c1c51f7902f60e28f0080ef020c4cd405f8c1e14c201dc5f50d1213c401d86830d12017c0378077017a14d4b87947280ef017c03b81ee817b017c95b803b0fd6013c026804b0a9e02f20f7c03b0fd6013c026804b0d061a242a6854f2e1e382c2c389d713a2274c4ea85971bd236ea03bc03b00be1fac027804d00961a0c344854f2e1e01dc29980bd8b0e371a03bc05f0d121a0cb87806b00de00ec273854280bf09f4124805f0cfa01dc1fe81ef07aa092402f803b090a57fc05e838c890b17bc2f487fc87fb09f41b4827d06ca07bc1ea805f00760e3676c87ff19d507be1ea827d0492017c01d85ef0bea19f494b989f07c610f40f78d9900ef1d5403b41ef8d061a2425985ef0e4607bc05f86e884fb092413e815307190f56124805f00761a0c34484e11b060f8460484bc871b209c124427d84fa092402f803b0bde17a432f87df1b7a499c70f8e211c321474693427d8076153c2a687db0b8d092613e85e90cfa1c3412483690fe109f602f8506849309241fe877f0bde17a432f838c84931fc402f803b0bde15342f4855304920f541fe865f101a4fd413e43fd80be1fc401d867d106a61e43aa93a687ab00ec2f4836701da57fc412944127ea0ff2124c7f100be201c124803b1b2200dc34185ef0d121a2c2f4867d0e46197c40681ef1c3e2bb46c38e211ace37bc1ea8dc11a4e036c0bd81410a1a142c6d28dd11bb6011439e925b0e961d74aba882d1aee12146ce42498fe2017c01d854d0a9e171c41a87d930f208ac9d382490cd5201e02f867d06ce03b4aff88250eaa51023f8c7f130991ffe70f8dbd0a3a38623fec65d0fbd1fc63f886830d121a2c33e95e925b51fc602f87f12bfe61323f8c5ef0bd219843efc03b1b7e387c708851f1b790e36710803b1b220e34345854d0a9e2804178881f17f91dfe345854d0aa61ffc0f8466b8d16205a02fc5130fe214dc29987fd252e03dc3ef877f08da5e046ef98870cd63b640a5805e817b54d405e477f8fe2201c3ef405fa52e00ec6c880370a9e017c7748dff180e1dfc2c38dcb1a2a5afca1e47df8ffa1fc429b87de8ffb00ec3f887fd100e17a42f7865f08da3d0c03f88278bea1a24a2c84f8900f14cc2f785f50d12302477484f91bfe2e6ca2c84472f551ff63f88537007617bc34585e9104e11b432f87d91e8623241bb85050bea1a241ad880709f11fc63f8883b0ffa1fc429a984c9077558c70148278076209cb9b4835807617bc2a685e90a9e19842e34827807615342a7951d104d1ffe3ff82ec8fe314143f8482b834a4f4a3f8c5430fe2512470147f1906a17bc2a186830e4607bc27d803b0a9a153c41587f1201e621c1b58d7d17c62f845f48d5d17cd1fc62f7803b0a9a17a42a78661104a171c3f848358a8656b4701482b86ce0da44124827807615342a7953c904b00ec2f7854d0bd2153c33085c7293902f66c8854d1bfa38846b380bd1b99207e6fe8d87058a37323f8c7ff0fe1205e177835a807f135401f4811921a26ec4fe480d901a1fc66c8838d0a9a1fc23bfc77f1b8a373a1a1c3150685203634186890a9a19f411482d916691ffe6c8838d0bd2154c11493e48cd719ac69d8db48eff011c0208d6e8dd31dfc70f45f789764aaa2a8c0f12a6e236201dc5f50d1200ec27844158a1614344c0403b9b1a1a0c344868b0cfa17dc3ff803b0bee1a0c33e85430dda154420a85e90cfa48222a8c67d0d061bb43748689256e203425944158a8617dc33e86830dda1ba4289854f0aa21174ac3812d0b0e4f541b384151bf919ae0a481471b5517de2fa868909e200543fe85f70a6a)) (q (ReplayFast.packedGroup 6 0x13741718e0d064e15c45b28571048d0c9e37d82cb007614cc26a82e309be13747068a8d2cfa024cc168327285e1602193c315064e10fc63695e7190d0c9e8d18a930d760c9c4558c2685c71bec169c2d30e210b3610b905e859700ec26f84dd0a66377c33286e706e90b0e1a38a2a850b3754c31802e84fb184c21d85a725ea16ec7404269aa4a0bb20aad22f0a864c44ab397ab04aa0554aee8a030359098e1ab93a0848f2dfc6838b111002310201dc505007507ae8db8991283504d61618264807700ec9198543007604d49888727245e1ca4ab386850be20b2a0aac0952bb904d601d928509f6055409a9709246607aa09ac5430076055409a84fb24664a14bd592b51ad207ae40b8a9082ab4f8c01d4135aace00ee2a180f10a26117409a8019198a055401d8ee704d234320aac019039e1b1c9698855109e1bb42a88564826b03c400c851308ba00ec2a1844908c6119c2348285090633148b894db02c214a42428d0d0a8e04d42ce87550c06166419596c104922a544174135a33a317a078c03b1521024eb47811c8077150c01d846f08da03c40498019026a06b408e915d181209f409384011f564e0a09ac019104a1aa4bdc84ef02d204d40168247107a0dd209accc508ce11b477e83bf096a30240f28f1081e3024c2a1803b08da120c07881eb0a8600ec049896f08ce13ec0b0813502aa098c34984490c1a4c7c43087d70f5e480418041559902119c224860d196618ac1f983ff02aa19a433682e3182a2c320aac60d07fe1c1443087d72402289a09ac54308ce23d4af1848308da11bc09a8f1902aa4d3c25a84b70d9a41dc4a687bd05fe47d2078c0f10a5907ae2a1803b12de192c233844909f607ac6428cb70c1a1dfc38288610fae480451541eb88ce11244138cb703d6110c38288610fae2c449008c8483d7209435440938e1a2a4c04985430076119c236846f03d6055441286470f3e53bc18486bb09f6578c47a8d3d059a3c6425d874f27c2217c4a687fb0a5507ae54980930a8600ec233846f09f607ac1668135151e0ce419e87eb15090b36542850f0f5d04d61ba86a90caa196409a41eb951e25a499841db86a60ce209ac4ef11ce101a078cc0901e1024e01d823d0a8500ee049854309f6153c2418135059a00ec21c80f12bc60064bd592b50cee0ca425a848f096e3a341ef86cd08ea0efc554807b005a07ac72e403baf5613ec01d95e328b2078c241835303b6331435981e3279e0d4c39c870110b2454c42f88611016073c224861f138a5b04a8083c3050e0b6421a81a70a621a4c33545318b262cec67e805506be16542b58c54886b12d432081b083b75eac21a80728077073c2418ee509f24f9c2f585f1086600ec0ed84b4886b4ad43c484b5096e0e7c366868a859b153c09a80930906150c27d846922e2578c166840708721ce421a85c11a0510d638088610892187c4e2828706b60dd400c848322e253940b6934d096a0e7c21b84350f0e14c22e0c32d2da10b36241917108920b3440f83c30ad31ba468143c38c02187c1e185868acb078c2adc6c7039e1bb416788688a9f341c0498543089213ec09a864b2f0621843eb8565152600646628c850ab6153a078c91309f203c4aa2456589f604d4325978310b2467c04984830a861124a72917102c22a4c00c8ee7090a32142ad8c6116764f022adcf0b1a0104d6049854300ae5b2c9ed83df1812006409a97ab0d6e4ad448941358a8604d4049448588c6207cb8e81270ad10b3640f87f126fe0dd4bbf9458826b4f6c00c805707be5b2c241846929ca45c446f92af2569024e402851308ba13ec09a8093151a187c242867d0bde17a42e08718852729d42878a848127150c28982cd151a5eac08f84fb06521bc4149891301e2029c04988ba852713ec194861f2f5604c422495e311ea078c69e87391d1a0d9481189c5043627cc8fa88610fae29d4287856506c60a4a194c6010892164c1f696c10d6e20c439c8902859b0c54166413589f6150c289845d100a0ca409a91710cfe1a142ad88650c8f57fc489455b8892207c54686010c3e2a3c34987830787218440583c2826b12142a1844909f6578c91881350f3e4d6433b85e91a7a1ce44a6861f10be27143fd828706ea0c24547852b8db212645424135a46211a42248513103e04d469e894d150a12643239034826b51640818a8d026a1a0c300861f151e0014349878310c21f5c40596c10c9e29942c9821b0b425ad44d693348653150c2348463100a13ec46f95c907f645c4231846911be1bc42c9851308ba11249188a8d0ab60ca430096c10a5620c4481c72f204523d6075932a900b144c22e8a928ab7118c23488df06525a3c37883d527aa555c234855b02be2324402455ba8b2040c34191a71cf90ca6378832926b2057c7398374807700ec2ad47a580761e92473c03b2dc111fe01d847e885f00ec217418d8076063236ec03b0db90b5e01d82d691b300ecb9648cd80764fb204cc03b0131094e01d8252915300ec4af409180760242450c03b271d222e01d970090ef00ec7db4873807623d23bac03b0ee921c601d95ce90d300eca52486580765ab242ec03b247d027601d809c90b700ec96f4279807609e2429c03b133909ce01d8272822300ec088484f8076557a13bc03b04ed0b4601d82d0909b00ecac9483d8076) (q (ReplayFast.packedGroup 6 0x2148a88d9707de19d485d8495217d15360c5839101da220a168c17d1fc106460c58f5307223f840be90b083170404a474121895a129c168400b82420644090800b1f4e15340c581a123ad062e0c590bf00163e9c2a7946b1fc1153e2a681212e9d15360058fa702424304a058fe10a9a05fc7a9454d801654947d3418b83163d4c2a6800b1f4e07149e9454d824225c2257c3ed116d062e09090c102fe3f840c5800b07223e9a0c5c18b0243002c7d38513024242fc29a85331812403485e8f5301c204fc2a68d610a9e3be425784ab21760f2c13f92c68a9f069c2b8454d891a048485f853500163e9c6048f53095f40340058fa702a205ccab68fe08243002c7d3804b097e00eca14800b1f4e012c25f803b0242220c1c8c10903424e5a090c54f001704840058191072242f429990c3217e126401d8049086a06c444a4391895e0e4400581910fba00ea257c4af1df20e44005900d2ac6055c8618fe10846360424684a12176550c3ba83e1000e00acaab44afa83e01241c8800b0322306cab1803a8723002c8068e1b1ea6002c806817329663f82006c0012d1e0b4cab7400b8a26003485e800b1fc203fc1c88535218642fc24c83d728b50e4600581210ac9002e00580dda8923d4a005c4af28923d4c00590b9001a42f429a90c3217e0f5c06e8ef9167e22d4abf90ba81bb265c9a8957f0ff900f62af87e4801751247a98137001a42f401e85130b02002ca0f8e8b01ba065486085352186153485f400b801a42f42c0803d07a2144c77c8b3f08b61f943f087bf0e8e0e4400580b08b0310749a88ef90846430a257c581218100f62058586801b144c29c8537218642fc860813d093200f485c83d31a6e3f84a2d800d095e103c2c3d5ad1d151606ad681951d1500f6aea90c30a7242fc28990bb079a00f47a994490a6e3fe427a4191832240321ddd54f06e906460da83bb0322153e6048fa6832306d41dd90c102f23f840c890b12a9e153a2b8d3d3283e386a2b5d41f1df115968608fe1030a154e858855186ce3d7a2a7cf5d216d153624c8dd28a6308c46cb405188ca0142295c9051da10846107821121c1136e7608e710a3a3aea25dc6230b322fcca71449f8392071c04244938cb615120dfc4d50d8e06fc969867f252a1bc4249866308da11bc46f4493893e13540df86f1045a1b1c969867f252a0c7401d8edf0925127e26a849e837f13542d785c3097606fc02b96cb108e14ac08484da8a57135429585c30b8a16bc5fb853f0f3a1bca295c4670a75136e9cb803a837f12ec2e185c50b5e13540df981b0a86215476f44bb89aa248224fc43512e9124e378836b0a89124694484f2890b47040e891dd2d7911de1f797ed010911a60fb90a088c720ec959445f807614fa180c2210601110e39b83e888771ed44164439869a26d221ac04b2081101e24f84911f890ffe89484931f7d0fa61f48c35150e05ac54383e9206e30d21fec3552e510fa619083fd19d20fa46778f6d0c3e0054676884516090fa654383fd19d20fa45ef83ff245e0a0c9ec43ff87fe0fa45ef888d19da0ff46748ceb017e4c749428b7319ce0d2495143ff817e0fa45ef81cf11510ff61fe8cef150e48bc05f43fd8e260c847b683fd07fe0fa45ef81cf0d8e1bac37685c50b7200fc3ba897a87ff0fa418a8bde87fb02fc54343e9857a006454343c38d8e21a21d8c61d07610ede241895522b90ebe1b186bb2de90d1e2ec84770cdd0cae76f8ddf0cc10ca61ff87d8864f0d241a288e08603517445e42e383c20eda16cc1cf0d8e0c549ea86eb09b641ba13fc0d70842230a12fc4d309ae377a060c69329ed025e01d853303b6135c2698ddf1c02199404784fb090613e4ab180c105b20dd4a2b823106a60ac40429381012e25ca060c4d709a6377c700848309f24ad433286110df618dcb97825f2966184c1808a9301262ab406086ab06a209fc3b787af0fb612a4c368e5f083e3a5a16cc09306ea0dccb0b945705b20b3c0e793e7291109fe25e8111077e5624777809504fd03066ef93812ff628241ad80c11f550b4e952843f0c7660b2165c98309f1076e27d808f0076076c1658cf116120b4c5498321275a411cab18679129a0fa41a996d1118a165c17d83ae85a74f7c98888c5054e0dd2165c1db007614cc25f93ad011e13ec16587130d762a14039858710be21643fd9153240e154ca8087af0c8615343fe92a50d26001ca0f86d902ae0bec4a642cb85c62a4a12fd37f048f515c1ba41dba4662a4c047803b03b6097c5328b09048e1a4c27d931f286a216212fc08f151d091e14f937f1c11076e322803b0a664eb4047851309f6024cb0b81db0e261aec12381d31f72444c814910d220a04e407083d103762a143b4850f08bd091e25f829f2e5e2a3c33185fd0d26164ca7b41db961214cc37d81db04be32149428247050e286a12fc53303b62c245499285048e0a1c12f4247936e1f120edd3111525023e0478ee7007613541658283011e137c26e824703b62a4c27d8a65149222c451a41db862a076cab187f085970b2c0478ee71519091e706904706e61b7c1ba86e507f9023e01d84d50e1a00ec12392850df6023c22c84df09ba3834169408f8076091c36287750e1247d4733808f0dca0442123c03b09aa1c34165803b09aa091c171c2831519091e165803b09be) (ReplayFast.packedGroup 6 0x13c02b843f00d2140413080a127c6275a050c049009e015c21f850100d25d9c130811b0a12028208dc069050601240278057087e012c050d3e31325012e02b804f0092012c227855b0a5501b60358049009e015c21f806900de26044cc89950a0210641a888be80d701240278057087e004c035406980d201b4444806f80ae0c9a036c057054101ae455898e80d3006402b8049009e10fc35397b51212253c455872a80af223c03480572a1101a600987f480af144c009806900de05ac0008435090614cc8b98474809b117444740138026092408d40138026013428981bf08ba015c03585390a6e15c444a406b8026015c027804925fa22ac0e28888809b0134183806b009e004c02492fd1912015c44a88890b2a5594455406b8026015c026804f0092012c25a92fd0a7222ac444404d8026071402b401380ae48cc08d806b00d2013402481cb0026279422e83f513be1aec312806d19d61a4c19689531e3223ec38b88ca80db01ac03480570396004c22e8019062a4f6c01f81868027015c02580a106ce004c173806c802701a403580570396006405083670abe0da41a99233009a0124025894f002640fc6878b3b065a2442050c06b00d2015c0e59233009a012414480a106d609ec00995091a1e2444483832d02d623ba050c11b00d601a402b81cb2a1202841a4835102d622ca050c04b009a0282144c06b00d2015c0e580190236013c026804b1ee20c540c3855f05120d440504289a466013447288c711a6229c2858468830f1b1cb8787dd0d1a0bb2036c06b00d2015c0e58019003e01b403787dd03e60f543788c6905dd015e08d818700ae0926281896c830f013c024863507f6111a02bc069009e0124025953700ae092425a87dd11a225fc3b988191202215c0c38eb1084238b2124c0570492144ca9b83070236117444488950616013c7b8889907461f744a240578492144c183805708ba322202bc249009e015c4df83070512013c241804b097a1b3435684b5097e00840378395307a046c20a816b1132221c3068d5d0182607c44b4415865a253a124d537060e1f741248d3d068310541f44327809e0124455430b913a106c1a8887e860f48cc4e74289911e012402581aa849301ac027804b00de242427584b48237046c12483fd2ff20a22145c4ef10790a2600c8355002a01ac034806d063e14140e583708493046c3f1889e8237013c2af811b0da200547b8887d12c624344fe823b11c20c9c18582bd2616159435f824910222854bb58581060e0a2c14487b302760c3c93c87a90c52279c421411b823648cc2cb8a148617006444f411baff2157c08d88a70b0e22cc46d88ad2ece0d0418587ad11a5046ebfc80690036029c2d3834500da01ac18f801d003205c408d804d0092012c05085b906d216ec4f088f68b770d7444045b9809a012c3c5887a8b4f0064442458791ca238400a85868b2f258c1968a0e8b2b013c0258407a2825a9489643ff880e0ffa2c3c8b3065a236a2c0c9630f5a27f22b8c04f00963e0a2b5c2fd2145159648681f713f90986349978310c61ccc13089d503722602130c4c304c260ec4c5455f809a0124b8f455b921e448a2a9c6212ded154635f86288a9f457c0b7816d07f618d430985fb114223fc12183b5050a3c944de4549821e39ac0b843f1839e3b2c347423586925f34a55418f831e47c441980c307e2462411a985c87e3152430e8599031e20548f8915b10660fc48f14527855e1aec4ad446387f65fec31a887125e90e9632187868607149c81442d1807e156a0c8c8e711b1062623184ad275904861a982b11c55045615a82ec81bb0404090812e815b556c01f91a88017037480681910aa60374806800b015a04547a98b931f763a2c0c0961f1fc1045608a90b10312064c745418981ba403408a90b101da4ba4168411581ba40340c8855081bb04547f080dd217e02b400595631ea6386c0c495e3283e42c486190bd1df2108c28f8a790bc22a8c2608aa50b6a28e485b411581ba42fc0da800b02c2306c6ac954300461a544394105a92a50fa06ec00b01ba430a056c0ad002640340828fd8815b15ac0568fe1020b004c80681052966386a082d0c3002640340059563217e037628e83e8815b004c06e8161015a06aa06ecc0902c23584009d0c303223e9c1d2800b022a42fc0ad80dd1df201240738013209e021485e90b721760f9c25090b92b4a1f343b082fb105a42ac7a982ff291e385c8418029109a0414a9386cd09c1037606e8191015a06ca06ec0dd03463be418190bd167e045485f81911f4e0e9420690bb009e0f841544303a16e045485f815b03223e9c1d280f507d62bac17f9082822b06447d381151fc20c0c85e855f03660d9c85881812a763a2a181c4990a360c0a24ac1d12b11045624a90ab02b2512485b81a31df206447d38499097e0e947a980fd12c242f407a8115010a2bac21a908304f609ac47c43a5874a0c242a7855f83223d7a2a7d735074912560c883091ebd0e968558311003106460c58191217a03d400589f52bfe220a08acf53078e0fac1f283df217e42e485d814306f610a424a83a50f8e1d4408a854d857a00620c8c18b1ea606441b390ab028242dc1c88fe100660534025800b0a9a072c0d290c3000a3be459f8423287e1d2c4d190c50a9e089417c90828a9f))))) (q (q (q (ReplayFast.packedGroup 6 0x10dc8784105820203d44fa41018c0e14dcba780b18162509a06ac14d262902c6a058fed001e43e488095251ec202c406a90f501cb57fc72a40d58a3602fa058c51300324f14000400f801e07149e99397001e14d40848430801f053408080e5001e04a498a400f81ca0fac3ce83911fda0404255848d029a440409581a51e0643b413a800f291e3d82007cf0301ea0fac87881130162002c06a800f079e440c23b8018816308b43e090c905f24242007c0331e0602241048047016204143a5800f0e7a05048648231045a088c881824f03f24242072c3911fda040425590f1091a440487a83cb083e08540d281291e0609fc3fc959921fa523c2c180e4842b040425583912566042c88090f121ea107c876922f066a0c5c10a843e862f2a0c1af8a5482030534080812e842b039ca204101a8163fb410a810101c909d6880841d0852087602990f0842b043473180ed0202042c00c82ed062e024445c420fa192083c10c821d042a0afc84890b12206417c13a90ee8c0f0e447f642bfa192085415f905e85af417c16b91ac8bfb302413245fbadb646dc28345e9a83e3a7421b90f12202128402180ff02461d742f485efa1920bec87645e98aaa013c881800b04363c72295d41f1e05126e28f95e321e90afe864820f043a424415f910285d705e4a2c8fec856b0ad4175427584ea14ac1b590c884eb105487c80f3044e054c08081031d1e02847d98fed29e643c487a827509362704781452b8612008c015852b2a9913a618897e305d50c5e0ae831709d11766322946e8b8b00ec28396df01020b948fb4057844e015a2e0c3eb0a7207ca222c6c50d9a139a1d4d547088a0ea22c1c0ed0a6a141c00a8e6d09c115f6bef84e28753126c1d444338fde132a0ebc3810afa522cac4858303ae10cc2fd45af8a6a51022cdc22100ad041621481048b1f05bc0174587838a117a267c4711d9a0eba0b3c0ff099d058e0b18166875f14dc01d4389a85e54842a1430789fe4a1c1f442bb8d26130c284931283870c1c61c418782de061a0aac5c115bd04860908c8502aa48bc63b415594ca08f40908c85091a0a0c322815502423214ab38c65047a19141f48471089e142489c4155838a0552090c12116b6161c532801902422d6c9bf8c17002a320c11e861f108a2bba090c5c50576166c640823d075e320c30081c30b2609740908667182d04860e786c5062a1bbc158812110a65174590858f08fe0e222cdc23d075e320c3498aef06c60d44b0643af8b8a070c11e80151902166cbe28c7a838708f4915886f1016070c57742bb98fa08f430f8aef046e0a340fb836323be48aa11ecc7f047a5fe42e2423d8b5e32141d78b5b057608f463e8a6503ee0d8c84d91bd275240022d7d23318fd0ebe1d7931119090ebe1d7858799020cb460b937f0b890ebe5328c7f05760d360df870c85770d3463b823d18fa31fc15d83e919064c2c642850b24ca21ac397961b28662bba1a6c2bb0d8e171418cc48306c25dd215dcc8118fe29949198c850fc60c6211ec23d0b89005e00b86310b0e01ec19540178c6211b400b423d98fe08f464082bb190a2994353831885771b24927423d847a4c2c642423d8bb2305c3dc8c831ee24bec2d7957f259e31ec303869911fa2bbc0908bbb069a08f41d78b5b053e0aec78c423d88d2023c11e85e188d2198c2a282a5054601a22ecc7b919062bbc7b8957f259e364c63d45c5803229922e0c32d161916f6308855530e916ee70084f08b73120c8eb84f90a6638022d8c2490b61153e15283a28a97152c9888a348a972a3c50f92850a962a2a009c0130a9d1526009854887e3004c1f84477802611da22fc01308bd127e009849e8b4f004c43a43b780260eda04bc013012d0b6600982d8850b004c142427d802609f214dc0130535165e009882484bf004c12f40938026024a078c01301e10cae009832a83b7004c0ed403b802600ea047c013011d0476009811c82cf004c0b3459580261e6a2aac0130aa914be009852e8553004c154458780261b8a2c0c0130b7911ae009846a8ae3004c50845658026396a18bc013062d157e0098b128ab7004c7d5452b80263482262c0131d451206009865084db004c136423d802608f2234c01312e910d600989a88843004c47f441b8026283220ac01312ed0fd600990708747004c8374361802625521abc013208d0d06009848083df004c0f7433980263dca193c0130cc90c2e0098f4a860f004c66240bd802602f2173c0132ce90a8600983388513004c77e426380263bda130c0131dc909260098ede83d7004c765418780263ae208dc0131d0502860098e72810b004c8a8406f80263852036c0131c2501ae0098e0c80d3004c4ff40578026378a027c013105101360098dde8097004c6e44049802636ca017c013005d00860098084803f004c46f401d9262392428f881306c20bec262401b8c3a166435c94f10c91004e0269767009601240278057087e004c00e801b003e008403788892da6262c00c931104c623c44a488bf051a0d144dd404d8092013c02b843f00d201344558980809b01240278057087e01bc44489990092013c02b843f00d201341a097bf0b29013600c804b00d2007c289800106ae07aa025c069009a01ac024804f00ae10fc034806d050602844ec89950a12012a050d7670092) (ReplayFast.packedGroup 6 0xac7b09351018e02c2030c03721f2003c36d8fb300563d8407e82c70eb21d442a6961880af0f9410482bf02b20082027c00f009e00dc36d404f806e43e40078fb300563d8407e945b008f00dc87c802b07ae0f4c1ed83cd21ea43bc88190f1026a1554864800f1f660bf40eb9090806f011c01b90f0808f011c0159101026a43d41c7901b016a003c7d98f61081a14aa01bc02b008e09941c795e9006e002c106821b04264244881849520bd00de01b8047203602d4289800f1f6600ac7b081370066010c09a90f5009e1cf43b389f6809f0f2c1e890f121de0e04b0b4047806e14d4015803d8b9a10c201bc037001e3ecc0158f61007a0f9c1f090f1008e20b42509100808f43bc87a800f1f661d743e595a5220100f601b90f5001e3ecc0158f6101fa04dc01e815b03e613ac24686d102461d7c3ae87ab009e432402382fd2122166c0058219061d013e0078fb300563d8409b80330086013c373800b2206038c1ec8522808f0af40078fb300563d8409b80330086432498080570016038c10c925b2b2e0f648778257220500f601e8fed203600ac1c7910109360fa201ed01b005605cc7b0403787d600ac09a815b01ea00840e5801915b60c441b7402b80560374008c00f1f6603fc015803d21ea011c00885c1001e3ecc03090f88023004487c802b007a43d402385c080231d743e5800f1f6603fc015803d21ea03d40238153027a00447818089019e43f429b80ef017e43b400c803700420c4417d90c8806f073c87684bf001e1b6c88090ef007a43d40238fb307da0f7c88190f105f60ea401b89eb219215cc848841d0a1a0b7c103905f0ade4c442ab40cf80223c0c0c1941f1d390226a0f8e9d01a600f487a83e5005603d40078fb30a6e17a423940118056004406894291d3900de2ba83a8802302240078fb3027a1d743a6875901fe00ac01e90f501ea054c0218e1d04ba033c85880a12206505c82f822700420f941ef90ef21e200dc1bd83a90e0e00442b99091039a0802067c00f1f6604f43a6802b007a43d407a81532c3a4244257910307b6086c3f68085abfe3a7201ec02b007a03947f680cf01ce3c0c04290f9001e3ecc07f91010db6108c45182c6810b00ac01e80ed1d3a01f40728fed0306041487e403d808e00ac01e80850a6a3634270408581ca00f4040c87709e500f687c83d7001e3ecc021803d027a04fc74e948d0eae03947f680ff00c31b6c163403d807a04fc74e403d841200ac0a9803d081643bc04082bf010a0b7c1669102807b018487c83d7001e3ecc0728fed01fe050c0bc84610db600f20bcc16721f1050e87c814302cf146c880414380c243e41eb800f1f6603947f680ff0056054c88086db02ce0b1c2d1875d291e440c3f3820f0a625574878413f9e3600aa023c02b2892011a077c5372629011e07790f9091a003c7d98fed01fe0b1c3b087f3027a011c87783d30996123407790f9001e3ecc7f680ff22020b1c3ae84b5008e43bc1e9813d0056054c02185130a3643d498a83df055257fc1048e9d115e1fb48588f03009a1152077c04721de1234015800f1f66512407783e107d6134c87890f52202569420f87bb0fee566487e942f025b141c080ce0727e903be3ba802b020a43f402390ef091a054c0078fb3095215f488090f10a720dec87a8325083e1eec3fb9598808f123401580ef07ce041487e80470a7243d4880812d095243c420f95990fee1eec080959a825b1dd40774047805603bc1f38153008d04160a98535008d03ee718853a81df003cabf84b481cb512401540dda8923fb206cc72d0eae0b1a069c18321f900ae80d91010056144c28f851d21ea43e41f58872808f15f43ba402b87d2011c0ab800f1f66406c88080d3091a0464ab18775005603ec7f684a9239205e4878875d21fa1f2c299961721ea43bc20f959c81a7011c8808157001e3ecc80d81192ac61dd4015802301f6034c87884a100ba4724983875d2c2e43d43e595a521dd034e1f084453059011e22f83e8801f003c02380d501a60364096845f017d036606980d5001e04d42a183e881ab003c80d91010a3a43e428f90f507d6011c28980d481a7011c0078bb70bf9011e880800f2036011c87c851d01c9011e25590f1094e12b40a880d3001e406c88080d901ca147c28c90f521fa0fac27580ef016a011c1e485fb21dd011e368804702a2003c80d80dd22061b9c05090c9001608642a68c6a81bb054400781052192037409a41058b260c2437581cf003103be0698151001e406c88080e50a3e43d41f5851921fa062434f850681cb034c1f440d9806600d416b8f6081a71234069800f2036036487a854301c212ac8788047079603947b08033027e03bc03287cd020903be00780d90a86134c0a882090042003c07281e301de0dca082d59d2af643bc080c3792c2d039606c800f0a8612b43ba40d9801e117c29990fd001e054480d82eb0269034e0078c09026a003c069841d220243d42a1841f043903560a884e281a73024007901b22020fa428f813521e902d606c80d30a563a72007c18b001e3d84a0f80e4816339547f6400f801e035487a91010162123478181011d3a59f487690f91ec2050c1eb851b0016099c05a84330e9504067b0817b0c0d039672a860681ab02c40828fed01aa04a4a4780e51ec1035608080d483f3)) (q (ReplayFast.packedGroup 6 0x645448a8d05c6292204dc019151d01f69ad94c10032048cada839b00fa548404d840f032a3dda04dc12309fe0fa403e81c703925304a90800f285200641838037265214ec08a83fb22e6492424585e702e2026c0e98386822b530400c847507be4ad425a85a5026d01f6a60812300324d6cada84ff07d204542a24037802a048ca60801926b618541fe807d2b6a0e6c01b8c96826f00645424037a982048cb9483fd26b6005430a807d2dfe19fc00c830709fe0fa423188232b6a0e6c09b800f038e005c09c947b265213c4c2f88f5006e17e494581d302aa028c2ef8ea11c52548c75441398c2a048c27f96ff07d253049ad801507fa01f433f801908c656d41cd853b026f325c00795590b75048e09180a32982006450f412394c640e203ed5ff2cfa02acb82866300fa01ec26c4115abfe0e6464b40cd86b60332087c03506a638da083c489071500d69858034820b3b74108908c81af1a0474340a18bee362201ac0a1001e0a94151803501ae363207fc00f065d03f600c834a81e71a5c164404b8096061a075d6ab0921039610f848480b3016413e407780fa01da070c533075d03761b7800f06e10236348808c800704e400140d9828a0a5a050c0a1001e31e2050c0d9054600d40ab854f0142410c4c1956309ed036600780350de2196c29082a505460fa406bc0690076124c3784035854a007c2e180350cba260c18e836501ae546c19983370d021a1c346810f0aca390c2c740d7862a0d9406b4035863a0d9401a82a3002a003c124841b008b141c2af403585460a94363869101b2007c2e195a7006a0f7c25940358d8e0a94151869101b20c742b28681053e007cbc991bd0b86569c1b2908705b21c7c0df848d002a003c32e833301ba00d43a9830323c210141918578806b1b442c4834321ca4054873905b211e43ac0a380e1006a085c02295a281bb00649a784b681b30a8c15286910d8e421c16c829f001e1bc4adf86530cae03641b886f12e7e0f5438f80dd0662239c0ee804a81bb29dc1b840d9802a003c1b882a505b20d5c1ad40d7802a0332069c4d11ff903165a583490a8d02d66b991cc81132c7c3f48329065a1434618835115b9021640e8020801f02140798089001e054c0e5836b2b5230242838f4e810b003c0a9836906d646dc04295208143028420d86f081631ec481f400f81a60da41b5800f018a02c43d8839102fa3f7417c8fe4816302c406980f3037a1f041108369001e0dac00c819306020bb417489ab016a263434391cd00ee46dc2d5967d119e0ca2058c0b1018b0da4007967d0ba502d61b4836b1f26105478b40b186d203cc1b580b1016a035c01580d907224e5c011810b018a0cd48468fe51dfe0c8c1358b4a81b30dac1b480b1016a035c0bb8fac81af25ac8de951b250a116205ac36900560a6412e836906d602d417689ab12f61a1cbe291b901ca1f7cc2540b58162034c1b580b5058a4164aa691e9211a00a417f93971f5902d61b4836b016a1c4c06c8a172a3649048f495ad20b2094474940b5a6222942058c0d306d20dac17d80d701620b0405a80dd0fe2546c92091e92b5a285c7ce82511ca1037606b931101ae02c406982c106d60da405a82fb01ba56b40c98e5081cb0d7c1618ab681bb0dac1b480d301620b0406c80d7053225ec05a82fb01ba0c8c7c740ddaf8a1f7c52f40b58722509c05a9241263a0366522835f14a1035e06980d7058202c206bc2f905f60da41b580d70fe2546c3c9896b14a2504c1c88fa481af0da41b580d906ba15649428a2d237a035a06cc36906d6291418080d7816a38ca069c0d31ede0dac17c8f5881a73d34069808906d20dac079814d0f8208840e5801906020bb44c686870d1a1e941d980770965034e7b78f2106d63512044c0d301120da492580cc81a707141b480892e460d2c01540d1a1aa443c3699114819b0cfc01540c79fe205f47b740898112071c0e2836906d602d4063945905da1a1c39380cc818f031c1b58369038a022405a80cd86020332067c68d0d0e100c50240cd83a640fa063c7270e521a14b3540b5a7a604549cb408986d200ac05a8369011203340e280c7068a0d4461f40c78fbe28a2044c0b50532071c1b4836b236e022205ac0b50a0a071c1b4811f007902d60e2834b01630da4015408992f6021608c80292c2a0ad2023d6cf06920d145954011a83e3fec6a08ebd1d7e0604008804705b620ac7a740478032011a030c6c7007e1bb202bc4f30d0a20d2027c3ef116d011e07396ab2216041a01bcaad03e24d6c1ad402b8056003c05a901a801f00ac0078f0301a23a7406b8914801f507c0158e9d01b642c40078fb306d617ba015c03721f2013c015816721e900ae02b8f03009e144c01b90f9001e3ecc0158f6101fa04dc030808521e2440436d851d058e406c3ae876101ea1cc43f9843b1d3a011c26682bd0fda0c3400c97792191021602b8f03006e43e40078fb300563d841e688b52201018620e80571e0600dc87c800f1f6600ac7b080fd0db60b1c3ae874d2aea021202bc04f0a2600dc87c91010a3643d402b83c7079a07e4ae94057806e43e402791010a3643d403080eb0a3a406c00786db1f6600ac7b080fd026e00cc0218089083a10dc87880b113d643bc02b80d8816300dc00786db21f23ecc0158f6101fa1f343b082c68113) (q (ReplayFast.packedGroup 6 0x3740d080192d2e01240d2800f005a09ec18a922f01121c7403f408983420404024407f818a00aa036c50b0a1a2da2024c1a1037a0704024812f004654940538cce809300640d081bd025e04340858023005254940e2806d029e45ec40e80492ee201fa024d697009245c42f5811f011200aa036c1a12d2e06f409780232a4a07140d2800f005a031c0e080a706b201fc05f827b014214042838d40805b06940d0800f037a00b41b3801900da549409787a50052008c177945d2382034c208406d81aa0694007821f28ba01b48e040d5981200b400c81a106ce0984177406d80da0aa2069c5f9009102ce2578d28805b02cc0d081c5037a00b400a974d025e0434822402da8ba034c111877103fe00b40128c090989034ea2e8c0905d20062059c1bd038202cc6d080dc8167034c06e406d80aa18f405986cd0766026403b806d0965034e0d2800f010601540d081c5037a070408f8019062a034c05984110bf2090402440d3967a4904a93857b1e4e00ac04480d2818f068408781c518120fa406380d4829f1e94134413582320bc208fc01527ea0c7a087c019021e0704aa281c503420d642838c092b6e3282087c1a1039e13e48ae8685031901fe283926c808b01147f78ea7030243a2022c0451d2a061472c40458332053a020c4d508bd00be00e802f0c224752017c6a7056200bc1768135001e16f48ea402f805e01fca2c82a0805f00bc0a98249262900be087845f005e073c92e8041021e0112026c31306220082020c2b1249e167c9e280dd103a544c34285f9062600847788420805f475402082b1039e17e4122824300da013407b811f0b2a00840f68ef105e200bc08193c4829713a4124408580764792026c041010a0924026931506e50216026804100f60db40e5859701b90136122824300da17e40b18ef10562010402680f501090136122824300da17e40b18ef1008201341b94041821e0c4c3f8815300820dda087c2b1021e45ec158810f05da0574178822907e9043e0ab810f07ea0ac40a5943909d1043e0a59439021d052e0b593c4823f08b44074117ac820ef201bc159006d042642f886d26e90416322900281df153421d40998482026413c828081a3060c0bf8e468183179c5a8403786ce00dc00a80d0806f0c7c06080ef285200da060c3670056045c00c93a706ce56b4060972301f903be1b380d181fa00aa01bc3670032003c00a870b063e5e841118231023e00ac06880371eea0a843ea4037a36e006407784750eee1c3c01b867b2aa10346b9480ef064d00de19f8019001e06d43ea85c71eea16a4077803715e5030619f8505032d02f69a880952dc645ca04fc1ff23ba1e1a04ecfcb0ad6438204bd0db08a2437a03cc0a9088e11c202ec0f52ac10076020801d054601740ab8877009a106c1f7898309e10176b3e801d001e39e2020c01d001e14fc28a83e8803b59f4020800f122601e400c804102d2017404b85130039025e277807902d20a7c3f18041003201741b28725107a000405e83e880f30a7c04f84ef2cfa010400781e300f2196432a88e7013901e614f800f006a48cc03c809f09de579c04b83e9008259f40f18d3d23ea03441b28385000a13ec6a88ac10e6e397c6f384bf0f3239c47708f41084655d40a08a7f150628743a587150c1e268c06040d1abce2adc520850d06622a0441e963e812f003c04b8a90813f59f4020800f122501e6b3e97f900320104007807923e9027632a8189107901e6919829f03a50176020800f04160104007967d106d010614f800f013a0064a17803b07d21cdcaed80790082017204ec041001e00d4bfc809d01a20fa404f8105021257fc4768dd880bb003c01a84db1bb201742158feb06ca1392084c00f0e6d041602097f92e9a0346007803b0a66055c43b804d07de0b2a04fd74d09c10276020800f2d2501060079563006a0a7c15280411b1e579c04a8e6f2466006431a81cf09da027406e82d50d1e027c39b81872bb60c14c08977c813f003c01d83e8813b003c01d82a308d6110a020c00f2ac600ec1f49683001e00d4ab187370cb2195404e829f2bb6040caf4828706e20cf42e2818b003206c435482e50296061c138873f009a0f1c1ef858d01a2136c04f810502124cc499a851d036e3c4c894919b213a10a4135804082130cf414f8035050e04220c5c4ef032106260ce88d881a3034475681098bca028c64d8b611376308200ec365053e0d4c39292330546003c1f4801d0312061a00ec725261a1f4c08483e902ca074c00e828b10cd062601a84e106a65fe414f82a5001e05c424181892f665bb20c4c03509c25fe42568318830f1cdc145851482fb00d41ba417b85a204e20bcca9b156105de07487c082e7008418887f082cf1024090401f806a11a427d853f0a8211bc00f414d88d206fc18e831b029a0924bcd414d863a09242f040fbac2e03ea00fc4df07464e0c0a684dd09e2007c82141558a0604820a6c0150a6a023c0df870d1521038e07180db1d6d051e0ed854082870d4c015413f86be0abc35d834682730c5406e4137ad96068438d411580da12e203ed4c1006e06d403e8037036a045473c41238a4215141f44115806e06d475e94c126b101f6a598790806f530401b83551a9252cc1d0403782460054a608019060e00dc9ad882300fa12fc04d8a1f0d5e) (ReplayFast.packedGroup 6 0x201c0f282491a7102760df800502960ddc17881ef1c025554a23810705cd0216021800508be006412f81cf10d240041678372808748bc3f18003008613542b44043800a117a014c46d08de47942f885f90bd659048ba848301a6135c124804300521a1c471947b0979010e2f885f900524e0c2578f9a805309b43e082270b161a1c0ee40038086135c2698645016e17ac8f280e10a0a00a404296cb018252cc04e80db00050276ab185eb0bce36bcaf895a1087a22942e3809507f212a42b0855b10d203340b585488007191405b85eb23ca03840218535010a5b2c01480c129662b44ab184d709a6179c2828513091a397c0f1809d017215842b184a507a20354a3688a50b9e2aec02782091c9206ec0018ee281ab120c2228571119a0d6a05cc6ab0b8e4d8c05c93e7088a164400c83b90a9102760b4809c818300a4a5980b70bd6010c8f284d709a6038404280c101aa036e01480b70bd6010cab191e50a6a135c26980e1010a036c0d8809c81b7498c074806b2dd90356af880e902ee046c05840c1805202dc2f580432ac6479429a80e11d11010e05b85eb23ca03842828029010a5b2c2418513091a5e4425a9437007655fcad694490182003c7208043084e2d640058e4101c613f409e812105c2086c6d840c1a89256b42f385ed0c8a0f8c2e7825b23ce2324115800b03ba03340b5816d02de0a149a880c1143e0a3412c9854816f00a404296cb0c8a120c05b95ad01aa5e4424784b7096a034c070957f2cbe15fc090951d1b61035606a8029016e56b4042848d0a6a558c29c917526a244dc78a91450846157206ac029016e56b4042864509f645d4b2080fb01a618fc0b340d3ac8245d42419791096a51ec29d40b78052117cab180b701c2578c73c40b7805252cc04280d3016e06c205cd6db0ae2171a05bc0b90052034c0b4854109de117cab184d709a60214b6580d5016e09cc0108e8904620dd206ac1e30032073c32280c91cde24ac74482cf27ce229205cc02901a605ac0b481650a82141427d845f2ac6135c26984bf010a5b2c289848d083a559c297801901aa02e401080190e72397c69e91f515ee14440508b3b0fee1f3c35a8d63307601340f287bb0eca16841d58abb085e06ec81740d5839e125c1598b2c81a7034c014854109de141422f9563010a5b2c289848d01aa02542418daf03c6036c13b83b509520cc41f880cc81b719143fe8fe92bce1ffa06ac41d158210fcabf8e5f1a7a129428883d10fee1fe43ad87e70df2116a069c02908be558c04ecde11cbd00a604296cb0c8a120c8eb84f901c217ac2f880290076134c688809d01a60ab4a178775039e1b34b2d838d0c2d034e32280d3071a244a069d42f0eea073c3668efa813b00a404281ac8053120c27c84010bd619148eb9171010a5b2c29a9791091e12d4296965f107e020c002958101c2003c7ba83831c460e24a47818100522aa4015820305b60272042c0850c8a034c24180c522e203849e9812101b6035447940db8242021432280d3090603148b884f9080203849e995812f1203562268a74810b02148eb91e5072204a4241801906c2580422f408581c203540b584ef0722069c09b8085245e4afc1cb80db115632da06dc8ab049503568ae8401023a120c0948005007658041f8801881a745d48eb839128d614f495a40c5872251ac22f40b387da03d401040998d8e0eda043c1cf2d5101fe08182ee80ab21dc8224049839e0b3c3474031884a244a00ac0310032005402a8689009100561aa8031002a0a849ac923b01ba5e8401b852480634e940248055002a5fe4389856902420cb41f484530c061abc37b807f0a16143452b8c330d4636bc61c84bb00622d2a03fc3e909fe5cecc19886f097e3ffc40594bf0b32070c52b405580fe0154588407f80aa10b403f835900322a4a03fc02b068a310202ac055003248cc54680150a9501561ac97708093012400a8a8e809300540248019274a30f2024c049002a2c32024c01501360d141ac802a8063190c0c74005800a0374024830900620014015922f005a003c0de81c10032073c188804d2852021c03f808904f6015408f87e906520cb4059952723ba1b341d9807701320452059c1f503fa074461c889b22c22124583407f803200ac03f871d03fe517401481d90269021e002802d0b4e058c8ea8685075a17e472184b480ff006491780c5169646dcbfc83450d3a2b0c5628ac90e92261a024c005001e07144258049025a0062024c005001e212c8eb4031800a037418a8018800b0064168835906a648bc03f800509fe14042944005809201fc0d18019038200b40e282d11e460af41b3848d001e06f400580050166097413d8089010e034c7288ed31f5a00c406d84171396018c3a584b51f8a57b412d8fca81a70bec77f8e9313961d2c3ad882d28923d62043c0051e1243547568fb91e5a021c4e58219006204ec3a5929b0f4e1cf4031830f0992443a059c049001e002c0b08019005a0714168835906a60d9c917833d036a02c4059895d28ba044c17787d3018f1a1c34697128167517459d80a10e92505443187630336093482c82fb1f39022613d80b313b901fe0e283e88093071400c83592e9900b60e2800f038206840d2802d04f6012403f922f00325a5c168871d0ba2457c1db91d7099e19c425888aa80ff)))) (q (q (ReplayFast.packedGroup 6 0x1641908b7b000233ac302864501361b241a282350291026e02c8b7b000233ac3028345046a01641908b7b046e0a34302864502920d745c7873a80b32dec000956719d6042c11b828d0c0a043c617805910c21de49eb81df01360d4c4c4969682170a34302855310621cbc08583dd151d01661a880588217042c0b18058827f0d2409f408191da2a345458a8514ea03e45348a8e8003144c91780810e4e01740004081a7c6010202eceed26220174ab386c90d861b2c0ae8587038a4f7c5db96ed2f4202020aec05d0d86010202ec05d07d1054e1b989970e39017677693a106a60f74365923100ba0574988815282bb48cc36186cb192a5e84385956708f21cda0a9c3dd27421b2c918805d0d920206040837480bb1b249d3836726220172040d1bd016100d601a957280bb08140584045808a07248d44015aac60052022c00f1e3602040a9818100ba16bc06e8037062201340ae89b728b201149e28a730f2a4c447b4418188ba144c43b815328b204ea037c43f2be201bcc1640818102071405b817f010200b47a7811d010351242d7808082ff0b6c01b417780e650a43a1407380e635020aec3ef02ba00820b9c2af0189015637a93c6802b005402a4017802a005a0b7c0150ef5033600a80cc81fb005407e4167802a1fa20b2c0150631058e00a832882b300542ce414f802a151a0a5c01519c1052600a86fe827b0054b92413b802a411209bc015204104d600a8fd4808f005402340a5802a0292096c0151e7904ae00a97b282530054ba6411f802a581208ec0152b51046e00a8a9e822b00546184113802a32f2087c01519a1042e00a8c5e8203005469540f9802a2a42079c015174103c600a8aae81c700545d240e1802a347a06dc0151a31035600a8ccc81a700545ce40d1802a352a067c0151665031600a8c5a8183005469f40b9802a0d6a05bc0150a0d028600a8c72813b005464f4095802a2c02049c01515d1024600a8b2a811b005430c408b802a32d2042c4652c7d01f60ad804e80832a3c0019233151a00545428283152218049429311151628d425d83c505ed00e626a86c700824fa40e381c9006e121c01c808d0de20f8c09585b7269101ce0688f33032a3982032c7fb101649e430782390bae1bd435885990762571439196b30daa2304147829106fe022c1e6814907ee0192017c005274d0056017801480cf013406e40598a021c0a021c35f2c1e45b4401403b8dee454c9ce8740805f141403e812080372a4c762801a80530d4450f401b805e2a3c34986010dfa21648a982f310be1fec430880b0c3e0d5c0b7816d003600ec01483e91b4e010cbae937f14f6291cbff85f4808748ac519403b8d26180437e885922a60a4cb9d401b951e1a4c30086fd10b2454cb9d835710be006c918916726fe2a143fd86930dea29242b382ab00ce12646cd401b87f62a3c34986010dfa21648a9973b06ae0584430880b0c3e00a46d783e9003600ec2cc983b0a365b0201dd22b1475006e1f48a8f0d26180437e88630ec6217c3fd879710c2202c93c878926fe190c00d8a4b0ace0d3c28d851d01e627140cd824d144900be3448a8e802f16746a54003802e120c021802f005203146b484b52d96024c001845f01a6003c0e481c701c21acc33183e3116e128c3089665132e26e2017c00323ae5c24070848309f217c42f580170076003c330802f2d961aca017c0030052120c8eb84f92e1203842f885eb002e00ec007866100863da404893d31aa500a61ab801708be010c014816d002e4e5c069402982da5c8c9178017008603c4a4780c50392071c25a802902e60d4c1d6842123a900a602180c5002e48bcb9180f1038e12d4001832101c2003c01b802907c6072445b80b08053198cb6840178086000c24184d509a6005c1909723005e1b344298357018a05b40b784bd1dde0adc43486ab00b200a407094cf08810166007849f006e16b40fd81e7046500be00b835700b212b400b83210006120c0b6802f23ca098c0148539001e0212014c54100525b42017c0170006038429a802f06a601cc220402f8a6a005c0708003088200bc0394059802e134c26a80430906214c1ab816f00b2233443485492c82037429a97a102360dca042ce012da1016626a80172e461aac26b8003010a016422040858906010c06284bd002e214c19084d300060efcb2080e10a6a5b44039c4d709a6097c1238326802f48bc021809309ae134c26a8483010a01cc12f85b9018a12f400b83bf26360164bfd86ab012a1524434401780e6010c12f85b9018a021426b84d309aa005c2ed85eb0c2a1aac8f294b3022221a4070853502e20c9c04a85b301f2033a039c04309aa000c03940858086135400180850ad2135c269825f013a479429a8372813b17ac2f88e0127060cac02e82311da9021604284d500061acc12f83750a7214d470091e4810b12a436684d709a61354021800306ca02147b481d30f4216e431b87d118b216c2042cb2906ce47d41b284d50086000c03994b30b71010e00184830a26123400287e3245e010c0df845f097e134c26b825f003216e4bf0816902ca558c04286870d5a1b34254809d067a5f4405b8d112db60e548f2837909f60384568861303de0a6c2c980a11a9e204c05c83cb083e1dacabd40a19676358c05040b9a03e20347b240b78902) (ReplayFast.packedGroup 6 0x217400b4077ae0a005a039c6452cb501beadf801680db18cc00b406b8c26005a034c6450b8d0186322808c80bb197c00b40518cc6005a027c10f0269011e02e87268087014404240178086005c22080010ad1005e54687e300860fa400b85dd09c233742b49567196244c411e4043951a1f8c5468017008e4f8c66e8c3b1a0e1c341f4850b00862c2a00bca8d0fc648bc001801707d2341c09f8c3a8077042437a803b10822164085403d86a604e200bc0f1002e00f400c81cf009e034435380a502b21aec06281731a0602641e181610566256c069833901aa18ac390886b22d64e44048404f807a120c0e7801707ba1b2c98e8dc31116044408f81690566013c31c8f06809f034c06091f303ee425a00bd6d1007a005c98e80d30476559c06a862f0d960c8400c83b702c2047c41087b30f0a49e494280c103ee1544214826e802f5b44190803d02ba006400b8d030d8e059201ec03d0fc603c201ec0f101b6031402780d106be0184080850b00d2035409e83fb02c2149c06980c30c8616d403c803c80d30274bcf886f0fae484c04840618e1a03c2027d2850182559c06a80db018a013c98880d2809f189c360891703ee205440d916b0e6a1e8c8f7404dabc6145a022c0dd004e0dd201fd4ef289d00ce9188bd122e100be340837507aa01840064027801e00bc91792332622559c0198e6f004e5dfc07497f280674a14ab393e3245e0202017c01d006600bc01f83e9001e2f4491893ad02621cdc8b89002807f00cc1f4802f06ca003c143833d13f23cfc0bc851f0a322a4c285861f138a046a019c00f006606c41b2801d13d202c2019c02f07d2003c019801d176e1cdc0d3803d91ba0952019c03302a20fa4007804a806700bc09795250046003c034402f87d200cc007802f007a0a7c241803f06ae13e40d68f7b009900fe01e8045007d00f601e800f00660fa409495630e6e013c07b801d08f500f601e83e880d34c34489404d824a1cda01ec033005e003c01e803f0292031c5504045806600bc1b2800f053e0134034815f00c60fa46818e05008901a6019800f005e0a7c1a9806b07d2013c0318568809f1a9425a404d82060464007815707d2012e05b8514807f00bc01f4045853e0d9400796d100c61cdc0af84b507be01aa01fc0b90fc60c8400e96d1003603e201ec0f70d7900ce241800f006613e4200930d0f86120c01984f90802457c1ab802f07d2003c19e8127035e03a4064829f00d63dec39b84ad00c601dc68180171a0e33ec9dd8b0b0d6a4f3c6d18625108a30b2019c02f07d2003c019801d007a145439b84ef01ee3cbc26788eb08f500f600c8169034e049c24184ab0e8a0d841f896eb020d00ce007801d256a51ac46e8736805f120c1b2800f02fa1b1c01f806109661bc435083e3045e172c6d783930245009e91792332efe0952003c00d000a001c01f8576801b001c2708033005e01140068019038200b40138021000e02fc007815b03464f8c13d87b70b82413c79f80378e3a01b44558b6e805f00340e08007005e00ce0068007003204ec0f9868507de3772017c1a30f6e0c2a013c02102b6013c01380e5043e413a013c0d705dd0036a1680078392001c0348209001a14d40e28027000614e4007802102b6002c86e802f1bca01f47a886e1213e094c17e8fc6805f008429a90dd008a3e140a080330a7244dc8a284dd0a26395c89581172b6a03ac05e82d2800f000c022800d0a6a14e4289800f0042056c273800707de0f9c6f2800b228a44dc86e8f852256112c10c802e801b009c0e281c90a6a14e42898003008a56d40bb80bd05a6003497480fb02aa102445580a0804f000c013402f8282395a013c535001e14e4022802700e659041908037005e012a01bc6631e3e5b42017c1c902b60fbc45b849f04561f22013c1c5039214e49749581283e4e1c3b68027004601bcab78df88043008429a81c906ce00dc02684d3008a00f2010c15b00f603d41f58021063601ec1f5947301ea056c017802080f7043403d808f11ad01ee01b831500f60d9c0ad810d27ee037c184809f01ce02bc94293192752032c38e40af94c202ba073c341278a4ea40a940af82b64fdc33184bf1c7a340c55880f10c5a1a4c057409f8cc648bc04f8e3d1479027e0e7856d278a4754158847f132e57946fc407b825a0d9c0ad810d27ee04dc03d80e704f60334a8d809e826f04b40ad813701060c6c27541378d222312096c15b021a072c18a955a821b001404784e081bf0fbc0ad86e709d5036609b83e8811f0c5401b401f803e144c322930b003a11a4005808f2072037c0a690dd043203640a29433037621643b491530f1e0a549158a928083000c07c8175151e043453a8a85025a0104549412d8d2604b4baa410d80062a3c07c869302ea119cbfd87a1025a507c0a3957f234206d420488630a6a1d8c5428a1f01460d447608eaf1d76066c24c816111aa45c408694f882eb191411e40bb853a02ec1d2416f8a2605ba09fc501027d048e0ba80b7001e048a0bac00f08bd0576289800308b9052600e82a6821f13fc090410b8cd24ef2079c1b91871026e05b84f480b32c3454780590032026c1468ba301e6187c1a8884502862d2a04dc09b00b200641a98b3b0c8a002cbbf8365001e042cb4481748217399ca2c91f4813700ac3f1816280b3)) (q (ReplayFast.packedGroup 6 0x46aff8014801f00a4000801100264f440048003001e001400680bf00323c5c03e803500550066a14800e802b002448940118002006400881bd0006007400480af010a02cc13088c88023000c2f985ed001201dc489400f84ca002601480b7033e000475e8005001254940d9400b811a1bc2004c0110052013a001c029002a000c004836726224a14ab3800b020a176498a8205005a02c2005c001001200541b3800309820fa404b9311250a003c016803f2e7e02c2004c003004600249888058801300ac001956700060fa4004808b00161424917814a8017008c001922f050603648a040098006011c1f4850106920024942922f18720bdc614400980064a14001804707d214041a480f28007002400f80990002006c0b580bf00460054ab281a303421124007800b01225644052807901065f3c00b863b0006016463b82050a023c2c38e8b80803f000400280148037002404c809a801300540008009005a06cc05b801e801300cc00080150346068400c83e90042006c007800500161b5c01b8fc31e1e44e489a80271efe002417d817f012d002615e802b01ba002416f9072806f002c227803d07c600e2010c0210029006e1f48001002a068c0d08037003622ac25a803d802e016a01bc001002a0064017c1c100cd006e1f48001002a068419e8367012e00bc944801b2c82003c00282a9007e089401e8930805f0fa40008015034657c40d08019039e008c952800f0c7600bc24483b507021b3c039804900d200fc04b402f802a000400283c0804f12640774015816e0fa400a804d004900561f4851500461df40008063017e39e490d8014804b0004b448ebc80470154000801900461a1418a8045000e4f52011c027000200640e780230d8e1a3a011c023004a02dc0008019039e00dc02b402580460154000801905b60112011c023004a00dc489402580aa001c0478001004e0064378802d05de073c37684130161008e013800100320154011800701da0d9c17780a7004a1bc44648040804700bc000803700aa507c0d48151025e008c05680a6805f57fc01b8055005e1bc41b28838805f009c36e8044804f000400c8055059e009c017405b887e00ea01bc00100320c5402a93e3004e016c0bd802f06ea02fc1778007034207040de81a3016a1bc4747827b1e7e2324059843f006d016e02a802728920eea01ec4fb014200f463a405581ba0c54009404183da16fc154403f80a2390417d8e3c802b005439b403d889e106430f81152ed2025201dcc29022604fc65f40398b923d1201ac16302ce359426185ff1ffd0086003802080671f8c0004017802e101c7df8499225100a60ae80008043008406e401f823a0042009c0190001000e00980028037128c1de401380b2053c146832d0125000e067828d01c5000600180010025005e1cf96a528ea101a001c0f90026000c00d804080072a4c00980f9002e000c01483151012161400f8a57108a287a014c0cd003f2a4c07c8013002e000c01e801f006a0cf483a885922a6217c0148039150a287c9039825245629d451a803306ae01c4a5981211516028c02a849d1ca100e601e8a48806b03f401540298026000c02d80388007004c0018a93002603e400b8029007a007c5248a850d760d3ca568ded06c6143c51a8a75047e018442d4029802603e400b861f14ae0d7c07c805f143d004e0098029008e0332014c0290027004c5494029a50a00a403692470052011c1f480f90dea559c53a9311006a00ec30693b307e60aec4308a5915320e7451b403b94ea4c4401a8c7701f21a4c036801d098629b451882dd122e29ac93c806b10a21e0402e4035817a011c07c8a5d19be2aac51f8917102a45acbf44029807e00a4547806f0d6a00d407c83e900ca23a401d85010c1500ee02380f9151e217c3fd84c70b324c4401d4065951e011c07c86930c022964448889315320abc2808349295606e4430885f10b20194510406fa50a00d201fc03500520fa422b8047151e03e498c8a75262200ec04384fb037100ee07c8601147608d461c403581f2006c014c01327c62a4a009c01307d204fc07c401381f200a452b8143019a03e452483e90ce621648a9885f0ff60d3c0b7869b05561aec91580c7018a37b493287190076186c3158a7507f600fc0358035002601ecb4d837d146d00fe53a83fb003a03e41f4867310be1e5c0b78a35047e02ec45080b9015600fc06482b902da0cea01fc2ab01f20fa4339885f0ff61a6c1be803f143e27ec544403f891a0c2417d803f085600cc727403f891a0074060803f001a48e49d383ff00de471a062c3e90a1a29d41fd80f9149219cc42f80cb00aa11f406240cb8a1a29d42858a8b1b5e2a12064ca75003a02e4035954d019236bc5368aa712fa2892064c2ab01f231dc0998a21152e028c21c81e11349031e1f480f9149219cc42c91530d760aac0b7869b2942175453a847d0255031605b84f0803f03e434d8a48802f007c00b40418082005a061c34d002d01e63228078818305f400b40898112005a05ed30b002d004e00980168087010c00b40b9a49a005a00ec01d002d02be3088016815303fc00b40a58c8a02a2050c64505e9027e3268016806b00d400b409d8b02005a04cc6451ef5024632295d8811b10d400b4085b0ea005a040d59f002d01f6919801680f7) (q (ReplayFast.packedGroup 3 0x1e00780090006007403e8367000e004c00a81c1037a068c04480170022033400482892892079200bc009034600141c881b507d20e9c00182a90152010c00b8cdf18ee00ec2f18d1301c2312c5c48609046900560668009155a5a3c9d3817103d607b403f401382d20002007c029001e004605b9640801f03340e780090006000414481c1037a07a404e808080130004004800f0006004401280030012030c05b401186ce001c00540098022003c0048367002600040ea8d53005a0bec3c64013a85200460148011002a507c001801d0012000404f81ab07d20144018887911e6147c1f789db02a2014cb75848d00e9) (ReplayFast.packedGroup 2 0x66000400480050006578c0038e792ac60022003c029016d000e0008003005202dc28b40058002000c014804a800700a41f440018002000c0668005001a002c0e2800680170c540054007800601f40078007000a003400481a3037a0704001801d019a00bc0448083002d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34571 : (runProg 6 (evenMask 217) (s34571,get4 s34571 0) p34571).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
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
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h27 h42 h64 h78 h86 h91 h95 h96 h102 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s34571 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3761,Z7398,(R u1 Z4 1)⟩,⟨Z966,Z4708,Z966,Z966⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5408,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2755 53),(R (R Z6626 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4056 u15 15),Z7576,(R u68 Z172 68)⟩,⟨(R Z1179 u95 95),(R Z5010 u15 15),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u57 Z2099 57),(R (R (R Z5669 u42 42) u102 102) u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2934 121),Z6812,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4238,(R (R (R Z7767 u64 64) u111 111) u128 128),(R u65 Z415 65)⟩,⟨(R u27 Z1363 27),(R Z5146 u86 86),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u14 Z2364 14),(R (R Z5782 u42 42) u106 106),(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R Z3181 u64 64),Z6999,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u14 Z660 14),Z4520,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u65 Z1689 65),Z5280,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2648,Z6126,Z2648,Z2648⟩,⟨Z3538,(R (R Z7166 u64 64) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3797,(R Z7455 u95 95),(R u65 Z27 65)⟩,⟨(R u68 Z1002 68),(R (R Z4912 u15 15) u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1984,(R Z5529 u102 102),Z1984,Z1984⟩,⟨(R u53 Z2809 53),(R (R Z6710 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u14 Z243 14),(R Z4118 u15 15),(R (R (R Z7631 u64 64) u111 111) u128 128),(R u14 Z243 14)⟩,⟨Z1218,(R Z5028 u15 15),Z1218,Z1218⟩,⟨Z2207,(R Z5704 u102 102),Z2207,Z2207⟩,⟨(R u121 Z2974 121),(R Z6849 u95 95),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z493,(R (R Z4274 u42 42) u106 106),(R (R Z7817 u64 64) u128 128),Z493⟩,⟨Z1447,(R Z5177 u86 86),Z1447,Z1447⟩,⟨Z2465,Z5838,Z2465,Z2465⟩,⟨Z3237,(R (R Z7052 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z732,(R (R Z4556 u42 42) u106 106),Z732,Z732⟩,⟨Z1773,Z5310,Z1773,Z1773⟩,⟨Z2683,Z6246,Z2683,Z2683⟩,⟨Z3577,Z7221,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3837,Z7491,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1065 117),(R Z4935 u15 15),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2026,(R (R Z5550 u42 42) u106 106),Z2026,Z2026⟩,⟨(R u117 Z2847 117),Z6744,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z323,(R (R (R Z4149 u42 42) u86 86) u106 106),(R (R Z7684 u64 64) u128 128),Z323⟩,⟨Z1300,(R Z5066 u86 86),Z1300,Z1300⟩,⟨Z2247,Z5732,Z2247,Z2247⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z6882 u64 64) u111 111) u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4312,(R (R (R Z7847 u64 64) u111 111) u128 128),(R u4 Z560 4)⟩,⟨(R u14 Z1506 14),Z5204,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R (R Z2504 u111 111) u128 128),Z5865,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3357,(R (R Z7081 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u96 Z792 96),(R (R Z4581 u42 42) u106 106),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1815,(R Z5357 u102 102),Z1815,Z1815⟩,⟨Z2707,Z6354,Z2707,Z2707⟩,⟨Z3637,(R Z7280 u111 111),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3877,(R Z7531 u95 95),(R u4 Z153 4)⟩,⟨Z1132,(R Z4978 u15 15),Z1132,Z1132⟩,⟨Z2056,Z5585,Z2056,Z2056⟩,⟨(R Z2909 u128 128),(R (R Z6778 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4184 u86 86),(R (R Z7732 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1329,(R Z5106 u86 86),Z1329,Z1329⟩,⟨(R Z2289 u106 106),(R (R Z5759 u42 42) u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3092,(R (R Z6945 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z599,Z4414,Z599,Z599⟩,⟨Z1568,(R Z5255 u102 102),Z1568,Z1568⟩,⟨Z2597,Z6006,Z2597,Z2597⟩,⟨Z3430,(R (R Z7136 u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨Z882,Z4665,Z882,Z882⟩,⟨(R u68 Z1853 68),(R (R Z5376 u42 42) u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2732 53),Z6470,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3689,(R (R Z7342 u64 64) u128 128),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3776,(R (R Z7422 u64 64) u128 128),(R u1 Z13 1)⟩,⟨Z970,Z4718,Z970,Z970⟩,⟨Z1935,Z5412,Z1935,Z1935⟩,⟨(R u53 Z2759 53),Z6654,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4080 u15 15),Z7582,(R u1 Z186 1)⟩,⟨Z1183,(R (R (R Z5015 u15 15) u42 42) u106 106),Z1183,Z1183⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5675 u102 102),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2942 121),Z6823,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4246,(R (R (R Z7781 u64 64) u95 95) u128 128),(R u65 Z424 65)⟩,⟨Z1394,(R (R (R Z5152 u42 42) u86 86) u106 106),Z1394,Z1394⟩,⟨Z2406,(R (R Z5786 u42 42) u106 106),Z2406,Z2406⟩,⟨Z3204,(R (R (R Z7008 u64 64) u95 95) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u14 Z664 14),Z4534,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u65 Z1700 65),Z5284,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2660,Z6174,Z2660,Z2660⟩,⟨Z3545,(R (R Z7172 u64 64) u128 128),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3806,(R (R (R Z7460 u64 64) u95 95) u128 128),(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),(R (R Z4919 u15 15) u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1995,Z5533,Z1995,Z1995⟩,⟨(R u53 Z2819 53),(R Z6722 u95 95),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R (R Z279 u78 78) u86 86) u102 102),(R Z4125 u86 86),Z7641,(R (R (R Z279 u78 78) u86 86) u102 102)⟩,⟨Z1235,(R Z5044 u15 15),Z1235,Z1235⟩,⟨Z2223,(R (R Z5708 u42 42) u106 106),Z2223,Z2223⟩,⟨(R u121 Z2981 121),(R (R Z6853 u95 95) u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z532,Z4289,(R (R Z7826 u64 64) u128 128),Z532⟩,⟨Z1471,(R Z5186 u86 86),Z1471,Z1471⟩,⟨(R Z2475 u64 64),Z5846,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨(R (R (R (R Z3261 u95 95) u111 111) u125 125) u128 128),(R Z7059 u95 95),(R (R (R (R Z3261 u95 95) u111 111) u125 125) u128 128),(R (R (R (R Z3261 u95 95) u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R Z752 u95 95),(R (R Z4565 u42 42) u106 106),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨Z1789,Z5329,Z1789,Z1789⟩,⟨Z2694,Z6302,Z2694,Z2694⟩,⟨Z3585,Z7238,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3858,(R (R Z7500 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1077,(R (R (R Z4942 u15 15) u42 42) u106 106),Z1077,Z1077⟩,⟨Z2030,Z5557,Z2030,Z2030⟩,⟨(R Z2880 u64 64),Z6750,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z330,(R Z4161 u86 86),(R (R Z7696 u64 64) u128 128),Z330⟩,⟨Z1310,(R Z5072 u86 86),Z1310,Z1310⟩,⟨Z2259,Z5741,Z2259,Z2259⟩,⟨(R u121 Z3036 121),(R Z6898 u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4380,(R (R (R Z7852 u64 64) u111 111) u128 128),(R u4 Z566 4)⟩,⟨(R u14 Z1510 14),Z5224,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5869,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3384,(R Z7098 u95 95),Z3384,Z3384⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4585 u42 42) u106 106),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1822 4),(R Z5361 u102 102),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2714,Z6377,Z2714,Z2714⟩,⟨Z3645,(R (R (R Z7291 u64 64) u111 111) u128 128),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3881,(R Z7535 u95 95),(R u68 Z160 68)⟩,⟨Z1143,(R (R Z4995 u15 15) u102 102),Z1143,Z1143⟩,⟨Z2065,(R Z5656 u102 102),Z2065,Z2065⟩,⟨(R u57 Z2916 57),(R Z6784 u95 95),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4190,(R Z7737 u95 95),(R u68 Z366 68)⟩,⟨Z1335,(R Z5113 u86 86),Z1335,Z1335⟩,⟨Z2293,(R (R Z5770 u42 42) u106 106),Z2293,Z2293⟩,⟨(R Z3099 u128 128),(R (R Z6958 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u109 Z640 109),(R (R (R Z4473 u42 42) u102 102) u106 106),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R u96 Z1646 96),Z5259,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2607,Z6042,Z2607,Z2607⟩,⟨Z3472,(R Z7141 u95 95),Z3472,Z3472⟩⟩,⟨⟨Z899,Z4678,Z899,Z899⟩,⟨(R u68 Z1860 68),(R (R Z5380 u42 42) u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2738 117),Z6494,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3696,Z7356,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3783,(R Z7441 u111 111),(R u1 Z18 1)⟩,⟨(R u4 Z980 4),Z4728,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1945,Z5416,Z1945,Z1945⟩,⟨(R u53 Z2763 53),(R (R Z6670 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4085 u15 15),(R (R Z7596 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1198,(R (R (R Z5019 u15 15) u42 42) u106 106),Z1198,Z1198⟩,⟨Z2191,(R Z5679 u102 102),Z2191,Z2191⟩,⟨Z2946,(R Z6836 u111 111),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z431 65),Z4252,(R (R (R Z7793 u64 64) u95 95) u128 128),(R u65 Z431 65)⟩,⟨(R u96 Z1431 96),(R (R (R Z5156 u42 42) u86 86) u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2423 u15 15) u45 45),Z5801,(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,⟨(R (R Z3208 u125 125) u128 128),(R Z7028 u111 111),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z668 14),Z4542,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R Z1734 u42 42),Z5297,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2665,Z6206,Z2665,Z2665⟩,⟨Z3550,Z7189,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3827,(R Z7476 u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z4925 u15 15) u102 102),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2002,Z5540,Z2002,Z2002⟩,⟨(R u117 Z2833 117),Z6732,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4134 u86 86),(R (R Z7651 u64 64) u128 128),(R Z303 u15 15)⟩,⟨(R u121 Z1268 121),(R Z5053 u15 15),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2235,(R (R Z5713 u42 42) u106 106),Z2235,Z2235⟩,⟨(R u57 Z3001 57),(R Z6866 u111 111),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z544 u91 91),Z4296,(R Z7834 u111 111),(R Z544 u91 91)⟩,⟨Z1481,(R Z5191 u86 86),Z1481,Z1481⟩,⟨(R Z2480 u64 64),Z5855,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3335,Z7066,Z3335,Z3335⟩⟩,⟨⟨(R (R Z756 u95 95) u111 111),(R (R Z4570 u42 42) u106 106),(R (R Z756 u95 95) u111 111),(R (R Z756 u95 95) u111 111)⟩,⟨Z1797,Z5336,Z1797,Z1797⟩,⟨Z2698,Z6322,Z2698,Z2698⟩,⟨Z3593,Z7253,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3862,Z7510,(R u4 Z144 4)⟩,⟨Z1093,(R Z4951 u15 15),Z1093,Z1093⟩,⟨Z2041,Z5570,Z2041,Z2041⟩,⟨(R Z2885 u64 64),(R (R Z6763 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4170 u86 86),(R Z7701 u95 95),(R u4 Z335 4)⟩,⟨Z1317,(R (R (R Z5078 u42 42) u86 86) u106 106),Z1317,Z1317⟩,⟨(R Z2268 u42 42),Z5750,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3052,(R Z6914 u111 111),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z581 68),Z4393,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u14 Z1520 14),Z5229,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5962,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3413,Z7112,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z840 65),Z4596,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1831 4),Z5366,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2718,Z6410,Z2718,Z2718⟩,⟨Z3671,(R Z7298 u95 95),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3885,(R (R Z7545 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1156,(R (R Z4999 u15 15) u102 102),Z1156,Z1156⟩,⟨(R Z2077 u102 102),(R Z5660 u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u57 Z2921 57),(R (R Z6792 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4212,(R (R Z7753 u64 64) u128 128),(R u68 Z373 68)⟩,⟨Z1339,(R (R Z5129 u86 86) u102 102),Z1339,Z1339⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R Z5774 u42 42) u106 106),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨(R Z3103 u128 128),Z6969,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4497 u102 102),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R Z5268 u42 42) u106 106),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2611,Z6077,Z2611,Z2611⟩,⟨Z3506,Z7145,Z3506,Z3506⟩⟩,⟨⟨(R Z915 u86 86),Z4689,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1871,Z5389,Z1871,Z1871⟩,⟨(R u117 Z2744 117),(R Z6534 u95 95),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3729,(R (R (R Z7369 u64 64) u95 95) u128 128),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3789,(R Z7450 u111 111),(R u65 Z23 65)⟩,⟨(R u4 Z987 4),(R (R Z4907 u15 15) u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1949,(R Z5523 u102 102),Z1949,Z1949⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z6686 u64 64) u128 128),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4104 u15 15),(R Z7603 u95 95),(R u65 Z214 65)⟩,⟨(R u96 Z1213 96),(R Z5024 u15 15),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2196,(R Z5696 u102 102),Z2196,Z2196⟩,⟨(R u57 Z2951 57),Z6844,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4268 u102 102),Z7806,(R (R Z488 u78 78) u106 106)⟩,⟨Z1436,(R Z5163 u86 86),Z1436,Z1436⟩,⟨Z2458,Z5812,Z2458,Z2458⟩,⟨(R Z3232 u64 64),(R (R Z7036 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u14 Z672 14),Z4552,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R Z1762 u106 106),Z5305,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2671,(R Z6222 u111 111),Z2671,Z2671⟩,⟨Z3568,Z7202,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3831,(R (R Z7485 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4930 u15 15),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2016,(R (R Z5546 u42 42) u106 106),Z2016,Z2016⟩,⟨(R u117 Z2843 117),Z6738,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z316,(R (R Z4143 u86 86) u102 102),(R (R Z7666 u64 64) u128 128),Z316⟩,⟨(R u121 Z1280 121),(R Z5059 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2239,Z5721,Z2239,Z2239⟩,⟨(R u57 Z3011 57),Z6874,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4306,(R (R (R Z7841 u64 64) u111 111) u128 128),(R u4 Z551 4)⟩,⟨(R Z1498 u125 125),Z5197,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2498,Z5860,Z2498,Z2498⟩,⟨Z3351,(R Z7073 u95 95),Z3351,Z3351⟩⟩,⟨⟨(R u14 Z773 14),(R (R Z4577 u42 42) u106 106),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1805,(R Z5352 u102 102),Z1805,Z1805⟩,⟨Z2703,(R Z6338 u111 111),Z2703,Z2703⟩,⟨Z3613,(R (R (R Z7264 u64 64) u95 95) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3873,(R (R Z7521 u64 64) u128 128),(R u4 Z149 4)⟩,⟨Z1101,(R Z4970 u15 15),Z1101,Z1101⟩,⟨Z2047,Z5576,Z2047,Z2047⟩,⟨Z2901,(R Z6770 u95 95),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z345 4),(R Z4178 u86 86),(R (R Z7722 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1325,(R Z5087 u86 86),Z1325,Z1325⟩,⟨Z2276,(R (R Z5755 u42 42) u106 106),Z2276,Z2276⟩,⟨(R Z3075 u64 64),(R (R Z6931 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4402,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1539 96),(R Z5247 u102 102),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2581,Z5978,Z2581,Z2581⟩,⟨Z3424,(R (R Z7127 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z851 65),Z4616,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1837 4),Z5371,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2725 53),Z6442,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3677,Z7307,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z3935 u42 42) u106 106),Z7567,(R u68 Z168 68)⟩,⟨Z1174,(R Z5005 u15 15),Z1174,Z1174⟩,⟨Z2081,(R (R (R Z5665 u42 42) u102 102) u106 106),Z2081,Z2081⟩,⟨(R u57 Z2929 57),Z6798,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z384,Z4220,(R (R Z7762 u64 64) u128 128),Z384⟩,⟨(R u27 Z1346 27),(R (R Z5136 u86 86) u102 102),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R Z5778 u42 42) u106 106),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6981 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u14 Z656 14),(R Z4510 u102 102),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1659,(R (R Z5273 u42 42) u106 106),Z1659,Z1659⟩,⟨Z2635,Z6106,Z2635,Z2635⟩,⟨Z3531,(R Z7155 u111 111),Z3531,Z3531⟩⟩,⟨⟨Z940,Z4698,Z940,Z940⟩,⟨(R u117 Z1909 117),Z5403,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2751 117),Z6550,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3754,(R Z7392 u111 111),Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,(R Z7402 u95 95),(R u1 Z5 1)⟩,⟨(R Z967 u91 91),Z4713,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1925,Z5409,Z1925,Z1925⟩,⟨(R u53 Z2756 53),Z6634,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4066 u15 15),(R (R Z7577 u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R Z1180 u95 95),(R Z5011 u15 15),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R (R Z5670 u42 42) u102 102) u106 106),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2936 121),Z6816,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4241,(R (R Z7768 u64 64) u128 128),(R u65 Z418 65)⟩,⟨(R u27 Z1364 27),(R (R (R Z5148 u42 42) u86 86) u106 106),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u14 Z2368 14),(R (R Z5783 u42 42) u106 106),(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R Z3182 u64 64),(R (R Z7000 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u14 Z661 14),Z4528,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u65 Z1692 65),Z5281,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2649,Z6130,Z2649,Z2649⟩,⟨Z3539,(R Z7167 u111 111),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3799,(R Z7457 u95 95),(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),(R (R Z4915 u15 15) u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1986,(R Z5530 u102 102),Z1986,Z1986⟩,⟨(R u53 Z2810 53),Z6716,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u14 Z248 14),(R Z4120 u15 15),(R (R Z7632 u64 64) u128 128),(R u14 Z248 14)⟩,⟨(R u96 Z1226 96),(R Z5038 u15 15),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2214,(R Z5705 u102 102),Z2214,Z2214⟩,⟨(R u121 Z2976 121),(R Z6850 u95 95),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4275 u42 42) u106 106),(R Z7820 u111 111),(R Z515 u15 15)⟩,⟨Z1450,(R Z5179 u86 86),Z1450,Z1450⟩,⟨Z2467,Z5839,Z2467,Z2467⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z7053,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z733,(R (R Z4561 u42 42) u106 106),Z733,Z733⟩,⟨Z1782,Z5311,Z1782,Z1782⟩,⟨Z2684,Z6270,Z2684,Z2684⟩,⟨Z3579,(R Z7224 u111 111),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3839,(R Z7492 u95 95),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4936 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2027 u111 111),Z5552,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 Z2848 117),(R Z6745 u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z327,(R (R (R Z4150 u42 42) u86 86) u106 106),(R (R (R Z7686 u64 64) u111 111) u128 128),Z327⟩,⟨Z1302,(R Z5069 u86 86),Z1302,Z1302⟩,⟨Z2248,Z5736,Z2248,Z2248⟩,⟨(R u121 Z3026 121),(R (R Z6883 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4373 u102 102),(R (R Z7848 u64 64) u128 128),(R u4 Z561 4)⟩,⟨Z1507,Z5206,Z1507,Z1507⟩,⟨(R (R Z2505 u111 111) u128 128),Z5866,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3359,Z7082,Z3359,Z3359⟩⟩,⟨⟨Z793,(R (R Z4582 u42 42) u106 106),Z793,Z793⟩,⟨Z1816,(R Z5358 u102 102),Z1816,Z1816⟩,⟨Z2709,Z6358,Z2709,Z2709⟩,⟨Z3641,(R (R Z7282 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3878,(R Z7532 u95 95),(R u4 Z154 4)⟩,⟨Z1134,(R (R Z4991 u15 15) u102 102),Z1134,Z1134⟩,⟨Z2061,Z5586,Z2061,Z2061⟩,⟨(R Z2910 u128 128),Z6781,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4186 u86 86),(R Z7733 u95 95),(R u4 Z353 4)⟩,⟨Z1330,(R Z5108 u86 86),Z1330,Z1330⟩,⟨(R Z2290 u106 106),(R (R Z5760 u42 42) u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3093,(R Z6950 u95 95),Z3093,Z3093⟩⟩,⟨⟨Z637,Z4416,Z637,Z637⟩,⟨(R u27 Z1571 27),(R Z5256 u102 102),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2598,(R Z6018 u111 111),Z2598,Z2598⟩,⟨Z3456,(R Z7137 u95 95),Z3456,Z3456⟩⟩,⟨⟨Z885,Z4668,Z885,Z885⟩,⟨(R u68 Z1854 68),(R (R Z5377 u42 42) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2735 53),Z6471,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3690,(R Z7344 u95 95),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3778,Z7428,(R u1 Z14 1)⟩,⟨(R u4 Z973 4),Z4720,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1937,Z5413,Z1937,Z1937⟩,⟨(R u53 Z2760 53),(R Z6662 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z193 1),(R (R (R Z4081 u15 15) u42 42) u106 106),Z7586,(R u1 Z193 1)⟩,⟨Z1185,(R (R (R Z5016 u15 15) u42 42) u106 106),Z1185,Z1185⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5676 u102 102),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2943 121),(R (R Z6828 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4247,(R (R Z7784 u95 95) u111 111),(R u65 Z427 65)⟩,⟨(R u27 Z1398 27),(R (R (R Z5153 u42 42) u86 86) u106 106),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2407,(R (R Z5787 u42 42) u106 106),Z2407,Z2407⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R Z7015 u64 64) u128 128),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z665 14),Z4536,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1706,Z5292,Z1706,Z1706⟩,⟨Z2661,Z6182,Z2661,Z2661⟩,⟨Z3546,Z7175,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3808,(R (R Z7467 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u68 Z1012 68),(R (R Z4920 u15 15) u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1998,Z5535,Z1998,Z1998⟩,⟨(R u53 Z2820 53),Z6725,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R (R Z280 u78 78) u86 86) u102 102),(R Z4126 u86 86),(R (R Z7642 u64 64) u128 128),(R (R (R Z280 u78 78) u86 86) u102 102)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5048 u15 15),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2224,(R (R Z5710 u42 42) u106 106),Z2224,Z2224⟩,⟨(R Z2998 u106 106),(R Z6854 u95 95),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R Z540 u91 91),Z4290,(R (R Z7829 u64 64) u128 128),(R Z540 u91 91)⟩,⟨Z1472,(R Z5188 u86 86),Z1472,Z1472⟩,⟨Z2476,Z5848,Z2476,Z2476⟩,⟨(R (R (R Z3263 u95 95) u111 111) u125 125),Z7062,(R (R (R Z3263 u95 95) u111 111) u125 125),(R (R (R Z3263 u95 95) u111 111) u125 125)⟩⟩,⟨⟨(R Z753 u111 111),(R (R Z4566 u42 42) u106 106),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1790,(R (R Z5330 u42 42) u106 106),Z1790,Z1790⟩,⟨Z2695,Z6306,Z2695,Z2695⟩,⟨Z3586,Z7242,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3859,Z7501,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1087,(R Z4947 u15 15),Z1087,Z1087⟩,⟨Z2032,Z5558,Z2032,Z2032⟩,⟨(R Z2881 u64 64),Z6751,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z332,(R Z4164 u86 86),(R Z7697 u95 95),Z332⟩,⟨Z1311,(R Z5074 u86 86),Z1311,Z1311⟩,⟨(R Z2264 u42 42),Z5746,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z3037 121),Z6899,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4381 u42 42) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u14 Z1517 14),(R (R Z5225 u42 42) u106 106),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5871,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3385,Z7099,Z3385,Z3385⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z4586 u42 42) u106 106),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u4 Z1825 4),(R Z5362 u102 102),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2715,Z6394,Z2715,Z2715⟩,⟨Z3647,(R (R Z7292 u64 64) u128 128),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3882,(R Z7537 u95 95),(R u68 Z161 68)⟩,⟨Z1146,(R (R Z4996 u15 15) u102 102),Z1146,Z1146⟩,⟨Z2066,(R Z5657 u102 102),Z2066,Z2066⟩,⟨(R u57 Z2917 57),Z6787,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4192,(R Z7739 u95 95),(R u68 Z367 68)⟩,⟨Z1336,(R Z5114 u86 86),Z1336,Z1336⟩,⟨(R Z2294 u106 106),(R (R Z5771 u42 42) u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3100 u128 128),Z6961,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u109 Z641 109),(R (R (R Z4474 u42 42) u102 102) u106 106),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u96 Z1649 96),Z5265,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2608,Z6054,Z2608,Z2608⟩,⟨Z3473,(R (R Z7142 u95 95) u111 111),Z3473,Z3473⟩⟩,⟨⟨(R Z911 u86 86),Z4682,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u68 Z1862 68),(R (R Z5381 u42 42) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2740 117),(R Z6498 u95 95),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3719,(R Z7359 u111 111),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3784,(R (R Z7443 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u4 Z982 4),Z4730,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1946,Z5417,Z1946,Z1946⟩,⟨(R u117 Z2780 117),Z6674,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4087 u15 15),(R Z7597 u95 95),(R u65 Z208 65)⟩,⟨(R Z1203 u32 32),(R (R (R Z5020 u15 15) u42 42) u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2193,(R Z5692 u102 102),Z2193,Z2193⟩,⟨(R u57 Z2947 57),(R (R Z6838 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z440,Z4258,(R (R (R (R Z7795 u64 64) u95 95) u111 111) u128 128),Z440⟩,⟨(R u96 Z1432 96),(R Z5158 u86 86),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2454,Z5806,Z2454,Z2454⟩,⟨Z3211,(R (R Z7030 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u14 Z669 14),Z4544,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R Z1736 u42 42),Z5298,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2666,Z6210,Z2666,Z2666⟩,⟨Z3563,Z7191,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3828,(R (R Z7478 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1018,(R Z4926 u15 15),Z1018,Z1018⟩,⟨Z2004,(R (R Z5542 u42 42) u106 106),Z2004,Z2004⟩,⟨(R u117 Z2834 117),Z6733,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z304,(R Z4136 u86 86),(R Z7654 u95 95),Z304⟩,⟨(R u121 Z1270 121),(R Z5054 u15 15),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2236 u111 111),(R (R Z5714 u42 42) u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z3002 57),(R (R Z6868 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z545 u91 91),Z4297,Z7835,(R Z545 u91 91)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z5192 u86 86),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2491,Z5856,Z2491,Z2491⟩,⟨Z3337,(R (R Z7067 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R (R Z757 u95 95) u111 111),(R (R Z4573 u42 42) u106 106),(R (R Z757 u95 95) u111 111),(R (R Z757 u95 95) u111 111)⟩,⟨Z1799,Z5337,Z1799,Z1799⟩,⟨Z2699,Z6326,Z2699,Z2699⟩,⟨Z3594,(R (R Z7256 u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3863,(R (R Z7511 u64 64) u128 128),(R u4 Z145 4)⟩,⟨Z1097,(R (R Z4967 u15 15) u102 102),Z1097,Z1097⟩,⟨Z2044,Z5571,Z2044,Z2044⟩,⟨Z2892,Z6764,Z2892,Z2892⟩⟩,⟨⟨(R u4 Z339 4),(R Z4172 u86 86),(R Z7703 u95 95),(R u4 Z339 4)⟩,⟨Z1319,(R Z5079 u86 86),Z1319,Z1319⟩,⟨Z2273,Z5751,Z2273,Z2273⟩,⟨Z3072,(R (R Z6916 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z583 68),Z4396,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1527 96),Z5231,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5966,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3417,(R (R Z7117 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z843 65),Z4600,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1833 4),Z5368,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2721 53),Z6422,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3672,Z7301,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3886,(R (R Z7556 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1158,(R (R Z5000 u15 15) u102 102),Z1158,Z1158⟩,⟨(R Z2078 u102 102),(R Z5661 u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z2922 57),Z6793,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4213 u42 42) u106 106),(R Z7756 u111 111),(R u68 Z377 68)⟩,⟨Z1340,(R (R Z5131 u86 86) u102 102),Z1340,Z1340⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R Z5775 u42 42) u106 106),(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨(R Z3104 u128 128),(R (R Z6970 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4498 u102 102),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R Z5270 u42 42) u106 106),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2613,Z6078,Z2613,Z2613⟩,⟨Z3527,Z7146,Z3527,Z3527⟩⟩,⟨⟨(R Z916 u86 86),Z4690,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u53 Z1874 53),Z5397,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2745 117),Z6538,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3732,(R (R Z7382 u64 64) u128 128),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3792,(R (R Z7452 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z989 4),(R (R (R Z4909 u15 15) u86 86) u102 102),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1950,(R Z5525 u102 102),Z1950,Z1950⟩,⟨Z2806,(R (R Z6698 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z218 65),(R Z4105 u15 15),(R (R (R Z7604 u64 64) u95 95) u128 128),(R u65 Z218 65)⟩,⟨Z1215,(R Z5025 u15 15),Z1215,Z1215⟩,⟨Z2198,(R Z5699 u102 102),Z2198,Z2198⟩,⟨(R u57 Z2953 57),(R Z6845 u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4269,(R (R Z7807 u64 64) u128 128),(R Z490 u106 106)⟩,⟨(R u96 Z1438 96),(R Z5164 u86 86),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2459,Z5814,Z2459,Z2459⟩,⟨(R Z3233 u64 64),Z7038,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u14 Z676 14),(R (R Z4553 u42 42) u106 106),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5306,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2677,(R (R Z6229 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3570,(R Z7206 u95 95),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3832,(R (R (R Z7487 u64 64) u111 111) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4932 u15 15),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2022,(R (R Z5547 u42 42) u106 106),Z2022,Z2022⟩,⟨(R u117 Z2844 117),(R Z6739 u95 95),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z317,(R (R Z4144 u86 86) u102 102),(R (R Z7672 u64 64) u128 128),Z317⟩,⟨(R Z1282 u91 91),(R (R Z5061 u86 86) u102 102),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2240 u111 111),Z5722,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6877 u64 64) u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4308,(R (R Z7842 u64 64) u128 128),(R u4 Z554 4)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z5198 u42 42) u106 106),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R (R Z2501 u111 111) u128 128),Z5861,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3352,Z7076,Z3352,Z3352⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4578 u42 42) u106 106),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1808,(R (R (R Z5353 u42 42) u102 102) u106 106),Z1808,Z1808⟩,⟨Z2704,Z6342,Z2704,Z2704⟩,⟨Z3620,(R (R Z7271 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3874,(R Z7522 u95 95),(R u4 Z150 4)⟩,⟨Z1102,(R Z4975 u15 15),Z1102,Z1102⟩,⟨Z2052,Z5582,Z2052,Z2052⟩,⟨Z2904,Z6773,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z346 4),(R Z4180 u86 86),(R (R Z7726 u64 64) u128 128),(R u4 Z346 4)⟩,⟨Z1326,(R (R Z5103 u86 86) u102 102),Z1326,Z1326⟩,⟨Z2278,(R (R Z5756 u42 42) u106 106),Z2278,Z2278⟩,⟨Z3086,Z6934,Z3086,Z3086⟩⟩,⟨⟨(R u68 Z590 68),Z4405,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1551 u78 78) u86 86),(R (R (R Z5248 u42 42) u102 102) u106 106),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2582,Z5990,Z2582,Z2582⟩,⟨Z3425,(R Z7128 u95 95),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z854 65),Z4620,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1838 4),Z5372,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2726 53),(R (R Z6446 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3682,(R Z7323 u95 95),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3963,Z7568,(R u68 Z169 68)⟩,⟨(R Z1176 u95 95),(R Z5007 u15 15),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R Z2082 u102 102),(R (R (R Z5666 u42 42) u102 102) u106 106),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u121 Z2930 121),Z6800,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z387,Z4228,(R Z7763 u111 111),Z387⟩,⟨(R u27 Z1347 27),(R (R Z5137 u86 86) u102 102),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2348,(R (R Z5779 u42 42) u106 106),Z2348,Z2348⟩,⟨Z3158,(R Z6983 u95 95),Z3158,Z3158⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4513 u42 42) u106 106),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u1 Z1663 1),(R (R Z5274 u42 42) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2639,Z6110,Z2639,Z2639⟩,⟨Z3533,(R (R Z7157 u64 64) u128 128),Z3533,Z3533⟩⟩,⟨⟨Z947,Z4702,Z947,Z947⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5404,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z6565 u64 64) u128 128),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,⟨Z3756,(R (R Z7394 u64 64) u128 128),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3763,(R (R Z7410 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R Z968 u91 91),Z4714,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1929,Z5410,Z1929,Z1929⟩,⟨(R u53 Z2757 53),(R Z6642 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4068 u15 15),Z7578,(R u68 Z174 68)⟩,⟨(R Z1181 u95 95),(R (R (R Z5012 u15 15) u42 42) u106 106),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u121 Z2123 121),(R (R (R Z5671 u42 42) u102 102) u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2937 121),(R (R Z6817 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4242,(R (R (R Z7775 u64 64) u95 95) u128 128),(R u65 Z421 65)⟩,⟨(R u27 Z1365 27),(R (R (R Z5150 u42 42) u86 86) u106 106),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u109 Z2377 109),(R (R Z5784 u42 42) u106 106),(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3183,(R (R Z7006 u95 95) u111 111),Z3183,Z3183⟩⟩,⟨⟨(R u14 Z662 14),Z4529,(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R u65 Z1694 65),Z5282,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,(R Z6158 u111 111),Z2658,Z2658⟩,⟨Z3540,(R (R Z7169 u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3801,(R (R Z7458 u95 95) u111 111),(R u65 Z29 65)⟩,⟨(R u68 Z1006 68),(R (R Z4916 u15 15) u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1988,(R Z5531 u102 102),Z1988,Z1988⟩,⟨(R u53 Z2817 53),Z6718,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z251,(R Z4122 u86 86),(R Z7634 u95 95),Z251⟩,⟨(R u96 Z1228 96),(R Z5041 u15 15),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2217,(R Z5706 u102 102),Z2217,Z2217⟩,⟨(R u121 Z2977 121),(R Z6851 u95 95),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z523,Z4285,(R (R Z7822 u64 64) u128 128),Z523⟩,⟨Z1469,(R Z5184 u86 86),Z1469,Z1469⟩,⟨Z2469,Z5842,Z2469,Z2469⟩,⟨(R (R (R Z3259 u95 95) u125 125) u128 128),Z7057,(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩⟩,⟨⟨Z736,(R (R Z4562 u42 42) u106 106),Z736,Z736⟩,⟨Z1787,Z5312,Z1787,Z1787⟩,⟨Z2692,(R (R Z6290 u64 64) u128 128),Z2692,Z2692⟩,⟨Z3581,(R (R Z7226 u64 64) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3841,Z7496,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1069 117),(R Z4938 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2028 u111 111),Z5555,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2859,Z6746,Z2859,Z2859⟩⟩,⟨⟨Z328,(R (R (R Z4152 u42 42) u86 86) u106 106),(R (R Z7687 u64 64) u128 128),Z328⟩,⟨Z1305,(R Z5070 u86 86),Z1305,Z1305⟩,⟨Z2249,Z5737,Z2249,Z2249⟩,⟨(R u121 Z3027 121),Z6888,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4374 u102 102),(R (R (R Z7850 u64 64) u111 111) u128 128),(R u4 Z563 4)⟩,⟨(R u14 Z1508 14),Z5207,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R Z2506 u128 128),Z5867,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3373,(R Z7086 u95 95),Z3373,Z3373⟩⟩,⟨⟨(R u96 Z794 96),(R (R Z4583 u42 42) u106 106),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1817,(R Z5359 u102 102),Z1817,Z1817⟩,⟨Z2710,Z6362,Z2710,Z2710⟩,⟨Z3642,(R (R Z7286 u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3879,(R Z7533 u95 95),(R u4 Z158 4)⟩,⟨Z1135,(R (R (R (R Z4992 u15 15) u42 42) u102 102) u106 106),Z1135,Z1135⟩,⟨Z2062,(R (R (R Z5653 u42 42) u102 102) u106 106),Z2062,Z2062⟩,⟨(R Z2911 u128 128),Z6782,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4188 u86 86),(R Z7735 u95 95),(R u68 Z361 68)⟩,⟨Z1331,(R Z5111 u86 86),Z1331,Z1331⟩,⟨(R Z2291 u106 106),(R (R Z5768 u42 42) u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3094,Z6953,Z3094,Z3094⟩⟩,⟨⟨(R u109 Z638 109),Z4418,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u96 Z1643 96),(R Z5257 u102 102),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2600,Z6022,Z2600,Z2600⟩,⟨Z3469,(R Z7138 u95 95),Z3469,Z3469⟩⟩,⟨⟨Z892,Z4672,Z892,Z892⟩,⟨(R u68 Z1857 68),(R (R Z5378 u42 42) u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2736 53),Z6474,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3691,(R (R Z7352 u64 64) u128 128),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,(R (R Z7433 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u4 Z976 4),Z4722,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1939,Z5414,Z1939,Z1939⟩,⟨(R u53 Z2761 53),Z6666,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4082 u15 15) u42 42) u106 106),(R (R Z7587 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1186,(R (R (R Z5017 u15 15) u42 42) u106 106),Z1186,Z1186⟩,⟨Z2189,(R Z5677 u102 102),Z2189,Z2189⟩,⟨(R u121 Z2944 121),(R Z6830 u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4248,(R (R (R Z7786 u64 64) u95 95) u128 128),(R u65 Z428 65)⟩,⟨Z1409,(R (R (R Z5154 u42 42) u86 86) u106 106),Z1409,Z1409⟩,⟨Z2409,(R (R Z5788 u42 42) u106 106),Z2409,Z2409⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R Z7021 u64 64) u128 128),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z666 14),Z4538,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1712,Z5294,Z1712,Z1712⟩,⟨Z2662,Z6186,Z2662,Z2662⟩,⟨Z3547,(R Z7179 u95 95),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3823,(R Z7471 u111 111),(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),(R Z4921 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2000,Z5538,Z2000,Z2000⟩,⟨(R u53 Z2821 53),(R Z6728 u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z281,(R Z4128 u86 86),(R Z7643 u95 95),Z281⟩,⟨(R u57 Z1242 57),(R Z5050 u15 15),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2225,(R (R Z5711 u42 42) u106 106),Z2225,Z2225⟩,⟨Z2999,(R (R (R Z6855 u64 64) u95 95) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z541,Z4291,(R (R (R Z7831 u64 64) u111 111) u128 128),Z541⟩,⟨Z1473,(R Z5189 u86 86),Z1473,Z1473⟩,⟨(R Z2477 u64 64),Z5849,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3319,Z7064,Z3319,Z3319⟩⟩,⟨⟨(R (R Z754 u95 95) u111 111),(R (R Z4567 u42 42) u106 106),(R (R Z754 u95 95) u111 111),(R (R Z754 u95 95) u111 111)⟩,⟨Z1793,Z5331,Z1793,Z1793⟩,⟨Z2696,Z6310,Z2696,Z2696⟩,⟨Z3589,(R (R Z7247 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3860,(R Z7503 u95 95),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,(R Z4949 u15 15),Z1088,Z1088⟩,⟨Z2033,Z5566,Z2033,Z2033⟩,⟨Z2882,(R Z6755 u95 95),Z2882,Z2882⟩⟩,⟨⟨Z333,(R Z4165 u86 86),(R Z7698 u95 95),Z333⟩,⟨Z1313,(R (R Z5076 u86 86) u102 102),Z1313,Z1313⟩,⟨(R Z2266 u42 42),Z5748,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z3039 121),(R (R Z6900 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4382 u42 42) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1518,Z5226,Z1518,Z1518⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5954,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3386,(R (R Z7106 u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨Z811,(R (R Z4587 u42 42) u106 106),Z811,Z811⟩,⟨(R u4 Z1827 4),(R (R Z5363 u42 42) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2716,(R (R Z6398 u64 64) u128 128),Z2716,Z2716⟩,⟨Z3651,Z7296,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3883,(R (R (R Z7538 u64 64) u95 95) u128 128),(R u68 Z162 68)⟩,⟨Z1151,(R (R Z4997 u15 15) u102 102),Z1151,Z1151⟩,⟨Z2073,(R Z5658 u102 102),Z2073,Z2073⟩,⟨(R u57 Z2918 57),Z6789,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4198,(R (R (R Z7740 u64 64) u95 95) u128 128),(R u68 Z371 68)⟩,⟨Z1337,(R (R Z5127 u86 86) u102 102),Z1337,Z1337⟩,⟨(R u109 Z2328 109),(R (R Z5772 u42 42) u106 106),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3101 u128 128),(R Z6962 u95 95),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u109 Z644 109),(R (R (R Z4476 u42 42) u102 102) u106 106),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5266,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2609,Z6062,Z2609,Z2609⟩,⟨Z3488,(R Z7143 u95 95),Z3488,Z3488⟩⟩,⟨⟨(R Z913 u86 86),Z4683,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1863 68),Z5387,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2741 117),Z6514,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3725,(R (R Z7361 u64 64) u128 128),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3786,(R Z7444 u95 95),(R u65 Z21 65)⟩,⟨(R u4 Z984 4),Z4732,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1947,(R Z5521 u102 102),Z1947,Z1947⟩,⟨(R u117 Z2781 117),(R Z6678 u111 111),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4088 u15 15),(R Z7599 u95 95),(R u65 Z212 65)⟩,⟨(R Z1207 u32 32),(R Z5022 u15 15),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2194,(R Z5693 u102 102),Z2194,Z2194⟩,⟨(R u57 Z2948 57),(R Z6839 u95 95),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4265 u102 102),(R (R (R Z7796 u64 64) u95 95) u128 128),(R Z464 u42 42)⟩,⟨(R u96 Z1433 96),(R Z5161 u86 86),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2455,Z5808,Z2455,Z2455⟩,⟨Z3230,(R (R Z7033 u64 64) u128 128),Z3230,Z3230⟩⟩,⟨⟨(R u14 Z670 14),Z4548,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5300,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2667,Z6214,Z2667,Z2667⟩,⟨Z3564,(R Z7193 u95 95),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3829,(R (R Z7482 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1023,(R (R (R Z4927 u15 15) u42 42) u106 106),Z1023,Z1023⟩,⟨Z2009,(R (R Z5544 u42 42) u106 106),Z2009,Z2009⟩,⟨(R u117 Z2835 117),Z6736,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z306 u15 15),(R (R Z4141 u86 86) u102 102),(R Z7655 u95 95),(R Z306 u15 15)⟩,⟨(R u121 Z1271 121),(R Z5055 u15 15),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2237 u111 111),(R (R Z5715 u42 42) u106 106),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6871 u111 111),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z546,Z4298,(R (R Z7836 u64 64) u128 128),Z546⟩,⟨(R (R Z1496 u95 95) u125 125),Z5194,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2493,Z5858,Z2493,Z2493⟩,⟨Z3339,Z7071,Z3339,Z3339⟩⟩,⟨⟨Z758,(R (R Z4574 u42 42) u106 106),Z758,Z758⟩,⟨Z1802,Z5338,Z1802,Z1802⟩,⟨Z2700,Z6330,Z2700,Z2700⟩,⟨Z3595,(R Z7257 u95 95),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3866,(R Z7513 u95 95),(R u4 Z147 4)⟩,⟨Z1098,(R Z4968 u15 15),Z1098,Z1098⟩,⟨Z2045,Z5574,Z2045,Z2045⟩,⟨Z2895,Z6768,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z340 4),(R Z4173 u86 86),(R (R (R Z7704 u64 64) u95 95) u128 128),(R u4 Z340 4)⟩,⟨Z1320,(R Z5084 u86 86),Z1320,Z1320⟩,⟨Z2274,Z5752,Z2274,Z2274⟩,⟨(R Z3073 u64 64),Z6919,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4397,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1530 96),Z5232,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2560,Z5970,Z2560,Z2560⟩,⟨Z3420,(R Z7119 u95 95),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z845 65),Z4604,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1834 4),Z5369,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2722 53),Z6425,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3674,(R Z7304 u111 111),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3910,(R (R Z7563 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1161,(R (R (R Z5002 u15 15) u42 42) u106 106),Z1161,Z1161⟩,⟨(R Z2079 u102 102),(R Z5662 u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u57 Z2926 57),Z6796,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4214 u42 42) u106 106),(R (R Z7758 u64 64) u128 128),(R u68 Z378 68)⟩,⟨(R u27 Z1342 27),(R (R Z5133 u86 86) u102 102),(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R Z5776 u42 42) u106 106),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6972,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4505 u102 102),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R Z5271 u42 42) u106 106),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2623,Z6082,Z2623,Z2623⟩,⟨Z3528,Z7150,Z3528,Z3528⟩⟩,⟨⟨Z917,Z4692,Z917,Z917⟩,⟨(R u53 Z1887 53),Z5399,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2747 117),Z6542,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3750,(R (R Z7387 u64 64) u128 128),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,(R Z7453 u95 95),(R u65 Z25 65)⟩,⟨(R u4 Z990 4),(R (R Z4910 u15 15) u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1977,(R Z5526 u102 102),Z1977,Z1977⟩,⟨(R u53 Z2807 53),(R Z6702 u111 111),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4112 u15 15),(R (R Z7626 u64 64) u128 128),(R u65 Z219 65)⟩,⟨(R u96 Z1216 96),(R Z5026 u15 15),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2202,(R Z5700 u102 102),Z2202,Z2202⟩,⟨(R u57 Z2955 57),(R (R Z6847 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4271,Z7810,(R (R Z491 u78 78) u106 106)⟩,⟨(R u96 Z1439 96),(R Z5174 u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2461,Z5815,Z2461,Z2461⟩,⟨(R Z3234 u64 64),Z7042,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u14 Z677 14),(R (R Z4554 u42 42) u106 106),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5308,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2680,(R (R Z6230 u64 64) u128 128),Z2680,Z2680⟩,⟨Z3574,(R (R Z7214 u64 64) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3833,(R (R Z7488 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1062 117),(R Z4933 u15 15),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2024 u111 111),(R (R Z5548 u42 42) u106 106),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2845 117),Z6740,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z321,(R Z4145 u86 86),(R (R Z7677 u64 64) u128 128),Z321⟩,⟨Z1288,(R (R (R Z5063 u42 42) u86 86) u106 106),Z1288,Z1288⟩,⟨(R Z2241 u111 111),Z5723,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z3013 57),(R Z6878 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4309,(R (R Z7845 u64 64) u128 128),(R u4 Z555 4)⟩,⟨Z1500,Z5199,Z1500,Z1500⟩,⟨(R Z2502 u111 111),Z5862,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3353,Z7078,Z3353,Z3353⟩⟩,⟨⟨(R u96 Z790 96),(R (R Z4579 u42 42) u106 106),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1813,(R Z5354 u102 102),Z1813,Z1813⟩,⟨Z2705,(R (R Z6346 u64 64) u128 128),Z2705,Z2705⟩,⟨Z3633,(R Z7275 u111 111),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3875,Z7525,(R u4 Z151 4)⟩,⟨Z1129,(R Z4976 u15 15),Z1129,Z1129⟩,⟨Z2053,Z5583,Z2053,Z2053⟩,⟨(R Z2906 u128 128),Z6775,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4181 u86 86),(R (R Z7729 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1327,(R Z5104 u86 86),Z1327,Z1327⟩,⟨Z2285,(R (R Z5757 u42 42) u106 106),Z2285,Z2285⟩,⟨Z3087,Z6940,Z3087,Z3087⟩⟩,⟨⟨(R u68 Z592 68),Z4410,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u27 Z1564 27),(R Z5249 u102 102),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2583,(R Z5994 u95 95),Z2583,Z2583⟩,⟨Z3427,Z7131,Z3427,Z3427⟩⟩,⟨⟨Z859,Z4649,Z859,Z859⟩,⟨(R u68 Z1848 68),(R (R Z5373 u42 42) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2728 53),Z6466,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3683,(R (R Z7331 u64 64) u128 128),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3966,(R Z7569 u95 95),(R u68 Z170 68)⟩,⟨(R Z1177 u95 95),(R Z5008 u15 15),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2083,(R (R (R Z5667 u42 42) u102 102) u106 106),Z2083,Z2083⟩,⟨(R u121 Z2932 121),(R (R Z6805 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4230,(R (R Z7765 u64 64) u128 128),(R u1 Z389 1)⟩,⟨(R u27 Z1349 27),(R (R (R Z5138 u42 42) u86 86) u106 106),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2362,(R (R Z5780 u42 42) u106 106),Z2362,Z2362⟩,⟨(R Z3179 u64 64),Z6990,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u14 Z658 14),(R (R Z4514 u42 42) u106 106),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u1 Z1668 1),(R (R Z5275 u42 42) u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2645,Z6114,Z2645,Z2645⟩,⟨Z3534,(R Z7160 u111 111),Z3534,Z3534⟩⟩,⟨⟨Z956,Z4704,Z956,Z956⟩,⟨(R u117 Z1913 117),Z5405,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2753,(R (R Z6566 u64 64) u128 128),Z2753,Z2753⟩,⟨Z3758,(R (R (R Z7396 u64 64) u111 111) u128 128),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3775,(R Z7414 u95 95),(R u1 Z11 1)⟩,⟨(R Z969 u91 91),Z4717,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1931,Z5411,Z1931,Z1931⟩,⟨(R u53 Z2758 53),(R (R Z6650 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4076 u15 15) u102 102),(R Z7579 u95 95),(R u1 Z176 1)⟩,⟨Z1182,(R (R (R Z5014 u15 15) u42 42) u106 106),Z1182,Z1182⟩,⟨(R u121 Z2125 121),(R Z5673 u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2938 121),(R Z6820 u95 95),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4244,(R (R Z7779 u95 95) u111 111),(R u65 Z422 65)⟩,⟨(R u27 Z1367 27),(R (R (R Z5151 u42 42) u86 86) u106 106),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R Z5785 u42 42) u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106)⟩,⟨Z3203,(R Z7007 u95 95),Z3203,Z3203⟩⟩,⟨⟨(R u14 Z663 14),Z4530,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u65 Z1698 65),Z5283,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,(R (R Z6166 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3543,(R (R (R Z7171 u64 64) u111 111) u128 128),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3803,(R Z7459 u95 95),(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),(R (R Z4918 u15 15) u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1990,(R (R Z5532 u42 42) u106 106),Z1990,Z1990⟩,⟨(R u53 Z2818 53),Z6719,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4124 u86 86),Z7637,(R (R Z275 u78 78) u86 86)⟩,⟨(R Z1231 u86 86),(R Z5042 u15 15),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2219,(R Z5707 u102 102),Z2219,Z2219⟩,⟨(R u121 Z2979 121),(R Z6852 u95 95),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z526,Z4288,(R Z7824 u111 111),Z526⟩,⟨Z1470,(R Z5185 u86 86),Z1470,Z1470⟩,⟨Z2472,Z5843,Z2472,Z2472⟩,⟨(R (R (R (R Z3260 u95 95) u111 111) u125 125) u128 128),Z7058,(R (R (R (R Z3260 u95 95) u111 111) u125 125) u128 128),(R (R (R (R Z3260 u95 95) u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z742,(R (R Z4563 u42 42) u106 106),Z742,Z742⟩,⟨Z1788,(R Z5328 u102 102),Z1788,Z1788⟩,⟨Z2693,Z6298,Z2693,Z2693⟩,⟨Z3583,(R (R Z7237 u64 64) u128 128),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3854,Z7499,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1070 u86 86),(R Z4941 u15 15),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2029 u111 111),Z5556,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2878,(R (R Z6747 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z329,(R Z4156 u86 86),(R Z7688 u95 95),Z329⟩,⟨Z1308,(R Z5071 u86 86),Z1308,Z1308⟩,⟨Z2252,Z5740,Z2252,Z2252⟩,⟨(R u121 Z3028 121),(R Z6892 u95 95),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4378,(R (R Z7851 u64 64) u128 128),(R u4 Z564 4)⟩,⟨Z1509,(R Z5223 u102 102),Z1509,Z1509⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5868,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3382,(R (R Z7094 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4584 u42 42) u106 106),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1818,(R Z5360 u102 102),Z1818,Z1818⟩,⟨Z2713,Z6370,Z2713,Z2713⟩,⟨Z3644,(R (R Z7289 u64 64) u128 128),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3880,(R Z7534 u95 95),(R u68 Z159 68)⟩,⟨Z1137,(R (R Z4993 u15 15) u102 102),Z1137,Z1137⟩,⟨Z2064,(R Z5654 u102 102),Z2064,Z2064⟩,⟨(R u57 Z2914 57),Z6783,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4189,(R Z7736 u95 95),(R u68 Z365 68)⟩,⟨Z1334,(R Z5112 u86 86),Z1334,Z1334⟩,⟨(R Z2292 u106 106),(R (R Z5769 u42 42) u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3098,Z6957,Z3098,Z3098⟩⟩,⟨⟨Z639,Z4420,Z639,Z639⟩,⟨(R u96 Z1644 96),(R (R Z5258 u42 42) u106 106),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2602,(R (R Z6026 u64 64) u128 128),Z2602,Z2602⟩,⟨Z3471,(R Z7139 u95 95),Z3471,Z3471⟩⟩,⟨⟨Z894,Z4674,Z894,Z894⟩,⟨(R u68 Z1859 68),(R (R Z5379 u42 42) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2737 117),(R (R Z6490 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3692,(R Z7353 u95 95),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3782,(R Z7435 u95 95),(R u1 Z17 1)⟩,⟨(R u4 Z978 4),Z4724,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1942,Z5415,Z1942,Z1942⟩,⟨(R u53 Z2762 53),(R (R Z6669 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R (R Z4084 u15 15) u42 42) u106 106),(R Z7588 u95 95),(R u65 Z206 65)⟩,⟨Z1195,(R (R (R Z5018 u15 15) u42 42) u106 106),Z1195,Z1195⟩,⟨Z2190,(R Z5678 u102 102),Z2190,Z2190⟩,⟨(R (R u121 Z2945 121) u125 125),Z6833,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),Z4250,(R (R (R Z7790 u64 64) u95 95) u128 128),(R u65 Z430 65)⟩,⟨(R Z1420 u32 32),(R (R (R Z5155 u42 42) u86 86) u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2418,Z5800,Z2418,Z2418⟩,⟨(R (R Z3207 u125 125) u128 128),(R (R Z7026 u64 64) u128 128),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z667 14),Z4540,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1724,Z5296,Z1724,Z1724⟩,⟨Z2663,Z6190,Z2663,Z2663⟩,⟨Z3548,(R (R Z7187 u64 64) u128 128),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3826,(R (R Z7473 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u68 Z1015 68),(R Z4923 u15 15),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2001,Z5539,Z2001,Z2001⟩,⟨(R u53 Z2822 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4133 u86 86),(R Z7649 u111 111),(R Z302 u15 15)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5052 u15 15),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2230,(R (R Z5712 u42 42) u106 106),Z2230,Z2230⟩,⟨(R u57 Z3000 57),(R (R Z6862 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4294,(R (R Z7832 u64 64) u128 128),(R Z543 u91 91)⟩,⟨Z1479,(R Z5190 u86 86),Z1479,Z1479⟩,⟨(R Z2478 u64 64),Z5852,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3331,(R Z7065 u111 111),Z3331,Z3331⟩⟩,⟨⟨(R (R Z755 u95 95) u111 111),(R (R Z4569 u42 42) u106 106),(R (R Z755 u95 95) u111 111),(R (R Z755 u95 95) u111 111)⟩,⟨Z1796,Z5334,Z1796,Z1796⟩,⟨Z2697,(R Z6314 u95 95),Z2697,Z2697⟩,⟨Z3591,(R Z7248 u95 95),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3861,Z7506,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1090,(R Z4950 u15 15),Z1090,Z1090⟩,⟨Z2038,Z5568,Z2038,Z2038⟩,⟨(R Z2883 u64 64),(R Z6761 u111 111),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z334,(R Z4166 u86 86),(R Z7699 u95 95),Z334⟩,⟨Z1315,(R Z5077 u86 86),Z1315,Z1315⟩,⟨Z2267,Z5749,Z2267,Z2267⟩,⟨(R Z3050 u91 91),Z6910,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4384 u42 42) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u14 Z1519 14),Z5228,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5958,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3390,(R Z7109 u95 95),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4588 u42 42) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1828 4),Z5364,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2717,Z6406,Z2717,Z2717⟩,⟨Z3670,Z7297,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3884,Z7540,(R u68 Z163 68)⟩,⟨Z1155,(R (R Z4998 u15 15) u102 102),Z1155,Z1155⟩,⟨Z2076,(R Z5659 u102 102),Z2076,Z2076⟩,⟨(R u57 Z2920 57),(R Z6790 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4200,(R (R Z7747 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1338,(R (R (R (R Z5128 u42 42) u86 86) u102 102) u106 106),Z1338,Z1338⟩,⟨(R u109 Z2330 109),(R (R Z5773 u42 42) u106 106),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3102,Z6965,Z3102,Z3102⟩⟩,⟨⟨(R u109 Z645 109),(R Z4489 u102 102),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5267,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2610,Z6074,Z2610,Z2610⟩,⟨Z3489,(R (R (R Z7144 u64 64) u95 95) u128 128),Z3489,Z3489⟩⟩,⟨⟨Z914,Z4686,Z914,Z914⟩,⟨(R u68 Z1864 68),Z5388,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2742 117),(R (R Z6530 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3727,(R Z7366 u95 95),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3787,Z7449,(R u65 Z22 65)⟩,⟨(R u4 Z986 4),(R (R Z4905 u15 15) u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1948,(R (R (R Z5522 u42 42) u102 102) u106 106),Z1948,Z1948⟩,⟨(R u117 Z2784 117),Z6682,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4100 u15 15),(R (R Z7602 u95 95) u111 111),(R u65 Z213 65)⟩,⟨(R Z1208 u32 32),(R Z5023 u15 15),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2195,(R Z5695 u102 102),Z2195,Z2195⟩,⟨(R u57 Z2950 57),Z6842,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4266 u102 102),Z7803,(R Z487 u78 78)⟩,⟨Z1435,(R Z5162 u86 86),Z1435,Z1435⟩,⟨Z2456,Z5809,Z2456,Z2456⟩,⟨Z3231,(R (R (R Z7035 u64 64) u111 111) u128 128),Z3231,Z3231⟩⟩,⟨⟨(R u14 Z671 14),Z4550,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R Z1761 u102 102),Z5302,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2668,Z6218,Z2668,Z2668⟩,⟨Z3566,(R (R Z7201 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3830,(R Z7483 u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4928 u15 15),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2010,(R (R Z5545 u42 42) u106 106),Z2010,Z2010⟩,⟨(R u117 Z2836 117),Z6737,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z315,(R (R Z4142 u86 86) u102 102),(R (R (R Z7659 u64 64) u95 95) u128 128),Z315⟩,⟨(R u121 Z1279 121),(R Z5056 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2238 u111 111),(R (R Z5716 u42 42) u106 106),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3010 57),(R (R Z6873 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4302,(R (R Z7839 u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z5196 u102 102),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2495,Z5859,Z2495,Z2495⟩,⟨Z3341,Z7072,Z3341,Z3341⟩⟩,⟨⟨(R u14 Z771 14),(R (R Z4576 u42 42) u106 106),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1803,Z5339,Z1803,Z1803⟩,⟨Z2701,Z6334,Z2701,Z2701⟩,⟨Z3596,(R Z7259 u95 95),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3868,Z7520,(R u4 Z148 4)⟩,⟨Z1100,(R (R (R Z4969 u15 15) u42 42) u106 106),Z1100,Z1100⟩,⟨Z2046,Z5575,Z2046,Z2046⟩,⟨Z2898,Z6769,Z2898,Z2898⟩⟩,⟨⟨(R u4 Z341 4),(R Z4174 u86 86),(R (R Z7717 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1322,(R Z5086 u86 86),Z1322,Z1322⟩,⟨Z2275,(R (R Z5754 u42 42) u106 106),Z2275,Z2275⟩,⟨(R Z3074 u64 64),(R Z6923 u95 95),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4398,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1533,Z5233,Z1533,Z1533⟩,⟨Z2576,Z5974,Z2576,Z2576⟩,⟨Z3422,(R Z7125 u111 111),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z849 65),Z4612,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1836 4),Z5370,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2724 53),Z6430,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3675,(R (R Z7306 u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z3934 u42 42) u106 106),(R (R Z7566 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1165,(R Z5003 u15 15),Z1165,Z1165⟩,⟨(R Z2080 u102 102),(R (R (R Z5663 u42 42) u102 102) u106 106),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u57 Z2927 57),(R Z6797 u95 95),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4216 u42 42) u106 106),Z7759,(R u68 Z379 68)⟩,⟨(R u27 Z1343 27),(R (R Z5134 u86 86) u102 102),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z5777 u42 42) u106 106),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6980,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4506 u102 102),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z5272 u42 42) u106 106),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2634,(R (R Z6098 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3530,(R (R Z7151 u64 64) u128 128),Z3530,Z3530⟩⟩,⟨⟨(R u27 Z935 27),Z4694,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R Z1893 u45 45),Z5402,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u117 Z2748 117),Z6546,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3753,(R (R Z7391 u64 64) u128 128),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3795,(R Z7454 u95 95),(R u65 Z26 65)⟩,⟨(R u68 Z999 68),(R (R (R (R Z4911 u15 15) u42 42) u86 86) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1982,(R Z5528 u102 102),Z1982,Z1982⟩,⟨(R u53 Z2808 53),(R (R (R Z6706 u64 64) u111 111) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z228,(R Z4116 u15 15),(R (R Z7629 u64 64) u128 128),Z228⟩,⟨(R u96 Z1217 96),(R Z5027 u15 15),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2204,(R Z5703 u102 102),Z2204,Z2204⟩,⟨(R u121 Z2973 121),(R Z6848 u95 95),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4273 u42 42) u106 106),(R (R Z7814 u64 64) u128 128),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1444 u91 91),(R Z5176 u86 86),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2463,Z5816,Z2463,Z2463⟩,⟨(R Z3235 u64 64),(R Z7044 u95 95),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u14 Z678 14),(R (R Z4555 u42 42) u106 106),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨Z1765,Z5309,Z1765,Z1765⟩,⟨Z2681,Z6234,Z2681,Z2681⟩,⟨Z3575,Z7217,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3835,Z7490,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4934 u15 15),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2025 u111 111),(R (R Z5549 u42 42) u106 106),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2846 117),Z6742,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z322,(R Z4148 u86 86),(R (R Z7681 u64 64) u128 128),Z322⟩,⟨Z1299,(R Z5064 u86 86),Z1299,Z1299⟩,⟨Z2242,Z5724,Z2242,Z2242⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6880 u64 64) u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4310,(R Z7846 u111 111),(R u4 Z557 4)⟩,⟨Z1505,Z5202,Z1505,Z1505⟩,⟨(R (R Z2503 u111 111) u128 128),Z5864,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3355,(R Z7079 u111 111),Z3355,Z3355⟩⟩,⟨⟨Z791,(R (R Z4580 u42 42) u106 106),Z791,Z791⟩,⟨Z1814,(R Z5356 u102 102),Z1814,Z1814⟩,⟨Z2706,Z6350,Z2706,Z2706⟩,⟨Z3635,(R (R Z7277 u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3876,(R (R Z7530 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1130,(R Z4977 u15 15),Z1130,Z1130⟩,⟨Z2055,Z5584,Z2055,Z2055⟩,⟨(R Z2907 u128 128),Z6777,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4182 u86 86),(R (R (R Z7731 u64 64) u111 111) u128 128),(R u4 Z351 4)⟩,⟨Z1328,(R (R (R Z5105 u42 42) u86 86) u106 106),Z1328,Z1328⟩,⟨Z2287,(R (R Z5758 u42 42) u106 106),Z2287,Z2287⟩,⟨Z3088,(R Z6943 u111 111),Z3088,Z3088⟩⟩,⟨⟨Z595,Z4413,Z595,Z595⟩,⟨(R u27 Z1566 27),(R Z5252 u102 102),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2585,Z6002,Z2585,Z2585⟩,⟨Z3428,Z7133,Z3428,Z3428⟩⟩,⟨⟨Z864,Z4656,Z864,Z864⟩,⟨(R u68 Z1851 68),(R (R Z5375 u42 42) u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2729 53),Z6469,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3684,(R Z7334 u95 95),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4052 u15 15) u86 86),Z7571,(R u68 Z171 68)⟩,⟨Z1178,(R Z5009 u15 15),Z1178,Z1178⟩,⟨(R u57 Z2097 57),(R (R (R Z5668 u42 42) u102 102) u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2933 121),(R Z6809 u95 95),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4234,(R Z7766 u111 111),(R u1 Z398 1)⟩,⟨(R u27 Z1358 27),(R Z5145 u86 86),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u14 Z2363 14),(R (R Z5781 u42 42) u106 106),(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R Z3180 u64 64),(R (R Z6991 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u14 Z659 14),(R (R Z4516 u42 42) u106 106),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u1 Z1672 1),(R (R Z5276 u42 42) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2647,Z6122,Z2647,Z2647⟩,⟨Z3536,(R (R Z7162 u64 64) u128 128),Z3536,Z3536⟩⟩,⟨⟨(R Z964 u91 91),Z4706,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5407,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2754 53),(R (R (R Z6598 u64 64) u95 95) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3759,(R (R Z7397 u64 64) u128 128),Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34571 ok34571)
