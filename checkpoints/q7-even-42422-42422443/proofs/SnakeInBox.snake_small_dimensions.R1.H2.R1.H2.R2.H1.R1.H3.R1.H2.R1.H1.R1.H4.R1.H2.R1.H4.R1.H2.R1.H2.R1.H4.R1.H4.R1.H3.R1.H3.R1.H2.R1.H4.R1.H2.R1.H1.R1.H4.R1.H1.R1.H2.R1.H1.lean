import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s33333 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3277145) (lf 8191147090228696973344) (lf 548869)) (node (lf 1384489) (lf 1080989263955099748) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 8265105217603160948794) (lf 1679437) (lf 1679437)) (node (lf 132506789404873) (lf 104460248924220) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1384601) (lf 3408255) (lf 8191291214212866113584) (lf 1384601)) (node (lf 91277957943850287122137102) (lf 8265060173910305767468) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 680003) (lf 8486529212276024311894) (lf 680003) (lf 680003)) (node (lf 1974385) (lf 7231790286609372577804) (lf 1974385) (lf 1974385))) (node (node (lf 10182836929063844724740) (lf 1008905281503756340) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93696104730988573316399126) (lf 981902372551442478) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1008925627905540248) (lf 1022398488803180558) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 13872496543862660726840) (lf 7674638246268285353998) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 4228079639) (lf 963882479503720524) (lf 4228079639) (lf 4228079639)) (node (lf 5167947843) (lf 1008905280631341108) (lf 5167947843) (lf 5167947843)) (node (lf 123709622460577) (lf 1022408385615937568) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195173) (lf 828744798835245078) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1204359) (lf 3375461) (lf 990910676015448096) (lf 1204359)) (node (lf 12416524453) (lf 131949449314311) (lf 12416524453) (lf 12416524453)) (node (lf 130306960629901) (lf 8486529196882861523002) (lf 130306960629901) (lf 130306960629901)) (node (lf 811083) (lf 124809468690492) (lf 811083) (lf 811083))) (node (node (lf 9887652990688889487364) (lf 918828887084204039) (lf 7969876249829001691198) (lf 9887652990688889487364)) (node (lf 1466419) (lf 981879284820557868) (lf 1466419) (lf 1466419)) (node (lf 1531272257321074708) (lf 1026940569861783642) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 16175145137) (lf 7969786150348663422988) (lf 16175145137) (lf 16175145137))) (node (node (lf 1253401) (lf 112155286749189) (lf 1253401) (lf 1253401)) (node (lf 11584834534455804051498) (lf 1144037459110920238) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101305051) (lf 1044959917650018318) (lf 15101305051) (lf 15101305051)) (node (lf 17114783935) (lf 999920073085534222) (lf 17114783935) (lf 17114783935))) (node (node (lf 1319065) (lf 1008923973201428566) (lf 1319065) (lf 1319065)) (node (lf 12027664485213765386246) (lf 1035930175722176566) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 13134568226422340206628) (lf 1130525562998865952) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3211569) (lf 990910675344359446) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1351813) (lf 3359083) (lf 936838887815741476) (lf 1351813)) (node (lf 24741897609229) (lf 1144008871808188460) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040648847) (lf 9371909871923351961676) (lf 16040648847) (lf 16040648847)) (node (lf 2056363) (lf 124809335308356) (lf 2056363) (lf 2056363))) (node (node (lf 1140973581) (lf 1144008872412823596) (lf 1140973581) (lf 1140973581)) (node (lf 33538930286643) (lf 1144008871808794668) (lf 33538930286643) (lf 33538930286643)) (node (lf 122610110881943) (lf 9372026976508780085344) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056439) (lf 7305586271203111387150) (lf 2056439) (lf 2056439))) (node (node (lf 12416393365) (lf 131948911968261) (lf 12416393365) (lf 12416393365)) (node (lf 1564735) (lf 1080962874132054068) (lf 1564735) (lf 1564735)) (node (lf 15101321435) (lf 124804636295190) (lf 15101321435) (lf 15101321435)) (node (lf 3416479) (lf 82467398828054) (lf 3416479) (lf 3416479))) (node (node (lf 1351717) (lf 1008926172358901850) (lf 1351717) (lf 1351717)) (node (lf 5436416069) (lf 1080981565829988406) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563847118798886) (lf 1022418281623388198) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473723) (lf 999889283538255898) (lf 3473723) (lf 3473723)))) (node (node (node (lf 598033) (lf 3252619) (lf 828759092486406192) (lf 598033)) (node (lf 130303739076749) (lf 1008900880973873196) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396716473473078755344) (lf 8855473095452583051340) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 15906676941) (lf 124809335472216) (lf 15906676941) (lf 15906676941))) (node (node (lf 14026940557) (lf 131950455947310) (lf 14026940557) (lf 14026940557)) (node (lf 1098979476296319124) (lf 139646432886830) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1777753) (lf 124803965206540) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 1044913185855062030) (lf 8121147447) (lf 8121147447))) (node (node (lf 120957017686156) (lf 1026922976333217797) (lf 120957017686156) (lf 120957017686156)) (node (lf 12819243169) (lf 918833288083767348) (lf 12819243169) (lf 12819243169)) (node (lf 1585320401054597152) (lf 124805307432986) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195157) (lf 7969714098252183502870) (lf 3195157) (lf 3195157))) (node (node (lf 8412526040113556504708) (lf 1026943869403299936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8560262142083443769540) (lf 125352379449398) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642343) (lf 1022431476434206768) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490125) (lf 999903577189629978) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548871) (lf 3391835) (lf 936836688792485920) (lf 548871)) (node (lf 7046766631) (lf 1144039658604183652) (lf 7046766631) (lf 7046766631)) (node (lf 12249124497688531386436) (lf 9371909862027747311674) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1080992019110461608) (lf 124807723647036) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1138699) (lf 3539327) (lf 855785088431390776) (lf 1138699)) (node (lf 62125695688749) (lf 9371864818334892130348) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698602707) (lf 8855473100950141190230) (lf 14698602707) (lf 14698602707)) (node (lf 13577312605488510992432) (lf 8191029985643268849676) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 810731505810817156) (lf 1026919677798285319) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 66524279136281) (lf 117655797940270) (lf 66524279136281) (lf 66524279136281)) (node (lf 1558297154224275482) (lf 1022407284896333838) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 2056379) (lf 8191183109130111352846) (lf 2056379) (lf 2056379))) (node (node (lf 6375858203) (lf 1026932871938015239) (lf 6375858203) (lf 6375858203)) (node (lf 97926681079912863791333380) (lf 1026919679140855860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859683) (lf 124805307662368) (lf 1859683) (lf 1859683)) (node (lf 3326245) (lf 855766396733718550) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335435) (lf 3506533) (lf 747687702123823140) (lf 1335435)) (node (lf 15637881001) (lf 1144046255808168048) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898132620) (lf 8855473085556978401338) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958125) (lf 1022424880303865918) (lf 1958125) (lf 1958125))) (node (node (lf 11610988683) (lf 1008900883591462956) (lf 8191327250706466537534) (lf 11610988683)) (node (lf 3959873587) (lf 8855446056262632734764) (lf 3959873587) (lf 3959873587)) (node (lf 48934106587207) (lf 9371981937213971415130) (lf 48934106587207) (lf 48934106587207)) (node (lf 974947) (lf 972854491232043020) (lf 974947) (lf 974947))) (node (node (lf 5972893719) (lf 117656670355510) (lf 5972893719) (lf 5972893719)) (node (lf 11584834533905444192282) (lf 1144039658134208558) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1826911) (lf 1022413882368851988) (lf 1826911) (lf 1826911)) (node (lf 140204310257855) (lf 8191029990041315360788) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 15100813457) (lf 1035945571099918422) (lf 15100813457) (lf 15100813457)) (node (lf 14430052551) (lf 963882476215304246) (lf 14430052551) (lf 14430052551)) (node (lf 134705812644037) (lf 1022418281489170468) (lf 134705812644037) (lf 134705812644037)) (node (lf 3277107) (lf 8560289131788860375062) (lf 3277107) (lf 3277107)))) (node (node (node (lf 188423) (lf 3285391) (lf 8560081975002093977638) (lf 188423)) (node (lf 59927477755949) (lf 7896017206044386557996) (lf 59927477755949) (lf 59927477755949)) (node (lf 1071978771065159822) (lf 8855419052257054507084) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7584194661) (lf 1022435875957178438) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214731789) (lf 102263507337262) (lf 2214731789) (lf 2214731789)) (node (lf 33538930286613) (lf 981883680853491758) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976631495) (lf 9371981942711529554020) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056419) (lf 8191029986742780477454) (lf 2056419) (lf 2056419))) (node (node (lf 14564139161) (lf 8926462006) (lf 14564139161) (lf 14564139161)) (node (lf 4228341807) (lf 7896044232040197341236) (lf 4228341807) (lf 4228341807)) (node (lf 140202699612375) (lf 82470016352278) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178761) (lf 972859988789903382) (lf 3178761) (lf 3178761))) (node (node (lf 88253503491431971867082756) (lf 1035947770123173978) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047094345) (lf 1026940568519524406) (lf 7047094345) (lf 7047094345)) (node (lf 135805324288167) (lf 1022424878693253158) (lf 135805324288167) (lf 135805324288167)) (node (lf 3244349) (lf 96761050169370) (lf 3244349) (lf 3244349)))) (node (node (node (lf 79791760605869320014184452) (lf 3449251) (lf 855780690384879664) (lf 79791760605869320014184452)) (node (lf 1062946280693907596) (lf 94566053494828) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15101206729) (lf 9372026965513663807564) (lf 15101206729) (lf 15101206729)) (node (lf 7584211047) (lf 1130525566756962392) (lf 7584211047) (lf 7584211047))) (node (node (lf 7674638256168252850316) (lf 139647037456430) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638441930803) (lf 1008908577555300398) (lf 34638441930803) (lf 34638441930803)) (node (lf 53332287348761) (lf 1022413881831981068) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986798679) (lf 7231844330904412749838) (lf 7986798679) (lf 7986798679))) (node (node (lf 120957017686156) (lf 1035930175722176519) (lf 120957017686156) (lf 120957017686156)) (node (lf 1515697) (lf 8486466143189543338036) (lf 1515697) (lf 1515697)) (node (lf 123710025179345) (lf 124806918242330) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326229) (lf 738672806287671318) (lf 3326229) (lf 3326229))) (node (node (lf 56628003282983) (lf 1080987064931844192) (lf 56628003282983) (lf 56628003282983)) (node (lf 5167996939) (lf 131949449314358) (lf 5167996939) (lf 5167996939)) (node (lf 66528037642341) (lf 1044959919931719728) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342673) (lf 999917870841004058) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548883) (lf 3539291) (lf 7674701306558673305632) (lf 548883)) (node (lf 3825606697) (lf 126452763656294) (lf 3825606697) (lf 3825606697)) (node (lf 12249124497688531337228) (lf 8855419042361449857082) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1080992018976014504) (lf 124808529051708) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1812062219) (lf 94566925844524) (lf 990899682509619256) (lf 1812062219)) (node (lf 11216124826914795094032) (lf 8486466138791496826924) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698569875) (lf 1144031961552978006) (lf 14698569875) (lf 14698569875)) (node (lf 16175194289) (lf 8191075021639542636556) (lf 16175194289) (lf 16175194289))) (node (node (lf 47832446984211) (lf 1080962875676033076) (lf 47832446984211) (lf 47832446984211)) (node (lf 11511308765289750265880) (lf 1035947767908483118) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 122610379350227) (lf 78071969841166) (lf 122610379350227) (lf 122610379350227)) (node (lf 25502253116) (lf 990896381156114446) (lf 25502253116) (lf 25502253116))) (node (node (lf 6375858191) (lf 1080976069815566412) (lf 6375858191) (lf 6375858191)) (node (lf 918844288368394372) (lf 9371981916323250487348) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 811043) (lf 1022431475360464928) (lf 811043) (lf 811043)) (node (lf 3326247) (lf 7969849206241004863510) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597603) (lf 3457383) (lf 7010555471708161441828) (lf 1597603)) (node (lf 3959808043) (lf 139647037456504) (lf 3959808043) (lf 3959808043)) (node (lf 14966988999) (lf 9372026955618059157562) (lf 14966988999) (lf 14966988999)) (node (lf 1941675) (lf 1022435875420307518) (lf 1941675) (lf 1941675))) (node (node (lf 13758734477) (lf 1035922479140667399) (lf 990906280519008326) (lf 13758734477)) (node (lf 3959840787) (lf 8855464070661142249516) (lf 3959840787) (lf 3959840787)) (node (lf 52232641372183) (lf 8486529217773582450784) (lf 52232641372183) (lf 52232641372183)) (node (lf 811059) (lf 8191020979543525720078) (lf 811059) (lf 811059))) (node (node (lf 3825475609) (lf 123154228576310) (lf 3825475609) (lf 3825475609)) (node (lf 137451705688234) (lf 139646433427502) (lf 137451705688234) (lf 137451705688234)) (node (lf 69825498701911) (lf 1022421578950361108) (lf 69825498701911) (lf 69825498701911)) (node (lf 2089185) (lf 747678906030800916) (lf 2089185) (lf 2089185))) (node (node (lf 87650737709102135901454371) (lf 117656670634070) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 127008023044291) (lf 1035940071326974006) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074085041039229124) (lf 1022424878559035428) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522871) (lf 855771894291628058) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1237127) (lf 3457393) (lf 855775192826740774) (lf 1237127)) (node (lf 90673421238059478307651596) (lf 8486313016404165951532) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53331750395977) (lf 8486511192379956658252) (lf 53331750395977) (lf 53331750395977)) (node (lf 893029) (lf 1022435876628267088) (lf 893029) (lf 893029))) (node (node (lf 5436088337) (lf 117656804573230) (lf 5436088337) (lf 5436088337)) (node (lf 11363464596172608782356) (lf 102258474139694) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 135804653068439) (lf 1080990362460094566) (lf 135804653068439) (lf 135804653068439)) (node (lf 1859763) (lf 792711602964217870) (lf 1859763) (lf 1859763))) (node (node (lf 6107389979) (lf 139647037456438) (lf 6107389979) (lf 6107389979)) (node (lf 69823216672815) (lf 8486340042399976734772) (lf 69823216672815) (lf 69823216672815)) (node (lf 1843297) (lf 1130517865746268182) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 6125039690877872898070) (lf 3293449) (lf 3293449))) (node (node (lf 99517413499043) (lf 1080983766396960858) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564270279) (lf 1144034160575987766) (lf 14564270279) (lf 14564270279)) (node (lf 9076870068535266394278) (lf 124809335062566) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227973) (lf 999900278654697498) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1646727) (lf 3391869) (lf 972874282441343024) (lf 1646727)) (node (lf 34637904994343) (lf 8043618180232095678508) (lf 34637904994343) (lf 34637904994343)) (node (lf 16174948497) (lf 8855419057754612645974) (lf 16174948497) (lf 16174948497)) (node (lf 7449927727) (lf 138003609256030) (lf 7449927727) (lf 7449927727))) (node (node (lf 3422724115) (lf 837768490630152199) (lf 3422724115) (lf 3422724115)) (node (lf 34638441930775) (lf 102262634922030) (lf 34638441930775) (lf 34638441930775)) (node (lf 8120901657) (lf 1022421578413490188) (lf 8120901657) (lf 8120901657)) (node (lf 17114783959) (lf 990879888481452046) (lf 17114783959) (lf 17114783959))) (node (node (lf 6375612443) (lf 1080966174210916410) (lf 6375612443) (lf 6375612443)) (node (lf 1597507) (lf 8265123228703135580212) (lf 1597507) (lf 1597507)) (node (lf 15101321377) (lf 124808529051674) (lf 15101321377) (lf 15101321377)) (node (lf 3162395) (lf 8191102048734865047574) (lf 3162395) (lf 3162395))) (node (node (lf 88858040197222780681601030) (lf 123154362990688) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980291) (lf 8043699252721969889338) (lf 13758980291) (lf 13758980291)) (node (lf 66527500738601) (lf 1022424879901212728) (lf 66527500738601) (lf 66527500738601)) (node (lf 3473749) (lf 8191093047033168429088) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 8191237162221244547104) (lf 1204357)) (node (lf 11879653543) (lf 1144040757645852679) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323589) (lf 8486511182484352008250) (lf 130306155323589) (lf 130306155323589)) (node (lf 892971) (lf 138003205521468) (lf 892971) (lf 892971))) (node (node (lf 11476787339) (lf 94566925910060) (lf 120959567183932) (lf 11476787339)) (node (lf 16174686381) (lf 8265123224305089069100) (lf 16174686381) (lf 16174686381)) (node (lf 5570600981) (lf 1008926171352268890) (lf 5570600981) (lf 5570600981)) (node (lf 16175177937) (lf 8191093036038052151308) (lf 16175177937) (lf 16175177937))) (node (node (lf 83573018345606) (lf 1144013269854748679) (lf 83573018345606) (lf 83573018345606)) (node (lf 101716906541208) (lf 1026943867054456878) (lf 101716906541208) (lf 101716906541208)) (node (lf 1126021967399051466) (lf 1022431474152505358) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 1720444884563509310) (lf 8191291195521168441358) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1318945) (lf 1144026464464650316) (lf 1318945) (lf 1318945)) (node (lf 1026932878649892996) (lf 918836583665713206) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1859747) (lf 120957017284640) (lf 1859747) (lf 1859747)) (node (lf 3408175) (lf 8191237156723686408214) (lf 3408175) (lf 3408175)))) (node (node (node (lf 303109) (lf 3228009) (lf 828752495416639524) (lf 303109)) (node (lf 12550758563) (lf 918828887084220460) (lf 12550758563) (lf 12550758563)) (node (lf 16040730767) (lf 8412679180088710447180) (lf 16040730767) (lf 16040730767)) (node (lf 1958059) (lf 1044959920871243838) (lf 1958059) (lf 1958059))) (node (node (lf 3154239499) (lf 1080958477629521964) (lf 8560289168072744091736) (lf 3154239499)) (node (lf 12148170899) (lf 1035922480349102124) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038389123694614) (lf 8855473106447699329120) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056437) (lf 6493929531958414721038) (lf 2056437) (lf 2056437))) (node (node (lf 10805780631) (lf 125351036895239) (lf 10805780631) (lf 10805780631)) (node (lf 4094124085) (lf 981883680853508148) (lf 4094124085) (lf 4094124085)) (node (lf 6376087639) (lf 124809334915092) (lf 6376087639) (lf 6376087639)) (node (lf 3195139) (lf 8191210134026410508308) (lf 3195139) (lf 3195139))) (node (node (lf 11476983971) (lf 1144031962022789206) (lf 11476983971) (lf 11476983971)) (node (lf 4899528773) (lf 981902372551442486) (lf 4899528773) (lf 4899528773)) (node (lf 9003074083391570215076) (lf 124809335046180) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309881) (lf 120957016735770) (lf 3309881) (lf 3309881)))) (node (node (node (lf 139271) (lf 3424627) (lf 1044926379994873894) (lf 139271)) (node (lf 95119232770189) (lf 837764092583657516) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192777) (lf 8486529206778466173004) (lf 62128917192777) (lf 62128917192777)) (node (lf 892973) (lf 1022439175163199568) (lf 892973) (lf 892973))) (node (node (lf 11879456911) (lf 125353251864622) (lf 11879456911) (lf 11879456911)) (node (lf 134702591025317) (lf 123151745204270) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571222) (lf 16845135932) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 936826793187557390) (lf 2023543) (lf 2023543))) (node (node (lf 14832378005) (lf 963872580610506759) (lf 14832378005) (lf 14832378005)) (node (lf 17047216314) (lf 7896125296833490157620) (lf 17047216314) (lf 17047216314)) (node (lf 53332287299617) (lf 124809334931478) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260685) (lf 7010483406417541988374) (lf 3260685) (lf 3260685))) (node (node (lf 125906229502117) (lf 1144034161046044762) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638012101) (lf 123153356161078) (lf 15638012101) (lf 15638012101)) (node (lf 1908841) (lf 96763667513392) (lf 1908841) (lf 1908841)) (node (lf 3260743) (lf 122052099407898) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1646725) (lf 3506557) (lf 990896383437815856) (lf 1646725)) (node (lf 34637770711055) (lf 837764096744439852) (lf 34637770711055) (lf 34637770711055)) (node (lf 8855446076609772716176) (lf 8486511197877514797142) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1974511) (lf 6124958620587021942796) (lf 1974511) (lf 1974511))) (node (node (lf 12013723795) (lf 963869285364187188) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 1008918473160097838) (lf 34638307581975) (lf 34638307581975)) (node (lf 123159866687688) (lf 124809334849548) (lf 123159866687688) (lf 123159866687688)) (node (lf 66527500640313) (lf 747675607495917582) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 4228128783) (lf 1144016568860000314) (lf 4228128783) (lf 4228128783)) (node (lf 14161584323) (lf 9371927873127721943092) (lf 14161584323) (lf 14161584323)) (node (lf 15101305041) (lf 15235514394) (lf 15101305041) (lf 15101305041)) (node (lf 3244321) (lf 7010555464011580047382) (lf 3244321) (lf 3244321))) (node (node (lf 1035920284480454790) (lf 1035953265466703879) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1794251) (lf 8855355991966666555450) (lf 1794251) (lf 1794251)) (node (lf 108807751488355205487591464) (lf 124809335210040) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3424599) (lf 7010555469509138186272) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 90119) (lf 3293529) (lf 7969822190140798730272) (lf 90119)) (node (lf 2751782949) (lf 125353252028516) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921869) (lf 8486466146488078221370) (lf 44535388921869) (lf 44535388921869)) (node (lf 132506789388489) (lf 124807320944700) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1646745) (lf 3441023) (lf 990910677089189936) (lf 1646745)) (node (lf 91277957943849737030778894) (lf 8412634126500250615852) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 679955) (lf 8855464093750886432854) (lf 679955) (lf 679955)) (node (lf 62129856913489) (lf 675616911664529420) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10268876947) (lf 1008905279020367879) (lf 10268876947) (lf 10268876947)) (node (lf 1515577) (lf 1008923970718318638) (lf 1515577) (lf 1515577)) (node (lf 123159866572952) (lf 1022399588314824718) (lf 123159866572952) (lf 123159866572952)) (node (lf 1693419987324829752) (lf 990888684574605326) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 6375563287) (lf 981896874993221639) (lf 6375563287) (lf 6375563287)) (node (lf 6778560579) (lf 9371954894725486215220) (lf 6778560579) (lf 6778560579)) (node (lf 15101272225) (lf 1022413883174158368) (lf 15101272225) (lf 15101272225)) (node (lf 3227941) (lf 7010591492808599076886) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335431) (lf 3391845) (lf 8191327234213792120864) (lf 1335431)) (node (lf 15637749925) (lf 131950456012912) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132676) (lf 8855464078357723643962) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811051) (lf 138003608223804) (lf 811051) (lf 811051))) (node (node (lf 9887797105876965343236) (lf 981879285692973100) (lf 8560181067388035842110) (lf 9887797105876965343236)) (node (lf 3691421747) (lf 9371927868729675431980) (lf 3691421747) (lf 3691421747)) (node (lf 186922480205844) (lf 9371972930014716657754) (lf 186922480205844) (lf 186922480205844)) (node (lf 132506789224625) (lf 8191147079233580695564) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1677910037) (lf 112159112134710) (lf 1677910037) (lf 1677910037)) (node (lf 11584834534455804051482) (lf 1035953265466703918) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14832853197) (lf 1022405086275698708) (lf 14832853197) (lf 14832853197)) (node (lf 17114718431) (lf 8560289127390813863950) (lf 17114718431) (lf 17114718431))) (node (node (lf 1319057) (lf 1008923973335646294) (lf 1319057) (lf 1319057)) (node (lf 12027736542807803314182) (lf 1080966172666970166) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13134568224772871192612) (lf 1044959918857977888) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3244337) (lf 8191327228716233981974) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1613957) (lf 3391851) (lf 972867685371576356) (lf 1613957)) (node (lf 33538393350181) (lf 810742494550982700) (lf 33538393350181) (lf 33538393350181)) (node (lf 1071978771065159878) (lf 8265123241897275113548) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1663147) (lf 1022439174357893188) (lf 1663147) (lf 1663147))) (node (node (lf 2214731791) (lf 98964972404782) (lf 2214731791) (lf 2214731791)) (node (lf 31339638579221) (lf 98959670804526) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804250415303) (lf 1144037459111116896) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023651) (lf 7674521152677973508110) (lf 2023651) (lf 2023651))) (node (node (lf 14563877013) (lf 131950321729590) (lf 14563877013) (lf 14563877013)) (node (lf 34638576148527) (lf 98964100005940) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321431) (lf 720658410395402262) (lf 15101321431) (lf 15101321431)) (node (lf 3514795) (lf 855766396733440022) (lf 3514795) (lf 3514795))) (node (node (lf 29140078338083) (lf 1026940568519524357) (lf 29140078338083) (lf 29140078338083)) (node (lf 5973286981) (lf 117655797940278) (lf 5973286981) (lf 5973286981)) (node (lf 108203214755541699262988326) (lf 91266109374502) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3506491) (lf 792724797103849498) (lf 3506491) (lf 3506491)))) (node (node (node (lf 335897) (lf 3375481) (lf 7010591507102250238000) (lf 335897)) (node (lf 792728653582860428) (lf 1026915279751790636) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553901350691461164236816) (lf 1035940072535146572) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 15906676909) (lf 138003475005528) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879587985) (lf 8926461998) (lf 11879587985) (lf 11879587985)) (node (lf 9002839869819446395028) (lf 918836583665713198) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288983) (lf 1022405085738827788) (lf 6510288983) (lf 6510288983)) (node (lf 8523800679) (lf 6493974567954688507918) (lf 8523800679) (lf 8523800679))) (node (node (lf 14765260948) (lf 1026922978548154426) (lf 14765260948) (lf 14765260948)) (node (lf 1564849) (lf 9371864822732938641460) (lf 1564849) (lf 1564849)) (node (lf 123710025212121) (lf 137999446966298) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227925) (lf 990879889018322966) (lf 3227925) (lf 3227925))) (node (node (lf 8412526040113757855876) (lf 1035951068523839584) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1663051) (lf 1144039658134208566) (lf 1663051) (lf 1663051)) (node (lf 62129454243881) (lf 1022435874480783408) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211601) (lf 1044939574134423578) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 155659) (lf 3440987) (lf 972865486348320800) (lf 155659)) (node (lf 3288670245) (lf 1144039658134208519) (lf 3288670245) (lf 3288670245)) (node (lf 12248998395249496195084) (lf 8265123232001670463546) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8855486620552901755048) (lf 108858295500860) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1006739467) (lf 112159246352389) (lf 882806686598266936) (lf 1006739467)) (node (lf 62125695688721) (lf 8043744281021662281772) (lf 62125695688721) (lf 62125695688721)) (node (lf 14430134467) (lf 1035945570093285462) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488510795824) (lf 720652908340920332) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1237015) (lf 1035926879268028468) (lf 1237015) (lf 1237015)) (node (lf 66524279119897) (lf 1144031961552699438) (lf 66524279119897) (lf 66524279119897)) (node (lf 1558297154224209946) (lf 1022408384407977998) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3113068) (lf 855761998687207438) (lf 3113068) (lf 3113068))) (node (node (lf 4228046863) (lf 1035940073541779532) (lf 4228046863) (lf 4228046863)) (node (lf 112713432342723) (lf 9371972909123995729972) (lf 112713432342723) (lf 112713432342723)) (node (lf 827491) (lf 1022421579755667488) (lf 827491) (lf 827491)) (node (lf 3162407) (lf 972859988790181910) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597579) (lf 3359079) (lf 7010510435711887654948) (lf 1597579)) (node (lf 1400875) (lf 139646433427461) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 1035930176930496570) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941731) (lf 1022431477373730878) (lf 1941731) (lf 1941731))) (node (node (lf 13758472331) (lf 1026915281966759980) (lf 8560262132181328658494) (lf 13758472331)) (node (lf 3691405347) (lf 1008900882584829996) (lf 3691405347) (lf 3691405347)) (node (lf 52232775721031) (lf 1080983765390327898) (lf 52232775721031) (lf 52232775721031)) (node (lf 974931) (lf 8191210129628363997196) (lf 974931) (lf 974931))) (node (node (lf 2214797333) (lf 117656804573238) (lf 2214797333) (lf 2214797333)) (node (lf 105015911276715) (lf 1144040757645852718) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034775) (lf 1022418280415428628) (lf 53332690034775) (lf 53332690034775)) (node (lf 9408965512754617893054) (lf 972858889278275604) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2617548835) (lf 1080981567239487574) (lf 2617548835) (lf 2617548835)) (node (lf 127008023060679) (lf 981896874993221686) (lf 127008023060679) (lf 127008023060679)) (node (lf 134705812644005) (lf 90166597746724) (lf 134705812644005) (lf 134705812644005)) (node (lf 3424565) (lf 792721498568917018) (lf 3424565) (lf 3424565)))) (node (node (node (lf 319495) (lf 3375473) (lf 828753594928267302) (lf 319495)) (node (lf 33538124849165) (lf 8043591158634331406380) (lf 33538124849165) (lf 33538124849165)) (node (lf 1071978771065127054) (lf 981896877006602316) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 925805) (lf 124809335324742) (lf 925805) (lf 925805))) (node (node (lf 3288473613) (lf 102258474074119) (lf 3288473613) (lf 3288473613)) (node (lf 31339638464533) (lf 1008905279020367918) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 1080989262948466788) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056403) (lf 8559964868217642598414) (lf 2056403) (lf 2056403))) (node (node (lf 7969822190145161576596) (lf 8053506055) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 69823216705583) (lf 8043618184630142189620) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114587355) (lf 124804636573718) (lf 17114587355) (lf 17114587355)) (node (lf 3211529) (lf 120956345597974) (lf 3211529) (lf 3211529))) (node (node (lf 88255274378863047984037892) (lf 1080983764853276677) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047159881) (lf 1035947767908483126) (lf 7047159881) (lf 7047159881)) (node (lf 128108608413863) (lf 1022425978204897318) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309885) (lf 855780690384781338) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1187975) (lf 3187075) (lf 882802288551755824) (lf 1187975)) (node (lf 1062944631225090188) (lf 1144008871808253996) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16174948553) (lf 1144026463994839116) (lf 16174948553) (lf 16174948553)) (node (lf 8523751535) (lf 1044959922616074328) (lf 8523751535) (lf 8523751535))) (node (node (lf 1204243) (lf 98964972421172) (lf 1204243) (lf 1204243)) (node (lf 31339772796967) (lf 1026922976333217838) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288969) (lf 1022418279878557708) (lf 6510288969) (lf 6510288969)) (node (lf 7986798647) (lf 7305631307199385174030) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214813719) (lf 1080966172666970117) (lf 2214813719) (lf 2214813719)) (node (lf 1515681) (lf 8855401024664405458996) (lf 1515681) (lf 1515681)) (node (lf 15101321433) (lf 6644269082) (lf 15101321433) (lf 15101321433)) (node (lf 3162391) (lf 8191093041535610290198) (lf 3162391) (lf 3162391))) (node (node (lf 30239724199971) (lf 123153356161029) (lf 30239724199971) (lf 30239724199971)) (node (lf 6107521091) (lf 1144046255204073526) (lf 6107521091) (lf 6107521091)) (node (lf 62129454227529) (lf 101161714024504) (lf 62129454227529) (lf 62129454227529)) (node (lf 3375445) (lf 122060555403290) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548899) (lf 3318163) (lf 7969849211738563002400) (lf 548899)) (node (lf 7046832169) (lf 126452897874022) (lf 7046832169) (lf 7046832169)) (node (lf 114912724082829) (lf 981886981401952314) (lf 114912724082829) (lf 114912724082829)) (node (lf 909421) (lf 138002668585020) (lf 909421) (lf 909421))) (node (node (lf 9597722763) (lf 810742499852582956) (lf 990910677626060856) (lf 9597722763)) (node (lf 11216124826914660876304) (lf 8855401020266358947884) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 981902380672499858) (lf 8412724223781565628506) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 132507191877809) (lf 7010501415318493364236) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5838921751) (lf 98964972961844) (lf 5838921751) (lf 5838921751)) (node (lf 11511308765289616048152) (lf 1080983764853276718) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122610379350219) (lf 124804099702798) (lf 122610379350219) (lf 122610379350219)) (node (lf 2089087) (lf 8191210130727875624974) (lf 2089087) (lf 2089087))) (node (node (lf 10551960982613844508694) (lf 112159112495180) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 8412634141899923931268) (lf 1080962874669400116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876195) (lf 1130517866417356832) (lf 1876195) (lf 1876195)) (node (lf 3457325) (lf 990896381692985366) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7158066364012550996100) (lf 3539303) (lf 7969786163542802956324) (lf 7158066364012550996100)) (node (lf 11611234467) (lf 810742494416715820) (lf 11611234467) (lf 11611234467)) (node (lf 16040730823) (lf 1144016568390189114) (lf 16040730823) (lf 16040730823)) (node (lf 1958115) (lf 1130522266477199422) (lf 1958115) (lf 1958115))) (node (node (lf 7527046280383705464964) (lf 1035922481355735084) (lf 990910679236673616) (lf 7527046280383705464964)) (node (lf 92484965266054652776169490) (lf 1026915281094344748) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 103367511432038939215151174) (lf 8855464099248444571744) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 679987) (lf 675618011176157198) (lf 679987) (lf 679987))) (node (node (lf 5972959257) (lf 123154362794038) (lf 5972959257) (lf 5972959257)) (node (lf 137451504287914) (lf 837768490630168628) (lf 137451504287914) (lf 137451504287914)) (node (lf 6510338135) (lf 1022424877485293588) (lf 6510338135) (lf 6510338135)) (node (lf 1974497) (lf 792714902304587796) (lf 1974497) (lf 1974497))) (node (node (lf 11208532131) (lf 117655797940231) (lf 11208532131) (lf 11208532131)) (node (lf 15503909063) (lf 1080976068271767606) (lf 15503909063) (lf 15503909063)) (node (lf 9003074085041039229092) (lf 1022425978070679588) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178809) (lf 891800691847462938) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1368199) (lf 3482023) (lf 882796790993616934) (lf 1368199)) (node (lf 90673421238057828838834188) (lf 8855247897879028072492) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62128917192781) (lf 8855446073854818779212) (lf 62128917192781) (lf 62128917192781)) (node (lf 7315693645) (lf 1130522267685158992) (lf 7315693645) (lf 7315693645))) (node (node (lf 5436219409) (lf 119855693643822) (lf 5436219409) (lf 5436219409)) (node (lf 101716973740197) (lf 112155286749230) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116066455) (lf 9372026979807314968678) (lf 135804116066455) (lf 135804116066455)) (node (lf 1728691) (lf 828740400520052750) (lf 1728691) (lf 1728691))) (node (node (lf 50031738707987) (lf 918836583665713159) (lf 50031738707987) (lf 50031738707987)) (node (lf 8523341879) (lf 8855274923874838855732) (lf 8523341879) (lf 8523341879)) (node (lf 53332690018385) (lf 972859989528608790) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326217) (lf 6493974572352735019030) (lf 3326217) (lf 3326217))) (node (node (lf 125906229436579) (lf 119855693889626) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638012103) (lf 1026943867054456886) (lf 15638012103) (lf 15638012103)) (node (lf 8781695141208057757862) (lf 1130525563401519142) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3342661) (lf 104457765879834) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1187973) (lf 3416479) (lf 120958090706992) (lf 1187973)) (node (lf 26941189316623) (lf 8264979109117012951084) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085556937) (lf 981902374564741206) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523735087) (lf 127558584336488) (lf 8523735087) (lf 8523735087))) (node (node (lf 5570207763) (lf 918833288956182580) (lf 5570207763) (lf 5570207763)) (node (lf 31339772698647) (lf 1144016568389681198) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769417) (lf 1022424876948422668) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577781975) (lf 8191075022739054264334) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214780943) (lf 102263507845178) (lf 2214780943) (lf 2214780943)) (node (lf 4765294659) (lf 8486484157588052852788) (lf 4765294659) (lf 4765294659)) (node (lf 123709890961617) (lf 138002668584986) (lf 123709890961617) (lf 123709890961617)) (node (lf 3490079) (lf 8560036930209727168534) (lf 3490079) (lf 3490079))) (node (node (lf 88859811084653856798556166) (lf 1144037459580928096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698520779) (lf 8265060181606887161914) (lf 14698520779) (lf 14698520779)) (node (lf 66528037642281) (lf 1022425979412856888) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490133) (lf 8191102054232423186464) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 8191246169420499304480) (lf 1335429)) (node (lf 12416524455) (lf 1144040758250029158) (lf 12416524455) (lf 12416524455)) (node (lf 114912724033677) (lf 8855446063959214129210) (lf 114912724033677) (lf 114912724033677)) (node (lf 909411) (lf 14764761148) (lf 909411) (lf 909411))) (node (node (lf 13624270987) (lf 94561624227847) (lf 972891874627551292) (lf 13624270987)) (node (lf 16174686377) (lf 8412697176895033917484) (lf 16174686377) (lf 16174686377)) (node (lf 5973254165) (lf 9371954915616207143002) (lf 5973254165) (lf 5973254165)) (node (lf 16175177905) (lf 7010510422517748121612) (lf 16175177905) (lf 16175177905))) (node (node (lf 963853893275631750) (lf 1144013270459334708) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1531963) (lf 1035951066443415598) (lf 1531963) (lf 1531963)) (node (lf 1126020867820241098) (lf 972855591482097678) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1720444884026638398) (lf 990910674807488526) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 6509830169) (lf 1144026463994478599) (lf 6509830169) (lf 6509830169)) (node (lf 1630279) (lf 963872580610506806) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 124809335013408) (lf 1876069) (lf 1876069)) (node (lf 3440943) (lf 8191246163922941165590) (lf 3440943) (lf 3440943)))) (node (node (node (lf 565253) (lf 3260777) (lf 7969822192339821985828) (lf 565253)) (node (lf 12550758539) (lf 981879282806931500) (lf 12550758539) (lf 12550758539)) (node (lf 14966939847) (lf 8486466156383682871372) (lf 14966939847) (lf 14966939847)) (node (lf 1859787) (lf 1022425980218163268) (lf 1859787) (lf 1859787))) (node (node (lf 9961448974183116652550) (lf 94566926450732) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12550824099) (lf 9371981911925203976236) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748167) (lf 1035951067651424352) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007267) (lf 6789077437138304417806) (lf 2007267) (lf 2007267))) (node (node (lf 12416393367) (lf 125353386082358) (lf 12416393367) (lf 12416393367)) (node (lf 4094124077) (lf 1008905279020384308) (lf 4094124077) (lf 4094124077)) (node (lf 8523604059) (lf 1022439171136667668) (lf 8523604059) (lf 8523604059)) (node (lf 3227907) (lf 720658405899059222) (lf 3227907) (lf 3227907))) (node (node (lf 12013854883) (lf 1144031961552699399) (lf 12013854883) (lf 12013854883)) (node (lf 5436416071) (lf 1008923970718318646) (lf 5436416071) (lf 5436416071)) (node (lf 1892455) (lf 1022439172210409508) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 999887084514967578) (lf 3359035) (lf 3359035)))) (node (node (node (lf 204807) (lf 3473779) (lf 7969849215037097885734) (lf 204807)) (node (lf 97318390243469) (lf 918828887084285996) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716473473078755400) (lf 8855464088253328293964) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16175177957) (lf 1130525566220091472) (lf 16175177957) (lf 16175177957))) (node (node (lf 14026940559) (lf 126452763508782) (lf 14026940559) (lf 14026940559)) (node (lf 134702591025301) (lf 125351036895278) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076770979996205891734) (lf 1022395190134030348) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523817079) (lf 972855590743392270) (lf 8523817079) (lf 8523817079))) (node (node (lf 14832377997) (lf 981886982274367546) (lf 14832377997) (lf 14832377997)) (node (lf 12819308721) (lf 8043699249423435006004) (lf 12819308721) (lf 12819308721)) (node (lf 1585320401457315920) (lf 1022439171270885398) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326221) (lf 7231844335302459260950) (lf 3326221) (lf 3326221))) (node (node (lf 6641602578041397330052) (lf 1144034160575987719) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14564335817) (lf 1144037459110920246) (lf 14564335817) (lf 14564335817)) (node (lf 62129454243941) (lf 124806381404208) (lf 62129454243941) (lf 62129454243941)) (node (lf 3293511) (lf 936853181466918938) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1253521) (lf 3539325) (lf 8191210149419573297200) (lf 1253521)) (node (lf 91276186993368266130636814) (lf 9371783753541599313964) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1728595) (lf 8855446079352376918102) (lf 1728595) (lf 1728595)) (node (lf 17114718439) (lf 639588116927201292) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161207443) (lf 981883683739484212) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 1026932871938015278) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1008925627905540248) (lf 1022439170599796748) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1693419988264484952) (lf 7010510423617259749390) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 6375612431) (lf 1144016568389681159) (lf 6375612431) (lf 6375612431)) (node (lf 14161600707) (lf 8412724202890844700724) (lf 14161600707) (lf 14161600707)) (node (lf 123709890896033) (lf 138003608223770) (lf 123709890896033) (lf 123709890896033)) (node (lf 3277089) (lf 7674638250666331865110) (lf 3277089) (lf 3277089))) (node (node (lf 1035920284480454790) (lf 1035953267681312868) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663115) (lf 918836586618650682) (lf 1663115) (lf 1663115)) (node (lf 108807751488355205353373736) (lf 1022439173552586808) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3490135) (lf 7674638256163890004000) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 155655) (lf 3342681) (lf 8191183119025716002848) (lf 155655)) (node (lf 3288670247) (lf 125352379449351) (lf 3288670247) (lf 3288670247)) (node (lf 59928820162629) (lf 8855401027962940342330) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789388457) (lf 138001460478012) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1646761) (lf 3473791) (lf 8191327243009885143088) (lf 1646761)) (node (lf 1450033) (lf 8855355984270085161004) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 1026938370838528086) (lf 6107619411) (lf 6107619411)) (node (lf 62129454063665) (lf 5903633720499123699724) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12147925139) (lf 1008905281637974068) (lf 12147925139) (lf 12147925139)) (node (lf 66524279136309) (lf 1026938369496236078) (lf 66524279136309) (lf 66524279136309)) (node (lf 1794139) (lf 124804099424270) (lf 1794139) (lf 1794139)) (node (lf 2089211) (lf 8191147080333092323342) (lf 2089211) (lf 2089211))) (node (node (lf 4228079631) (lf 981896878013235276) (lf 4228079631) (lf 4228079631)) (node (lf 6778593349) (lf 8486529193584326639668) (lf 6778593349) (lf 6778593349)) (node (lf 15101206689) (lf 1022418281220735008) (lf 15101206689) (lf 15101206689)) (node (lf 3260709) (lf 7969822184643240591382) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597575) (lf 3424613) (lf 999920074293493792) (lf 1597575)) (node (lf 12416589993) (lf 1144046255673950320) (lf 12416589993) (lf 12416589993)) (node (lf 8117504253868195217548) (lf 1026922977675739194) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 614443) (lf 127550328954940) (lf 614443) (lf 614443))) (node (node (lf 81000834017446539126980612) (lf 981879282806915079) (lf 7969930293024530235454) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 8412724198492798189612) (lf 3959857203) (lf 3959857203)) (node (lf 186922882859028) (lf 8855473103149164445786) (lf 186922882859028) (lf 186922882859028)) (node (lf 16174948529) (lf 855760899175579660) (lf 16174948529) (lf 16174948529))) (node (node (lf 2214797335) (lf 112155286749191) (lf 2214797335) (lf 2214797335)) (node (lf 11584834534455803985946) (lf 1080989262411497518) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 15101305037) (lf 1022407285298987028) (lf 15101305037) (lf 15101305037)) (node (lf 17114718399) (lf 6789077440436839301140) (lf 17114718399) (lf 17114718399))) (node (node (lf 15100813457) (lf 1026938369496236039) (lf 15100813457) (lf 15100813457)) (node (lf 98531217821732469624815622) (lf 102262634922038) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307766132933) (lf 1022408385884373028) (lf 130307766132933) (lf 130307766132933)) (node (lf 3309873) (lf 8560262110191096102934) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1105927) (lf 3457387) (lf 6789194543922755797030) (lf 1105927)) (node (lf 26941055082509) (lf 6862999537914772619308) (lf 26941055082509) (lf 26941055082509)) (node (lf 999913480043151502) (lf 8412697194487219961932) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 9224444023323630321834) (lf 1044959921273897028) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3288473615) (lf 8925921326) (lf 3288473615) (lf 3288473615)) (node (lf 33538661834789) (lf 837768490630152238) (lf 33538661834789) (lf 33538661834789)) (node (lf 119311441649815) (lf 8855473108646722584676) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023635) (lf 7969669057857863204878) (lf 2023635) (lf 2023635))) (node (node (lf 12416458905) (lf 131948911968263) (lf 12416458905) (lf 12416458905)) (node (lf 4228341815) (lf 1144013269854765108) (lf 4228341815) (lf 4228341815)) (node (lf 17114603743) (lf 1022405086409916438) (lf 17114603743) (lf 17114603743)) (node (lf 3547567) (lf 891795194289274902) (lf 3547567) (lf 3547567))) (node (node (lf 29140078370853) (lf 1026940568519524359) (lf 29140078370853) (lf 29140078370853)) (node (lf 7047028805) (lf 1144031961552699446) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563297027211302) (lf 124805710315558) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522875) (lf 91263491948570) (lf 3522875) (lf 3522875)))) (node (node (node (lf 598041) (lf 3408249) (lf 7231952435987167510576) (lf 598041)) (node (lf 1062946280693907620) (lf 1035922479140749356) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101206733) (lf 9371981929517390020684) (lf 15101206733) (lf 15101206733)) (node (lf 15906480301) (lf 999917871176597592) (lf 15906480301) (lf 15906480301))) (node (node (lf 14027071633) (lf 9060679726) (lf 14027071633) (lf 14027071633)) (node (lf 1098977826827436180) (lf 963872580610506798) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120901719) (lf 1022407284762116108) (lf 8120901719) (lf 8120901719)) (node (lf 8523800663) (lf 6789122473134578204686) (lf 8523800663) (lf 8523800663))) (node (node (lf 14765260940) (lf 1026922976333217799) (lf 14765260940) (lf 14765260940)) (node (lf 1564833) (lf 8043744285419708792884) (lf 1564833) (lf 1564833)) (node (lf 15101321437) (lf 124805710135322) (lf 15101321437) (lf 15101321437)) (node (lf 3277077) (lf 8191075027137100775446) (lf 3277077) (lf 3277077))) (node (node (lf 1368103) (lf 1035951068658057312) (lf 1368103) (lf 1368103)) (node (lf 5167996995) (lf 126451891093558) (lf 5167996995) (lf 5167996995)) (node (lf 66527500755017) (lf 124809335144496) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244369) (lf 999913472794427418) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548875) (lf 3473755) (lf 999887084515196960) (lf 548875)) (node (lf 3825541157) (lf 1144039658738401380) (lf 3825541157) (lf 3825541157)) (node (lf 12249124497688531386380) (lf 8412697184591615311930) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1049465172316979368) (lf 124807857881148) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1812045835) (lf 117656804573189) (lf 972878680487854136) (lf 1812045835)) (node (lf 11215841098488869093392) (lf 8265105209906579554348) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134419) (lf 1080981566367072342) (lf 14430134419) (lf 14430134419)) (node (lf 13577312604388730732592) (lf 999876089398640652) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5838675991) (lf 1035926877187244039) (lf 5838675991) (lf 5838675991)) (node (lf 11511025036863824265240) (lf 1008926169741606958) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1558295504352788506) (lf 1022413881966198798) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 25502253116) (lf 7674701296663068655630) (lf 25502253116) (lf 25502253116))) (node (node (lf 6375530511) (lf 1080976069681348684) (lf 6375530511) (lf 6375530511)) (node (lf 125907571876035) (lf 8855473082258443518004) (lf 125907571876035) (lf 125907571876035)) (node (lf 843875) (lf 1022424878290599968) (lf 843875) (lf 843875)) (node (lf 3211559) (lf 999881586957058070) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335443) (lf 3408231) (lf 6789194542823244169252) (lf 1335443)) (node (lf 3154485291) (lf 139646903238776) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898083468) (lf 9371981919621785370682) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056429) (lf 1130517868430622782) (lf 2056429) (lf 2056429))) (node (node (lf 11611021453) (lf 1026915279751708679) (lf 999920076306759742) (lf 11611021453)) (node (lf 3691405331) (lf 9371954890327439704108) (lf 3691405331) (lf 3691405331)) (node (lf 52232775720983) (lf 9372026973210245202010) (lf 52232775720983) (lf 52232775720983)) (node (lf 974899) (lf 7674512145478718750734) (lf 974899) (lf 974899))) (node (node (lf 3825410069) (lf 119855693643830) (lf 3825410069) (lf 3825410069)) (node (lf 1126004372998078634) (lf 131949449314350) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 69825498701915) (lf 81370504724500) (lf 69825498701915) (lf 69825498701915)) (node (lf 17114734817) (lf 999880487445151764) (lf 17114734817) (lf 17114734817))) (node (node (lf 2885984291) (lf 1080981567373705302) (lf 2885984291) (lf 2885984291)) (node (lf 14430036163) (lf 1008918473160097846) (lf 14430036163) (lf 14430036163)) (node (lf 128108474179749) (lf 124805576097828) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424567) (lf 828750296124751898) (lf 3424567) (lf 3424567)))) (node (node (node (lf 581639) (lf 3408241) (lf 7010591501604692099110) (lf 581639)) (node (lf 90673421238059478307651620) (lf 8264952087519248678956) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1071978770662473870) (lf 9371927886321861476428) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7584194637) (lf 1044959921408114758) (lf 7584194637) (lf 7584194637))) (node (node (lf 5435957261) (lf 112159112134702) (lf 5435957261) (lf 5435957261)) (node (lf 33538661720085) (lf 98964099989550) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804653068487) (lf 9372026978707803340900) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056371) (lf 720654007852548110) (lf 2056371) (lf 2056371))) (node (node (lf 6107127827) (lf 9060679734) (lf 6107127827) (lf 6107127827)) (node (lf 8523341883) (lf 8264979113515059462196) (lf 8523341883) (lf 8523341883)) (node (lf 17114587351) (lf 1022424877619511318) (lf 17114587351) (lf 17114587351)) (node (lf 3227913) (lf 999881586956779542) (lf 3227913) (lf 3227913))) (node (node (lf 88255274414891845003001860) (lf 1080983766262743130) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490512069) (lf 1080983764853276726) (lf 13490512069) (lf 13490512069)) (node (lf 131407143297191) (lf 1022431475763118118) (lf 131407143297191) (lf 131407143297191)) (node (lf 3350935) (lf 999895880608120858) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1253511) (lf 3219847) (lf 891809487940714544) (lf 1253511)) (node (lf 1062946280693858444) (lf 7527109346167288709164) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16175079633) (lf 8265123247394833252438) (lf 16175079633) (lf 16175079633)) (node (lf 7584210991) (lf 122060555444318) (lf 7584210991) (lf 7584210991))) (node (node (lf 1543675923) (lf 837768490630152197) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796951) (lf 1035930175722176558) (lf 31339772796951) (lf 31339772796951)) (node (lf 8120967257) (lf 76972458213388) (lf 8120967257) (lf 8120967257)) (node (lf 7986667575) (lf 7674566188674247294990) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214813711) (lf 1080966174076698682) (lf 2214813711) (lf 2214813711)) (node (lf 1450145) (lf 963869284357554228) (lf 1450145) (lf 1450145)) (node (lf 123710025179297) (lf 15234203674) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211543) (lf 747680005542428694) (lf 3211543) (lf 3211543))) (node (node (lf 56628003266595) (lf 123154228772960) (lf 56628003266595) (lf 56628003266595)) (node (lf 6107521035) (lf 139646433427510) (lf 6107521035) (lf 6107521035)) (node (lf 62129454227497) (lf 124806918275128) (lf 62129454227497) (lf 62129454227497)) (node (lf 3391829) (lf 1044957166320730138) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 990896382364074016) (lf 77978150488493595035746308)) (node (lf 7046897705) (lf 1144040757645852677) (lf 7046897705) (lf 7046897705)) (node (lf 121509793849485) (lf 9371927876426256826426) (lf 121509793849485) (lf 121509793849485)) (node (lf 893027) (lf 118753900298300) (lf 893027) (lf 893027))) (node (node (lf 11476770955) (lf 810742494416699399) (lf 972881979022753852) (lf 11476770955)) (node (lf 11879686313) (lf 963864886311043116) (lf 11879686313) (lf 11879686313)) (node (lf 5973368901) (lf 8486511200076538052698) (lf 5973368901) (lf 5973368901)) (node (lf 132507057856721) (lf 7674584201973245181964) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 84023517546404981246148614) (lf 98965107179572) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416622761) (lf 119854821228590) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956933029675210) (lf 1022424877082640398) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1720444884563640414) (lf 8560145012202737745934) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10551960982613844475918) (lf 112159246712908) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 1026930679425286276) (lf 9372026952319524274228) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892579) (lf 1022435873407041568) (lf 1892579) (lf 1892579)) (node (lf 3522861) (lf 8191210135125922136086) (lf 3522861) (lf 3522861)))) (node (node (node (lf 106501) (lf 3178857) (lf 8191147092427720228900) (lf 106501)) (node (lf 12550774955) (lf 94561624244268) (lf 12550774955) (lf 12550774955)) (node (lf 14027382927) (lf 8043744298613848326220) (lf 14027382927) (lf 14027382927)) (node (lf 2056431) (lf 120959030550590) (lf 2056431) (lf 2056431))) (node (node (lf 1171471) (lf 1080958477495304236) (lf 999920077514719312) (lf 1171471)) (node (lf 12550840499) (lf 9371972904725949218860) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151126) (lf 1026943868396666976) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1666396739890462770) (lf 5903633721598635327502) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5973155865) (lf 125351036895237) (lf 5973155865) (lf 5973155865)) (node (lf 1126004372998078634) (lf 918833285130797108) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8523620447) (lf 1022431474555158548) (lf 8523620447) (lf 8523620447)) (node (lf 17047617760) (lf 990893083023835156) (lf 17047617760) (lf 17047617760))) (node (node (lf 11476967587) (lf 117656804851798) (lf 11476967587) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 112158239719478) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8707908163813707907236) (lf 1022431475628900388) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227961) (lf 936836688792256538) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1630343) (lf 3359091) (lf 972868784883204134) (lf 1630343)) (node (lf 97318390292645) (lf 810742498980167724) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750395921) (lf 1008918474770874444) (lf 53331750395921) (lf 53331750395921)) (node (lf 7315693613) (lf 124809335406672) (lf 7315693613) (lf 7315693613))) (node (node (lf 9731956877) (lf 123154228576302) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740181) (lf 117653515976750) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571270) (lf 1144040757646000230) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9224480056518695862450) (lf 855761998686928910) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10404369013426299748362) (lf 918836587625283642) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 8523341871) (lf 837768494790950964) (lf 8523341871) (lf 8523341871)) (node (lf 53332690018337) (lf 1022435872735952918) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195149) (lf 6789122477532624715798) (lf 3195149) (lf 3195149))) (node (node (lf 99517413531813) (lf 119855828107354) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399365) (lf 1035951066443415606) (lf 14027399365) (lf 14027399365)) (node (lf 9076843046387410583718) (lf 1044959919260631078) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162439) (lf 114354578489370) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1253509) (lf 3441021) (lf 999895880608219184) (lf 1253509)) (node (lf 34637904994319) (lf 8412553061706957799468) (lf 34637904994319) (lf 34637904994319)) (node (lf 132505178579145) (lf 9371927891819419615318) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194343) (lf 1044959923018727518) (lf 16175194343) (lf 16175194343))) (node (node (lf 3422773267) (lf 918833289090400308) (lf 3422773267) (lf 3422773267)) (node (lf 65424767508503) (lf 963882476215304238) (lf 65424767508503) (lf 65424767508503)) (node (lf 103972048137830297584074776) (lf 1022431474018287628) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 139654554501334) (lf 8560009904213916385294) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 4228128791) (lf 102263642062906) (lf 4228128791) (lf 4228128791)) (node (lf 13356277955) (lf 8855419039062914973748) (lf 13356277955) (lf 13356277955)) (node (lf 15101305049) (lf 124809065988122) (lf 15101305049) (lf 15101305049)) (node (lf 3522847) (lf 6789194535126662774806) (lf 3522847) (lf 3522847))) (node (node (lf 88859811120682653817520134) (lf 1144037459715145824) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758980235) (lf 8412634134196832010298) (lf 13758980235) (lf 13758980235)) (node (lf 108807456308923179341512744) (lf 1022431476971077688) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359063) (lf 8560036935707285307424) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 990906277968871456) (lf 1597573)) (node (lf 15637749927) (lf 131949449314309) (lf 15637749927) (lf 15637749927)) (node (lf 121510062301325) (lf 1008908579166224442) (lf 121510062301325) (lf 121510062301325)) (node (lf 909387) (lf 15235514428) (lf 909387) (lf 909387))) (node (node (lf 909820592747806859) (lf 837764097616855084) (lf 999913472794427452) (lf 909820592747806859)) (node (lf 16174686353) (lf 8486484153190006341676) (lf 16174686353) (lf 16174686353)) (node (lf 186922882973764) (lf 8486529214475047567450) (lf 186922882973764) (lf 186922882973764)) (node (lf 132507057660081) (lf 792710504258076684) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 117657945956486) (lf 102263507337270) (lf 117657945956486) (lf 117657945956486)) (node (lf 34638710399003) (lf 1080987063388209198) (lf 34638710399003) (lf 34638710399003)) (node (lf 1126021967331868874) (lf 1022435872199081998) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 14093884494345342271550) (lf 8191327224318187470862) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 6509830161) (lf 1144026464598868044) (lf 6509830161) (lf 6509830161)) (node (lf 56630687899719) (lf 1008908577555300406) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731139018789) (lf 138003474546720) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457327) (lf 990906277297782806) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1155205) (lf 3309929) (lf 8560118002699601379364) (lf 1155205)) (node (lf 837764100167843978) (lf 1008900880973807660) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13624729743) (lf 8855401037858544992332) (lf 13624729743) (lf 13624729743)) (node (lf 1859755) (lf 1022431477776384068) (lf 1859755) (lf 1859755))) (node (node (lf 79174434898054) (lf 94566053412871) (lf 79174434898054) (lf 79174434898054)) (node (lf 12550824083) (lf 1080958476622889004) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748119) (lf 9371981940512506298464) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007251) (lf 7010438366023221690382) (lf 2007251) (lf 2007251))) (node (node (lf 14563877015) (lf 126452763508790) (lf 14563877015) (lf 14563877015)) (node (lf 4094074925) (lf 1026919677798301748) (lf 4094074925) (lf 4094074925)) (node (lf 8523604055) (lf 1130525562193559572) (lf 8523604055) (lf 8523604055)) (node (lf 3260675) (lf 792716001010728982) (lf 3260675) (lf 3260675))) (node (node (lf 12013887651) (lf 1144031962157006934) (lf 12013887651) (lf 12013887651)) (node (lf 5973286983) (lf 1026938369496236086) (lf 5973286983) (lf 5973286983)) (node (lf 57731273252903) (lf 1044959919126413348) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391803) (lf 1044923081459761178) (lf 3391803) (lf 3391803)))) (node (node (node (lf 335879) (lf 3506547) (lf 8560145025396877279270) (lf 335879)) (node (lf 130304007577765) (lf 963864884029079596) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396644407632368042000) (lf 1026932873280389196) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16175177933) (lf 1044959922079203408) (lf 16175177933) (lf 16175177933))) (node (node (lf 10805715085) (lf 126452897726510) (lf 10805715085) (lf 10805715085)) (node (lf 828761849185206420) (lf 126450682740782) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9076798002144061472918) (lf 1022398488668962828) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147495) (lf 120955808727054) (lf 8121147495) (lf 8121147495))) (node (node (lf 14832279693) (lf 1008908580038639674) (lf 14832279693) (lf 14832279693)) (node (lf 12819308705) (lf 8265060178308352278580) (lf 12819308705) (lf 12819308705)) (node (lf 1585320401457315872) (lf 1130525562327777302) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162383) (lf 7305631311597431685142) (lf 3162383) (lf 3162383))) (node (node (lf 8412490009117514285188) (lf 1144034161180262490) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638077641) (lf 1035953265466703926) (lf 15638077641) (lf 15638077641)) (node (lf 66527500755045) (lf 138000520937520) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342663) (lf 972881979022753818) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1384593) (lf 3359103) (lf 7674737344151785357360) (lf 1384593)) (node (lf 91277957943850287122169894) (lf 7896125292435443646508) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 712787) (lf 1008923972329013334) (lf 712787) (lf 712787)) (node (lf 1958119) (lf 7010402336126691033100) (lf 1958119) (lf 1958119))) (node (node (lf 945853788350218387) (lf 981883680853491719) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 93696104730989123407855638) (lf 112158239719470) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159866687640) (lf 1130525561656688652) (lf 123159866687640) (lf 123159866687640)) (node (lf 1693419988264484920) (lf 792711603769704462) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 6375858209) (lf 1144016568994218042) (lf 6375858209) (lf 6375858209)) (node (lf 8338874188302428700867) (lf 8486511179185817124916) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101304993) (lf 127558583386138) (lf 15101304993) (lf 15101304993)) (node (lf 3424547) (lf 990888685111476246) (lf 3424547) (lf 3424547))) (node (node (lf 126455112851590) (lf 1080989263820882020) (lf 126455112851590) (lf 126455112851590)) (node (lf 14698504387) (lf 9371864826031473524794) (lf 14698504387) (lf 14698504387)) (node (lf 132506789404901) (lf 1130525564609478712) (lf 132506789404901) (lf 132506789404901)) (node (lf 3178841) (lf 7969786161343779700768) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 286727) (lf 3359067) (lf 855771894291857440) (lf 286727)) (node (lf 3825541159) (lf 1144039658134208517) (lf 3825541159) (lf 3825541159)) (node (lf 44535388872717) (lf 963872582892437562) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992019110461640) (lf 107758783856700) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7379454317793767374980) (lf 3506559) (lf 999920075367235632) (lf 7379454317793767374980)) (node (lf 26941189365777) (lf 918828890037256236) (lf 26941189365777) (lf 26941189365777)) (node (lf 5839151171) (lf 9371972927815693402198) (lf 5839151171) (lf 5839151171)) (node (lf 13577312605488510992464) (lf 6789077436038792790028) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12147957909) (lf 1026919680013271092) (lf 12147957909) (lf 12147957909)) (node (lf 66524279136297) (lf 1080981565829988398) (lf 66524279136297) (lf 66524279136297)) (node (lf 1558297154224275530) (lf 1022405085873045518) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 2056411) (lf 7010591488410552565774) (lf 2056411) (lf 2056411))) (node (node (lf 6375563279) (lf 1008918475777507404) (lf 6375563279) (lf 6375563279)) (node (lf 6778626117) (lf 8855464075059188760628) (lf 6778626117) (lf 6778626117)) (node (lf 8302034753247350751392) (lf 87967574491168) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3309861) (lf 8191183113528157863958) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204363) (lf 3457381) (lf 8560289137286418513952) (lf 1204363)) (node (lf 15637815465) (lf 1144046255204073479) (lf 15637815465) (lf 15637815465)) (node (lf 8707800064226900869260) (lf 9371972912422530613306) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13355938164704931299370) (lf 127558583386172) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 9887797121270329483268) (lf 981879285827190828) (lf 990910678028714046) (lf 9887797121270329483268)) (node (lf 3557187619) (lf 8486511174787770613804) (lf 3557187619) (lf 3557187619)) (node (lf 1761367) (lf 1035947769116541018) (lf 1761367) (lf 1761367)) (node (lf 8892402629997261095088) (lf 936825693676208140) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3825410071) (lf 112159246352438) (lf 3825410071) (lf 3825410071)) (node (lf 11584825526706189451290) (lf 125352379449390) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123160135155916) (lf 1022408384810631188) (lf 123160135155916) (lf 123160135155916)) (node (lf 17114587327) (lf 7010438369321756573716) (lf 17114587327) (lf 17114587327))) (node (node (lf 1843361) (lf 1035945570965700694) (lf 1843361) (lf 1843361)) (node (lf 12027736550504451858438) (lf 1144016568389681206) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 130307766132901) (lf 1022413883442593828) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195187) (lf 999920073622405142) (lf 3195187) (lf 3195187)))) (node (node (node (lf 122887) (lf 3539307) (lf 792724797909237798) (lf 122887)) (node (lf 33538393350157) (lf 7527082324569524437036) (lf 33538393350157) (lf 33538393350157)) (node (lf 1071971074081079438) (lf 8486484170782192386124) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1941613) (lf 1022431477910601798) (lf 1941613) (lf 1941613))) (node (node (lf 5435957263) (lf 102258474074117) (lf 5435957263) (lf 5435957263)) (node (lf 33538930286629) (lf 963869282075574318) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804250415255) (lf 1035953266674679908) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023603) (lf 990874390923231246) (lf 2023603) (lf 2023603))) (node (node (lf 14563942553) (lf 131950455947318) (lf 14563942553) (lf 14563942553)) (node (lf 69823216705591) (lf 7527109350565335220276) (lf 69823216705591) (lf 69823216705591)) (node (lf 14967070935) (lf 1130491477466808342) (lf 14967070935) (lf 14967070935)) (node (lf 3383707) (lf 936831191234068502) (lf 3383707) (lf 3383707))) (node (node (lf 55528894341157) (lf 1035947769988956250) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973352521) (lf 1008926169741606966) (lf 5973352521) (lf 5973352521)) (node (lf 135805324288199) (lf 1022421580158320678) (lf 135805324288199) (lf 135805324288199)) (node (lf 3195197) (lf 855775192826560538) (lf 3195197) (lf 3195197)))) (node (node (node (lf 598057) (lf 3424633) (lf 8560118009296671146032) (lf 598057)) (node (lf 8707655931444491223180) (lf 1080958476085542956) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16174948557) (lf 1080976068808933452) (lf 16174948557) (lf 16174948557)) (node (lf 1957999) (lf 1022439175700070488) (lf 1957999) (lf 1957999))) (node (node (lf 14027202705) (lf 139646903238702) (lf 14027202705) (lf 14027202705)) (node (lf 1098979476296204436) (lf 981886979388424238) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 66526963769431) (lf 1022408384273760268) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800631) (lf 7010483402019495477262) (lf 8523800631) (lf 8523800631))) (node (node (lf 14765162636) (lf 1035930175722176517) (lf 14765162636) (lf 14765162636)) (node (lf 12416589985) (lf 8265105214304626065460) (lf 12416589985) (lf 12416589985)) (node (lf 123710025212065) (lf 124806381305882) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293461) (lf 8560009908611962896406) (lf 3293461) (lf 3293461))) (node (node (lf 30239724216359) (lf 1080987064797626464) (lf 30239724216359) (lf 30239724216359)) (node (lf 6107537483) (lf 1144040757645852726) (lf 6107537483) (lf 6107537483)) (node (lf 66527500754985) (lf 1022439173015715888) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260753) (lf 120960775290906) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 286739) (lf 3490139) (lf 7305766425083811184672) (lf 286739)) (node (lf 7046766629) (lf 1080990363332509798) (lf 7046766629) (lf 7046766629)) (node (lf 12249124496039062568972) (lf 8486484160886587736122) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1080992019110232232) (lf 114355853721660) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5033271307) (lf 139647037456389) (lf 8191210153817619808312) (lf 5033271307)) (node (lf 91882494582086001678942224) (lf 8412679162496524402732) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14698569923) (lf 9372026971011221946454) (lf 14698569923) (lf 14698569923)) (node (lf 16175194321) (lf 720652910220017676) (lf 16175194321) (lf 16175194321))) (node (node (lf 5838659603) (lf 1080962875541815348) (lf 5838659603) (lf 5838659603)) (node (lf 11511308765289750364184) (lf 1026940568519524398) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 12765570287405265141786) (lf 1022418280012775438) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3113020) (lf 7969849201842958352398) (lf 3113020) (lf 3113020))) (node (node (lf 6375858199) (lf 1080976068271767559) (lf 6375858199) (lf 6375858199)) (node (lf 125907840311491) (lf 1035926878395613236) (lf 125907840311491) (lf 125907840311491)) (node (lf 811075) (lf 1022425977802244128) (lf 811075) (lf 811075)) (node (lf 3309863) (lf 7674701301061115166742) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597587) (lf 3424615) (lf 792723698397610020) (lf 1597587)) (node (lf 3959791659) (lf 139646433427463) (lf 3959791659) (lf 3959791659)) (node (lf 14027415695) (lf 1080966173204283450) (lf 14027415695) (lf 14027415695)) (node (lf 1941707) (lf 972881979761164350) (lf 1941707) (lf 1941707))) (node (node (lf 13758505101) (lf 1026915282100977708) (lf 990910678431367236) (lf 13758505101)) (node (lf 3959840803) (lf 8486529189186280128556) (lf 3959840803) (lf 3959840803)) (node (lf 48934106488855) (lf 1144034160576233562) (lf 48934106488855) (lf 48934106488855)) (node (lf 811091) (lf 7969660050658608447502) (lf 811091) (lf 811091))) (node (node (lf 5972893717) (lf 119855827861558) (lf 5972893717) (lf 5972893717)) (node (lf 137451705688242) (lf 1144046255204073518) (lf 137451705688242) (lf 137451705688242)) (node (lf 6510338139) (lf 124804502355988) (lf 6510338139) (lf 6510338139)) (node (lf 2089201) (lf 8191075026037589147668) (lf 2089201) (lf 2089201))) (node (node (lf 3422855203) (lf 117655797940229) (lf 3422855203) (lf 3422855203)) (node (lf 15503777987) (lf 1026932871938015286) (lf 15503777987) (lf 15503777987)) (node (lf 134705543946405) (lf 1022421580024102948) (lf 134705543946405) (lf 134705543946405)) (node (lf 3473719) (lf 87964957016090) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1171591) (lf 3441009) (lf 8560118003799113007142) (lf 1171591)) (node (lf 90673421184014633310388236) (lf 8412526040109193527340) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1712209) (lf 8412724216084984234060) (lf 1712209) (lf 1712209)) (node (lf 7584194605) (lf 972891875365814352) (lf 7584194605) (lf 7584194605))) (node (node (lf 3288604689) (lf 117656670355502) (lf 3288604689) (lf 3288604689)) (node (lf 11363464596172608782372) (lf 1144013269854748718) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 122609976533143) (lf 1144039658134372452) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859795) (lf 747675606019424270) (lf 1859795) (lf 1859795))) (node (node (lf 6107127819) (lf 139646903238710) (lf 6107127819) (lf 6107127819)) (node (lf 4228309039) (lf 8412553066105004310580) (lf 4228309039) (lf 4228309039)) (node (lf 1144037465621479638) (lf 1022431474689376278) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3260681) (lf 1044917583901573142) (lf 3260681) (lf 3260681))) (node (node (lf 99517145063587) (lf 1080983764853276679) (lf 99517145063587) (lf 99517145063587)) (node (lf 14027399367) (lf 119854821228598) (lf 14027399367) (lf 14027399367)) (node (lf 9076870068535266394310) (lf 1022435873809694758) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3547567) (lf 855785088431357978) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384583) (lf 3375485) (lf 936845484885508144) (lf 1384583)) (node (lf 26941189349415) (lf 7896044227642150830124) (lf 26941189349415) (lf 26941189349415)) (node (lf 15101206673) (lf 8412697199984778100822) (lf 15101206673) (lf 15101206673)) (node (lf 8523735143) (lf 124809469722718) (lf 8523735143) (lf 8523735143))) (node (node (lf 1812111379) (lf 837768495663366196) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930791) (lf 1080966172666970158) (lf 34638441930791) (lf 34638441930791)) (node (lf 8120901705) (lf 124803965485068) (lf 8120901705) (lf 8120901705)) (node (lf 17114783975) (lf 7969714093854136991758) (lf 17114783975) (lf 17114783975))) (node (node (lf 4228128795) (lf 1080966172666970119) (lf 4228128795) (lf 4228128795)) (node (lf 104465954111648) (lf 9371909858729212428340) (lf 104465954111648) (lf 104465954111648)) (node (lf 15101321425) (lf 124807723647002) (lf 15101321425) (lf 15101321425)) (node (lf 3277079) (lf 7010510428015306260502) (lf 3277079) (lf 3277079))) (node (node (lf 56628540203047) (lf 123153356161031) (lf 56628540203047) (lf 56628540203047)) (node (lf 1679563) (lf 7896125300132025040954) (lf 1679563) (lf 1679563)) (node (lf 66527500738633) (lf 882806688678707256) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424597) (lf 738678303845810208) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 8191210140623480274976) (lf 1138821)) (node (lf 11342766245) (lf 1144040758115811430) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301381) (lf 8412724206189379584058) (lf 121510062301381) (lf 121510062301381)) (node (lf 893003) (lf 124809065988156) (lf 893003) (lf 893003))) (node (node (lf 13624254603) (lf 94561624227845) (lf 999903577189630012) (lf 13624254603)) (node (lf 11879686289) (lf 9371909854331165917228) (lf 11879686289) (lf 11879686289)) (node (lf 5973368853) (lf 8855446081551400173658) (lf 5973368853) (lf 5973368853)) (node (lf 132507057856689) (lf 7969732107153134878732) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 118207768879251) (lf 1144013270325116980) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416622745) (lf 1144034160575987758) (lf 12416622745) (lf 12416622745)) (node (lf 1126021967399051474) (lf 1022425976594284558) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1720444884563640382) (lf 990906276760911886) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10551960982613441822734) (lf 1144026463994478597) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 1026932878448541828) (lf 1144013269855305780) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859779) (lf 1130522264463933472) (lf 1859779) (lf 1859779)) (node (lf 3359023) (lf 8560145016600784257046) (lf 3359023) (lf 3359023)))) (node (node (node (lf 172037) (lf 3211625) (lf 8560081973902582349860) (lf 172037)) (node (lf 11611234443) (lf 837764092583591980) (lf 11611234443) (lf 11611234443)) (node (lf 14966988943) (lf 8265105227498765598796) (lf 14966988943) (lf 14966988943)) (node (lf 1958091) (lf 1130525565012131902) (lf 1958091) (lf 1958091))) (node (node (lf 3154255887) (lf 1080958476085460999) (lf 999920078051590232) (lf 3154255887)) (node (lf 12148170915) (lf 8855473077860397006892) (lf 12148170915) (lf 12148170915)) (node (lf 103367511405016791359471638) (lf 9371972933313251541088) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023669) (lf 6124994650483552600078) (lf 2023669) (lf 2023669))) (node (node (lf 10268893333) (lf 125353251864630) (lf 10268893333) (lf 10268893333)) (node (lf 33539064504365) (lf 963869282075590708) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364451415) (lf 1022435872601735188) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162371) (lf 972858889278554132) (lf 3162371) (lf 3162371))) (node (node (lf 12013838499) (lf 1144031961552699397) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 1144026463994478646) (lf 1646665) (lf 1646665)) (node (lf 9003056068993060733092) (lf 1022435873675477028) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277113) (lf 972865486348091418) (lf 3277113) (lf 3277113)))) (node (node (node (lf 57349) (lf 3391859) (lf 120957419618342) (lf 57349)) (node (lf 97318390292621) (lf 9371756731943835041836) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843418129) (lf 9371954907919625748556) (lf 62127843418129) (lf 62127843418129)) (node (lf 893005) (lf 138003474939984) (lf 893005) (lf 893005))) (node (node (lf 10805715087) (lf 123154362794030) (lf 10805715087) (lf 10805715087)) (node (lf 101716973625493) (lf 119852807667758) (lf 101716973625493) (lf 101716973625493)) (node (lf 8191327264458147414166) (lf 1144046255204139120) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443547829) (lf 891790796242763790) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805747853) (lf 963872580610506757) (lf 10805747853) (lf 10805747853)) (node (lf 17114325179) (lf 9371783757939645825076) (lf 17114325179) (lf 17114325179)) (node (lf 53332689952801) (lf 120956346195990) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244301) (lf 720658407778156566) (lf 3244301) (lf 3244301))) (node (node (lf 125906229469349) (lf 1144034160575987717) (lf 125906229469349) (lf 125906229469349)) (node (lf 14564270277) (lf 1080987063388209206) (lf 14564270277) (lf 14564270277)) (node (lf 9076870067985174806694) (lf 1022418282294476848) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211591) (lf 118753161871386) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1384581) (lf 3473789) (lf 1044931877553012784) (lf 1384581)) (node (lf 25841409253391) (lf 8486340038001930223660) (lf 25841409253391) (lf 25841409253391)) (node (lf 132505178579089) (lf 8412724221582542372950) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114734831) (lf 6051171644292049518604) (lf 17114734831) (lf 17114734831))) (node (node (lf 10134659219) (lf 963869285229969460) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680279) (lf 981896874993221678) (lf 34638307680279) (lf 34638307680279)) (node (lf 123709622509721) (lf 1022435872064864268) (lf 123709622509721) (lf 123709622509721)) (node (lf 66528440295513) (lf 738668408241160206) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 6375612439) (lf 1144016568389681157) (lf 6375612439) (lf 6375612439)) (node (lf 13624713411) (lf 981883682867068980) (lf 13624713411) (lf 13624713411)) (node (lf 123709890961569) (lf 138003205521434) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211553) (lf 792716001816215574) (lf 3211553) (lf 3211553))) (node (node (lf 92370185240710) (lf 1035953267547095140) (lf 92370185240710) (lf 92370185240710)) (node (lf 1663171) (lf 8486421110491804434490) (lf 1663171) (lf 1663171)) (node (lf 108807751456828358694338600) (lf 1022435875017654328) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408215) (lf 792721499374354464) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 8191291205416773091360) (lf 1138823)) (node (lf 11879653541) (lf 131950321795184) (lf 11879653541) (lf 11879653541)) (node (lf 121509793800333) (lf 9371954898024021098554) (lf 121509793800333) (lf 121509793800333)) (node (lf 909355) (lf 122052435230780) (lf 909355) (lf 909355))) (node (node (lf 1155085) (lf 837764092583575559) (lf 999917870841004092) (lf 1155085)) (node (lf 1080961228892078224) (lf 8855419034664868462636) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 186922882973716) (lf 8855464095949909688410) (lf 186922882973716) (lf 186922882973716)) (node (lf 16175145169) (lf 7010555458514021908492) (lf 16175145169) (lf 16175145169))) (node (node (lf 117657878806662) (lf 102263641554998) (lf 117657878806662) (lf 117657878806662)) (node (lf 33539064487963) (lf 123153356161070) (lf 33539064487963) (lf 33539064487963)) (node (lf 123709890977997) (lf 124809334865934) (lf 123709890977997) (lf 123709890977997)) (node (lf 17114783967) (lf 8560262105793049591822) (lf 17114783967) (lf 17114783967))) (node (node (lf 1297089471455625232) (lf 981902375437156438) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 56630687883331) (lf 1026922976333217846) (lf 56630687883331) (lf 56630687883331)) (node (lf 13134568226422340206660) (lf 1022439171941974048) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3522863) (lf 8191291199919214952470) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1220741) (lf 3342697) (lf 855774093315112996) (lf 1220741)) (node (lf 1417261) (lf 1026915279751725100) (lf 1417261) (lf 1417261)) (node (lf 14966907023) (lf 963882478497087564) (lf 14966907023) (lf 14966907023)) (node (lf 2056395) (lf 1022435875822960708) (lf 2056395) (lf 2056395))) (node (node (lf 1187857) (lf 1144008872278605868) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 9372026947921477763116) (lf 1482805) (lf 1482805)) (node (lf 122610110881991) (lf 1080987063925211232) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007219) (lf 7231799294908138962958) (lf 2007219) (lf 2007219))) (node (node (lf 10805780629) (lf 126452897726518) (lf 10805780629) (lf 10805780629)) (node (lf 1423171021246464044) (lf 1035926877187260468) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 123710025195735) (lf 1044959918052671508) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293443) (lf 828744798566563862) (lf 3293443) (lf 3293443))) (node (node (lf 8338730055520019054755) (lf 1008926172224684122) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047028807) (lf 1035945568885194806) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563847118798918) (lf 1022413883576811558) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440955) (lf 90163980304410) (lf 3440955) (lf 3440955)))) (node (node (node (lf 335889) (lf 3539315) (lf 990906278371524646) (lf 335889)) (node (lf 130304007577741) (lf 981879282806997036) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396716465226405969936) (lf 9371972922318135263308) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175177901) (lf 120960775381080) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879456909) (lf 131950321729582) (lf 11879456909) (lf 11879456909)) (node (lf 1098979476296319140) (lf 8053506094) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076798001593970114710) (lf 1022399588180606988) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 999877188910268430) (lf 8121147479) (lf 8121147479))) (node (node (lf 10738630796) (lf 1008908580172857402) (lf 10738630796) (lf 10738630796)) (node (lf 1564857) (lf 8855355988668131672116) (lf 1564857) (lf 1564857)) (node (lf 1585320401457250336) (lf 1044959918186889238) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178773) (lf 7674566193072293806102) (lf 3178773) (lf 3178773))) (node (node (lf 8412526037914533249156) (lf 1026943869269082208) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638143177) (lf 1080989262411497526) (lf 15638143177) (lf 15638143177)) (node (lf 57731273498697) (lf 1022424879364341808) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457357) (lf 120959030247450) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1646737) (lf 3383707) (lf 7969930285327948841008) (lf 1646737)) (node (lf 91277957943850287122169870) (lf 8043699245025388494892) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 745555) (lf 9371954913417183887446) (lf 745555) (lf 745555)) (node (lf 2089199) (lf 8190993956846249820172) (lf 2089199) (lf 2089199))) (node (node (lf 1220629) (lf 981883683873701940) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 1144026463994478638) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311374549144) (lf 1044959917515800588) (lf 119311374549144) (lf 119311374549144)) (node (lf 1693419988264353848) (lf 7010555459613533536270) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1812127759) (lf 963882479369502796) (lf 1812127759) (lf 1812127759)) (node (lf 1613893) (lf 8855446060660679245876) (lf 1613893) (lf 1613893)) (node (lf 15101272273) (lf 1022407286104293408) (lf 15101272273) (lf 15101272273)) (node (lf 3178789) (lf 8191147084731138834454) (lf 3178789) (lf 3178789))) (node (node (lf 126455045701766) (lf 1080989262411497479) (lf 126455045701766) (lf 126455045701766)) (node (lf 14698504331) (lf 8043744288718243676218) (lf 14698504331) (lf 14698504331)) (node (lf 128108608659657) (lf 1044959920468590648) (lf 128108608659657) (lf 128108608659657)) (node (lf 3227993) (lf 990888685782564896) (lf 3227993) (lf 3227993)))))))
set_option maxRecDepth 524288 in
private def p33333 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x122c2468032a43b18f431d809d22b54266823906105e63dda82bd0990b7a415a90dc66f0b8144c68988282a43319540e3824ca42f015426b52158ce21b8c38e52138cf248461f78448a41f3ee47b1817f1de148362c686710dd64832905c34b241548360f785c0a41719cc43e479b8f3609f2904c1ef20a1481e328870ca40b0a6411a82668f5b044c43487ad05f940a681c8f6905e640a23c9c8530f25436e11890daa2670794142827c90fb1c34899887c8f7714dc38a47478e8e1eea901c23106860c82900c29904d947fe01f804121e91f063ce87c0a3fb071c6d651fb840637528f6d1ed00d147e603491ed014d47de33a85d0904f214c41351f58cde16fa3a6c8610e9a01a28ead1d500d147ce412886910e9215e09d80868ed721ac3b5476190e6215c35a475590da1d82266c755099a0a4a8f8c33914e547be52b833914f547b68ef874a8fff1ffc43091eb8ef2067a8f4c13d0231479e44191e590d21eb242cc86910b21ad28f1c8610ffd1d76435875ca3c320c43e047e38fc6477e4368754a3bb051c0718086a3b70cec19c8892a3b3039404349e186fe12724efc9df13c2021a8ead1d50e99475e3ff91d590c21f923c1c8610f05474e5048a0d010d474606d8086a39f052404351cd853a0a6c04351cb824e04d425a51c9a2fa43223e2c3250f8a143a89bc3f9226d471e8d0851b0c8a12442478237046600ca8e2c2bd0576458a8e1c2a902a243bc28487c58f8a1f3c40850fb868e45fa403c55f21f6201a8cfc6ed233d1fe643487f8a383039c04351bf8f9e1f128dec7af1063214c418513b868e44ea8ddc2a9068a0c8243ec87d0f761c5c8dcc6ad064146de372853d0e2946d629990f2a367205c2ae51b18dda440a8d7d10110dd46b6154862f0c5a18a419083410a3a1b1439551ab890a14228d4c3e72349469e242852b0a0d46960a8852f0a15468e371866f0e29468631d86cf0a35467e0898300a2bb20748ae519d88ce111a8cdc3ef084546661ec8086a32f07bc14151958e1242ec19990bd05760af48b3477190d61dc23a7c74f00d142ee3848643047208ec85d51938ef21ed643087b48f73204c3dc5191890a12d28b2c66b0e2921164228626a1e31c2436982bb057a459428e43358e12145c369833490e31c2487847418e8221c28c7c65722911d1e3a3886f0e1946361f390c8a3171cc45cb5177a2ee1fe28c3c665230d462611a9187816209a28a3d147100d461643f8806a2bb142c284861d22b943de38483ff21ee460e384823b0665446e33c911aa30343948bfc6e70e31207643e88810e8e1d04437880922fd1d0e3a1881ca25b01a48968312a2ff142c8bec6170e1513f627184b489f30c0c142836e89bb13e404184fc89af137436284d6a2f719cc37383510e2d45e633c8644a2ef21a4441517587f60fdc01951738e1645348b751718766113422180db017945be371866f0e2d17162c685c4a2db165433e83b30de6175a8a9c3ef22a545ae10e82170b6507e62ca859903f1210e421871490831d1c4208626901f1d0c407516990e620228b3c3ff22cb0ff4019516387ea0fc401950f98e2a43e440451618bb617028afc82f110545763558714a2b7165c2cc80328fbf214c3ef51598d12455e438887310994556862884a8f2f193c8a286890f2e21fc42551538cca446a8a8c66b0e2d06ee0dd81fea29f164c331911aa29b44cc43e514b8e2e452643e91478e8e1e7e437870a8e8b1d143cf479b8f3620be434882ea28b08b4144827ca2871c74898827ca283189c4068853108944fe14c8264a27b02c4135513b85520c8289cc23105520ca289bc4890a2944d6403913390fe21ba3cec8530f3944c63ce8853110944be07b8108a25b1edc3a7c8490e9d0b9e02082170366077a16ec2dd0d7e0b9a196c2b5065944ae36386d309a944a601f8141010d449e36b82e0a24b06cc0ee512385c20b7436b82230c194486029823303f1447e10c821704c910ee21d911d076a10c41ba8422a23b0f341e78422a2371c2411a8644a23319f41f78644a22f014c10d8086a22b084418644cd90da1e82264c4cd09921b52889c69f08f1444602a83d3010d443e1ee869f0c1d1e064368780a217085c885510d86ba0d9c834510b80a606cc0fd47d590d61f52388c7bb0f861d1c3a1886f101e142c30b8710a21308d419951078dce0d4c38e510587ba021a881d1030e2221bc3a387bb10aa0c8431186b4a207185430c86b50642216443487bea20321fc3dd50ff85521b9c19490dd0e2d43f6876855aa1f721fc40a50f98e82220287bc6d30a391826304851ca1a71c2486950f5856a0b92879c4e30ab543c61fc85188b63164c2d850cd8e0e4332877c151065143b686288148327044c0c950eb871e00ca874c7070912151c1fc8514a1cf1c1c244854707f21472871c65921c5439643e874710de430a871c33d0e19438644090df8e36184c38650dd91021ef643987bca1b70a9419050d98e120cb286bc80710121d1c3a0886f1102435638586130e29434e11a8330a19f054411890cf0a1143462a88734a19f1acc19450cd87f2122428e50cb8ce608b438b88438c4e22044398842a19311fc28350c782a20c92862c87f10f9430e32c870aa18311fc28450bf8dce0d4c38c50bd8a361b4c19950bb8a36182624784910065181e30380850c11) (ReplayFast.packedGroup 6 0x1fbc5f484ed0aba156c0cd819d08a2250484f90cd09b925064a38941128a250c87b8ba306720cec5a08a672556127425286ab09061bec37f8101042a4ab63aa8748a5570dfc1c38bdf2553076433185b8a1ef0d5c87b90f1065d4a9e03d8502a5132f34951928325114a96916913523194a8e23f873117d22fac36d853b21ad4a265eb852f247e219423f873517d213b4944850902a219fc5d192a186ae1cac94ac6c7065d4a0e94a854125054a7e1f99276a52308d486c5283a52a152c5f58bd70a52151c5e086e508fa138c94083f924f6156c227929110ea21bc3fc90c5250612d2948d22d0e162ecc32c852325214a761f985230a354a6e15a86d4a52b2f3494a929a85871fbc4098859093e0b0c37f529b8e6a14a45e6923f10ca205c5eb8941128a2fa42a68bc10dbe48ac273855d2533156c37f86fb0336067494bc3c9042a47568ea845ea52b1cc45f58be90a52150c5e0848525271b6c86b5291a4ee299a947c7410e154a36328870aa44f12d49138508a51708d419652899016203c3f78879093a127c385870f06fe191c328865917be299c2d885b90bb2076438182c916814a1e23f90d6a3f30fcc8fc52858766110a941c1750e314a0637284e324ff49ec2ae527d86f20e4293bc665016210a286bd23f21ae141c4409276a4f7205c40a8741218a435293cd0c50a0e49de30e8714a4eb0e1c329847d093a1fc43f588270fea167c25992738bb20e6c2e752718b9e17543149269a2d649a40fb526f8bb2138437d526da29a1c32935c7f310f149a60d985b28f4f1fec3d35267843a07da932c8790e15498e8b48506a4c31f34034525f8132111a92ec6fb24b720ac4315259901e1e9a8e3c387238d495e3a08864a4ab04ec08c52538bba1bf2928c2290c1d493e27191b3a47e46ca926c4ed247e219437f524b8f4a1d2a924c74b0f4a0a42884c6532211471e8e3918ca48f076416f5245910245a48c65243a26a1c32920c6590e1948fe8b48741239148f61c3923b89c648e623e849ca46f04543b5873ca46b11941f78442a4670f9c8d35231893a48be3f98828a45b195c38551f587f247d2915c657228e4812914c4ed0ab5486e3a1855aa40b1214900c3e70a0d47e628f8514a3eb148428a4297844e182a14ac297052a021a8e3c49d0fde202a8e1c3390e1a46bc86d51718cb245ca8b0c4ed0df545161f3850aa27b1d2c3d28292a273135c26a848d023144261c3859ea1ff139c37d50cf84620ca285ec2270c1d21fe05b8872888b18dc22248738e6e1cf2436c4e50df521ae33e917090d300d48fc48678e0e471a430c7092211217e1a490ce90bb08bc9144099809e026242dc34523851e5e14487968c131c1c304443b80aa10ea42ac7092179214e1a390fe90a3163490d48498b1a47d2423c65f2401211632f9204907f19b48a2483b8cca44f241cc3432271170e2c685c28b3f162c2cf4101806e04022dfc58d0b7d072e01c81ca839b00e40e641c9807207221c4c03b0711029601a80a4814300d405040a3806a028a053c035014d045602481148177011c05d41f3809607ca0fac04b03e907c602581f0874701341d143a5809a0e921d0c04d07410e9e02683a68b8316342e047ed90e61fb2411c87310451d4e43f8752905721fc41547f590fe1fd200ac84900291e1642487848eb321243ac481f909220ea3f3c8490fcd1f6642487d88e77218439d47d190c220e23e7c8610fa11d8e43087628f631f3c3d847958f9e1e523bac7cf0ee91fee40f87fa8fe7207c3f947e1903e1f823b9c81f0ee520f64298844904b214c42841b190d206c2409c86910cd1eae43487aa8fdf21a43f747d390d220923e6c7cd0fa520263e6883e900b1f3440247e98f9a1fa23eec7cd0fb91f2e409883c8f8f204c3e547a590261e923c7c8130f1d1e1e40987868ea321b43a8473990da1ce23d4c86d0f8d1cde43587368f1721ac3c546b590be1ad23d3c85d0d691df642d86b48ea7215435a4627908e189a159c7a905651d463d382b283631df40d840698ea601a23a5c75100d11d263a580688e7b1d2403440158e7a005239fc73f00291cee39d80148e731ce400a471d8cd216348b043258a760d340a883230d660c9431286ad0c3e1c7444088731012143a2d0c58b0b41168e2c585a2a3d301448f451f78b2a47da909c467242546263329188a26f1c1c89b41bb80a606ea8b5c59322d544be01f912e865b1c241965125842e4492887c229221d07de02981f683f7014c0fd41ff80a607fa1dac05507691cae382872a83fb014c0fe41dd8082077228cc7070a31145e38385168a3b1c1c28e45158e0e145228dc7070a3506fe2cc81be86fb165c1be45d78b2a175a08dc0510235047e028811e823b014408e40bd809e02f2059c03d0165042601f81088233014408c45b38b2616ca2dbc5930b6d17562ca85d48ba716542e945d18b2a17422e7c5950b9d076e02081da83c701040f141df8082077a0f0c04103c10e4e02183928723010c1c8439780860e5a1cac04307290e660218398865f1c2419743318e120cc2199c709066516d62c985b48b73164c2dc51a18e0e46820fcc05303f148a619d81510e22431a913c16b0ab948961aa853d24291cde39b8014813302f404c809b0c89488e03481010eaa1d2a1bdc3b50b2e0dec36a52218c7a08ec11c86d5243f)) (q (ReplayFast.packedGroup 6 0x21329b7d36f11054f562f4859ea7a70ae408282e0a7a3041c14a53cf86721c32876d0ed0e294f36244929ca5c3198c97053cba1a232e23d8d20d03de20cc3d88300a79344641da53c781f603e436a442d805a43da212c42d0c5e1092008c01107114f1615d823906654f0e080830d0f721d9a0f9c5bd03e54f0633185b2a77f00d4066873c8b8f169420c83928987171c26183b4a77b18c43218428a777051406b919888971b5c2dc4445888a112a7cdc04d00923e6a3d2c67b0e550a3e3a587a5051d4e7e9cf877ea773020428053b781ce11e29dac41d08f14ece291929ea76313b42718a94a75f176c64551598c9645629d6c3bf0e994eae317864304c94ea618a836ea74f04dc07b8118a74b04bc07684af02294e8e1f78428a74315fc23c477d90621df29cfc78b03e54dd606a9374a73b16b41ca539b8b56077a9ccc101001602829cbd38503914e562bf8502a7271e0c9c8c75701414e3e20b8390a71b0dd41c8538b89964e2607d811ea70f1e2c3bf53858f0e1d9a9c1c2f3035607d205dc08b017516a62d48394a7031aa4358937f8e2e4374190537d843e077a8acd1590e154dee8ba934aa6f308840ee52c58a5a4b129bbc1ab039a07d42cd85bb0c1946660219198a6eb024c059537387de4dc62929276a6df204c37e536d8dbe139c29584b2a6d7427c84d855720154da63098716a6cf1d4c4314e13a3e6167a230ce230aa6384a22dc45b00c211829b2c3c71cb94d8e7248dcf0b7a39aa9b0c74b0f9617ea9afd2570e1d4d76371916f22be21229adc6c70da613629acc0fd00654d5e2928422a6ab204c4415353835607229a1c25b03b94bbe69f82cd1b792a163288659151d272e4e5852308a24bbc1a986e7217e22043a09343150a4c2491682a30c2a30f423e8760a687151c4e54a85950a1c2a977c9cb25de148c634865708a214842a39343251e1fda9a8c39b09714d3e23e849ea69b04e408e534b8cfa19129a4c17f1dcd4d1e15192d6a5df152c97753458e86157299bc4e3266e13f29a1ccc12576323a9a0c47d25d94cfe271855ca67b194c98747598eb21d9299dc3e7081d4ce636d87188fc7033423187e301494cde2ae87f510294cd6355861d0a0d4cce15182fca6634c848ae532f8db64c22990c811101e46fc4439320a28719cc8a1532d8cfa1bcc1d985cea6570f7c3085329838e1682993c2a310b14c960a890c0a6470d5438c5321869a1c6c38c861f0d5a0ca298dc35526354c7e23f9292a63b0ce486d531b8ce61c6a98cc6dd10b14c5e1a4823121dd4c560b59190a627054419352dd8cae4b72988c6510cb22ac2987c3870b452d7e0ec82e4950b195c5af82b50cae19644308a84a61b45d4322530b8cae4c22923c6d7248d4c26385914d0e314c1e020803f05b948869108332a60b1bcc36a530388ca4c061f792858cfa4a1297fc6d70b614bf63108506a5f7176490652f9812600ca97bc6eb0dc2334297ad1bf10f61c2a4e5c56513954bce33792d71106441a978c6e70dc2335a977c54513954bb608992eb89ca12d295cc2a925714ba6272849ca5cf13948c852e5826e0462971c2b506654b860ec85b29397272c39a52dfa1a60d8c8c452dd8cb22a1296dd15f241946f68de82faa5b30a0c0bf8300a5af16343758858a5a30ad419752c5903a1c62961c23b06614b062ec85d0a5670d141548151065218948d249cb8a4e1c9c39184512566325c65584ed13954ad6117833b2375273e40986fe93971b844e589cf08024b0460892b513a22734387870b06760ce43238651153e2dd464f80b10dae07642dc826b04da0e3c119823706d200cc15c82dea5831b844e589cf08024b0438592b590ea21e44098743256a1bfa960c9d1139a194432c8c9f153e08d48a791c521b14ace22892c125662cb4370925988fe05441549258a58311442a684dd25861b8496092c508a211fc96686e1247e49342768817060a0c242ae92d10a124b560b5816f1f214b4e30a870aa5a3202c40787ef10f2127c387870b0c2a196442c833f055a4b3e3e4876302014b063708c7b247e044c27292c0a59b047c07c832ea58732fc64681130dda138c96152cb8ea621ba964c2a9233d4b1e04280810a054b1660284ed02264b0e91f92c18fee464282dc1ff20b54afe370924c8f4f1e9c25a52bd8346021a95dc1130dda13f623e84fca5730a8c5a952b78226464292cc85b0a12188c92c52b5860e0c24914855d0df606741e491d4a56708c423f885aa563190c13452af82261bb42719190a547044c3769190a5131c441915283827a047289bc21b03f92f3633f872a976701ec23c4945856a0b82228c94508a21af49418ba387f214724a2cbcd254611445e6873517ae1afc29792a5176648fc40b847f17d213b42ae8199128a21bc8c2850902a22e8c736c357065d251623f91c90e16202c32c87ef14ce127c05880ff02bd25061b1872a88a34a0c9448451128a1cc45f58e6d0a7a2502736d2830e622fac89b92831cda2f0423e86e517d2139485b8583204a4abc38c90ad11060d7c3f782c310b2127c5a082a101fe0b82957c16f1fd54aae7d181731e3943de09c8118928b1144944928317ae25145f484ed219b42dc89b84dc928b14cc4a0d1371781114694485210e6a2f5c944928308a214cc8668bc088a32f5c2918bb3245a21e43a188751026) (ReplayFast.packedGroup 6 0x4e72a8ec02f2a37126ca81551989363cca3b7c1150ede1f641d0540782d63f22033c06720c208041039407208d545e0a394ccaa2b16b4306551382ee3fda033c0671eee0dac7fb817506be41a2a88c1490631543e2e581faaa1b542c21f94f8aa1705dc83a550986e60e82a83c41f29d63a72a82c3d90729540e9ce906aaa030f4c1da45ab82920f7c27f40678402019c830813b0b555396010801907aa4762033c0f71e6600bc1068215205e41dc9ce906b00ce50e609e94fa80cf085483b802f041a40bc9ce906b01ee3ccc03394fa8b931f541d284a70239019e017820d205e085483b939d20d60f7c27f8201094e019c83085aba9ca0c62033c0f71e66019c031820101d600b46ed8ddd040e083410a9047205e41dc0fd85cb0b9216ec83693c706e616ac1d282bf28721f5aa72c13b29ca03ec6ed8ddd2a02411c101902f05a61bcc08e55018402501aa7dc49b20e15396100802d29ca41dc10494faa9cb03dc79982011bb63774a7293c70dae540430654e581ee3ccc7e480f90402008400c86b705c204eca80808729ca068c7fb54e5827605c4a7284d120e954061ef83d920e253fe24d906aa9fb03ec01693c705a64e6aa7dc1fb208d53e677e94f782da3f22a7ac49b072241aaa79c375079a0e42a78c3d709f553be0ac9072a9db033420380a2a9d7023405154e98de215345e654e787760e82a72c16b023a3ddaa71c4371df953863bb819ea9bf03dc08d54dd84464442a6dc3db0b0214029d6c04d27590b6600c8021010d0b4e16c82d30da94e668ef9398a9b30ddc1c954d78ec220b42e254d5883e0e42889c3dd0af2444a16dc2290c190b5608482d505b61b5204bc67d0ba1025604a80970c89534e1ed813d098213eaa68c5ad07254e761ec939ca99f0dcc2de83a2814b022c20380a4a99b00f406e8086a99710bc21c8644a7430f6c9d0443d887a1104322441381c2104c04b80b2a99303bc1658100a98f091405245ab8b560b9aa62c04b29871d2c3dc830ca98307eca5fc029017952f610181ab039900063ec874f00020e82882c0e72209208e2d08823105952ee67a855919ed38ae71885591c5552e673585551ce952de6ba85591ae152ae31e94aaa96b37d4a59c5591bed52c6a478da91bda0b3469554af81863462a56c3b7291a3972a55c26b26fa09a2a54c6851b21529e691812f1b29529620380cd014d528e164812d020152262ca9489070e319ca50c5db18c552262f485dd070e31825c4c5930b2a2e145c485e1170d521e07e915a9cbb521c72283c11cb947eea4491fb1b79527e16693528d431a843034d37826604ac69b549d8c7a16542cc911fa23e07eaa4dc0d52933024c05e5497808200f413554958e9e1be43db8312a9270324a48c08d01414df62c9859926f951be0a18502a75f164c2ca8c8d275e3212a36c5930b2a1be4a374b8fa8da2e3aa47d48f1a5e0b1c692548f85920b2c6d6548d8af24ed2a45ce110ab2385aa44c20f04123692a43c3c9078a38f2a42c0c901a233d2a41c74d0e921d5c9ccc7552731520620f8396a8ff51cc64285e1190551f6319863b08850b5e16b944ca8f739742ac8e6aa8f3012c0238d0aa8ef51dc6f482051ba951de10982091b7d51561e89454a8eb51d46ca8d9f0aa63642a3ad4751ca2155472c54758ab2155c7334d359a6e156469a54738b2616546408c8b0bd23222a38cd31093638a2a37cb8f171251b62ed8b92a8d72e1c2ee8b8ca89b164c2cc944ca8d351a465885e9197151a62ee85e11965519e2ce8d8ca8cb033c89e54638d861b3c26d843109b151866cd8e550ab23982a2fc6250a1951762c985990446077aa2dc52b235551662c985970729515e3e5874aa8ab16542cb84bf0769514e20b83d5072551461798d44a89f0f54070841b08f14ed607093b4a497492c146544d8442077aa25c88322dd512633586db0e2d4b8636b92e0a88f14dc2968c00a88b2ffc2988c0aa8871d2c3dc911483670b9c0d986630b61510609e943f898a0f4427f4a058df21674502543d86ea0e52a1dd3c70231134e1fc84488997132c26986d4a8731d540805437a78e047aa1ac21b03f544be09b912e836706cc0ed543384f2411a9b6c48526d950c60ef82e704461742a17c2bb04724362a16c5d724ce173aa15c5b9044616c2a14c661071e16e2a13c66504d50e2e32e84750716109aa12c523232943b627686db21da1572a11c69d0d261912a10c3f30a3e1462878c6d321e1507e321823904761822a0ec4850a1d506e3738716a8330fbc2339284a82f0fcc28a541589da46caa09c8630dfd435e372848521ad50469368714a81f1b4c28890bb21b1503636f84e728171c2c92b86faa8130ecc99693f909be175c8f4821d280f00b40fb54058a921caaa01c39b089e110aa00c13b02394ffe415886ea7fb21dc4128686a1e314741ff90f0a7f7122426a53f987661bcc26a47bb8dca1eea8f5c74d23d54fde2f086faa7eb17a437d51198b2a44629f9c88310261bea9f8c53f23f14fbe38b861f06414fb63d5881310b20b4424b86fea7d71bf4409884ea7d31be424e527da6aa1c5a414d27d07220dd426a440f881e1f8441441e38446078a9f3c3d907314f961518752a7c708bc19053e18bb20a1434453df836607da9eec4652335064e1a98192a7b71b1c16f53d983b2198c13253d79046))) (q (q (ReplayFast.packedGroup 6 0x41b46ed8ddd07820f1c83590710b52130c36a4065a9de00360068263027206948388f33093641ac032804d008e41b477e83cd01ae0b62032cf331f92098c0d2907104da029483b83cb00ca00dc033802f0e92477c2fd807f01ba53d474e840129d517ee79980eb004e3f2413181a520e241cc03280a520ee0f2c033826d006e1d3c3b28101057e1d248ef802d02b63a7404680a1047e076c81782cb20c244340c28497817a3bf2131c26d014a41dc0d2907100ca3ccc7fb849720de53fc2ac83cb006e019c13183cd20da15de02691ea84c741cc2ac8fc9079600bca7a826308023a7404680a30eb61fa422e449782be3ccc0d2907129fe3ccc01783d5083653d2136c00d034a41c4799802f093641ac839826d1fee0344064906f1d3a0f54131426d827253940ad826c88c7126c8359073079a53cc131841704db1dbc74e400d834a41c479994ff1eee029483b81a520e20f2c0328f3304da125c7fb83cb08c609b4024800d0bf5118e024803700ce0f5483780d10aed003683983cb006e019c01794f504c6100420b8e9d20de03242ac93bf275a1d3c3ea87570fca2004051846309ea00342f083a48bf741cc1e58049006e019c017906d079a53cc13184171d3a41bc06485778ab247aa136c049006e019c01784ad095e41d483683cd04da10c43a6906f0fca138ca7a840108b9125e2bb92bd20da0f347bb8049014a41dc0d2907107960194799803700ce00bc24b9061028a0b6405f80d70e923bf48ef9126892f41b41e683cb006e019c075802f1bb21be424b94f5072a166c2fd906f271f105c83945fb809203349df874b0ed61f2c08a85f70bf60bb417982f50cd2535a95ecf770092029483b81a520e20f2c0328f3300ce00bc95e93a50ed641cc0ad8e9d277e41bc1ea841729e94dde3ee8068a57b00b40fb8f77208e426417c910ca24f53d404591238802028a136c431087e41bc0638efc834b06947fb826d20da0f448938f77027a0b6489194f8a24f5434836512381aa057a136c1a51fee09b483783db22463ddc09e82d901b653e2891c1a51fee09b4837817729ee538c83a426d80ca029483b8f33006e019c0d28ff701a24eb43bc826d0b57501c7bb426d834a3fdc0688065033e04f42ab9075098204720d2c065014a41dc79980210032051c2d5906f034a41b495e83d704da41aa2bbd1271d3915b604694ec834b06947bb8147004200641e8808701ae3bf42b6818d20e915b61e88147097e15b427d41a5828e008400c857720da0f442628087034a13ea2bbcfc9014a41dc2d5906f028e0194799803700ce008400c802f04da41ac1eb94cd010e3a7405f808d275a1d5c0518401072109b60268fc9079200dc03391271d3a023406691ed29d9019605290771e6600b409080650256048c097812d1fee3ddc838906101f63f241368e9d011a448c835943f20da0dcc2bb906f0b570f6c2d55123805e376c6ee83d728724f1c1ca86d7063115de6ed8ddd080e53b43ab87cf0712166c2ce902f20e6077c2bb82d3098e1372136cf330256449c7fb40a59e66008489180a5025604bc7fb826d20e1029689180a5205e3ccc0108019271e41c41ef826d1fee4ddc04380d529f14dde1ef806701d600b409e814920c20b2c080875f0eca1e2c3c281f7208e42649bb538fa2463ccc017938ea7770f7433186950c214e3e24d906b20e60f64a6a51239d3a448c052902f1e6600dc03380eb004200bc9c79071025e126c835907307b20e44200841720de03341e3874f0e921d343b291df0fca040405182cb0116418477e93bb1fee156422e538f814a40bc799938f20e553ee9e39439898e13fa9c7c3df271e3ddc09e8fc909fe4e6c2608ff702e241d29c7c12307be00dc075939b1fee03249c78101059641840a49438a71f01241ef8067005e1d943a794392a4241b41dc83bb20d64e3c8375439a7363fdc28185632a154e6e2bb81470a0509b61ef951684c7126ca7a841f20d506a6131863104d9029679980a51eee06a47fb8139005e4e74835849b20e241cc1ef85770a05449e0ad9072a24700b489341a9805e540c79980a51eee008400c9123035241bc1ee9439010d449e026804b20da543c82341a9814a3ddc79980d1093641c409e83df0351448e799807f00f602fca7d81a99e6604ac0528f771bb637740d480f91e6600dc033802d288213fc83684a7098e01349e394fd0e7a4e6c89187d50b760e9a0d4c0a51eee0edca8e906d2a3e41ac1e183c120e241bc09e84c505b211bc27d40a5835241b4a8f906b014a0f0c83883c120de10c483a83d32a2616ae0a380e505b102960d4906d2a3e41ac1e98f330246012401b8067004200b4017951b0986548c03d80bf0e9a1d5c2d5950d1fee533407280d71d3a41bc77e80a5047e076c0ee82b9224d16ae0138021003200b46ed8ddd0b56487c1698318aa4700648889521828e54347fb551baa3e41aca7d8f3283533ccc01781a92a3641c23b7c0cd20dd06a6a8e876f1e660f7ca8f906b0352042c0108019005a02fc043814903ee42620d4c37307be048c024803700ce00b439e874d0faa1de4a9082d90a0615440d4819f1fed54860858149213207ec2dd83a2aa3b0ee4a8f906a8edf3ccc091951d20e2547c83595210ede12c483a90730ac613723b7c37301d61dbaa90c37301d6129c3b7551f805e) (ReplayFast.packedGroup 6 0x60c7a94f5b83a209aa774cee9031a3d6aaa2cf61031a3bbaa6acef11ec606348124ebb9d7640147aa818d1dc93aeea6a8f8702f63aeaaa1cfad200a060c7aa5087a10e05dc7be552b83de54aaaa0c5e10d1154fea0f90f10665449e8939074a1d71b5c875553b88fe54eaa9ec5e90b4154ee1f3850ca7af4f5c3445539a4aa046408382e086ef0ddc32255378cda1a22875c6610b6243ac2d9553583a600ca313c1870c4e1d1413f55338b6616dc1e683750cc20e4292fc6df09ca1bfa2d5c3c90b550ec602a83b1006520ae415884aa12718e431e864324bd42462f08cc89e6b424c79a849b212154c623f850c866b0cd43218518aa5f183c2d9552da85602141ec81db0b6554ae36e86690bc2170492d86fcaa53193c1285527884a10a40219162aa4b11fc3b050eb83a643aaa15c5b92856076a931c7bb090a14dc9318880aa470f4c30847af84620aa40f782fb04fa1e743d751338cea1a9c89991f6a7b71adc9ed5521904e20942d082430d11547e2ec8688aa3b500408e951b826e0b82a8cc6510b41459e36982b922ce1472a8bc5212a2b145428b851909220ffc0194515891e0ff428a551387e602c4332842aaa1f07440df550d856a2182a85c10502c54eae9d5851aaa0f1c348ddd1af2375540e32f823504c94dbe9b794488f3707bc3cd93e2a9ff4f1443081dca9fb08a430851bd83de46f4a7dc5dd24191f1629d81510e361c6430f861d0d561f129b9c46526e553e62909194a9ef438c8a6931aa237197c1fc911aa7e312249f853eba7d61a22411c6490bb6208c9f15219867a08b414490e324321e563ca887aa4db49b438b53e38bb6483219bc2a5066e4f8aa7ac3050dc21bf29bdc59526f548863849220a99b192ca6642d582820b52000c04d00015276315949ca78704b49e152ed8dda4bb21bdc05506f50c4609a8310a88f1b6ca0841938a7a064aa22d44728891ec637587b0a9df14448ca53818c364e029a0c6ed2681493e295924e8f2f19b43cb54e38552538aa6bc67b29ad506e335941a9bbb01446ee54c9825a5322a63c0cb298d533e1e294cea93f080ca4f41f3841207ca4e5c5291395537e29a90bea4a71b7492941b18b2206c29cbc13d272d4bfe11192fea20b088c88245c787ba171aa6dc14729b5534e09b94dea9a315a4a6954ab87b253429a9c20326a50e2e1f8838aa7ab19249ea53df8c5652aa05dc0c101754d0e10f9342a5bb192c96e53118c964c42428c6e310a121263718848842f085c9ef543d879a50f2a72c3d728b11e9637787a4a5531b5c954512580824492a71c22f068e0c82a6bc6ef285953560b981771e1153368a4941a9f930ae47e4544187e6219aa1fd1bf10f61c3aa14c6d703b220eca148237046600cc15c810505c950e61f985230a31501ea7985cea6ff184c30c937ea73b0f7c28151cf844a473a015c393005602ca9cbc4c7023509b61c8826d07294e3e1e380d30e794bfe1ec951486231be418852bd810a01fc12d9343005202ca94dc04902521d328ecc1db25fe07728abc2090b3a072e0d581caa20b16b40ef50778cbe1a9a839c1dd00624e72836c6290c720992835c41b29e5411e1139104a05f039c11386a3053d3f2615b80329e6719e41f7865d0c893a7632b83e70811377609c91d891131c2494d4841856e0ae48ba477581b202622fdc4ed0dfe1aac24e45a9a2ae1a2a24bc66d04fd118e2c6866910810e861b28bcc8327064c3ba8889220d0b6643b88270b45069624485490a2903ee32593ce814b200427a4013872253cc1bb8442801b003400984a7034a3ddc040811c80cf477ca754013802641b405285fb034a3ddc07b8f33006e3f24006808500ce00bc07d907105b241ac1d08217208e012c23194f50e92100483991df2a0d0e8616c906b01f641c4009906d014a17ec0d28f7701ee3ccc01b8fc9001a0214033802f205e118ca7a840120e6107c74e94eb0eae1d8c3a694c90096418410d904685b303ec83881a51eee03dca8c40fb80260e8483640a5805e06947bb80fb01f2029483780f71e660e8416c907087430694a208f76802706947bb800d010202140178ddb1bba004c1de83b9077e41c483590770b5253ea009c1a51eee03dc79985fb001a125c8238217205e086c8308fc9299206947bb80f71e66019c2fd87650ece1ee43c2875f0faa003424b90470436418410b902f0596087483b83a70742004c0e6910d8bba0c4a24bc00d00fa009c8868496a24f05c47e4510d834a3ddc7e4804d0bf603dc799803700ce443400983a10faa1cf406180c71fee41bc16c90710b02534c0c39074a21b01342fd81a51eee03dc79980371f920034033910d074e0e842de837320ee41ac1118229205e418416591270e9e1d94a6451278bf606947bb80f71e66003403e806701d6009c06380c120de3a7420d80b3020208fc9cb510d834a3ddc7e48091009a17ec07b8f33006e0034042806701d600bc3eb87d50e721cf41b980c7018241ac8378e9d0edf106c1c845fb834a3ddc07b8f331f920034040807d010a009c097907109fe130483a80bd030e3bf22d5d4570bed130e04b83b485b30034042802f093653d49c7906a84db19842d9425984b21912131c027017906967e4800d00fa009c0bf849681bb06ac0f8406587a2021a006c00d00ca3fdc07b85aa814b0edc1e483bb20ee)) (q (ReplayFast.packedGroup 6 0x162c36d88851106209c40993d510b1103e32683e708fe48bcaba840eacd7440441050c782a2431c3e191bf101e21ec38686172a6159a623f9612accf18e413454178a46505ab32c5290ce6511a9b4d3690e15598e409926fa65a49bc9fc56618cbe09a2b23c639230d171633785c4a88b511460f520b867608bc32c920aab7b0d2cb025131a2621c5a939c5290965464643a886f230a464433d87a50a5212cc63696472181464643a87f910ee20c4ade9645232119de33b9440834b0fcc0d244b38dbe139423e87f9102612cc939886cacbf2d9cb208b02acbb2dfc58e965b869250fab2cc5e12afa13e434456578a961e92a89c5232a25595619d9240a87f0ce4a1f5653a4be0b2470a56518be64f0ab27cc7b2456314ab26c2a525964f3ab25d1352181592607793c2ac8f054460056458a522f32a97d5ab10e94b9e8809312a3234b9cac4919118f14b9e65c8c7b0dba4b9aa96c1db2a5a54bab21cc0b161a2dc4b20c349238558fe10c829eac7b4c44385563b8d76164c89282deab7b325cac48c9487d324145ae8b8321e20f9632b962c855f0fa41f282aea7d321d43f78877104e2eecade8bd308fa4fa2b1cc88322fd58de9f3839907aa1a9ab1ac653261d525e32183fd07fe525c0195633845e541ab18ca81155a195c997562f93ea27cc01955bd977656f49165535aa9a54d2b16c529261158ae24485490a3958a6020803f05c9589e2a58bcca80b1bc4a02530f86060e1c3e987ef261e44240e086f905ba03fc252562587661bcc33e942cac470ecca165621a48a1c62b0fc67324d9587643c922cac372dc45e3922d2c33564443a52218de64882b0bc47f10ea585642c82a1066543e687c918c96bf198c5af54078bfa4cb23bfc5fd280e16c2157c2b1055e1cdc3bf81c8ac27054429d93210a11584629e8c6caba35744251560f8cae470ab06c1ef0b89582e42c916925f9582633c84670d4d581e29b9286a88b5114afd56058ce61c5ab01d0c5289158064d089a3284a57dc63655ff8cd6192c93655fd815e50f484953ef8f7e4fba35ad3810d6a21648df93ef91064fba8a0d16f228222029c0c623270150fea1f90daabf7302c98f8c1eabf31b6cafbc53b250d57d61eb8502abe702c40b255f18cba010c01e95e6abdf50a464955ed8bfa1a9aaf5c52314c224cc4989440a323139436f9190abd3554c909556590ea1fbc43b87df08fe0e1cab2933aa02b3c447c981732029579e23395e587de109aaf1c46707de49daaf0c3d50731577e04f81a8abbb1c2c9468657189d576e0a8953aab7f2fcc60b95db070e56faaedd28d182d45f623f91690e8245f428655d9876250b2aebc8312b115756aab842aa7cb1b849f255d38cf6173a9b3c6df26ce21b2ae8c1c101fe0b92ae7c44f0889573629487a4aa9b010c02085b8aa6b54d4aa655cb8de21352918c387246255aaae4c0d70131571e2ec932c93c31fbc40987030dfe176435589e10b6157160d4815d05b9471e23f91c6ab87124494e555d88fa5572975c47d25d557061f98428ab7f21d43f7849cab7b21d4409925ea6e30fcc9b843f18a4a02c49de83f0a7d344241c393e8870304041c084a2ab7707948fb53198b1a4c62adcc4e52ad321b4ad0849c96bf0764225956916bd1bde3f7858b22120e1c42c86f70939132e02a921f099603f2adbd4f30b6156d62ec82850d4d56ce89a928cab63459cad7c63b0da946c615491b0ab5b1b548b3c2b722cd55de2909576ab5711f4a9255a987f214628d8c47d2361569e2278586ab4b19842134161807a00fc0b055a387921d32ad0c5d906fe16c2a38d4711c61567e9708ca0ab3b139485353d58df612549ea559b80a601542eb55418cd25502accc5e110d9565ea148c66ab2b5644ac9c8750e1d56463709590881b0f9c206559185464fb2ac7c1ef107d56360b8816d0a0e189413f558baa7605c48c655898cd2178436e85c0a7f71bc49fd55878cf61bbc21248718a4221c2ac2cac925c22c3aac1c0ef02012d4661092e116a1560601b803b094555fe3f287cf071155f62f086dd0df955ee33085b4aaf32b949968aec88e715bc2398515072954962c69524aaef0fe42a08518aaeb03fcab9c09f02bd1a0e1c3858b07ce193441387df107a44243418408aae30ffc1fe8fc90066074416f556f88c6212a074c0af01d155b605893bd230d0e3e018838f28554ba623e92e8aad70e1c9ea556986fe03fc251486d8dbe21b2ab3c08301021842207c387081e4f52917c38727aa48bc25155658946027c07f8166aac71efc286862110b1558623f8151102254eaa91c5d12a46175aa92c6e910b110969548425285208cca79942caa1f1e74412827d0d124b060f292c0a283163436e95248d630adca8746a988fe19b4118864d2a76450435486b11021557e33d86ef0ba15576272849e9023202c4088859237e188c1944425a8520dda1f8c6650a4a02c441d949702ca059c0ec81d10b0a04149b8842507e2458c0388394a2830f9c8a0555b8a8a2f32aacd0271dea06347b3550f8466543aaabc62f0c8609aa1bbc5930cc64aa41bb954eaaab010401e81a8aaa702bc05580bcaaa307942e8440388061a2aaa6c44b2a9a16ca975c6df25d5553e95492e12a9b0f641c84b5f8dae2d7a993c6e1264d552ea7985b4aa931bcc8fb5141a28254eaaa3d0011f56) (q (ReplayFast.packedGroup 6 0x428626e8b6716fa2dec85084e50bba4f9c85552fd83de1efc947d1e505f5478623f847d18d938be26e858b1c5e139463b5191ab6e174a850c4dd16ce2d745bd84e5070e4282658c5e10dc220bc409958905de1bf25eac7d529cd0ba609e939c856314f49a0411182220ba45ea8cb123220ac45e3519182220d141744e3190ea21bc42c918525f92f565ea8cb1068a2eec36f945e97af075c8ec4bd59962501439786670cf638c45eb8ad917aa192c2f0870b22b221dc13895d69c630d0c58e8b1b0c961c2c43b88751062204c7184cb1868a0d345ed42e9a3c21cbc08891e105d2302c5ce86e1232232c2174c705173a1b8499384dd180211f4272872f18364a3c2ca87a50dde14a408992ed0fee1fd4431925f10da0c1417485e9169a1d8460b8d530dae50da993d4050e5e2ba433d8c1b1832192c2f0870b27fe48328f0cb9d02220d4c60f4e31aafa0bbcac44237907247849064111846e4fec088872f1836192c718928f8c96300460c85e1214b21b482dd28f10c938c660087a50cf61bbc29484b313c721d43854111a7f6137411b8c0109ca38c4717847d173a1b844f187070e6a307c1fc8679214a29cc32f864515d208cc33987171106204cb3b932724be0444175905aa14b08dc5ce93fb09ba300460f84e51c5e11f432c967126ce044611b8b9d27f613746008c1f0e6a13944f18b4d2a4a42940758111023e3e42a92c47d17e648b4adf88750cb617f436b87ef0b62512e1bf9238a14b0fe434084e5173a1b84200865d0a46119c21190a506fe116c3f287632896220c38b867315d1512e272847d0fde204c250925f061204029fdd0e713c54d9e8b98c1898f319aca6646ad818a44f211bc9e326ce1cd49fd86e10d5a59f411b90e709ba512c63c922d10ea21bc862967718fe1c5c3398b0298f3137463c95250a4630dc23e84e51c5e59caa92c4dd214e578c2728c36a8971374546967f2b9931e662b852313ea315c14c95550cbe19d4a2042378dc2439ca228237197a549463c42378dc259f487394452b9a08dc291944b0cae48b48b988752b5631fa11bc6e12cfa439ca2295cd09ba429c11b84e50cae45cc63f55cd955a2a34a92c47d2ce5512e62b916f22e622149bf865110620ce46278b5d25c217649068af8846f08dc62b8c3722de11f4a9242378532461c94e8237046611ec248848f2632512cb175525aa4a220a9b3d3fb0d5a1cbcb2b86e129d25114af5852326ce314463c922d08fa4b2a9b3d5ef0c96178438593672b9957be6298c7b2a5e48b2af5c4dd214e139463d8c790c96178438595cd90ee20c49068b02a7f71ab49398bdb0e6a1b6caf586db2bde45cc59d833926fd49ce3978bd70c961c2c43b88751062204c9398bd50dba4fea356c2a9054a2cec35695cd17b61cd4af795eb97aa19d4af5870b10de431438b867315b157ae32386570cb257ac5d655efa2e657bc32b8bacabdf24cc498916f110a220441387412caa29840589429108e2f4c0e085dd2a31573615486ad28bf1cbc5eb864b0e1621dc43a883110264fec5ea92738f4a19ec377854924e62eea9fdc5e10cd221b42df86fb17760e6c270854927f5511626e858d1c5e139463c5141a8be0ca24f1d6130dc2278c39a95cd2bde11fcb3d95fb183e511429491412ce63064b288e34acf71cd4370967b08fe440c19c8b83250e4504b3985290a6e2df471a965116cd59ee39a86e12cf556e687d95b91106186c42c567b88fe59f4b3d82992aaa5a042c586150c3638d4385852710de02c486288470e2e076465b5681ace621644fa8875251a48b465b942918ad59ee23f8aad250e4504b3985290a6e2a9c71a8a8d2ca3506429355efab9a1b846058c9b2cfa2a64af78b71060a0ce49f78e012b2157beaf7870b10de431438b8673161957be4df89c10cae1944af78c42ab9b0aa415195fb1816307ca228b4d0a5257348b9870b183250649968bf30a4e17f4ab28c16ab9b25744af86570ca219645f98c17285229ca4f1d6130dc21cbc8c8967b1962278c23f910306722dfc325870b10ea21bc98c91852ca22df2658c47f1836192c385887510de216498c91850c423064ae6850693c71b8423f967d2d02192c385887510de216498c91850b1638d4b28852719622a9c4f189e528515a0623f8aa92d0221d44379319230a594465c568193ce27a4946922d196650a4629567f89ca38bab3dd1910dc2302c64b864b2cf62dc41828339279e58667009618acf7325c325870b10ea59ec42c847d29d231b29eac5e927a959ee71a967b0a4d59f6117833b2caa46bc190567b937e27042c58e0119260ceca148a98a3230aa460d864b0e1621d4409919124be53a460051918552306c325870b10ee20c417582ed2b12306437794e92321584e5e38b9d08fe0ac4b098bda856311fc3978bd70c961c2c43a886f0fde204c8c2965117aa4c64abe82a50561594623f87a50a52054428442b188fe0ac4a748bbb09ca21b4b28849eacf30af4197567788fa13947178858a4b314ec92c567583de5622b39c76110b2220443a9368ace3438c9f2886e90230d141548151102159be2f085beac171b6c8b255b98e2a220cb058880a6cf11f49b355a188fa56e2ab4c8130fde1294ad086fa8fd71d4c3f588632ad159b61aa8716a1f319cc29d90f8ab33188c877557598ee5664658522f8bd2) (ReplayFast.packedGroup 6 0x4443708341084a28f4554864b0e1621d4437885922025662554d56118a528f68c88b1906820d8c0589187035208ac0ec965d0c964bd48774425855259f4554842514792c666598b19084b192c97a93168763307c60082a902224c9c1d886e10682325cb3e864b1532590c605870b084a313c43a8c6d25521fbc272944a884b109464b4c0b82220d04b3e8a99138226fc60544258de2192c0888b0d138226fc38286e10e4a2dfc3858c9310ee10944189366981750a45bf8c9298034c9c1d88c1f183604445748c0b0c961c2c43b88751062204cb3a8c190cfe1bbc9188c010a7212ca918c6ef0cfe153499683b306be50242ec85d70d7a1b4ca7a821705be2d328cfd23f0fed452e3fc82b099730764ae24b1dace6185430d914a954f149caee886f218a479c38b8b0d15f22c64309956494e71c1c39387212b59279e158853d0ff258e24aeccc1163a54bc62943b1983e1c1c3708a73264e25741548aa721ce279c3258c4f22ee597c272847d05521b840888341182e044c8e2887710ea20c48f287f910260ec48cf84b7197221b28bbd2e103b2553c95483d90062123c1ba94d724a242f46a9d5c52755313e3708b7f02220d046278c77245a11f4272811310ea47943fc8813233e12dc4369575197307941cd85d90dde17524f3c9e713d231ec23e95ef2cba464465c95871965305e1828339279e541c43a86232b212dfe325870b232221dc43a882710264f525bed22d23e655aa4aec111264e29cc60f87070dc20d044af895d15d2306c5538bf3245a21dc43a882710624794409956b2cea305c60c867b0dde10945a68305054653d496082fa954f552c0884a8dac8e5102539c1110682307c38386e121ce13748bb8b7f14e60aa4b3e8a3d151a2aa423e84e50226192cb208a4d2a962df4916923110ea2a9442c85930dae354c390943694e704441a08c1f22ee2dfc5398ae918360a24336954b16fa48b48ac88770bb217843ce8aa7107e554633d86ef2aa15676ae1811eaa971c9ca1c51778dc204441a0954b055259f454691771551552e3708c01183645de158853d22ee4592a97d22d2a5b45348f35525846644128d8c33923614c9e1ac8110a4eb0ce499352738dae1faa8f0c5232be5307e088872f06b12dfe60f838f15592a9e60c838f154d2df65f98a81071f0aa4b3e4111871e549459d8b7f178e11fc5be811129d213745dd84e50dbe478443a87ef10260b0cb29955ca3c3430c916870b14c22eb4325917108a12dfe5be838f24e52df61c78bdb0db62df4afb8bc696fb0e3c08892d1167624cc498942521a60cc45d68a6115b2507c32b833d2cc90ec65be8b7f2cea2b2a1c7c3b102220e3c94886c7179a04441d8838f25221b44397952d0a520a8437094e90cfe47848a9852724ea593c71893fb8c961c2a965c06d021149d626e92cb16190e3e08883310c720ec419786c70e5614a4150838f27f61b8496e870b2a5e11fc718438fa7f6549408892750cc250bc198832f0c7208ec35f86c7057a0e3aa97d52d2a4a2dc454c8b0d060a438c19e834f2c3149d6a9693fb02220ec43708331065e18e415086c724ea1cac294847f1c6258f2a96c11107620cbc3639626aa4b4b4408855038bb24562a2fc2252251511687a831503b949d664b927516194fee39783b0a7cb015484952cb98da0d3cace52758cda2a6464982890bd245628fbc5d9265a31fa5bdc07b053d0e3eaa6838f16f545c614c918887630ec48b8847f0dc20444a1792d117060c141519191196e47dc62b922d10ea204c98c925f197a31fc39a8b1b8de62c6a8fbd1710dc20ec423f811125a22e0c1519191196e1984a1790d306620cbc11d86bf057a0e3cb1751918b164b2c9465135a45a44d4a9d4b7b96f6566c01951718762428637095f69c5f0eb41be4b7b8cc25534a96838f00de00ca58dc5fd0cea196ca168b1b23ed2d9e32d85fd23212c6e10b954a8eff176437995ba87631b8408883b116ce1dfc64d8c6d25a22dc4182925f27f6218a3bfc7350cb6044496890d306620cbc31c86430d7e0a8436386d30a3a4a74294877f16362e0c5568c7f197a54bc8714b1b8d7e5534150811121a61b845bd830516360d448f3944522e12c6e5818b1b08fa16343f54b7b95960d441f44b6782222d9c6498c6d23c2162c9688b71060a4f94431925e96cf044496890d306620cbc31c86430d8e1b4c28e929d0a522d9c65b8b83155a428463f4b678dc22d9c5bd83051c5e2c645818a3d2143162c23e967096f742841a88aca96cf1b845b3830516f638be1a891e71c5e45c6b188883067a56425bdcb19160645c457c4b6796ce2dec5ae917189ca49d21d8c1110e6a0ec48739171193550c6916886f27f7431458691e786a258128b8d407192a479c5b8928b161a2a641a89170a3cf3254370830505462c341a881ef22de479c17d51c5a45a2d721d8c1110e6a0cbc08882b521ce324c5b883b10b160c1432e865f18862a6419e961a8763044415a8c9316e20c141d88651192a416c92943b19926162c08882b516e21b1ca17867528620ec4621961b067a2a6414c950287631b1c33a959b057a1b4c3688709253a26fc8e28645285a08ec1d853ef8de657623f5c4e50fd54e062d894f324e14d9eb3a8c94a4b31b6c92c530589124c12993c305068e0aa436d93ef27025642917d22f2891))))) (q (q (q (ReplayFast.packedGroup 6 0xe069b98c4483a31c4c088873307020d1c0e883f118f213e463843f18e660fc4358927516e90fc6358873305520d1cb3e8a9f0dc20fc49b98c490cae48b458e917310ea11ecb318ca487e30aa41a3967d153e14a42b790fb11021d0491683f118910746389838102221ccc35481d10a2a1ac61a38c788a2b0d1c93a8b1a83a3044438983810d520d1c27c873318f2148415483472cfa1b844d589ad15262e7428a95170d62074411981e5107630f4aa78657245a320c43a930f251d2e7615483472cfa2a4c29085290ade43ec94f8881187a279e3a0922c8c37150c9814381973a044439983810c3630546188c090c961c2c43a87f907d1186e37095f717fe13e61a989e687030444399838106a630c4325870b10ea32c461686f30c961c2c43a88130dc2150c60f83b329ea1bec37e8b5709c20c0c9fc91392256135c35e951a881f192c385887510261bf427c915887032e740888bbb182a04443998c31034e192c385886f230a30045fe953b231a14a42078c270dc211fc6218875102625f44bc897b12ee562c0a7814d0306307ca7a86fb0dfa2d5c27784f106060c1c36b8c0b27a615e41c0861b0cd21d4c61682a1250a0b7c0e991748703192c38588750fde21dc41291590d0e115c9c7874f0e6e1d941c04c438b220aac3a94c1f8bb217849968c2c9817058c7b18105020e0462600c64b0e1621d440986e10a4a150c1f784650b0e4a1427093f718592eee39986e118f22eea5e3c6fb0d0e1384ad343f581560fd42144bbbabee30425ced577022117562ea839b096d2dc69a08c869637279c5b54b0d8cd25962565c5e1109129ce1a78af28d531484874411182c224cc498811106820d8c56583570e5e2b645ce84510462192c8e18b3b14e62f1c0a890c70e161aa419d8877175a298441380b1285206a45e981c12a7929ce0b0811106822b2c56c8357173a1cbc228864b23862cec393836314e613745dd84e5161a2984a1c8bad22ee4fa49164b0d86760a248384a7382c204441a08357173a2b6439784510c96470c59d8727126624c42448b03175a48b443b88272ad62f4c2c986d714e52c0e2449416959705845ed8acb2bf22f1a18fc74122fa0c7c3874acb82c22f6c36d8111126624c41a0932715b219cc38b88810e8248b4a128bac955b0c149994aa78dae54d23bfc8130b161dfa54cd37f24d926fe23f8b1c92bb21bc30f91012275235607f82dc8eff4f5442c43e58b2a4c121d8c6f3270105860b083b102220d5c1f28b210efe3304325870b10ee21d441887f92cea0fa465e8c7f0de60ecc33e93c528591dfe0b0811107620d5c1f28b210a0a1b841a093c50efe149c62b8657245a21dc43a886f2aca1e743fc9185196e0fa4a9d918d18fe061c58d8cbd0b1a07bc338961704560a0a3bfc3b102224f141ab8b21068245c432e8aad045a430c43b88750f3a20c43fc867908ce0fa463f82b1197a07bc338920d2b6a09f21f4c6e109ca14e495b43e5a1420582158c6f32c45058608883b106ae0d040b082b107ca04441d8835707d2315c5908cc1245a21dc43a882710621fe4409956b2cea32dc65e877f17060c14a7a925f23ed1dfe2c989f313ea1c2415a92e30dae507c9828529268231fa1f4c3b102220d5c370834118f22572158c11107620d5c0b0834105620f9664d8c79192d0ac61d8811106ae1b8494e8523279a4f143698491091e30048c1962f23ce220c8a58c0a82c30ec408883570dc20d7c1b1836505620fa40b08c432862326a0b0c6e102220d049e28161196e315c590922d10ea47943fc881307ca2e0c18282a305f6497c0f78c7f163632f21f2c9f313ea4b8ca0f85292682439c63f416182c24f14370811106821dfc1f28305163a11f446a91e7110622048f2874105f6577491681ef186e2c6c62848d5a1ce2c0a1f2c6e102220d041f291e711021d04aee91c5218648b465c8a8087cb2b2c1f292e282c305848ca8c1f02ca007c035950d01651dfe370811106820a84430833307ca479c4408741218648b454043e591ae235457c83e5283d0fa68b883e919362c3454c90e523cd0fa632e870907e6148caf8885502ca465423380af27c90ac6088836506c60d7c1d883570dc20d042cd8c4f05622a9c3708111068226fc62b8b21245a0fa48c8887710ea0c1423e882723ca46f463f910905f61dfc65e49bf8b361b840888341137e0ccc5b888d711aa1944629d62d21e1307e0b08163232a008496543e98dc204441a08c1f056a24041f442b1876204441ab86e1068245c415882bf18a6326c5868a990ca20cf4b0f4c53a53a148c24895f102c64b2c8ca4c4f8b3604441b2836306be0ec41ab86e106820a8415182b1183e2a9e5538c9a983f166c43083330c6218e4b1b89bf18ae2e0c5568651251a0e1c43b8875104e4c3c99e90650486422a4dfc59b0dc204441a089bf16e3479c44087412bb926fe46b88d50ca258b4a0f42b1876204441ab82b113ea27cca128c9a85631b841588523161a54b494642b18cba0ec48b8858b02221c2437083411802479c442888310621fe4a7d82b118164f344df8b711532325432890cb0b2a19d437983e30c8a08ec11c950b2bb1302e37096009803235c46a91951619204615481511022558c8a04b19815643aa554c0f9023d28f63a38320884b0cecb1943b1876211fc60f8c010552) (ReplayFast.packedGroup 6 0xe2e873838aa28317f42da513b827e43c45b1512b8bba44aa621c53f09120fe487493f90ae64a1254fc07f254d2a7640b855a947746bc60547458cd21a1a1c5c38b0e5e0e2c65986f10dc20aa43a2816109da43c454f864b16fe1c2c43b887510de1e748f28813220245842ec85e1153a19ec2e881e514760d0c5bac2310cda4b6441c4a3bab0a109451d4a9d85522c4464e8b7306864b84b3e8a9c953f1d140b084ed21e232cc37082a916ea2c4c1a1967d153e44ec64f928d21de21d46528813188544ee4e689d128524b8462485d9245a44ae92b9160a1df4a349ff94fa90d721ac31785b8a0af496c8b049d9816206a23a2c731071510263a2828287631c1437886d509be44ac09e943a87571cc4088438ba1de0584276813f081232cc4ee89d90dc20aa48788b79076219741a2967d15460a640589429230e211c1d586390c8607540d181a1010e11d41c586a72a0a109a1d8cc4d0a4e195c9168875102631448b08ca30bb2196c36b92e1076216cc2d88aa31952442ca79833b20ad43c6370830506724d7c37f43aba1de0584276813f081232cc4ee89d90dc20aa4651928d10ea204c8b086ff0bb21774181830519522de433a86f32a92173c1d590f115464494b3e82dd0682041c8e6836ea1e302c410b8846a1df1ccc20450ed8dc22042204c13f0dc232cc656864b081205843858875102643b48b04409827e32cc204858b194632b432589dd13b21b84385887510de204c88090ef1c6b0c6c1a283591c69102609f8cb3195a192c4ee89d90dc20aa45bf870b194621d4437881322021024877d2b5182e2a8c6588b7888130aa4370813f196632b4325870b10ea21644098877104a1f7c0d390cb189a43bc2a18408a1df04fc37086fb21db17642f0932d1951102623d84e1092a161c22784090c3a2f1c9fc85e11951432e09f8cb3195a192c385886f22021b841548b7f194627744ec92b5182e2a8ca148b7899671b8464bc47f102132563e68769020120461a288109887571c8b04abf957e3332605c2a924052c66385922d0c9631a255fca29144a2e54a148abe9533041407e48538de62a621c9c3750725201633c844683a3114c326868a827f04fc65983470dc20aa44028b1d03a2148c58c865708fa439c53e41d1900a07442a888530a4d300633a95ec90a71b841a388050d6204fc62183391966074487786470c26194438b888321e244ec36b84ed2ad21bec07f85d90b62107c0af81990a6a43b2402c8530dc20fe44024b1987f2432a429c853027e32cc0e883470dc22c6463c8c951802195c64b8a7e9803428498491730a622a74a038a8a9633214c09f8c43067232cc0e883470dc2302c58c86570ca22a0a58cd0a10e1629fc54d8c5110e9214e370885307e62012453c7130e6920161a382a91009214e09f8cb303a20d1c3708c010cc2450436b954d0d6243bc30987171106214c45384ed13c255a437d830301fe17649e98b1902cd214e0e8813f0dc232cc87786130c3205444294c95992a2a7a877c34718f242843858a9f10de4314877514198860ce4659913b992e292a600c13f19660744600865121e3325c54d4c018dc20d1c0e88cb3027e3004850914921df0d1c87d916f0a5214c454e94191515302e5278c0b149530066598c0126224522865cb1d08f64c24294851c981719448504805963a11ec28d413f83a20d1c37088050d62302c877813e98174b8428ac5d922c104fe3708347027e0aa458e8c4306721454291847d21ce2d62564d27b0ab51ac643288630e8243149b4451585520d1c370813f163a1ac4621833903a2154429380b10a2a19cc11891e7110a220c443879d23ca204c3a1925916ea0a6442384ed08fa461c10b86fb0c721764605907703de113c141830102e6158228acc95159104fe0e883470dc243bc4028515027e432c954954f06f20ff428d50cb827e14546218339068e1b841548b1d08fa43a45ac413f8a2a20140e885510e2602c409f81d9108e1cd209fc3f30162146c248816723c204fc0844515900a1ac4621833903a21b8492c90cb16b613b497085d90a2a1bea865c6630162432c36b81d92a9a211c4e89428a1d7113c2ad40ad862e02b2628c81318a120160e890eb251a201443750eb83a20d1c37090eb21df195c86e50eba4b21ac40e88551068e1b8415490eb163a43bc293847d21ce30e2877c6e10a46327c58784ed0532479c8c388830c72204c37d85d908ce41da875d2590d6207441a386e1055213b458e847d21d631148748c38a1d70aa41a38b1d08f602c4875927b0aba06640b250eb8a52505caf18c9ea1cb19e498650dd8a6a4c22865d5e316e942862969308a1171f741d15065a5c24f849ec4cb78c72219a0e8d25906360742659c33b188532c697081d9255217641ec86fd06060b749e88cb8992f1b8464a4c5189da4c3c37f4805a18a31423c4c8050f113256154852d08fe56e2649c4530ab502b60438319015a07640d44b678cea2d9a636c4e70ab5314629a90fa989f0f2c3a647c5864a43743e24c438dc2257260fc1ab273e0732605cb652a922dca600c347289243ec2968a9e95330ecc26f495d85520d1c9bf870d12ba2a625ddc07d00f60c625cec63928592c6e12a825d0c892bde3448687271e1bea3bec6750ba5145643288630e82431491691e715ed0fc62c6877d2419)) (q (ReplayFast.packedGroup 6 0x303c5818c0296d730640cc8c2b09da155c33f8d99181e11fc860849f02d603fc9758c030a9a2dacaa9815e9b33148c2a590cc9967147c60c864b0e1621e43a18c2b09da32c42ae8c030a5e439c6074ba18cfe110a28fcd99180632cc61584f9174111ce28f93712a2650a42394d9995da2fdc9f88c0f196614ec98f8c2a95db48b4437918515da303c8c6853b0a5e30b43988c1895db2bb43548c0315da48b443790c5196614f437291650e6630a268dc66b236d32ce3988c2c96a30f441da4aed983248b443790c510ea204c43b8825104e195c5768c2d0a6a42fc5d04aed8e5e2bb46148c2b174219b422984ed2ad61b8434586870dfe0a242ec830516a132c6299933e99270d4c9844c6f8532461a628c2992cc1307e32b86ab228e480260bc81d22ba1c6c407861324c930062ad839b2b9d2f5e29886e522c92e6e2969286970f14b45bfc71b16eb48fc4404b6b889e48425a8cb5114ed2da61f9962a96cb19f435b86b90ba2446458cc219158f06e40fb4abfa65a2e6a54bc64b21492a4e1eb8043009e03648e74a91857a4362545c47f093927861f78467084526e62ec89b7aa3247cc946497fa3da524a408c3e710791f161a687c48fd7080c60f47cd8da258ea188c21506211da629690d68d5f196c60043e58e0e0f922e2c6e30b89188632e95e68b6319549944561807253120b0c31502c1145e2ec85dd0b9e334a241c5dd1999109615492fd18150e2e37795d28363119c221416184460b720a9c35f05bd02b6212815308fa11fc056838b0dc20aa40d88b650e621cbc0b08b6b0c961c2c43b887510de1e748f28813220245842ec85e116d219ec37785d103ca152c3d2834116ea2b1a212c1530d5e0c1419c9594836302b439881610716137439784250906152c0d844b78e86324a0d8c42509da054c23e80ad07161b8425b86d70a2e48b443a886f102644048b086ff0bb24b840d88a930bc22a4433d86ef0ba249c410b953283630aa4117833b2cfa46b417781b10b66442c82a4517896e1b5c212852302a611f4056838b0dc230f44c0897f0c961c2c43a886f102644048b08cb10bb2178453e8c3b045e0cec8d681b0896f109429184ed02a611f4056838b0dc20aa425b922d0cae21d4437887923ca204c62891010e86458464185d90bc2114c64085610cf61bbc2e887a503ca0d04582830102d620e225bcc3d16fe30e2241c0ad0e5e1cc40b0842502a611ec2a58516884b054c23e847f07161b841548c710c962dfc3858c6f10ea204c8b085d925c210945454481837207fa194c3af285906c6377867b24d217420a9c6e103620ca430a870b10ea1fe415491910fde127c24e8153015a1cc460b816082a71b8430a870b10ea204c37d85d90dfe0c241e2837f01fe21e43a1886f230a163c310858d21e202b41c587310e5e058426e8e5f09022dac5b486ef2ba6054c2298e4f0ab6158421a817b1a35054e1c48b590f9a148c3b48b650202054ca9844818bb20c0c2c682dd1c2a0cec24086d725c216c41708a910c52103e363840e890317642c68c810cf61bbc207c2170ba10ca60d890f10dc20aa4056838b0ec21fdc3988161182e216443a870b0c96430c91691910e5e320c4d689ab187a2a4ca148b6a860f17842ee8b86836302b427683aa815b04fc1c5830708fa26dc4dd912b0902120c23d83290dc20aa458c90f116de103c620922d0cae21dc43a886f0f26204c88086ff0df60c2498785d9190e196c05686d7152e16ccab4822f067659f40e08101064e0bbc129875f011a06c439b440f8552148c1a2967d2bc62a5a183c40f06521a041c5813f0dc20aa48c887eb21e220444dc858d0c2a163c38588750fde1fe4409849f093a1bfc37d83c5060e17d43e583090fb61d9c08080ed074612da4dcc6e1027e0e2c194840f055246443f590f11022216443a922d0e16317c89d864724e520466208c8716de48b432d86d710ea2784ab487ef10260c0c07f849d0df60b741bf85d903a607645eb47eb8dc20aa4207838b027e13b42728111188248b443a8859157e204463a440f865219741c586e105522c644dc840f0aa2137465987eb0a4636623f5d0f1027e1fac30a86210e1621d443787ef10264614ad091a722951fae09f86e105521fac36b90ed16f132ce1948b191372103c65985231c6932ce09f86e1055246446598ca29c6b0e2c2a884dd0dc20aa46ccce5f0ec21fdc60bc53325d926e609f838b06522c6415486e1137226f48c890f1190e2dbca148d53152d2c66276840f8e660442194c73521960e2c09f86e105520c6c0d38329163221d46cc847d191e192c5bf8425182e321c54b8b6f25c22c2c1ac85d90cda103a6ccc6e105522afc42c4d57809a012425b4abf8a4238d2194c1a7219614841c5813f0dc20aa4ace832908fa323c4dc89bd0c962dfc2128c17190e2a5ca148b6e865304fc37082a923222afc43a886f10b244043118d991aae0aa41a2816b065145de3f788132b41432e09f838b22561b84154919121962c6443a881310b218548768c751946139443690f10bb22de497084251545452e36b8b78957f1c2c38790c30c960ce455f512b88fe11f463a438da2564a32056c38d01592a36aaa85231519354e32c8424815b553c01280ac871b0a640ec89d8815b196c36b954d0532553c95492e103b20e3430280ad1aa5) (q (ReplayFast.packedGroup 6 0x14cc25988750f6d179e27685e70a5e46ca2f3c2b10a7e1b5c3db84ed057e14bc43791850bcd1ede385864b18551ab605886208bcf11fc91f91c921824634283881710ea0fac2ad87ef093a127c1e080ef025632541c4453f85621afc73644738cfa5022158c6d712ce0ac40888be30dc2000423988750ff2204c8b085d90a7e328c60c852921ce2dc229fc52f265a2dc2239d22d0e16430c62f864b156a45c4666431f842e0754a9142b18dae259c00086bf2a1a0ccc55a86392186259c9e28be3141a282443a87f90562328ca9f85290a7e2dc2158c8750ff22f8c1f482b1190d0c2635f86bd22f900461a092d080031f3c53b86d70d7a004418f8001199227ec4fb8c210db619cc1a587171102221c3a08743245a595462c8aaf282e4ecc2398529089e48a4088400180221f3c53b86d700021a04399811109da0c244b386710dba59b427686dd057e2214441888710621fbc409874322c21bfc2f385e50d5a24e48e246ad809a012c2e243098ce21b7405681ef12ce25844b28e3506a245ec35885e70bca45cc44286ff0c3219643ce8308800300443e78a770dae00040f78967185256248af917a80031f3c39a831f002229dc36b86ad12ce1b5c000834b173d1ab63e78a770ce21b7400886d710ca218c3a090c512ce1c5c1a5870b0c96308a000c6710dba1b5c15f871711021d0491680011846280462d89fd2caa11cc55840018ce21b7438b8885104a20c432585e12b1255f437d935d0d1221b40f484ef09e20a2c88a80010f6d0c7e00887cf14ee1b5c18f8c0d193a328c36e867106961c5c4408741245a59546228a9b0d5a4dcc39a46ad8dae0c7c53b8c9d0ce21b740088c0d0f9e328c1a58717110e1d0c44188130d5a27144e182bf0e66044427691610dfe179c2f291c4863f1b5c53b87cf00221ab418f893b126a1ccc8788110927719c436e858d08fe192c2f08c0f185a1c2c8ac8a97009607a4278887710ea09bc4188825107a1fbc40985bf0d0e0facac08bd515ed24d66668b1d18451ab6056851f229607bc0888c0f0e66308a008ca770dae004486586db0ce624d464e89c3138a2f241a8917b03de221444188810f3a20c440987412cea483464f85e70bca1ccc08884ed0e16430c37f861906130c2414186ad04f924d686587cf14ee1b5c49a8735235a478449b893b29f147868bd8885110220c43a09675245a316c27c93f1190546b64fd89f729f124d686586db002229dc36b8733022224d41aa8535261646b249ac733022213b43408a77219619cc36d86d7057e46f41a087170d6245cc4428883110e458437f86190cb21e743f787430bce179449a81ef06120a0c13e8047018a44f449cc0370076129249ac939126a471629a90eaa37b1afc19750cb8f9e1b5c0088ca317c61af460c929d0a52317c916854710ea1fe45b8401186361f3c53b86d7057e57e46648011199a303c0f78be280231a04399811109da14bca0a92a5247e066c0ce88172452432c00851b784e245628d6c9fb13ee3164a128c9ca2fb218494e8a82a2bb1c2c297964aa2770eb426f4b1d869644ea18fc47f1992308436d867306962c7418f8716a1e30afc36e8b9b1416281c29790f0a297309c60686db1735451e35e8b04a2771b744df916f063f0c7c44047cf8f9e0eaa895cbc9015a3032878c6dd09da493491f881710ca45842f385e521d715742ad813101a2530a3e7c6d70f9e43ac18d8c2aa1d71f3c05684ed0dae43366168bdc8f9f13b43e790cd185a415428f50cd89da1b5c86690558dae1adc1ab832d0e5e4a2c31c963d0e5621e429493448f9f13b436b87cf21d643c461690550a96303282ac6d70e5e415464f50f18a3e43b61ab92d0a1d71adc8758c2d21ae147a875c6d70d6e433486bc357065a18e439550cd8e5e308a3e7c52f09da0afc35f92a5247e205c91480d1033600448658c2d1cda147a008d2a508fe1c3c86191c9067e202c3e487ef0ec61f3c24f849d02020f0400850cb88fe21d443787ef230a127486483c108be0facabf5055a5a21c9c60cc6bf0d7a0ccc321851c9647495c9164a778dae30640888a770e622ca2582c54123e929de36b86bd183204445918a77160a14ec5874b058dae415427286a91609415635e8a770a5247e457d922d10ea204c43b88310cae45cc36d8c2d0dfe2c9423683f90cf2110c1cd85c505de2b6a53bc6db250e468c58788810e8248b453b8afa98331b5c60c8b2316521b5c36e8b9b161e13b436b86bd20aa220444387410e8648b48618afb147e505c9d9852921d5415629a91a29cbf45343874e4f8cba197c5414e358dba49744284d9990de431429a916498331b5c60c8b229967130426e4c1989da30b436b8c18985b1b7432585e1281530ae3978c29984602b45ef4c198e5e2c92607c64b2b124ffc3854c0381ae02f25fbd5fd27b92c0ea1e844695db1af453bc54123f1259e5f180ad184d147e4b3851f18322c0c6168535185625a627686db24fd259e5818c2d0a3e30645768bf712d2259c0cd819d1806113c61486810cba30ac36d8b9b181e0fcc29193b3084629dc1bf90c310ea1fbc40985fb252e4582614c51f16061cd2601c51f18322c0c616853518562dae27686db15912c0e28f8c1915da2fdc3978c291856192c276870b10ea21bc43c87ef0ff246143a18cb316d6156c294852f0a66) (ReplayFast.packedGroup 6 0x14e463e47b7a8020474a69808129fe0b723d3c72f03591e2623383ef0cf2197435f86bd0c42108c0ae95530a4a111c2a784cf075a4d62324c46707de19e490984432aa650f4310445786fe48ea17bc47f070e128a120c6bb0d723cca0d6c1ad04820bdc32482f7035a0904655866b299a2f3a17bc2f7048214d417b8241228e14f48738c7c85170a2c22b868a85ef0004946824105ee19ac43790c50e2a1b9c3728bc304820bdc335886f218a1c54373871b0682468c35f86b7069a2e948c1967921b250bc5f289490c725762324c35516290bde324878910ee209c000886f218a1e9c63391090bb209048d18cd110ea1fe40d68cab0d6e310c33e8c8d0b9e1b9423e839b0e32464425c82f717d11e9e0d68aed19551e260d68cab245a19d46334649997e090438990d0835b09040d688a68bcf1b94b0341ad8002194415f82410aa2179c5f4866b15be4a3443b886f106243143dd81ad17862ed430d8be50bb61b8c8b991b70e39179e120835304821b9cb348c79185e2cb42f390f918cd179e23286d70d7e1ae419986310a4a2fdc9de42af8cd61c6a120c241055e000435f86b70c921e2423f928d10de461488085e7179a14a42848151065e30722f3c357183a2c7c2f38bd8892f0a2424b464984821924157479ba35e4a32120c2af0002162c3d38241191a11f429984e30f6e0d5c617879b08a11ede3d382af0d6e589c49a8caa84830abc33f82410d7a1adca74854d06ae5024617845125ee325c33a8caa8f4f0abc33f80010d7a1adc946887710ea21bc41887f9230a1edc23f852f0a12054449a835715e22e949f1885b0a3e1e9c60349358a5e0004946886f230a11fc284815110ea1fe435f94e9065e301c27192a31749216e29792ae8f6f000494688750ff20abc35b87b72c4e2f34a74852918e64aec5e747b7855e00042c583570f6e14a42a5854d18262f3c639880d88fa138c3cd47b7855e0d5c12086bd06c61edca0b8c128f6f000494688771062090435e87b7282e2c523dbc2410d7a1edca0b8bce8f6f09041f782af0cfe000436b86bd0d6e354c9f1851d1542329c058831f03511e9e2a694088f370aa408986ed0f4d1e2639882ae8d0714e49024241855e090434186498c921cc464c46838d0609040008651055e1af4385887710ea209c3f7830918960e1c88485d90bb6329c996923b18e51a0e1208cab0c931edc1574627a51a0002120c0010ca20abc15f847f048228745108c67070e189c406880b101e209c3ef87ef10f24cf48848e9d2676128c24e870d0796083c066812f0496520a313d18d0a5e1cc465f4241800256cc12045eb85524b5a120c241231a43040a890ed17f50906000928d057e14e429781ad0e6231520d6c8750fde21dc3ef882708fe19441c38683267a442499d84a3093a06b42f685eb048204bc0e4878909e90abe000858b19ae19241578c3310b632bc3cd8c6b07ce44d4a868ac125a24b8c1a0822b0d062cc4406866d0512189c8c6479b97da0abc6198b31069e335c336800110b632bc49a8cc32a1a2b0411682890f36335430d867d192214e408986ed08fe1adc8ac923f0bb21fdc9a885ce926b11fc66b86490a5e1c2c8ae923f10de1e648c2950d21922b04968861d278a0d0459882892b1a456492785db1922589466a485b8d7a4a740008c6b070e335c35e8934855f000466b86bd055e31ac1c3885b195e24d6916887710ea209c3f791090bb2176c66a932d192248e42718b051985216e0a89134855f0abc19d8ac10002335c3248675195e05448ae937319851f3eb25870a8ceb1af494e42af8002335c5178a2b057e1af4598866d069208c48638caf0f9e0abc94e8c6a855f19242c586750e1a28f42f68877104e20f4157933c8f9f354c5f64675a21247cc38645e782a220e2000c0010dae2f8400086d7164e1b5c0008675194211fc2f38c250d7a1adc11887cf0dce1bac3768ccf198e321433d885b0a5250223e7c0010dae179c6128675192e328233ac0010dae1af43db8ccf0cea2c9a3dbc6bd0611179e36b80010bce43b466745e780021b5c59385e719421af433ad17b11021d04916929d18b9179e00086d70d7e0cbc1ab8ccf0dce57da29bc6e712b90c262a58ba285634614880885e80030ac436d8309022200043258d990e15000629b82b10db60c240888b9b09da1b5c000922d21862c3c57d8a3f276614d42278ac8800314dc15886db061204445cd86d7161e0ac436d8309022213b443a88130dfe458410a87ef127221e43a180010dae14dc59286750b761adc29a89690ab612cc09880d1079217d4404806921ce269229bc2b10db60c240888b9b09da000436b86b70ce614dc358871722c2221444088870bb21e743a08743245a1c2c86186190c8e192c29a855b089e44cc62d8ab12766327a29bc35505610c2615886db061221bc86285370a7f19ccb364537861221bc86282b10dae14fc1a0853725a22baa29fd4490e662c9229bc34d05610e0635e926e86131af4582830905621b6c00086d7070214dc606965515350e06158922d0db657dc36b83808613543436b82b1245a1b6c000853721860c2454d4537a45a4a1c29b870b218658f42948a8528322a0a158c2b107560ac436b853f0bce1edc2a5912a8f6f179c29f82b100021b5c35e87b7174630323dbc67b0d6e02b45e490e7177a)))) (q (q (ReplayFast.packedGroup 6 0xe0458541af8c022f1430d8be6802b0904000865101ea21dc413859f0706546401c816110ea204c436886f230a20c40f88601057e1b741c692530df6044424a9191035e158430e86670cd2289c64793f107de150c2328cad088614341cd814f02a205342e1801505d60aca2b0c00102c221d440980f510ee209c32886dd0b3e1bec24a919109e213841c6811124a60e144368825106207c430086bd0d6e17042df82eb07361584343885b191d15860b086dd01ea21dc41885c110ea204c000882724a62834a8c8601057e1584069915917d50906000865101ea21dc413859f070a546443a8813104a20c417b81f10c02058415f8c690b9e319436e86690e3a494c37d877f0d121a1c175820309e2034c2b041f181ea000417b8001048218040b085cf18ca0e340f88110871b1b741c641f182c2180412081f1000203d431386a91881189e313886c83e3090407a860102c2000415f86bd0d6e4a3443b887510de209c4188813230a4424a8c886d0b9e31346208c6508fe1b749299319071a1bec50681af022213842a184d5073616fc2e1861d0ce20bac0f8850d0f1a05440a687508ceb06d411e45d58ca2384c946424188ce0904321865d01ea058400086510a2e4a3443b882713c6167a28bc93b02221944385887710ea209c3f788132a32458438181c10d560c0c46a849e85ef2afc88440f58002145c0b086010baa0bdc2e782bf0be217bc2ec847f245a2b7443a87ef2b0203d499689ba85ef17c42ee85ef057e319450c8a1501eb0e1c23f8651245a44d443b8875104e1f7c3f786f71d3a4cec17b849d01ea033409792228bab145c000865102c21774300867518ca0e1c35c8cbd0e1621d43f788130ba91ae600081610bba180433a9147195119d633a91470a2e173c2ec860102c200049968add18e919d628b85cf02c2000432881110e1617ee43a8813070e1fbc2ead6350bf5145e33a800102c217742f485d90c021adc4c185d5279632b4660928d10ea1fe433e8517265a0e6c9b68c8e8bab05844c18675000217742ec86010d72175465446b982c2000432885dd0bb2180449d847f0e1621dc43a87930fde12741bf859d0cba1aec35c867908ce3ccc31086a70456027c12b828516ca093c55d45d58baa4cb463a49838e66260c3008161000217a42ec85d5265a323a4c1c00102c2177430085e90e66334a2eac0010ca205842ea85d92149175623e81610dbe139400082bf0d6e4a348c888750fde1fe4409955d10da497c07f80f10be20c0c16e93c305da085c2ea46278c4e21922e7c60102c2173c1d58bfd12a702b45db43ab82c20eac4a9852f0a66173c0b08a9915aa30d24a9c16109da000494688750fde24e443c874310de461433d85cf057e1adc259855d0ab606740cd8af715f617bc2f485f123aa260c992895295f713b494688750fde24e443c8743102621dc413865122c2167ca8c87030d561b841c2820d093e43ac00293c295ef05842e78a99953202b48738ba89533439c5f747b78e5e2fe22e7c60121da26644ce86bf066608ec32193c50dae1af42e7962500661edc54c4ad58d7a1adc2a684728c0305843008ad50d7a14d458281108b9f19f436b86bd0d6e0ebc1be93e70b9d2bb61a6833b24d92b762728ac895ab180429d8ad48c9319246524ad582c21b6c0008ad515ae1ab429f4ad58002194430085290d7a1adc29e835315aa2c04239917316212b5600086ad22f52b261c3922d24d648e255fd1f324592a161a88c7894ef43148bd4a2d8cf2110a506c5f114030834a8c49e386fe4d5a4e1d18524f124ee27681108c03000430086ad234518060b086db0002194498480010c0221d4946460180021ab440981610db6180408886b70e2a199c339893b09660d4c1c08ad492770d4c56e43818a860e0249ac131033e464c186485b8a8613523d3c4ef09e2084406994428c0318040b086db0002194400893088c03000430086ad217d1e26996851e8c03000430086ad9102189e3a0928c8c03058436d91a30e2a1c643098667069a058435b89e30a3e204c25991610bb22afa2f5c34d114d06b629a931a82c3000432881610e1621bc86281ad02c214d449a41ada63642fc56f41618c4e21dc41381ad0f4e058456080010ca219e42f58467053241dc2ec859f06fe1ab22f5c1ad0cf2189c43b87df104e1e9c0b08ac1000219446358387267a44240e085d904a70a6483b8847089e027c20841618002194438581ad0f4e216c635865d146228b400086510d7e1aec35c887710ea1e4c49d837f138632bc23f86791e66119c1f786210456108c04f815d015e1e241288253050a070435382dd02c20c5c1af8bed010e0cbc3008c330bd633523c4c7a710b631ac49d837f035a19744e186210d761ae433c8095146228b436b833b18664f143c48648938b138c9a7493b90ee209c00086510b3e17644379185035a1e9c42d8c6b0cba24d435f89c3195e14bc860846702a224ec61949c38f4e216c33a8c6a92770ccc197863906c61a9a42dc7a700020e1c49a885b245a32bc43a87ef2476439c648493592761e9c49a8cc292bb0cec4ae493b927624d458f917b17b1269623e8c7c92cb2b7c1a38af092c3027c423493b91021d0431349358e6606b2453c71b0e32187c8dc485ba51a21d43f788770fbe11fc1c392a51d3a154c24e47bb8a5e) (ReplayFast.packedGroup 6 0x152c8b340a78002025c60e93d317b20cec55589f113da05640ae92e5163e029c7d68f3b05ea044c64b8c7d193255c4b1540a7812e307441c91bf10f617040538e8305ea044c0bb8c9718fa168c74645c1893a203c79f811302ee31f48608fd10b47152464c40a7819204c40cf877723be48b40534561a326067a129c2530cb22aac3288cb50cae31546618097183a15845c08b1f069650fa2b0c9f113da50a2129ccc3012e30742e0833906762e045558bd904a6158458f851394ee21ba129ccb51986168c65f85c117b21b9c04b8c1d05520cec55582990a2612743f089bf193217c462a838705ee173c2ec81c120da094a2f8c65f13e227b463783f30a4632da2e7d22d23e64cf22e0ccc30a2617046618673163d17066618097183a21f404b8c1d04622c7a2d1ccc317b219ac04b8c1d068e1b9c38b88810f7a1d0407d8b810b822aac2d1856193e227b4a1485608b830ceca7145b3868e506a24ec097183a127419d8aab06722e0443c89f113da587462a94290b474a3465a4561a45a315224ecb1f0f86025c60e8c0b17b10ebe325870c85db0d0c60581ef0f8209f204bc9f113da12745558561278a2c7c5ec809719860d5c19782b50b822e04300833d0b9d025e24e8aab163e08b45ec85610ce6025c65d81ef05da0ad419986390c8617c4442879d10620a0c41f85c5016a32fc1cd844708ce463c62a42ed97b22e041518b1f012e32ec0f793c503fe1b9c339849d155608b42b082ed23ca0c042f888850f3a0a0c0bf833d1f890bb658f8673110617c20f5c2290631025e58f8673093a2aac11693c503d632d42c586550be22214413883d07c6025c5c082b5066618e41d7821b285a174c36282ec8437000410b81f704360b7a176c2b5066608ec24e8aab196a19549e289f113da17642cf837f06fa0bb40194487844607721d7cbd9012e2e0415a89ed13e200049108c7d022614f458f86730be2220c3fc86e70c4d025e58f86730be222144138883093a2aac0f58cb50b162f6437382a30b6221642ec83af012e1bcc4d243af83d632d424e8aab0caa2c7c33985f1110a209c0e385a30b620f145ec82a3110647943ce85bb0dce4f142b089ef13d607940fb85fb107e0c0417d8201016e17e4093945683d7166c2dd8bd90dce2c7c339849d155608b49e2856113e227b44f789eb0be22214441879d104a1fe430d8b8100020ad4910833318fa18e411d853d022616cc65f864f051220fc345868904fe07940f581e7079217642fb80b90ba60ebc3e5839b006612e407584870e7d16ce15a83330c7218c44f689f10002488463e85fd0b66085c2e98627873611f425c461b963e19cc2f888810e8212748718aaa8c034f1419783310d7e1b1c15e86310c7208eca15942d06ea00ca2fdcbd90dce2c7c339849d155608b42b081e5226117c65ec91070a7a14ec63e90e719311746b2286f10f75173e65d81ff2411170665a942f0ac212745558b8103c20cf40e3903e82a700040a9456197b20d3c58f451386a62f6224ecbd9093a32d44f889ed0a2e330c1a985c11976158464c91952a7e144c63c914f0cf232fa2b0d50d17020a8c29d85608b8308d4199849d196a198c11a870913e227b415d82bd26f5158623f92f2893b158464c8bd90a2e330c1a986e7093a3154329823513e227b462983328ac32f6428b8cc30dce127462a90f9163d145e11a835706611276332823510760704384917117b232fc58f8823223232ea1d5c65122e50e3649d8cc309c632421c1c001008200fc17142ed80024f4c082944484830ffc1f98aa683e3196c8bb41618cda192c38588770f3a0a2441f92c122b1005605684508003058400a8001057e0904088853303e1016e3b1873b00b604020f8c47d0dbe1394328928d232221dc43a8879104e1fbc3fc88130e8613c449c8d57096a21b492f85f105da43aa00ac161000209040888383015a0e340f880150d6e0eac2a490d715aa147a1d5c51702c200041208111071a158424e80150756311a2b0c51702c200041208111251a21d4409893b07061b849fa838d03e2005436b854d15aa192228bc00102c209042e04383800205841208111251a21d415f8383000205841208111071a07c400a85170e5e2da42288b7d0b9d145e56a8bca83630fbc0d8432d8dc2177482b94fa83e307c40b0832d0ac217ec5e0432d802a0d5c00a816100021adc86b832d285e1c8c39881111276145c1c685d90bd2322482a85d103322c649d481f68bf702b460245cf8b9e2ec22e1c72f15dd1706088928d10ea0afc1c1c52f0705158600a873102c200042f485168a1b001c0e444f1870a17bc2cf449d8bf64a321c1c4ed08fe1fbc24e8385093e471c9469415247e21bc0958817230a48a486080d101de04043b287e708be17a457d438182a24c4c359850885671994aea42418e6200520f8c72f002906be36f90fe81eb02b419d8a6a802b0004946816105661b8400a824101ea21d4409886d03e206bc39a42b3802a0904000865101ea21dc413859f070a546401c816110ea204c436882505ee180437d86fd22c224ec2788a0d07020acc8ac868701a611741c187e513761d321c1c45d0fca186c50c874c85670e0400a887510260aca1c0c16110ea204c07a86fb1276005443681f10c02323c1c08cd28567058407a86fb127621b4300866d1656)) (q (ReplayFast.packedGroup 6 0x33bc70484071c21208e6718d83048a35fa406c2731b011fce6a08d0502e635823f3c3df09451f8610c81f88f8318ac31e82650f8237a23e2c20d0422369a3e0c6bb0da20b7c6ff8dbd1c4e0b1c1218a568f77010431e862b04d2075407080868f3716542cb84c507691dfe19e91fc8ee7519c6bf4751a916362239fc6d1070618f42c9862b0b321aec16f93d3090e456c05482688e3b1b4435d82e0864b18ec31583248e070b2c6db46f78cda19a459546d7819e24d235ccd290936377a359c15b08451aae2ca86ab0bd2176c66a46ab8b2616548488cce8cef087c0ee46539b4652a46c1464984d20772313cdb90b3a390230fc63b0b2618ac2cb83d50c3710a41cb45fb9b1a33cc6b780c9025625fa2fcd3d30152456a2ebcdb31c9a167471d45d187ba128a2e2cb97171617745c845a387b6474228ed1a322be1712287c111012d004e1ec801289731b6c296893b1386504a24ec93b0dfd104632b85e127fa48b21f6c3f90a390fae33f83ef08990ec64f38a9c86f319e402a804f07de4672180c06d00e2140a17fc67b0dde566a156c3d107b6110a155d0270b7a406a143c04129b90a0687382808507014402a84de85030a0414182872aee14f429a8c7a850f14a45148a252a7d0a0e1408c31050614d460d42838a420a0461890e90a7a3012140c2810e62306c29990e718090a061ab852908222f32032c05500c909fe1f7841b06ea111a13dc0d717760dba0f2c35306aa2b7a0cbd29d0da60cba0c9c193185e065c6558a23143e07944e5919483cb064c61781971956288c50f953e832709fc43790c504f6335c0f2827b19ae14d40c9427f9446287c946870f245a5954665833918ce2af4a148b9284f7065c6558a23143e09fc1408c8d06f22da413d8b9318ce0d04b078b2c850314cc0c9427f832e32ac0c985510a96439c64684dd09c639944068be884f758ac31b940483cb43ec5f44197832614bc0cb8b9304f62af40f2827f06720a0213fc27f0503145c617427f854a054413f928884f7065c5c98b2d21c621bc8809185067a09ec141885f185e0d5c140427b99ae127413d4283a2024614a74835710be30ba140cbe9259a17420cbc197185e0ad473681e599ae12740f24197832e2af442e827f868a2fa213dccd71cbe0ec20f2cb750761065e0cb950d02a230ba0cbc5fb0f9d064e0c98be8832b0ce43e24193965a0a0437380972aee32ac29d9323110245a48608097032632342a182810dce0d4cabb8cab0a76288450e8151185e2cb4991888511061e7441891e5034e4f14b128cd103fe07bc9068ff30b8a05b40b583bf04f60bfc0678213026247aa0c9cb2d0226025cabb8cab090a0a0437383530a76288450e86732646220c44088870ff245a43b992b709720ef414181ef03ce06540c9850f032e030c09983eb211601a20cac0972aee32ac140853b0dce1214089932311061fe425c839b050607bc668867d03ca175c36381e7256e0ef44438773110245a4442879d0ce60d4c5108a1d02a230bc4308abd045a0aac05a819504fe04cc14391ea8557025cabb8cab02a230bc1998643088e11942d1428385021b9c04b9577195614ec991888323ca22143ce86730226129c1a98a21143a17e41808c2f05420a8c5c9800105564b8c11582390506086ca8e81a702da3d42155c35302261b9c29d93231106479418082ad055612143fc82ff239612e495b83bd110e1dcc44091690ce6064c2878197018618941f583ed22861cdc108873c8503025c3988cd684f70a0430f827a8bf7288c50f86510cae17ea176c67105d91806112829e8bf7565c66545f9868a4b222f8d2c3017917466468113069e3d0c0a88c2f21a64b4455e8b93067a3e222e0c16d1e25168e3418c668a3b19fc226449d86a62fa21d8d17f17d10c8e10f829e84a745bc8af8850814f0f3c1da4097864632644f889ed04a60ec429180970c8e19643258aab0cee32fa04bc3b1012e307424e8b81014e2aac117833b2a0e2f6224ec097093a30721d8c097183a315432b83b1170212769e7886f22020ce45ec8c0b163d12461a291b087630c8c64c82530a960c8c64c83b108231b145d143b193da27c41918c9922ce3154000849d0fe60e5423d848f076232d42e783872ba10ec662a922d10de440404b8c1d2a9e2aac95a8bd8872b1c1cad7851c86f3000438384890a921bc4ad8962a8483123c248862f04810c96055842a8647025c60e839506f22e0419c82a5093a203c0a883b110de440498983250646189466183410ba2142a1d8c097183a0e541bc8b8106721c3a1cac097183a2aac6a98bd8864f1d1c1934379814e315424e880f012e576c60e40a793da27c4a1480a71932544c9d983d5072a0de494e40a7812e30740a882530162199404b8c1d163e0d2424e880f0762544c64c847f0a1254c42e883e308560d7c05343b193da27c4a14849d101e50f41d883d52766326423f85092a6214a41f18ba0876350f40008097183a2c7c1ca945900620de45ec94d7055220e465d87bf2b561bac63e8c970762152c64c440b8822185c20544a38b2a164c30642f58cae1032053c097183a08c417a80ff094632640a880a7218d128e00093d3093a1fcc4f889ed0a4655c462a962b18fa11f4251837f070e4aa465a42f58002025c60e89f113da0b8416e82a103b232d43cd93171932) (q (ReplayFast.packedGroup 6 0x456c0758e09059a04022f7c9671b920a443c084ad0eda17bc6d8476d844a0a448ef85930b3207749a1823f19e61b26a488d6e86f70a443c089671b9236c41bd85ef99e615a6704824b293d0dee2f7837b1c1112b671e85930b32034c06380cd01a2377c68a8cf31b1a4d0c2f78e091b620dee11f949e86b70edc3e9429192ce00dc6e4804b0522353409187c1109e1d241ad84ad1c790d6e6e482911a9a048c3e080370096213c3a4856906b633cc06580c906f515a63eb83db079e0f7471f8e3b1c8a12bc2de83a6895b034c068837b9bbe0d761b38d8c86b700f46e482911a9a048c3e0803700961db4427874901fe1b0c36786d10d92165435d835d1c7e518c1bd8e3b274a0be4714835b1bbe031468a804f0126521a1aecdc90522353409187c1006e012c3b6884f0e9205241ae84a7095a390c2b484fa86bb03b4091811505f238a41ad835d1bbd213e6a683b70fa6213c72283bf1c7610c421a8e43031a3452427c2290ba11f4e2c985950fa51cfe013811885230a44714873f06b6377a39fc2911c521cfc1aec0cf06b91cfe6e48205052238a46e4804b006e164c2ca884f0e920edc39f82db1c89213e095835d86ba36323e9c2db1cb90a466e487d31b921e841b48ddf040a213c71e80d3052224d62c985950d021a143038e44909f37241b48ddf040a012c01b8595221e391439f89350e92033c42749358256213e1b58d8c8fa709c41b48dde8f8308141048ddf0f463912256c4a70b2a165c25684b11c7e2d4471d47bb809608243a447a38b261654350473f876e25fc1df86f78f3638ea359c6d10d760b849be45ef8c7618ac35993748bcb030c0678d0c8b8b17742ed8192865b17940b5816d1a050a36146832d0b8a0d1453945c5851a0d0431e86d121b10cb62f785c5174e0cb45f5829914d619dc19d86f6865b17bc2e2859517ce2b84338859317c61944142832d0da21aec2ed8689109e21343e987412a32481c0e082df0c191bde2c98be3065a1b4435d82df0e7d17be2ca8be70b262f8c5f685dd0dee17bc6f4828d1baa09c457046f7a2161bda3bfc5930b2a1ccc30345df9c56362a146c593051a16545f685df0d4217be2f786f78b262f8c196863d0da218ac35d86f68e7f47f45a245ef92a20cb439f945c8bbf16541468be70b262f8c2ee85df0bdd1bde13282df14d61dfc5a246ab8d5636122f2cd4502fe341a241c2a9045e28f21c1c5950b3208740fd428d890617941c18e0310f60cb436886bb0f82352c14693a705c10a3637b87c11a962d5c1b18ddb051a033c6c4934d1ada439c3dd428d865a37b437b87c11a960d8c6ed82110b262e2c3288b57126a1e8cb19828c926b0cb46f683631bb608449d38d2f025a1ed405683128f830cb46f685950b320bcc3e046f78b2a166437b87c183fe371237bc32d1bda0c1415f85930b320bcc6a586f70232020409b81df291d1bde15f832d1bda164c2ca85990b2e03dca478d6d28ba077c71380850b7a38341da90e7195e054461943838706120c37b47bb82a22de237bc63d0da22b3c19c833315e517be1968e3906c61f021c1c48311d20e0c43d8af287070cb436886bb05c24e9c19685950d761b4416f910b0dee0e0c0e081510b260cec55a8aa32342148c2e78a8887071aec19686d105be070431e862b0bde0e0c13446f79aca35041798d688bf326e435343838da20e0c35d85f88bdf164c2ca828505322ca459789e30ca21bdc2f746aba8a236022f7d3d72a31179624185951655120e24185930bca21ec61390ef18651796241859510f6147a2e2c63d0da20d8c86c448389060c6c2ca859903fe07bc2e24483890616542c98cc90ca2470c5c885950b26332419686d10d760b7c2efc1c1136d17161ac8dc6890716542cc81ff065a164c35584831b82371c10a836306ca36fc6c08dc5019e04c42f785e51456333c51785df0b8917962ee85e5140e282c2e245ef8d56164c2ca8a151432332466a85ef0b8b0cec89e44838b2a02b44e1432d8b2616544b3835f13d6287424187bb0686380c6e3832d062e0504a2685c51a620b346d747bb93d6164c2ca8b2b16521774598448393d61b4431e835f21b2164c2ca8c270a3e1774619432d943a1b4431e835f21b216544f88a0d1c0627ac241835f0b2a18cc1b4863d0da243644f88a1d03de27bc49a832d0c561a9c19d833915762e4442d846b0f7528764f585930b2a2f8c5f385dd17d928361a189ee93e327ac2c9859516562ca42ee89c293df147c0f78af293d71b4431e835f21b20da44b3832d1baa389c6f48e3904e22bcc18e8d7c93c7164c2ca8b2b165e176c59449c399aa2fb40f78b309307260c6c744838d56164c2ca81930906334a4ddc9bb07960f2472849bba6ca39aa4d2c5930b2e514a4c1cd810b7a368a16cc65105b24a324bfc3c5079638fa4b3c5950b3250d249cc2470496369a49ac951143607bc47448d58b3a36da43ec7731b451ae635c8de290f718f436883328c1b2d1419c8ba6865b165411485d90c7a1b442c986070c1a17441ef873306d60d7c86c832d0a1e1d4407a885b038226dc4b38cce81eb2b0407a8a7a865b164c2ca850f0ea20cec5d38c2715e6147c1968c328b632edc63580ad17f90cde2d8966b066d19de2c985990ced21766c182431b11214642891ee90b718f4315913e90a30cf419d8b569073) (ReplayFast.packedGroup 6 0x77c00782e3134a51ec37b85591bea08543b648218776003a3b6c1df001e0b8c4d280c9296e1db41dd8e468edb023401a85930b2e4eb43ab876c8ed7077c06480350dee003c17189a50b26165c1cb943d080252dc04680a30eae1dac9d68e490ab2391a3b5c76b042a52ca3e9c213041608446de82d71bfd1f0611491988f77028c0468d748f07339416b8cea8ed708541078df505ae36d208ac051022916261018dbe85c7003c2c482e28ea704cc0928d548e9f01340258dca89e313c472544ad895a003a2eac96723f50b8e17185d48def04cc32ac1311bed187e06894ae8bab164c31d800f0c662c0a171c2e3001d0f466be816b1abd077e00783d103be0b8e25694592aa6187a0fcd3af28e617842ee8c8283bf07e400789a50baa18cc2c9862b0b32056c0ac9459010a0db41b5871d0d4e077ca5885fb1bd233fc6ff8e271b7a091c1718d3e8bf716545c486550b8a17a45c643d18baa07e42fd800f07a2347ca7289a51a3a340469086330da218ac35d836d06d6344c17086a71a1e0b24a3643d18b120f422eac569001d07e62fd800f0b26165c683950503f10b8e31e86d10b2618ac35d81c105960b8c13385d5149d07e62c48da303f235fc1078039009e010c2ca85991b220f243a794e51b2a1d4c6c186f701a61dac3c1929b1a8a03dc8ad8093104650d46c09353057e44ba3b5cd610eae366c2c9859729020e5c6718401011a531a3a9cd910b26165c3b580cd0ea6338a3b5c1f90fc203643b5949919c51dae6c0804b1ac2368c6c883c91afe083c01c85930b2e02343b5874923be1db689183968ed753946ca813506d236123a7cda31b220f24691876b19c603343a7876d025a04bc6c28a931b291db60fc8d7f0fc236040258da3041e00e42c985970e92477c6b0861b29d51d3e6c8876b19c603346d183c903f235fc10780390c6618f431586530d4e208c13388b719c6348c6b094910eae1d34097874e8ed7165c2c98753872e107c6cd474fa9ca365237bcd851b461be437b41f99b4607e46c282150b1236441e485930b32165ca728d95026a1be437b93430cee338c11f8397287a03342008d8f009a21a237bc6330c56194c353819283f3368c2c48d910b2616642cb8221289a0b5c0ee82bf1a4653946ca812f0dee520401b823f0792338c06693990f7607e46c046f78c7649dc25646c9845244a232ac595171e2e2230dc401072d17ee0078589001e02d4319863b0776111a1e8c15702b20f421b0c18506c233c22f7c6330c76111a14bc5930b2a0a5a2c4c3d528b10a5e35182968ad3164c2cb950489e339842578d58895b164c2cb839687a318ec2c9862b0b2e186a1ddc59328790ede31d8633089105161e8879a801f003c69993a702890dee36186cf00a2015426d41238246025a0a2cd4d1c82003c6998159028a36321adc04f25f10c361ed946e85230f6c280414582d635ba091c5930b2a51a208ac0f722b503ce34f8606814f16542cb80a681e324ec27a400f801e048c6f880ff042208346ef86b31b61003e0788e3d024637c4096800f1a9a03b41ad81010eca04543c280f2822b03b40248e3d024637c409680370b2a165c3af87650ed61d3c1db8e5d077638ec1da84a7022a0bcc1c18dc8801f003c3b281231be204b46b780ef061a0402007c0f11c7a1e1400780f381a612b46ef87e11b91003e0788e3d01e6048c6f8812d006e1d3c0258dc9001e02140fc400f806e03c471e80f3024637c4096874f008e34540268e3b0f3610fc71f8e430aa6012c6e481231be204b42c48593028a0b9c6d882cb001e240c0cf81a71b19051607f86d10b2a1aec88582e281e70edc1e383bb0dee38fa078c12301e235bc0798d8d02e205b40a240f386da377c1bd8db11ade03bc0918df1025a0d6c08087670f721d943c2829101e613c41218e0889e3164c2ca8a4f14a24d4c2788dc907063912079c37b01e513c60918df1025a44321bdcd6f01de048c6f8812d06b604043b387b901fe164c35982e71bbe372488a82ef06ca38a21aec08d019602821adc1231be20c361648e088523164c2ca8201042a08447228ddf0d460f7430540f38c7a18ac13240f181fe1c72007c7790f6a1ddc3c08755025a00dc10682cb02020c4c1868005001e03cc07886e10e9a07240e687530caa208427841459c8610dc68a4123828a363414891df1ade048c679835b06ce377a1adc0cb06f652420a2cd6f02560512091cd6f06ba15a46ef8123028b382407782910eaa040415f82cd289a36c2091c14506b6038401e82910f0204bc0918e3f1a9a0f6c88b8ddd1b9208846d88e090486527a2b4c35b007a03bc1488755044a15a4080812f024638fc6a683db1bb915a62cc8593268636c41668e0886bb36346b7835d02da34521aecd8d1ade0d6c21b81711c850d6e1488781006e259c6e4804b095a0d746ef82050ad2363409585ef04e63454a4d856912ce37241ae8ddf040a012c1ad803719e60dec2fd45ef9c7a24d41ad92488ad30d746ef82910f02259c6e484ad23be15a4679815b1c8115a6364837b8b26166411f824526f236c21aec2910f02259c6e484ad23be0dec68a835d19e6022c050823f0cee15a46d8435d8b32164c9a18db105221d5470482cd1ade03bc080812b06b90dee148878112ce37242568755009e1db46d8837b1b1a04ac2f7803d0126)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9147bf80d9053d097602d8e891f36263c203938d1f3109560fe805b1d12012c7b88f9b224a07247b58fa900ba27fc4c7859d00b20e4c7cc41fd80b63a24003804b1ee23e6c332865f0cc607247d481fd079e01647cf805d131d07f600386630cca011c7648f9b07263e640048f9b00963dc4003865f0cc607247d4866500b63a2402e8407131d072610e83d30b96182a02dc04729363b2202cc3cf079a3e7c2038f9880af3e641e68392801310d47cf4007808e3b2400380db1f3e035474480d91efe01f40258f711f3607dc0fe8217037217342e58f6b04ce3ea4353824500ba22da003c0471d923e6c6ae8d5b08820262002c0570012001c002800300b20b3402d939080bb01743428f7e80bb1a040238ec900963dc47cd8d5d1ab6036410c829f00ba10f4890804b1ee2011c76480d91ab635747cd805d0b9a026202ec68100963dc40238ec90432036414f805d06d23e1a02ec25f1d12011c764823f0006016402e93931f36001c6ae8d5b047e097421e82550391097611f825d03933e347b582c7039116069c294c88ad3196457644fb84221b5a26fc305257d029e17180a709be35140ad8d5889bf029c17184df02ae05746cd44df814e0b8c36786d101fa0d6c26f86cf0da203f4053815b09f605fc6bc44fb82b60d6c68f43619cc20d8469c44df865a35821b3cd9506c2348a1adc03d0b32165c1ad43618936002a053c2e300160dfc1b080cb09be029c6c18de502b21ae2053c4fb09be518c05382e300160dfc2c98595052e15a43f083671a8a36546d189831b1e12bc640877305ae057a2b4c4fb052e137ca3180a705c61f842b4836d1b0a16546ca8da313061be45f245698fc20db435544fb89f60d8226fc36109be13ee06682e31b22032c1b68de089bf13ec1b080cb0182343421a8581028e0f6c2b484de89f70db42c044df8d861b3c21b84df09f516061b080cb01820b8c6838d83086e10d417182970fc2260c6d18d8f009e35141ed80bf00160dfc36186cf0b2616546cf84df096232044d38773239e087c35981430b4515a61b082e30ad2160c2c085731b35160e06682e30b0636422b4c6c30d9e15a42a184d88ad30d8417185690baa186c30f85e51a8a15ec6ac461f9b2a15ec730461b80160dfc31d862b0af210aa2f2c0cb05c6002c2c985950b0a360c6c782970fc212bc4c18c3b070e32022eac56906c2033417186330c76364472a8567088515a61b080c1019a029c6a78d19087e39640c18d7086c30d8467a80d319d20b8c1b68ce286c30b8c671856919b60314674836119c115a666f8ce1030610dc67d42e385c603240618cdb290a338421b817119f50e5e670816f19e10b8e17183970c3d12b60d5806100be1e3c3c387cb03ea52f418285f685c7030c1cb84ad05c616642c993431a1200f4319863b089a15a4a6880c3072e3474005849b1a02057468f45698186345c00582e3052e34842ce86c30d9e164c681856907b611a468e84db095e067463b45698186340c00582e3052e34842ce85930b2a15a468e9463095e32042de87e11a1515a60618d0300161674171805f017e164c2ca87e11a16533c2de87db13f61e3c8e793831a1d12b617180c3072e1b0c36780a7079e10c468f84ad09b215cc35293b4895b030c1cb83cf1a3e1e6c68e800b0936057468043bb82e235f21cbc093017e02f214bc3dd052d0b8e06785e501a2378421b8d6702e2379a079c2010426083c2ea40638b261654079400f819e067a005c00f29ca003c2b4800b072e018c735820912ce373a031c00f05c6164c2cb948100c5077e2c9859928ee4d0c8fd4063872e0eec10484ad0016003c17189a503be186c6e6855900c5186e4b3800a8bab18f42c9862b0b3219246d3406380c6017c10085930b32259c6938ce723f651340ee82bf047e186a1ddc4ad072e018c02f82010016003c17189a503be164c2cc947b1a7e1754a2681dd057e08fc1dd8cff0c374e64a7044ad872e002c16b85d4872f003c2c9943d00160c0c1dd86f7072e33dc0ef800f05c6269472880d1137615dc25684011aea05aca758d550eae1d349d38d36872f002c00782e3134a077c30d8559072e033c1b48de0872f077c30d85590016003c17189a5137620842bb81330606164c2cb9481072e35c437b8cf50802019e03387488c37003c2c985970c360b8c00789a51376002c410857703be04cc181800f134a164c2cb8397083e521437b874900d2477c3f4845d19ea53ac6b846f7806e00e401a878319b915de4b3874e8777003c17185930b2e5202005c00f05c6164c2cb83bb001615dca408cfe8aef003c17183bb0016077c4d285930b2e0e5c20f8cf719ea33ac37c85590a4a025a1ddc63d0b2618ac2ca859904020eec10a820f041236a46e0911f03b90eee10085950b3237fc10381fb1ba9002e00581df0dee003c17189a513760eec0ef80c9006a003c2c9943d0aee39321ddc00f05c62694381800b03be032401a86f713760eec2bb8df28e07002c0ef80c9006a1bdc00782e30b26165c3818397287a100472493ad0eae1eea381c6f9012e003c2c985970a4a0e5a005c1df0dee003c17189a51376164ca3d876b1a6a1db46fb800b287a3922005c21503be032401a800f009a4eb43ab80350e921d542c985990b2e51641cb80850802028c434800b047e04040ee87028edb) (ReplayFast.packedGroup 6 0xa8c18286e105da0d5c4b68339263a10943df87ad0e050bb678382732099016e1f888df069e250a00ec5b507e200741a0805b11be0d5c4a1896d25720ce498e82ed0f7e1c0c8f281130dda0bf41c9c3050325016e325801d0b6a016c1c98357118a02b446443938c960d048e1866d003601dc1ab81f7123a0c14370952b27d6147c2ec955e80b70d0447191c306ae25ca00ec7310082010c35586b700f20fc403b86ef0c1e16dc00e94e9076a0e4c2da867f00b6152c1fc84430e16113c43b8875104a204c30e8193128627f42ee94f48c3b1a2c346866d0b06238a02dc3f10c3a234c4e6805b13a624b4a9589c68c3b1db41f8870b10ea21bc8c2861d032626ac4fe85dd281918762da83f10c3a45642c189491362284415195aa8c3b187433691a7119d1aae33f801700e602f45e685292c4e556ca7485b50d5626c449489a109be267a355c0750032046c03b801b03ee1dac24287730b6a0fc40c988df12860c143554773803a01e432593fb10ee21bc41291850a0e0f8c30e91590d16176422784c3088d1dae469805b125a1aae1a781131ef20da47c145cd8dd61eba2dac5b511860b4448b83f100ea006400d807706c60d5c1af955503ee23ac08c88ef0ed6476c84c45b585a2245c398890112260fc4487864b00ea006403c94e911ee140408d84e70a6616d4377962711f648aca0688f30bb2120c2e645b5802e01cc05e891307e2243c03b80791216183c2f090ab1e3e062c7d2449985e241721f8c03d0082211c03a8019003601dc3b9891311760cf40fb831912920a8c1f88a03038e046481443f191c600fc02080430cb61aac2da8a110bb21bac0f783f120a61264798477385a21dcc39789168ee71cbc01e8041108e1dca3c1c34914791dce16888bf05a20cf4473807500e6006c020807700f207dc4a78319060a40e482581c703de474c3558a168edb04444f642ed84620bb22c1c5dd0b0508be118822f112117762f485dd141d1dae487828911251bde02080432a9a16dc323951e89070104021957a85a31bdc168848324161dac48e448385a21bdc464861f11890b4637b848300860b4446488c511220aa43738347137e544c46942d18dee120c168864b0082010c3b5891d11320d2c8e1866511d6112c0009629126e0a8491789488ed72a1416846f785a2120c2d9864b0cd61b5c3b686f7118a230c373833d06a649b237bc2d1090616cc36b876d051219ac02080430ed61bdc33095030b691dae16884830b661b5c3b6866b067a1dac475476d85a219ac44888990ed70d44a6646f785a2490443790c522f623ac90c89368b6700f40208235284d120e37b83550ed61dcc3b685b309060b449fd8c7910de24c486282af0a5221c23b9c2d10c9619ac00d85cb22e631e4494962512791db6168866b299a24b23b5c2d10cd6533449146f785a22334916886f218a1bdc15791510dca233c29d90e711a51bde1a988c48b671bdc466922d10de43142d946f785a21bdc542891c8def0d2c37b8923027e264a37bc2d10cd648b443794cd218a51244a445b385a223242d988c489070b4434b84828c171d049fd448385a2192c3358bd7035a23344678453245a21dc41286870bb214d48d1932d11b50b46168860b09051aae32d86f68c1723144a486db0a7e00f402188810e8248b4305448392860b46021848305a2237c0c9813f22f625b444086d70e82243c91690e3131a544c45a42d18dce1aac471813f1192238c03a803d0082010c03b884511221b5c18c88c321c60cf4182887505a2273a37bc04100864502355c4830dee45ec4408741245a00f402186ab0c4223ca355d0c30d551bde8bd88810e8248b43738075008601dc15f90e306321bdc4c9951311751bde4418813007e010c18286ff09c224ec2908f34890700f402084830dee1dac46988fb13a645ec09f888112b61d0442290e311451dae3738b9b0e66143a37bc4830dce237c4e686f7121d1c0e00d89ab2c4a283a37bc351054626fa36bc00123fd120e355865909060004373803f008258a487a82a11192256c1a889be8d57000401f803d00821aac09f90f5113a211c4b646ab807a01040c9884711751a5e8a693fa8d2b19ac1a994cc8c9321bc2f5d101218a14d42f5461f8dce257230dc66b0d11120e1a3833b0905182e310892285a31eac18282a327da0b4424d8dee8bcb19ac32594108bab0b2481d45cd920e17a448745cb87ce498a2d3c049246d16960e389b68b47114c9fe45838bc227da220c247206910f627386df0dfd106640392328727191c328864b2a9a27f21c0d1a50c4a0e02133c18702fe3d9212ecef303063ad212acfb126923d620fec87527f5072636e85e122c1017632886591155016e49688fb060a274a02ccb2310d9002649d8c2c800f012c0238f9b1ee23b24003805b1d1207f4004865d0cc244940e48f6b1f52015c7bf8245116e22b402e859d1f3e10647cc405781b258fa004c0071f36002432d805700b23e7c0258f7103fa001c004865b224a3dac02d8e89080e22844c482450b3a3dfc34b8fa880b3012c7b881fd000e002432d91251ed6016c7448f9b079e1a7434a83931efe3ea47cc82450b3a22b2004c0471d923e6c004805b1d123e6c12a8fa900ba263c02c825c84ab09540fe805b1d12001c0238ec900963dc410e85a50b4e3e647b584071142)) (q (ReplayFast.packedGroup 6 0x1b5e00b921e8d57005c90e4295802e0a52346c01723b9199e00b90ba8c6f005c433461d802e473230cc01722e9182600b91628bf3005c8ad45dd802e18222e6c017222d16d600b91108067005c0194087802e021a2d9c247227916a612382431ced168612382431d290d2e4b2835106962e922cfc01707b6470225cc551097109ee06c827a880b190420245838a624a022b4c0ef2945144e1dc95088a0f0ad402d44d181b202f2002c24b0009037610180dc8917122c71743ed8a960fb224ac65b1c9d120e000894488e70004444445780024f4a172c00105c90b8600082e0800f0124003444b82de5632214c0012a7110963308a8c880b18c4849432180025472162c6f308e509de317949683db1b6c9b741e9a912002a0e4c01707be089c8ee4077880e01da086c7410f7a0a949e78619064102e6289922c803f013c02a84450a520fc405c801f0a9e0fe422386790cfa04344f488e1135a4f2c1aa9215110622043f78741245a264422b8422821b02e400f8055009e11142a783f9088e19f4333863900da01ac0378071021a268c46b89e50dca48944428881104e20943a0864b0e1a07244ef85db0b42186ca9081c1050a41b445441c98c9621544af85692c8222a48328904821b013c02a80b9088a043429486972345043605c801f00aa013c222854f07f2111c33e82fb1351007e08680b9003e43a44c2804f00aa1114294802500e20e44036804f00a201c428189d50db624ec85990af1e363e84202818b2611007e086801f0172013c02a84450a5207240f4806d00a201c41f3850303da25d436d893b2c423f9c0c08fa08393013c02a80b9088a14a402882c5088e07241f18643073a22048b4850b06620d9413b920e873b468c85f893e858b19e439a4277809e01440b5824f82da3b1a0f6c151264246920f4c95502a24cc200fc10d0172007c4c341c98de6566a00fc01721d22704010801f0046235c0e489e50cfa4fba0e4c6e321f1043602a804f07de111c33e86670c720fc41bc90e901721114294810d13a223849e5847f06aa16343719215110622048b487bd10be58544b8410d8852027c08681c9139223741aa8b868393468c4418813039227543718b9a821b27044f488d713ca0d542c686e308fe4854442888311021e4c8b487bd0a0e217c312861712be4b8c93b890511520a241278859058a54a205cc0b9133a109433c8a2911d218dc027806b00a201bc93b88c1053e0a247818f7d031605cc83c83651ffd02e6212867d143619e451488e9111e27d4229827721d226f402a8053008a013c0288f9d20be42c478b810d021e07b40f4839d073e02e443f4277884a19e4514864d13ea114c33e8a1b11d2199c027805500a627741f3905f21623c5c2de82772ade1a1a212c04f00aa1114294844707de0fe44ce92a513b90fc6314862f088d0ed60bc818b1ebd0dc635b86bd09b50d761a9834d123d0bf609981310dfd0bee9fd914d17ad0b7e260928285a304ec08c811d09a24f1a167c24706b9019e01a8066857300d4066874a845f00d4060873c81f70dc41c8407980fe01f43074077819253aa03ac81323ca1b8418294f505f61764aa840738cbe09a40d48639038217e202ec64f045a0a24126405b80020b7a021c00105720b92020c93b0a1e138c603403f86be4a4201ec01700a2215a00dd2432a61005e00b800100360a84b14401b807a194400d8043118a08c43c18043003600fc19d80411131010e02180ad0035010e00d803f007a1944471894904620d0c51e833b117601061b495548037006c946803c8037016c48e89730dc223241688979007e0c0c03b801b03ee00f4328858b10ee21d4413883110262164a7d851f2abe17642cf84950e0100fe9838016807b016c01e88c90086005c4b192a9113a0104225865b12da0a2433680012a0616da01ec01705a201d4039803f007a006c020804300ee01e407d805d2552474caaa81f7126e0b74423828506860c0ca7e89fd2abe19b42e689f680bb03ec00b804100860174117844b11560cec1da8936845f08bc44c80ad117508be02e833b01f6006c03b81f7045e213416782fd076b1d1c60542fd926e196c4a142cf802e0004168807500e601dc03c86810cda0a2434486f70bb2474c501955f0b0508be3a0870c81f7005c02188d925522244117833b118a46ecb2a405d802e010402186470896017202dc6d7002d007677a82731fe900663218426802f16d41f882d1002e289400c897901f60b4400b88e7003225e42da886f22020d2498e401985a20fc400b8a250c9616d4473866d003a00644f9805b117e16cc4cc922d08a616a202dc2d10c96239c33690e3243221dc50488250d161a2422985d90906266200ec2d111ce0a141449555117d006601f803d034e057a00bc01711c6005c02d801d050a0a24aaa88ba802f0bf42da801d050a01d400c801706ae5554a7488910236233c19e90e310ea1eac2da8075007a01dc18c88c505460c1408982cf048a3a1a00bc05b002e01cc05e82fd003a0a1414483572aaa16d403a801b00ee07dc18c8899060a0d3c17642fd80b6192c2da801d050a0ed417e88c90672541caaa822e85fb192c1da8285007a010414482fd035222721dac8c52c82247217ec3432385016e02d83f10326237c00e85b500ea01cc00b801b00ee02f40fb89430632) (ReplayFast.packedGroup 6 0x83c8334999810a4ee24c9c22701b117bea2a85ee931f04c4896426b8c5618f4135498d84ae097c322497f8c5618f413449798c5e4ac24b9c6292ccd25c62f485e118b10bb617690628c331864223496d86762942130cf8121120be4825425984c20962183c681060e17a45c24967867229e24b2c037007600d4740489d87b622724b1c17502e63c3247bc04d11ed257e4af816f02d63de24afcfcb02ea3cf24aec5e9157108be498822e8ca71a042ca86070ca5256e4ad816b02e23ea24adcf4f02ee3fb24a7c1831ebd239e34288e6904721f4411888891d3002c0d48ce91bb637a445d8da684ab23a412a45f981fa17e24a4c1811f5d239e473816b02e23e7a496c049125925160bd8eb2876b3b0c1da8f8e928703441e491ea91cf3f940bb8f4684ab09544738ecd03163cea49fcf3d02e23dfa49ec16b02ea05dc7f049379f0e05c479f49359d861a14765490b81a6242a498c213041608440d9903c8177011c04580350e9a02ec3ab8289014108be11781b3840206cc479422f841a085481b40bb817608ba496c04b008e3ada494c0530432021a491c9231f96062c79e4923830a05fc7bc491f8aae1564842475d842a18fa2f6cf4902ea3f722f1c5f30bda178c66340d9809e036205dc75d017523a647388e902f205d4759491d868a2b8248bc1d5062a0b72489ceed076a4042487ce13240d242e0628eec920f106ca55490580aa0f34043490382e63d1a47bc0471d8122d612288b4913b1534280476382f605cc7d446cd82e63a2231fc3cb2929000e8ef8003014118d607084788c5b133c08f45af88ae0462143c65d13c1071e2d782870b5e071c72d85591cd218b49418d5c8c5b05ac6bd45af838e16bc38287090c5a396c2ac8e69098a35740ba83591c6d18b62aa85571ca613140bb8d50838f071c6d08d9311ee16bc3838705115613146a381831ac5118619d8aa2850704f428041c7838e1c1c38285511186071c48185510c5a18d41418e69080239c40ac815b1af634f467e846101de033404680a30eae1d8ca51836b1bf918b673887070c7e18b4293815b084d18d60a394f0850f1c1c2a8870511850a0e38385510a4e39c42a98e62838f0d9431f86350892035c22183a90d961b0414189030aa2242c4878553120a241c26c8147010e071c3828734838f035c38286cd0c8218d4316870905361a9c143836b0c0a016c13288511c0a18b432082650e0a1c240e3889c920b1c1c38287091209243e485863f0c6a112406b844307521c1431687090aa238dc487836b1bfa0db439a86a7174e0bc41778d5d1ba604e4457490f9c6e388c18e8d7a921714d471b834d1c6e0d541a9870915a1241e2628e331aee0c7470c49058a5e3052481c90306ca38b2481ce5b031235ca480c7050e0e153a47dc62b0c76109a47bcda10aa6365a2d7c6350c7e110a1ccc5af073123ce47988f70426081482748f791e64114104906691e7081c10a8211209123be10a95a28f8f560c18e87670f8e0cfa25cc47f097123ae04f840a91d33d0c7d881731da9239e473818502de060475a48e784aa05b40b58ebc84cf0974133816b02e23b2212ec8e704ce0972473cecd1e7606347dd48e3ab1e147a46fc3d508f1180606f86008a13121429c85088cc7164c331864491bb4b6c8bd48db836a076a46cc6350c7e111a469c03729050e4e1c9845084cf05b413348cf81022dea085c10b241e05ac0b98edc919b0a941548b4491931b9c37186e5177d036606c8086918722ac4618c7f0a72326a462c3ef0cfa111a457c053043a021a0dbc1b703c111be2d088ae88d311bc2348086918714ecb0844418882090c1258ea28883110474c48bf842a04c42b0c561062522ee12588b58b3a222203fc07f010a0a7a457d041048a3a9a456c2451d5116a62d48ef7048a39ea455c5350a6614bc63a48a986a60d5456141c7838e228e1a7834906aa2e9a0e3c8a1068a2b0c51a81c715b52286579835315a122767df81811ed122667a681731dbd224e2ce83c526c122465d382a316ad14de19c8536911f0d3429a8151182d22264448ab514c61b9c4578ab3027e29d44478aa50f0657dc54d488f91122ad437388af17362a6c3818a3f01722a0a444c8890e622a92444cab3111229d40568a6291130d5c44494e9151d22264448a9b06ae2acc3978ab109ce30b4b2b8aae91130d5c559872f2c7a21d443788790ff246143a1852f29d22a3c24286df09ce489a2dfc21123d512a636f882f10264c642df84a90df5221e338960c90ff14cc6364871933a28a422989f490cf0c1437086fe897f12fc26e485f81062eca3a2c64d08a61d1242bca4b06762d2a201c64d104a100c41e485586664f1436882bd0f59043619c810c909f034437f86fb05fa4a5a426d4e90235208629688210e321c6c4079334908b08545004841806e04ac067873c904314b444388790e36184c3854807826a530a3f8c09501651efe14495368f7b02c4aab92768f77037c14f44a5807600dc49d84a4807f0ad401f92468f5f11fcac087f10fbe045601a803b0cae4cea00bc0170229019600b80648f5b005c87247ab802e54fa265c01709951e6e00b95148f1f005c8b34783802e53e23b9c0171bb91db600b88408ed7005ca14474b802e3f223a3c01723291c0e00b94248e03005c82346f7802e503a376c01729dd))) (q (q (ReplayFast.packedGroup 6 0x2b4521445d878e11748eb84f494573a3c5158ff696473ebc2ac8fd684eb09d477c4b199632423258fc22303b513d61e384f4963b15542a9900896333cdc1659042962350cc77e47f3a8d6064a0f1c1e3044619843f944198a56114c20c4b0f8a3e02b459f4b05969602b459c4b03a13a15648064b0189ce30b257dc5e10e89210e339822d1085285e0278055142d2b0e37286e715852bde5dc80ad18e52bb665780ad17a109463278289045a094256eca87027e296a56ac0ad17512b0e36d8bc292a7254c6354abf8db65812151cc3f027e2ea203ac2a300e920ae41586869093192c33583af282221dc43a88311026178442484ab0df523762ec88dc837f08e415d81be94e73ebc0c18f56915722ac5399016957b29d47d8818f1e752aee01b92ad0ad123ee00094368def002c1bf88fa8a371bdc28d4ab989c62ae24ddc6a511bd241648289ba957313b461f4ab59ac206146834ab389da138c5b64ab18bda3edc80981811ec12aae5558ab11f2205fc7874ab1830206147624aa5954a2a6c0c08ec88b6708442d946058196084426646038c0a180c0434a6394c6404c5318fb7030a3bba557d3c5065608ec07e803295573b6c7ee818b1e912a960c28a9a899b091c26682ce8eb315a43ac82ce953b034c1088868915729cc4554a9b9e263f840bf8f9495333fac7d3818113ed04be094812f026a3c92549c0cb018a39f2547c129025e3c9a546c3bd0796428a542cf1d02da3fa22e0ca8502de1702542cfe102f23b7a539ca73127a3d340be8f42950725cc83b4a778c6218e43534a75830606247ac4905920a05bc0b58f8e920b3f6c0ba8f468d271a4c4824a7382de05ac7ca498d81be26343f845eda5aa17b2531ca631fba05b47874a6382de05e476d41b994c606e4461854f1cdd298e8d081b8949f08d462846cd9d221b3473f4a198f1e0b824dfca19137e405251fd0071f1205ac7e94a3d947a0cf48f84a3d969a0cec52641b98372143a193c2a5064d28be7f4902302d63e8a513c129026a3d52456c131024a3e12450c8a1208622b483841b98372534c0b14287853a0a1a4e1cd9d144e395a455cfbb03023d920dcca2f037222ac7f589c32049289e2ac8e62920b1a7414c8a26850f0fbc33c8287053624142234a2f8372153a48ec3d5085522864508ea1049640ca450c24704863a5a3aecf2f0936406233ac91d114118de29a8533087730245e280ad1921108e09a875c84ff049c7b0426d89da138c58441b983721cd211ec07f276d06e63a381b8837b19d411e81bd00b506e631b8a2f27661974ae080af08ee0fd41f987071e6619e432e84232936025411e840504fe10ec88e943d0bfa06e435b826c945f119c31b41cf839e016a31bc1650c6e058a500c6591401025632280950ce918de31b937529a6042a31bc67907f2197c31b4a2b848a3fba23bc477145615542ab90b288ef40848128553203911d623b8475010d06d60da821f23b1224e1078892945742d42ac90b6944f03843f84a258cbe45e2511cbf1027e2eaa4f7c9ef04e209d473c49ef93de39f2510ca2104e209d47674a219daa09cc7e34a1f859609145234a1d87be0f6c3534a19943205d40b98f1094333e4c0bc8ec6836306c49ba8a178cf2113250ac0cf01923a8a508c1432be9283e00583c507723932506cd591af205ac6cd4a0b809e01542224a099e4205b47f54a07a31e468a501c65d2c112806328888893fb2e44567920d16890f461e88da293e3061c77349ed86a22282491c92313e127ae1b983b9074927868738526928b1f541d2489991323bac7ae817f1f65226644c8ed702e63d1244cc16d02d63b0212ec26704ba22640bb8944929f239c46d890313d627b4342894e921f44dc4f048cd8ca2243a448c8cd11211efe32787be8bdf17bc1db490b819e242a3b7c3d50edd072e10181ca836319e40d8448b87ee122a4fdc66d2a1d0c7e0ec831e899700b426540678192019a1c0c52f07011046334841093ef3e4c7ef8183215927c677f8eb903023b424f1d4d513e2278a4f9c355069a22824f8c17702f63b1a261c17102f63b72117c437065906ce0d9822e83734f240dc84c293df09cc74d4971879217da4adc97112b5186e8a891550c3527b681390010d0a407a4f5cfab1f7a1a147da40c381a2030c78c49e39e4240940b98fa693c3085c0ff82b700b5277e07293a0938f277c4e3817102ee3d2a4efcfb91ec6060c81249839d163a140c18e9092b7528462e4931834e13723b1c7632ab1240e4ad898291b724c4aa347f391b61912196c32d0fe520364068d06849f093c4ef816d1205277e76c816b1d85274e1039058939b27347a38ed903163f6a4e6c9d3139a3b0a4e9c18502fe3e3a4e7c07100da140249fc93f02da05ac75c493f9dc605fc7a9424f9ebe3bb40bf8fb4821724fc085824f241d27360c08f0c938f3fac4e1c16b1f4d26fe7b1818b1de126ee8088f5f03023ed24dccff903023eaa4cfc3f907de149a3b1c763133e3b2a00cc631003126c64d3815d11f526ae83a8ff702ee3dda4d3c62b0c76108a4d2c62b0c7610aa2fcc6d10d9e17e23a5c74b05c1268639884dc93073d9c81381831f7912c62ca8d9f1b0a363c6a28d81130612c41798bbe91ef012447b499f82ee3c8a49fc10b1e95239e4ad88e7126324fc0bb816b1f9908be1178931205a) (ReplayFast.packedGroup 6 0x181c14182e511d222d451e8c0b0aba1cd41b5881b113a52c441286f70bf6294c523874514a10a0e36885930b3230ac0f041b3816601dc17382830c5618cc0d9822f0d4d0b9e05981b300ee0f441b3815f016601dc173863d0c56099405980771966305c2f74367971225fc0548cb30bf10b9e1ed93b4836701dc059810187be4b1c25140b38a5201dc43d80b302b618f4315826903321b442c985950b320dac17081e12962143c08088e9116a0d940d9844f0abe205486282e70e5e0a348d1896d0a3d0b9e617800a8367143c005837f0c6618ec31586a7084e1cd42fd8527280a2acc73541018b3218f431582690b261b4417081e12962165430383650e5e0a34005837f115251c2059c62b0c66040403b83b707a21a9c0af841d01c2149c0d993750166009c19690e7023d06ce03b83b707a2057c315863302021a9c20e85270a1e10c41dc868100160dfc35d86d105c206cc5c98593047e216c173874f086e151c1b3800b00760dfca3286b887a3289c39a43b786be0edc21b800b06fe0f44a3843b780ee04040af835f0c6618f4368862b0d4e1cd41db82e51712461c05485270bf25014a0043b780ee18ac43d815f06be18f4a26826529361a821b3cd95101a09b2080cb9300ee002c1bf86d100c60edc170945d29620d9c287810129162f9412186b8876f164c03b835f00c62e4c36885990efe0afc17284870a1e08fc3a883b70ca6177a3bfc5950b262d3416d46a1985228f41e885de8ca71f1c5f58d608b432f6439a43d1956a05bc0bc8d04876f34d469140778af215d40d385251766154400585930b2a0edc03b87a306d20f446c88ce3171635846d184070cee02344ad823f0fc50f4632a87a317661544171819f0eee15941b191df0f520f442d086770fc2081c350856c8b4308fc9ef8bc1057e3384678831d067d0f466b681711c41019e5c5800b06fe164c41c8b8518322624033407791fa21ec1db85250aa2164c3bf882300ee338c6c48d610ca6360c3028d8480ef195431e862b04d22e1c5d9819f0eee477c03b83d10f9a23cc2b6804b19ce36fc1678d6487a3195431586330d4e18f41348b871766002c1bf85930b321aec89781e103660f444ff856d0bf6168419c889e904718ac3bf863d04d21544005837f0b260b5c47488230fa615949d3862b0c661a9c5c388e713ff2ecc2c9875307a215b40f489fe8b132e042c48da691fb0edc29086d111fa1e8c1b482e10d6652c49ef8b8b0aca1ccc1b18c210bf622ec0be8e3891fb2e4c5d98551001600ec1bf863d0da2164c31585990d762e1c134877f140a0b840f081b30aca1cc460d94b1104647ac45d828d0a7623f2502c62b0c661dfc353863d04d2002c1bf8b89171630842b2835f117605f4a3846a18016164c0258dd51b8236945028dce876f002c36885930b2a16640ae83b70d424d0c172873306d252c4617c5fb1cd6126c69f43b78a4a15942a8877f185e4dd41db4c2f82ba52740ef949b170e2e4c5d9800b00760d9ca3c91ea98572e241704c299b1235b40b68d129847002c01d82e323d5308637b800b06fe164c2ca88391832389c4ad8c5a983b22ec7104c1b8da20b849ef86f700160dfc6ed8d2f1b5a33bc41c8a1f1bd922ee00585931cea33ec45d8dba9833002c6d6859d1c4d081e103821504123702103cdff040e3752033c00b1c4e33bc6b683c500cd01de0058e1119de01dc6b64c17815617e2486c3db0ae64eda484c53505190eae2c9859512120eac4864c0d801600ec6cd898f1bf11686368859300b623a489788b50b421a141e84c0b8486091c67245efa6ea17ba5fbc12b026234aa5f8c7e10e9d1436a5b816b225e353c2ac8d5482032ecc005803b05c634d4a5b8be501de04043b287550f0a143410694b48a1b14343a44beb82de52da42ecd7f10fa21744444be980a2013c1964b8b84d6002c2c98b8a97cb36dc2ac8db4916b002c2c98cef1b5a22d47134bd98d861b3c36886bb0a4e152c1ca4bd785c6360c0658ce297ab133c08e4bc180165244a528d70977f52ec6714b8980160dfc3158599044247625c3c2e31b22034c6c143b98772002a2b6c00b00761d248f591df1b2235842b68ce2970b36240998e168f8b2e1c3e2820b1b511d4e3a98b848cab2e2432a8d949767002c1e083c31ca12e4e69b94a6971f39bc72a85571b352e36111805a971735fc6c48ce31176368a5c4c135026636125c3c7c51bad2e166ca81291a892e0610582051b490966038806b08f1025612c809496f713740dc4b718b7a26a2141c6330c560a0a5b4c07100de128a5b2d07d095e3dea5a8c29b08e92d2e01a8422937304c44dc428389820a0a51fc43f09b526e609381351ec1257e4af89b91ea50a0e50e8282929328fc5a589491ead2d36041808506312d2e0ba816f1e812cfe10e8ac6944f1c9c1b743b987720f0c72448ad9e163e240bf8fd284ff289c456827f20051df634f84310ef92c462ca870707f24d2a4ccc9992a212bb60d4952504d109c61388b108dff1b6c93e86fe85e32bb460a426185e209847c482f320a120364068d8293a708544e94b39842a083c81c42f184c20bc41778f6c84eb1b4c26d427184e209d258ed05120d209cc7854b03a6d62c745814b2d857a03f2594c0330dae44ea582cb0516ed2c9e2a98ffc944f04cc5134b2587b64e6a522ca4514aa)) (q (ReplayFast.packedGroup 6 0x34e46fc8d5901da08542d382f303f6374200bc00b06fe000c0318e61093634e419280171419018e0318089000601242c9850f1b3639842aa800b12760e1c95291a11941022600180490b2a164c28794611b3639842aa8e6f0862392c026813305c6002c1e2803b0d861b3c03b895b15721a9424d893b09b6379469c8893042644bc6dc82bf05ae3032031c063000639ca031c0630092000ca30850e80cf0dec5b4805500a6014400185951ce6374472584f116e10126024857f00cd01de2ca859312b6316c2e28c6080cf000c0248d9b0ad639bca3e814502ee3562024c7330006366c024856f1cde019c21a817b1a3d019e0018e6f0b2a164c3038e731cc21b0c36784d51c9612ac0fc4049800616542c986071ce61cc41468d9b1cc204cc00583c3000a15441bf89a70b0e07a429493a71ab2019c024839b1846178c104851d1989019e00185950b26181c73986c30d9e136c278947e800b0d84001c00300e200149cd800306f600145b4805500a601bc31e86d10b2618ac2ca859900ee05640ad833306da09a40ee82e511d222d46058a3d11664ec49b1400597d2000e03386c3011201dc3198005000605740d840058d4a0012044c00302b20274001806700ee002c01d837f0d861b3c31e86d10b2618ac2cc85970d762f5c134839503620c3410680b305ae47640f091250caa080415f81050a4e00cc3558401011210d450784d50e9e1d24a6980fd0e9a477c3bc80a30962067c2aa8cf6816718f431582690b2606cc4748c1d116a302c44480b30a1d083604e806303631b4435d86cf00ce1b0c1ca80770dee149a07ec00b007639d46fd863f1ccd02ce00594b90aaa235204ec15d000702741b68002813b000c03380770d861b3c31e86d10b2618ac35d80b304d2027414188e905ca22d460588bb10f628f41ca836b296214bc525409d8c7a18ac05982690006019c03b86d10b2616542cc8607090e0b94031836b0dee306c43d8a3d0e5e0a3429a8d3b1bce36ec6fd8cfb013a287a059c15b0007000c0af409d801639642038cfa8007000c03380b30d4a01dc0338003013a02cc36886bb0d9e1b0c1ca863b0a4e143c60b9475028a06c2059c5930b324d0c3d186d105ca0da4a5885fb1cea0eec6d1409d80ee1b4435d86cf00ce1b0c1ca863d0006164c2cc93431076149a002c9410e69000e005803b0c7a164c315809d016609a45eb8283036623a445a8c0b111200141e280f304a616743408ce51a4a0a4c09587a100065192002cc0b001636f469f8cff25de082c002812b070a234a059c09d00ce01dc36186cf0c7a1b4435d80b30506461c1ca85268167027435d80b30da2019c03b86c30c661b3c315839501fa52c431e862b04ca1b44170800b06fe52b42fd8de91c4e36f41068243112902ce36886bb0d9e019c3618395013a01dc319862b016603f6353841d0a4d02ce03386c300ee18cc1af872b0e690276033807700c621ec05986d10b32164c31e862b04d2121c17285950c0e1a04005803b013a306ca5887c5147a1cbc1b78909051a0d046cf8de71cb211041d58bf707825192059c0630da21aec36780670d860e5403b85270a1e305c1749474813b164c2ca82db07a651f2033c0b306da02cc03382970862283c5f88077059e03f4186815d0caa1a941b1822f0cee08fc2d087e1013a100410380a710d20cdc671422f80ce0b3c07e86d100b644bc11740fd859e02cc03382970e3a1acc3528363296217ec6d18e39086e05e4690409d8c7618f404e406781660db443d80b300ee002c1bf82cf0f4603f40ae89b100ce4df433b810708ae0a5429386ab00160dfc2a3843f09ba0f82033c00b06fe01dc059887b059e03f44d8815d0f46019c0a0c9e109b9019e1358b8b0da2016c0a08e271672019a0a0c50d147903f63d1815f0e3a0d8c0a08cb30d9e1b4407e835b065908367138da31bfe36f469f8d7d05c62fdc1068aba82831acca58800b06fe164c28781410ea2177c18e8beb10fa2d3a167c36901650506a5b8d60816702cc0ac814084a7164c2ca88890b8a257455b4141816601dc005837f0c6618ec3158141061a1374a3789b1143a149cb158734828302cc0ae8bd70c7a18ac134887b00ee164c2cc8253028210c41dc82cf0caa0f4434082e703c2041421b86aa85cf18f43158269001600ec1bf859311d21f1445a8c0b111244f402685d6859f01dc059815d10f6094c0a0843107722f5c31e862b04d2002c01d859305ae15dc0d988e90fa622d460582e70d020a4c89e87a10266477c6ba82cf19ed0b9e21885770772057403b87350e4e0b9c20083b7066f21a41cb42e780ee2f620a0c6330c561a9c1e8862b0c661a9c31e82690b260b5c0a088e918421f4c60587350e4e0cdc173875301ee213219bc595009622dc4588c0f1179094e2c985950c0e1a7c31e862b02ba09a42cc8593090e165430385d90da20e0c32a805b0f8a0b9c025836f0e5e0d0414682530756147c458833713f10e0e2ca85930c5618f40ae82690b32121c16d83d30aee0e0c17383b7a74e1d4a1c1c5990b26121c1c1858885cf2ecc5eb800b00761d242b691df0ea22efc49c8bc0813b005c21b809c836718f4315826500160dfc2c9885c816702cc03b86330c5606cc43d82e7143a4e6a1b3c12d15750b9e31e862b02b609a40a3819909c214a436885930b2a) (q (ReplayFast.packedGroup 6 0x438203acba906c22d6461b8af5069e01d462085350546537c37394f717de220453e874103fa08d4384898110c24f1415e93fb04ee0ba461e41fd986e310457a836116b214d4a7b8a7d21a60d8c1b28235186a153c96290a10c8e21841348aa92936099a03acba915ea0d3c1b08b590e5e30f461f83052a5630ec03a81fc86c30e0c62083610e5e30f21b0cc3f0706310461b8ab907120d5c1b04389986e192c38588790e8621bc8c28c2d187626843d285290aba152c61a8527218205bc8534383987e30dc57a81ad11021d041aa8535251a09bc8618c390bb24b8453e437b82ca058ca4d93a7021509be36d933926aa4582102c80f0e861feca2d93150ab903d619d80f4807f195c102826f007e2d6a1b9c6612b4107e60fc853b0a7a31c2079c8a30ce9019e45580f300cd0d8656a8bee866f1ccc00d426f8cae194462242058cb2195c53f411587664a1489c84450c5e01ec04c401b8e62006c2908525022a0814624922d10de43140c986db0a7e2c4a102c11500361594290852527f621bc862869510ea204c43b88251a36192c5e78bab17722df4a248bc906822c341378bca822b006c29082f1003614842928c4d245a21d440987ef10ee20c46568565195e2df46518bd1022a31d4102826f19510816b3a8b16822b1394aae925f10ce03fc181848316f1006e00d852506c211fc29d95f725261b9c5da401b822a15e42b2852508fe0cdc4cb8c6917fa31ac32593fb02a2006c43b887510de20948c282052a62142463283e3250a310219bd22d10ea479443b8825104e4a9489a87af08fe05440c181890a7230c46198c092ad6309c19b837b174d0cde5ab82050a3e4a149fc862f07f60fdc2468aa684df4cb42ff8336822b149408a8c6918d62edc9fd887510261fe443b847f07d231041378b6329ea4d1c2ec932d18c909be412864b132e0afca86820515122bfc632822d05120d3c33e86f313f5045689a93c5254a48b4437918510ea479443b86570d06562c0c18189022a064c5978451191e4bc4b128aad19a62e543388372822b48b443791850d064f1408a86690cda2c2cb128b2a822b44d49528189030648b443791852b161a0c9e2847f10ee1f7c08a887523ca209432b83e706e60e0c1c4826f071a17849a38bec84df47948ac826f071b58945f3837b19a909be9a3846315c22fb41378c0e87132e5c102962517210e0e6488b6f178a0dee3708aac86e74b44971835f0456120c40893a71a850d8629d92a48037054415283390e1a006c437862525cd0d6e29d8b7e866f1bcc1d993f92c4a4cb48b6882922721af40149567042e21aa19ac5d90bc21e22196cadd14d90c9e5fd84e517dd0c96b01884a8007000cae441e38006078a190c00313190c7600188fa861b000c34942e98006289204ac00301290b9e00187f085a3000c16842e380062c6a16dc0030f590b5e001915285ab000c26542d380061dd2167c00322350a5e0018f328527000c239428d8006532a141c00305a509ae00182d484cb000ca11425380064f1a04cc003013108be00184c8841f000c322420d80061b52105c6590cae2a22104c6591085081e57b8bfe840b204c32586692a82303c616957d0bc24c64102804b09de1a1c17580d3100d07ee1a7958e814b207c05241f9995a14e464741e99e0e3bec1798ebc83bf0814105902a800b197c11a800481fb1c6498d933901f9077629d800a836719a4b3741b19d761d8c37c817d82fa55140bd81771d8905f69559022828f1c4c4f94145a18a346a091c5e9136d0406539817102ee3d02033c8ab00ce2af449e8f4281fb1b9458440f382fa2af2076c0ed01e606240be81911d9903ce07685c11f76061477940ed81da03cc4f88fb081e705c40bd8ed481db170480b40b386720c9a04ec51b066902262a8838c80ef2aa4190406782e229d2024c0e71375005e29992ba8017463c60f9164800b1c2442a40038092001400191a10016005c0a386330c56140c1b68a1c8017000c0808e73002e002c1bf863b0c56019c0ab842b19f2277c03b84071ca9019e0018e730246005c0a3800b06fe18cc31d85931a722a7c963850309ba01941ed84a71c96269c72a807703d2114c22a809d193e064c09684b9055a15341464005802e000c005837f00ce26940ab800480cf000c8d08e610092005c0338e73000a055c6bc80b30d020db40018cf91c3a379407980888167164c287807703d224ec65080a78a5e4a92033c0031cc2005c00585930b2a181c340800502ae35e467c808d014e395420380cd29da1d6c3f48066814f000c70e85950b26181c34082970ba23794100808981961332033c00b0786117a024c1a7002f000c6cd80170092019c04484a7139d02265b48055141e01440538053008a000c005803b1ab237447258e73024a08241b985bd00c7251439e40178006366c17180170092002c1bf84dd153e4b1c25387e70a1e018c043806507b6392c72a8b8f009a0dcc6598d59024a02744d38088813b013400580031ce60f1401d85950b32101c2898cf90faa1cf40fd81de8113002c0018e73078a366c171837f0c66164c315859900ee1a9c04e91d9257a022411f8cf905ae1f841038868813b002c1e2800300760dfc3138db90712083c93040898006164c95e816880c7002c00187e71ce60f1401d85950b3204840a18149027a) (ReplayFast.packedGroup 6 0x84518852913ea00742278023009e014403780250d321a9434f8379133a48b443b886f10f21f7c8c287430abe156c0cc84e7137a151c4ee91a907ce0bd474e897d0a16027c1bf8a4f127e05b48ec85a91181009639a802180da0154027805100de01c417f80210e621cbc1f5860f07da1c9c2a685011556009404b894d11ca25d44ea83430705009610484e7135226b4495849911a100863988075003a01ac010802500e21cbc1ab847907d653a40cb871f09260a4a03ac72f05fe0074227806d00d6014c028806f00e211e41f5867f0a521c9c16b829f06320dbc0cc8075128e244445c833d04c101d6325807513ca24cc46b8397012d01d62af80458c16205a00fd4bd270e037200ec01d14160154027805100ea053c0c9801f0e4e1c8c04b804513aa153422389b507de265422984190332051a022c055009e0fb200fca0b003a01d40a78193008a192c294801f13ba1f3c0a8897d04ea254200fc01f009e01442918871049e0d944e6427580d6015402989dd0956101450d93fb08fe21d49a392e31235011600e814f141601d40c9852900a609d402284ab0d2e0e7213ac52904ea1a5c1ae82ae84eb007c293864b0a5201ac02a804f07e2151c2028b11066223241a0930880eb0074505814f0e6a1c8c2948055009e152c2a6844707de09d49fd88790e8601d44c389c12456268a03ac2ff054e262c5808074854f114c2088c6d135109d64c889d1245626b2104c9e913ca24cc24c88d6829f00743978055009e007c4cf8804829b015402886c704e90116291801e803b282c1bb83930a52468c4418813110a209441886e30b7615c42b5855100a60114027805100de01c40a686810c96183c2a08543029e2b2cac4957d0bc255044dc86fb121608241de88d1111a16fc00e420990261b8c2f086fb2afa19bc42484a905d60b0425784fb1ecd053e8d18881247e27520a6ca0b06ee0e4c29491a3029a150c4d68379231e26020a6ca0b06ee0e4c337814d0b96150439989d0829b282c2a08a0b06ee0e4c294814d07c6468c4408055009e201491f89d0829b282c1bb83930a52468c440916911061b8c2c685710aa201540278209132226544028643130a222c022804f00a21214a0e84a3029e05440a6824f073e116c3f2895526321cec15392e311e908261bc93731172082447043938e62282c1c9854313790e4e1bb8a310e6628a42f08a9686ef1ccc505852900aa013c25c82ff06ee15042a188c513ba26f4915899c86ef282c1c986db06ed0e4e2948055009e064c2a088c513aa002c4ca4377941614a402a8053009e01bc038839311b2231433e85d30c22111c25e864311020ddc3a092dd0e150e4e294805500a6013c2a08543118a19f42e985d9097a220c440881322d20e4c47c88ff0d0623d225ed60b26720d4c4a343938dfa53d41c9892f0016249a25cc529142615142a08a1b263e2722258c93b09c626d2255d16d0a9d128e02a804f00a2226224cc5e100a601440f7952b09323dca239c6ef096511a6375888688c73ba40bd81771d7d111636d93f32891110eaa1893702ee05ac7e8401388861ccc00944438886214c09e939d2659110e996939d0d9619f403d846308861114317809888c74cb434f83958d961af4996956710be0fbc330839480274cb48b6821d0de619f4acd923509ee4cac2348443002618bc16282170d7a16e222fc3610a3d1156273852b2466202c8c287f9102a30049b6444b8aae2c9a220c20510f110ae51d870e880f0fbc2034427a0ea41c42aa8ff6841f1994119820e87d7013c02a8a0b07d60962203c665041d0fee2ec957886a30a042958c10856314bc15841a58676290a0a2c35114aa06945aa92df16c2101c0a28b770a7649141fd4407972e0d4452a81a50a2e2d521a8c407032605145bb87330e5e025c5cb86590a5a2b345a186e706a24c22203c681080e1cd4213880f10f24fea213c4270c161e62213cacd051205145bb8407012e19b40d28b5506ae53a45b684850a12112c92744078e622e5c0a28b770a761a5c1fd41a5828a2ddc0a881a5172e14ec99841a5828a2ddc398872f012e064c297864b159a0ac43cf4145834a025c8c581a5012e148420381a5012e1ccc0c9842716c248b40a2886e884f109c0d29421012d109e0d28541012d06960d28b61084e439c5b64427a45a21d43fc8017168506962a88523084e1cd40d28b6d134214cc2158ab3216d10ae2a884270a961cd2213c72f0a4643a45cb8551122a2db42c1819916f5101e8748b6c87f742fc5a143f78036161a1dac18903063e220a3c91312c60ed2079c14701e50f867f183df9f2e05fc78a43d39ff23bfc0b68fca87a33f3c7c1817f1e0d09ae7c6816b2019094e12984c7250503de07b811b272e09aa1e2c679289d0f0e0998c4e84d712f413543c187ba22ba1ddc4ed131d0ee6173865b00550ede11485b4818303240608ef2875708b414489fa872f19b42f0882b2ce90e5633e916d041e45ac563438d8ac60cda1c4c3eb10bd042e293810a87070aa429781510562433c43787c30e16203c30b91a484a7094c8f443618bc2176c61242e990ae0cf419c8a7085470f6c9ca4277866e161a126c65924821e54126426980a2485a133c267188201d6398807484cf2ea437382a317de01d44c087832bee30d20fec535069a0ce42f5810d10de))))) (q (q (q (ReplayFast.packedGroup 6 0x24e073813d071a05344948201043e38946e180e31b5500f6112803c811701a42538199011602941e58e25029a045c04940a589c203dc07883371c35024e0348cd9077a382c31683750866387c2e3817b05a63442045c4e100d20f5404584a701ee200c3fe91e30f0e1f2c3ea877907d638940498061033d024e696819900d2163c2c680d9074a017c0648e0b039a33b41ba89071b55022e25380e701ee04dc175814d00d624a46f58e250402087c6e18dab01c6385437c83cb014a0faa034c0690116024c2538d871c1e38542ac83c701a2036670a8d8701ee386c19b87ff01e1024e0348d87012634440b68d6a81270364676809309a10366a6980692ae5022e0348d8706d237ac707813d07ae022c71289931a2213fc26083be811704f406880f70b22163c10a83c9024236ac10f806b01b2037c6888ced008e00d49df808b024a1cdc075811a8243085401c812529a635ac69680878b020732034c3691bd601a470a83d70392021c0958e2513a6087c6e18dab2506038e01c858d0b16048409284ad0fb501a6071813906d237ac70780f7078e0f34494806b1b860804113821f009638946d583eb007220243e580690572031c67694991a210f361e381390b1e16341ec83cd1c4a382c1f585c9106900f61ea80e7007907362c8858b059607321f5c58d0b161be410a83cb0bed0efe0bd8e1e825708640434125898a382c02680f702420efc9bb41218b1e163425384c51c160efc1d240f787d6361c0928d49025634b40988deb026638540908cd901ed0fae1b58deb025a049c69693a71a910de679c8f2d03023ca20abd3a702ae09520c6ca9b030706340c381831d79063676a818d1e850dce1b98353069e2c821b9cad906aa2f6a1a8c709052e08ec11c810b08ce1974a1e83ad099e466c310803302ba2cb2181c0ad1689081e287852f0a66081a140cb9d066109d61a88c0483e30a0460840598ace0de2004c00906e62b8a004c05915d20c0c13a800100122b9457884e703e248b457784b710f10dce1f5827500020dcc2e143eb860609d4000800915ca2bc402c8ae909ce1b7c46588c715e60fac57783f10e2a184c0f8896916d6416c42743f187d62bbc02c8ae900122b943b483f115cd0c0e02c8ae9001214cc5724275958a00245728af100b22ba4273827515d60fdc946427595e20164574830315ce2b140048ae509ce09d41fbc8751026219c5684275a45a438c9fd8ae3146e09d45774303958a00245728af100b22ba429584df15a101661fb800100122b9457884e50e662bbc1fd8ae3245a2b2402c8c2d10ea2bac2ec851f0fde204cad092e92aba497c314837f01fe0c0c2db840f05c10fee3998aef07ee00041b9c64b15e2002457284e50dbe4feca0588750bd21fbc409837315d507c6578800915ca13949168ac910ea07c457543f78e622bcc0048ae50a7a1cc4579873315de19ac3258ac515e2582ca238881067a1d0451b922d26e62b8a1cac46526e900262538af107ee2bbc325840515d21c2c004887510260e5457986db07f645821cacaf107ee2bbc20280090a3e045633d87050de615341d98013058a44e41ca8114880b0fdc57783eb0e622bca1fbc3f70e662ba21fbc3f70e5e2bca1fbcaf10db6439c5cd8ae687e322043a0922d15c64a348618aeb146e09d614c827487d71a5456843e784663d6a194c67d06510f9642f8476860f0c1c0a243e38a9e133c40240418aa20102120d1830482051c03643ab8e6600721cfc36525a10e762a180138766004a1cbca152002032c74843938c7218c406dc0db01310e3609e82a6803b15942bc857d0aea00721c1c4dd08ed007600e83f686f300741c64277803a09da00dc01d00350cde00e8336800b00740024377803a28621b8c01d16a10d7600e8618863300745bd4301803a2ca217fc01d155d0bd600e8602813b007404e42eb803a517a0dcc01d03710b6e00e847485af0074a9342c1803a1d2a157c01d0f810a9e00e859e839300740e44295803a1b22120c01d04810a4600e82da84eb00742124269803a1eaa12cc01d0f35093e00e878e841300743b641b3803a1daa0cbc01d0e8d053e00e8702829b00743804147803a1bb2085c01d0dad027e00e8294810f00743464075803a199a038c01d0c3901be00e860880db00742ee4033803a00ca035c01d010d015648f907e80a7247c84040518cd217840d994030d0d013e32783aa804b40042258ffa8043062c7a6401d8042069c00e804f00a215e42b789e2804300942878021003a113c029852900aa2dac4da405580421b940298529004a143c258801d089e01ac3398b6b11c9014e012850f096201b400e82910042013c028853502fa3e8c78e8365031642a2012c01d00de015402880250602135a012c0210e26007422780530a5201c40cc81a7004a01d4270854709560de404f855f102a43148d183b1131501d602980210e2601c40d3805500a20dc40a68075004a0664294801d089e0de404f855f102a43141ce409f930e281c4f2407587ca12aa012c071034e0092038c01d00de151c010871300e20de439a4071809e0144085406f8afe15bc134406ba1fa1c52011c53529ed008600e804f00a200842b785790b0a278a010c01d0042119c01240218046013c0108a3113ea00740368259133a285c1fc89dd08aa26f415182688047) (ReplayFast.packedGroup 6 0x2f84325818317a653a42a58bbd17921b7c27384410e15063e0c18bd3031e14bc2998bc921ce2ef20c7cbe103062f4c276818f00162f8c0c18681022a2f843408190831f002c5f18be103062f4c3408bbd09ce063c5cf83570f4a06465ee86070bc242e20c7cbe103062f4c5de84e70c960d24b2090a9167a0d9403b8a2e8307002c3988be282a72f840a986db2bee2f22005c14917a6054c5e4853b00162ebc23285e7250e2ef4371854326022f720a9c1492aee2f4a0a4c153173e05245e490e7177a14c4372858305f605f45ef87f9059e13f45008175261105262968b750291054e0c18153175d060e4478bc90a460d3429a93cd177a1b9438c88810e82595444495e305f611420a9d22d10de43140a4c1ad15b5036e2a183b3073a589426b842d04ed021619993c50c62064203ec06b052a2e32036c2b523060004384832f06664f14134864300da1ca4106403b873e1ccc34c869f0d4a1a3c397807d02920ad415f87090372054c241805b01b6534c10b892d0306021429388c3082e10741cb803a830709a415a815300b6085c397807d028e1df408d415386be4b42075c317062a01aa042c46d0a9d01f615a8333056a060c318823504724b44042818f056a060c9688631046a08e4042823b00fa0c5402d845701d600ca042c08507ba0f548ec815281d701ac0eb80eb0915060e18b818283231c24148823b0065060e083848282930f6c15a818305c205241728221031f11c4035418984522e320c1c143054505f643a888321a905360c1818f03220624759414194423f2a065c035019500ee3b1817d1d76108c0a0803b08c505063b1817d16961b3209ccb7917a20c146574137834e1cd2099c3ab0e6901c618387f280cb04cc0a1807107ae0a6c153829d00ca0a641b686910d36466c46c82e702c904ce099814302ba01c41eb862082671ccc0a0412b8cba5792092d2cf067d048663a88c30e6607e4639866b0db6048434b871682430d4c5dc411b8dea0a4a08bc71110de46141c040f9910622044098741245a213a07bc6ef0a6612ca078d0131eb212bc807401b8ae615ec00d406d8a2201b2075c4672bc1039e33c809881cb0aa4118867103de483411b87b1106605fc204404b8ab2012a071c6d304810386018832881bf19041c940d9a65a45b410e83b3002619f422681f70de644e403d94be8197032c2d940bb818a02ea064c371050d0296052833d06722962052c1a51665024e1a9834516ad022e1a2834f0011021e1aa834f17d9020619782bd21ed01be0378f8d1fb2060484b406f876a3f4c0c78f4080d302c40d487bd05660f5404f40638d821b2c26c404da936057a025c13301a2044422e4049a2ae4e1c0f9404380de569201ec68110bd00be11185ad20e5009e20d83d501c20f141dc944e801f009c6c38d6b001e35240c083651c0100b64048790804f003c6a4816b1ad5003e045802d001e381c2c6934d094e00bc3eb89eb1c161314013402f805a35ac077800f1c0e00ec2c8858f093638542628e0b009a386c39c808d02b633b2016cd87005a385416f8d6b02e2387a016d3a71a5a003c24d8e06804f126c70a400f8092383c00780271b0e15642ab8e1505be387a013cd6b274e34b401e8dd919b204e49a690f7005e00b4013804b1c4a010c0348deb05821e14882876500c5012e9a684a70272003c9d38d2d006e00f46ec80491c1e034c2c7858d0b16084c1e48685024a17d470a88350aa61f5470f83a517aa382a007d3a70092383c01e8dd90b1a162c0078139269a43dc025881f0f0a01a4712821307921a142fa4069804e00b40178d2d19b2010c6f582c1042207348828daa8097003c87b8027005a00bc9a681391ad64e9c6968cd90eca012c71280431bd60b048828063a99236aa021c48d03d6010c14186f325fd012e400800f269a129c9d38d2d006e00f46ec80491c1e034c07b82130792049470a80f10afa386a007c03d1bb203dc6c3804b0ef6003a025c0491c1e163c3ec804b2506129c26294e71c15012e3ec93a71a5a361c01b80491c1e00f46ec80f70b1e163470a83c70096382c03183a51bd6129ca00404ba74e386ca79841f02bd01260248e1507aa47a49d3802f0ede0e4420b816680930f5401e8dd901ee01a46c380490096020409d8deb010e018c8358e0a80c70844067804d077a018c27185be810f33b403493a72ae5018e2c7858d077a018a040d3a700d603840af404b806e00d46968ced026e038403540498402020403e80691b0e0f5401e8dd90b22163c08c811d274e35ac01380eb01f234b402480371bd60abc2e68e251b860f2c02580bd10823444048873680d30f5401e8dd901ee16442c781390ee603941008d6b269a43dc9d3802701d603e46968037009237ac15785cd1c4a370c1e5804b017a3444062809110e501266968027040216342c580491c4a088c1e08dab1b860b2c3f58273017a3442024cd2d004e129c1ea8cd90b1e16341e583eb106a20dc3ea8781074a07347058e1b1b560b5420b8398807b01a41ea803d1bd601246c381390ee60534100821f1c4a36ac0438e1507d620dc3c081cd01174e9c69640878126536a024c069007a37ac04594d31a5a012470a838d0402087c6b580871b55012603481991c36138420b83370091022e034803d1bd60f540498e150116154470d84170091)) (q (ReplayFast.packedGroup 6 0x48607b812109f255dc58b83e90a72467a090c695166103de3408734816702cc36f8093054a0ce423e80f70c2a2164ac940f781661b7c049833908fa003cb2640b38166143c39880f681f72fb42f38bce81ef024c152833908fa03dc5f686e506961ad207bc491012502ce04983390e1e21d43fc80fb002e0ce425380b30db22b0c5f681210e1e21e43a1834110de461407b945b2c4e2f3a090c3390e1e21bc88090db15bd02ce19c870f10ea21e43a182a508fa440c42c86230c2a03dc05940fb81260ce4387887508fa138c36f800f058503de0b78cb08127051404980fb0e5e04840a2809301f604ec0568b41166e03dc3988b3a81ef13949fd8c2d10ea2c3c33f80f6824304ec0a28b331692050c5a98121022205069fd88750ff2005a09dc13b028a048449d8b330dc205240a08b528293192c19a940a827704ec8738b04828705140a0c0930e5e03ea09dc1210a1e0514056809301f6054429787cf0c961cbc5a04121828a024c39880fa821f1cc428740f9a7122e8a049c145021e2ccc04984f91691024e0a2810f11e223b459986db0e26024cafb8b050d52143c49d94df0a6a31e45b580f912d1043e0a286db027e043c1a695f7160a1aa459d853526122dac32b8659089e2cd49d98a44821f1c4c0a280fb027e2cdc1a685e7160a11f427286db0a7a1c6444188810fde1fe44098741096a21b492f9655245a043c10a8a45166a4f0ca89837f094103ee1818b5681b7036c090813b028629aa06dc0fb14c2036c2328a5b0282299c09d8a6b0d52077452f40db8282299c34b813b14d6036c0a1c14314b9036e06d812191021d040a440db827629ac07d8a6101b629943718120829305049fd8a668287050468d8a66828303ec3998a60827703ec3988a6081f7050409d81430292299c87480fb14bd050e0a1852314be052407d8a6682931cbc0a041438aa2149c0a090e7027505060a08a5d0286297c244814911021d04916929d14b5052653581ad1469050e53595f70db629a20a0c14114d614c437288971136138c2c1927b02fa156c3fc84fd02ea1c6407c8a6882830bec535413b94ba1cbc533813b14be29a429986df09ce11049fd413b94ba1cbc533853313424fec27188790a961d0c85b90f30a46114c52d40fb8c96452407d8a6b14d21b6c090c53f146903ee51a873114c229a406080fb06ae296207dd3fb10f214bca748a5d01bf1b7c273820481bb1c1412e80ed0e420c7202ac05501ba3a7c1218e9281bb092c123903080ab40fc83482451d49014e5918fd4804b0094029855500a9031e33f8406818b14cc2978c72818705240a040c1856221bc9fd40bf845a1e4c201825081534cb45d8407f92762a2a038c66b064a1a1a030c53d0a760482014c02900c203ac0a182c080c301ac075815280bf17642f492e10015015e336828a809309c458e4021954a06340108ede805705e40b78ed0803f007c7698fd102f63eb200fc01f1dca05c4784401f82da061c802401b8186015c05f801f0152006c80080c5017a3bca00dc01f00ae02c40609025003624340ae944f0eba408a00fc05f1de60314800801f1fe6015c06082190f75007e02f8ef3018a4004352801f1b42031c02b805f1de60314800802b1fe206ac81380bf00c2405c13c8071079e0f5403f901b203208fc024406180be3bcc06283632001007e02f8ef3018a400400f827906c6405a015c25b043e104c3dd830d04ca1a7420d81b4803f017c77980c52002015c05f80c1003e096c191401f8182017c77980c52002015c06390271fe203743c68781003e40642ce9157297a08fc30081b8803f3fc406e87910fba1e343c080c100be3bcc062900100ae02fc20d83d500c2097c300802b0b36007a030c0bf00ae0f5420d8ff100be3bcc0629001018e01846d080df0866406c15580fb0745037e1738321047e53642cd81ca8183017c77980c50d4a400200fcff10372007a038c2ef02764014112806a80bf526c02bc0df1d22033480f80570036059202bc0df0e6a031c74880c1019a407c02b80df00be0e5caaf90271b4210bc21c82e303921adc9e08369201a3fc480293db058e01c20e4c3631799017e74880c1019a407c06f8435072e031c05f873504320e2ca6040579d22033480f80c1072e031c05f81c908ce0a7c467807f00ae10d4112821f1fe6406c8028ff1055606ac02f82f31eca1cfc268405f818e409c030805f03ea1e443c587dd0f660e9c18884a70a02408a0e4ce91019a407c1cb823d01bf0e5c74880cd0d4a407a063c0c3018e037c817839681bf030c0e483dd0d46037c9da90248393030c80080c51de6031c9ba841d2049037e06380c301be40041cb80c5072a3bca0dccff1200a0b1c806413b85f20bbc7b2813b2009037e06186a30371031e0618da1018e03047798e91018a400435180df0373006c81240df84ae097c35183dd0c6a446485e40c7818e526c1cb40c79b42030c06f822727760a32061d01f019a3a44a4d80c3203e031c77941a58ab2155c34290b880a7014c800419186a60d345cc417782ee3a0a0c7cfe31fb61a147e541839446312a0a9c2b7039d05265108fc304f23b42005c153001605245f1400b80161cbc5ef415397a6002c5ef81530e5a2f8a005c00b17c6063c4d081830d0204540c784e1219a2f820c7cadb031e002c5f187270a52) (q (ReplayFast.packedGroup 6 0x158201bc037077647aa0a3c4f30a5e1c2ca0588790792486a09bc967028904d67b782731d7904ce1b5908e82530d4c1a78a40824304e45e6410d8d0204ca07dc00701f6035c13190f681f7013400340f9800e439c07c40d994021c2a068c177212d03365378339149103062948269118500e6060950d00720512060cac12aee439c04b805d029e31ac01c8269278a051c0078bed028a064c00b8001056a046c3fb821b0fda2d9c91e8cce807355dc2878bed00722b0416790e70326050402e4039a1c621d43fc8017007102fe23e91028027154416283b30026036424684d70232267c1f790f707c902e617e8942816f02dc7dc8ef1030e409205bc4c31411014636e8050811f168c9164087821a220419c88a7235e437a039c54b0cfe4a8201cd0e700b900b633586970e35003e007802d05122cc434a8ade805b003c34081330d0200b401c8073010e0da404780a3a9360592047c06d047e233c2d789be810f00e4007804f20f101ce0078681026d00e61b28363001e0d64016835f00724e9c241806d867a051201ccfff210e0d7c00786810e6a0d642b7856b04fe00e483f8f7b02e63c0421f854316ca017201cc00f0d021cd42b59083001e1a0439a855101a2067c3bc91e3005a013c27a803902263dd40cf87790f6a0cf409088bf0626079c3cb4039832e03ea016c00f009e08fc340806d00721cd42b7856b0ae20d7c1b1855120de41c4830800d1fee034409a819f0ef21ed48f184f5094e047c7bb811317da2b7c016830e80db1a0439a9069119e0db407689490a860472027c1e5010e2cc201cc36506c6449c7fb402d845a19b4144864f21c6486443b824d2bfe1e7441281c3038a1b8c13e87bf0d1625c401681f4801f01b4398809700e6003c01c804f0856589c0608bce809f0cec0074039801e0cec007807300da1cc404b803906860e3a01cc6f100ba0d2429980c1179e152c84b400f80da00e4a74800e807301cc5d280b710ee19fc3ce808b03f6147c377804e801f01b400792d10289003e036813900e608b433682890e62025c32790e3067a486443b8879049a003c3c9879d104a00e40e280bf107a09443df868b011e033405183c90eae1f444b8805d0dd2589c06281fb12962f3c3a684e9040902de327870a80e701b456f94e902420172036c34106ae0d8c39887250e4e0d94390809700da2b7c6a9800880db0a24036833b174a4fec43b81610f3a238a036c427001a47a44d540618e62025a02ecb0900ba301c1a48bc3287e354c039814480bb01740398b090cb22f0c1a7806118e6065c134814700da14a41498c910db24c22030c06119222b0cafb4061a1da01760308c9106ae01748698a9480bb0184648872f028a2f0c0c989a106ae26cc4d792cd1612438c43b88250f3a1e4c19e864b045a0d3c3368289107e486402e87bf092e563c84a8f890d16080c05b81290b5501860308bc3158602e454a92df04ce14d432b8c92817301840a290e310de4314a6f4061812e1cc46488061161219cc1aa957716fe31ca030d57700c101ce54a8073032602e404b873119224fec43790c5161245ec5e140b98326192c2a8870b10ee1f7c05c817b089e0614642818b04ce27648c48b090382301c16c837f2a2603046394185a5520764a2781a882f7192c38588770fbe06140bd8c8503664aa40ec826706fe23ac0d4417b82f6099c0c5c3870b9e102c0e095de82f702c48c389d9003207040bd418588a6099c33280b113b206ccaf281c1190a05ee1bf82d88173064c325870b10ee20941428b090cda456434581d10bb2113c13392e10cca02c49d98c852bca31cc2e2943d02f60e2c6454073952a061454a872f19220a6432f80b9190a01cc0c580b10bb2099c35385cf038241b205cc1b304ce2c2405c8bc2831701cc17b80b104cd06160c581851909062e34f92e0830b113c94688770fbe06142338266830b0e1c2e7840b038225820bdcc910a5a2b0c943417995224952015c3d300563eac1e9802b030a3b8a09cc3572529034e5cc80d317fa1a545fd8bf90316034c5fe835302722fd43288535265d04e65fd813917f2034c5fe819118f104e63998bf3027229b432c80d317fa1b9c1a990dc827305e4970818f01a62ff409c851f0bfa31e45fc417981a62ff45a3830502f22fe4335818f0dfe05ec0f6418f81a606445fe417982f2062e3998bf282f70cd41934179968e0c142a880d317fa1b9c24e89ed0d6104e697088dd0011034e069873117e5034e5cc80d304ce05043db40d397f61edc398864b0d021c2c43b88310012045428f9675173100fe178836d195e17640d380d3057e2f44370893b2816196401f91891545034e1b68caf0bb2275c4ed8b790342068c0d38139182a0ce439a870f12761a0434f82f506d64e7443b909b2cb6328c838908d104e034c46688450b4a0e14185828e827305e41b2813882f306840f54139834617c4a178b1706da2f4409c9267069e0bb204dc0bd013628b20bbd07b1fc2423c3028eaa82eb219c049416b8dc22e9a0a9c1a702c505264e689230d0a05240a98ee1030224d20a9c18b030a3d3a0a4c923139a1a141ef818e82873ab42ac8eae820304041358fd8813b260c04e817102ed0276744816b1d1901d603a942f013a43641fe83ff02770af401940ed81da019c026d3a7009904860908141021d) (ReplayFast.packedGroup 6 0x18c4a1786bf2586030c04b8375285606dc02a80db02b22594601808112462a4c01081a103461b1c070848b086206ec49889cd029224b40ef8aab078e0edc547924b227a07a405d89ee812f013c9618c030662190c31c8447066218e432192c3009e300c040832f0da6030c1be809b285e1b1c14081bb11ee056c0ac836d1246004445681a10346073cafa836b22262aac26d83d1025e0f8454686f90196025c4f7826c8137105c223404f8662190c31c8631065e0af436992c30186434c38480ed009e026c0af949b04aa0464316807b06fa107c173409ba5a24e9c12a827b0be1013e0b281632936055a024ca4b149a295c0898a32802300441a092d1065e0af4024801506de2eec92a85f104a901261a0801121a64b4419782bd026a0d04094812d067a252408c9255013500461a092c3065e0cc436380c3002203842404011826a0e7c096834121a604a419e92c3180602040a6801106e60dac1b6819904c201245708969009d0046002814b003a069c1a0813502520044096833d02c64e9c4a4409b839a0dba033c5b10bce060a030c67f0892267c05b400f80c2019c325802b0aa2026c609852f001e002408a8a790a3e2e94375870b08fe48fc43a8e31105a1fbc9a382a1241a05145af83608137026c29780d081371544033864b001e2c5408a8aa12c82329c0a28bcf01ca17640e5959e80cf1cc404b80c500ce0174015809b01a3054432587ce813705045d2406780ba1cc404b8141179d018e36d816a807f0dac033400380ce27dc01f852706da09a40ad800306d6143c086863701a100fe00189f700ce05640ad852300de230c1b68fe106f206fc83d87590265000e033812b0006154403389f706d60db4010815b01ae17c403794e901ee05dc2978535007e2c9406b809a807f056c1b684bb174600fc60a843503ba1182001c55113ee019c031935b004205640ad80d7000601bc1b582e106da53a407b81770a6a070c42841398272059a001d0d90c6218e400141c3831e039a0dfce8903023aaa07dc04701f63b7a0a4c14903b100860a6802082630d7c0df4005800a00ac07b81a7021a0dea096c8a9168a0d3c56740c99342153406489c6824f04c4093812d1eca4e9c79741bf9e120b2475840b98dc2192c336887710ea1e744128813107e1a2434581e701723ffa08dc03b002a070c08d890f01c6074c0df4197832e4b820f9c0ff138907c6182814b093901960bc846501ed00ae340802a80631a0401840138d02004a00ac0650029026e04d8014810b021400a403b80760052073c0e7002907be1f1801483d70d4400a401d8d02007208ac68102290016002801483cb0bd400a41dd950600520ecca770029075e16d801483a3280c00a41cf8d02237a0e6c681119d01e6340807883971a042e241c98d020c7a0e3c49500290716637801483871abc00a41b98c4200520dac297002906be340948c835b211c00a41aba42600520cbc5fd0029064e33c8014831f197c00a418b8cba00520c3c65b002905fe238801482f711ac00a417988ce00520b9c72f002905c6340860682971ccc00a413b8d4e005209cd679021104d6397802a825304a406d4121834e03b2015c12106ae53a496689a10e6200ac287826d156104861ab94e9259a2684398802b034617c4287826d1555030e15d813a80570d5c015836d21a60cbc19888cf057a18e408c87090662095431882d280570d5ca178139065e0cc415e823b006600ac07081fe80570054015828902420d5c0d185f10102145c06d836b01860d3c0f4817f026904861ab8121029604e4395863902f20dba0a5c1210e120dbc8de82d0824309542f892d104f500ae1ab802a823f05b40b88f0480630e2489c402b806200ac018895f29d2047408f807b04c500c601880d70be100c60408922805300c401440578c9a015a072c34f01c9031e38280c6822714ec40e81ac817b083c12c40738e824b4c3b04015817a154439a8193002a044c8738073182202f42a8893b024248fc40b855b10ca5054952807312d625bc22886e1109d048603980bd0a5e00540f8411380e602f4089801504e9044e0398451017a154449d86e1015a25bc4b58c05002e044c3fb87f90fea4cdc3a0881910c6066c0ce870f2186156c92f81af10ce23bc3e4833e80e7114405e855112760d5ca7484dd0242272c853834f160e02f42a8893b06ae53a426e81211396429c1a7852900e6005c3fb923f1625021e1a680868257069c28740c9a74e058a05ec50f034e00741bd40138a9a004a032c06502e6148c399872f06c60db405e854f01d902f60648065017a0574399850f0d221a940b9865d02960b4c09586c10d96071c5088a3e829703241b1836d04a903269d380bd82e6019439986a50e5e0d8c1b6852302be526c20a95e907c60952032c1730cba1a941fa829d017a1ccc287836d019211dc032816281930a740b9865d0d4a0fd405e872f06da1ccc348836906c605ec1f793a30192111c1f184bf02ae052a0bdc1730e5e0db439993cd063105ce35287330a1e0a6414e836d030e149c33c816302e60594032869b02f5061e14c829d06c60db438386910d360b4c173815f274e09520c2c527063105ee4e182e682e70a641b6937502c9058628793b10676010209bd1452356099a036c06d026d053e1649648806f0b2401b84ef09d6)))) (q (q (ReplayFast.packedGroup 6 0xa665c81c91901001e012804500022684009873100ee0d7c39083630cfe0afc015800708860374a4d839702ca027401a8a2f02c2108c0d48cb90066240a012c04501d900068738013008a1bc40158705001e19fc39883a129d204541af836308ae00040148429274e082416e81630a4e00940af4029a6b6135c17083a9005206c421a894e8053041c03c807c8003115c000804704a62a7c293899f055a00a4a3783010156057a022c72729d2004c39387310a96003c4d080771276143c0228529007b17b42ae4033839205c2009c01300a2015c019867f0a960fb426983cf035d00ce02b805f002600cc00b864d005655dc00f867f0a960fb4269839b007a0f3c04993fb013e0ce443b81a9001220c441282170cda1a1c2ec955f0a3e17842348ba480af017c009949b016a00cc00b864d005655dc00f870507f219fc9fd850f012621dc19c879d104a0024336808f0d16176414281a9042e557c28f845f0bc2198c5d2822b0116465a028c0130a9656a2019c70507e6148c33f854b0179004e00787310026017c0888033067200ac04940338cfe192c015805100ce1c2c43b887510de21e43ef88250fde46143a180df00560144398864b047e25644ab8033002e04dc229800907621034046855f0cda015c050808f0eae17cc1e1403380a201042ad807f089e0dfc0194067805601445ff84e727f630b443a84730a3d0146299852f17fd004e087802b00be0144058801708a61934009800f0e161044437918500d9014600780750c96017c033897312f21c2c43b8831104a192c015854d00a2147c19c809280eb004c087406d8a3e46a419c8b7280cf0d8ca74405f8056020402f802b00ea0ba42a48489282e019c0364075805601b4325855100be00ac03393fb10ee21bc4188825230a440433f83ef0a9a045402880a52566147a038c6f10a9a0e8202fc02b010200ac02f81410149019e015807100be019c0404071805601c4174807501031cc451e4075802e00ac916886f230a21dc412855115f646a408a851e80e355dc015806d147a016443a881309da01b40ba80a480cf016443c8743002e114c43f405f819a0cf419d8b4880b348b400b4055828615640b68f2a806702c400c80c6805b054408b870e802f00b40198731002e034a019c02d01a600cc00bc01712a500ce01680d300aa05440b980330a1d015602a80d302e62eac056800e80ab143c00f817327f621e43a191b500b100ce325915c805b00b400b8135004e008462b814b026a005c62b8363176e265c4cd80110066001454483ab18d60a2432580b90e1500b600b802d026a00846268bb706c601540a08059a1ce099a02ac2690a52005c09a8bb7000a2a241058c6b0dc213b4861940b10ea21e42ec88130e86219c2ad8b63089e0152016c505005900ce00b813515fd00b62a88023804e149c1bd401780b20014016801500b200843848713278a017c0a58017000200ec15a92e30c8608ec0ec835f0312016c22b852729fe16b4019826901c6046c117837c802f00b402c814b0022005c57c8a3915a614d48c04017805a052c00b8bad01b6008c59a401780b200b402f814b22f6220c44087f90e8201c4293801700ce09a2038ca8121c62d72033c54704cd017e02c802706f500b602c80110cd600b429a835b00be31e45d5405faaee143a02cc05901a6017c29b813f0289017e02c80d3166a017c0fe8bac80bf0654abb8baa80b3016402f8bad01a6019c196833b0c924902033c059176a1b6c069806710c64314ade8ad280cf01645da86db00be2eb428a805925c2002c5da86db01a62b4c35695bc80bf052c069805f065a0cec1d5806680bf192c02c8bb50db6248449282bf00be06440f680710c361e9c22240678c9619ac02c8bb50db6069c38995ff0bca0ebc1a0852910ee21d4abb88251026019c5868bc704ce1764054405981a60d1c37380590d2e454202cc14b01a604fc1a386e70c3e31e42878a870a6a4c240be8651105e31740cb92e115fa4bec631405583b24b8a027c1e1163e061c09d40499fae3e2c0c09094808f032407b4037802a04ea012c4210129007e227801f279a152ca0b86c50a46009200fc30902e6007c87389a10a961e94377844f0cfe134c1d0836306be143c9c488db088609fca4d845308b22c0c01b809d01f2091c54e403788a614cc13340258a96143c1d08382803f0c24227854b02e60fe45d086c50912123cb1389a12a020d8c28784530742099c55c80250a660694811401b804e013ca4d801b1e5e0154758401b8042013ca4d802706c6006c800811f1f99006e010835f009e0164a4d8027002204d418d801f024e08449e2826902c60eac01b801b1de63eec023856901de02440a783670ebe1d9c09287710f7209240aa83130dc24cbc0a38b82806f0844067807501f6012401b8243150a3f0496381da80eb033c108856901de053c3b38755024a1ee43bb82490626067c370932f12322de40a3836680b30084a4d802702620164164801e80b3009c797805582da3cb2027c15f004f0d94010c021004e016409040278042013c01381a70145013e01093a702a5009e0108011031a15c412a4021a5a250bc86981350e124b0c197833101860af431c804f0342300c040802100aa01d42a7848b075a0d74013813880ab434c027836d0022056c968832f0662) (ReplayFast.packedGroup 5 0x42c010832b02f200540e883ef0326009c0d580e9088e01c40f583ad03ca021408182fe8017003c0008709036a003c000802106be00140138709002a0cac1bd800f0c8618e40e88179005e078c03480188003003c00a80010016005c0e280b1046606b40e881b92c4a4bfa005c00900ea029c28740018012002c022850f0a5e000403e802c80030144019803500b6000432c870b10ea21e44098743001e143c29784ed25325052022c0090a1e002c2978009254a002e01480451aa6004a004c00f0a1e14d4004808d00d6220c44087ef10261d04387922d251a430c00b81c70016022c5508ca1000a06cc60980870125022e00786e70a1e14d40468015027e25a45b5826f093a12940f8833f033a066c22783c90bb208543e481d90e9a0714452400b8a1e2f3c00580db16d606cc227808a80d7002428794df00d50236287923f11022082045c00f002a071405881dd15da0062035c50f10422f3c55f8ad680d3057417040118022141a00ec00f03161c2404c400986aa0022008c35f00410026008834d0011003e00781a7003a0dea031c0b10cca0f9c0318107020a01a416b81d5001e075a031c6650162245c0b481a103460db4035956d12f22472000c00100c5022600089fc80070004001406580020192041c001023500e60008038810300040c2407f8002030203ec00101e901e6000843a80eb00041784071800207ba037c00101e501b6000831880cf000404440618002224202fc0010c19016e0008a7a80b300045a2405780020d62029c00116dd01460008c32809b00042a7404980022f12023c001174d01160008c14806b00044bd4033800225da018c001162d00ae0008ca8805300045e840258002295a00fc0011581004e0008aa2801f000407b400782f605fc075400182e61cc40098001003e1c9c2a5800f004a00a400f800700261cc4393854b001e24ec53140298002004c003801f0e62152c00784370a1e014c0b7893b2015009649d9094803f001c0008101003e1cc400394d3023a020c0af81632936009200fc0070002004c080804d274e1cc40af8163003e572c1d48025835e018200fc6f1000e4e2c01880608027001c00089a10e62011c54f92c70cfe15344cf82ad00d604f40804007800e1c9c00380010a9a26842a5800f0342004c08e80488027069c49d400786ca001c0d080710239001e03780018056004c02280010e6201dc00383a10d8e1b145d1820706d60b840ac83651531001e00980010056011433f87310a1e001c299805d040e0fe400f802506be1c841b18377049e2e8ca1c851901fe016c23d801700b20704208887502461fbc0148161093d)) (q (ReplayFast.packedGroup 4 0x14a4026890100ee002400b922d10f21d0c01e400780022b0c0068021000614a4287804d120201dc00480170cae001c0cc896906964c22003c00f000213740108529002a143c1b78007156209544828041087e15641a680f1265e0172004c00f004200540c5800900ca074429181b52b82466c1fa80af07b203ac0de400d8042024c009836b00022664a00800d1561007628780610016006436f843d10ca11f40394019801602cc028400d800200342874013801e0064001801506de004c0cc80210a52000428780d910de21e43a1855d02c2019c2f580408033003c001801506de068c0d08199032614a4287818703ca00dc0e8844f002e157c4f388168027003c000801506de24c49a681a30042000c480850f031e039c5558093001b019c0fe80408007003c0008015004200341b7934d00de000a006c001280200fa005c00100f1002629180628003439c00080090802008a004c00f00020014004800b0026005c3848015218621dc418800f006200a40e881b50bb22cfc906916d0055002e00780170002001401387090012129c00a850f0a5e002c008819303a205e40da85d9167e45b400c801d01aa01ec54f815f0212003406d801f09be0092006c00f002a430c45088771062022419e800d1456012c2374019801e1c240da823b0472) (q (ReplayFast.packedGroup 3 0x1a49e292e303b2121c017808300860202003c00700ae000a003c0010a1e001403f800700ce2acc9d894f704d9001e0018365000201b400380170a46013403f800509ba427c00d912f145d001e007800306ca00041a080150a1e1004040922d10ea21bc43c87ef0ff2204c86287430012001403f93c501fa019c01c81930ab61574227804f000e014c9a08058800f143c000806700060d9426e835f10ce001c0f980488013000c916886f218a0d04049800900c200740058019060a1b7c02f80bf008d002600180010682143c56185350e31001e227815f16324dd402a82cd0ba9000e2878001000e019c26e800d0006) (ReplayFast.packedGroup 1 0x1e052c0018057001e000c1af800708ae0d94000806d002a001400882b50076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33333 : (runProg 6 (evenMask 217) (s33333,get4 s33333 0) p33333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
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
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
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
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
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
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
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
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h15 h42 h46 h58 h62 h64 h77 h78 h87 h91 h94 h96 h103 h106 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s33333 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3729,Z7431,(R u1 Z7 1)⟩,⟨Z970,Z4680,Z970,Z970⟩,⟨Z1924,Z5552,Z1924,Z1924⟩,⟨Z2698,(R Z6533 u94 94),Z2698,Z2698⟩⟩,⟨⟨(R u68 Z171 68),Z3882,Z7675,(R u68 Z171 68)⟩,⟨Z1154,Z5131,Z1154,Z1154⟩,⟨(R u57 (R u42 Z2091 42) 57),Z5802,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨Z2859,Z6740,Z2859,Z2859⟩⟩,⟨⟨(R Z461 u14 14),Z4286,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1367,(R Z5277 u87 87),Z1367,Z1367⟩,⟨(R Z2293 u124 124),Z6030,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3076 u58 58),Z6976,(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨(R u15 Z717 15),Z4480,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u42 Z1717 42),(R Z5400 u124 124),(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨Z2498,Z6298,Z2498,Z2498⟩,⟨Z3489,(R Z7238 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3775,(R Z7479 u46 46),(R u65 Z25 65)⟩,⟨(R u68 Z1010 68),(R Z4711 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1970,Z5572,Z1970,Z1970⟩,⟨(R u53 Z2731 53),(R Z6558 u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z249 u14 14),Z4143,Z7771,(R Z249 u14 14)⟩,⟨Z1235,(R Z5169 u124 124),Z1235,Z1235⟩,⟨(R (R u42 Z2160 42) u58 58),(R Z5825 u124 124),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R u128 Z2903 128),Z6824,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z546,(R Z4321 u91 91),Z546,Z546⟩,⟨(R Z1469 u61 61),(R Z5297 u87 87),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u78 Z2378 78),Z6094,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u128 Z3244 128),(R Z7031 u46 46),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4594,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R Z1787 u39 39),(R Z5426 u91 91),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2582 u58 58),Z6340,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3546,(R Z7283 u46 46),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3801,(R Z7525 u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1082,(R Z5072 u87 87),Z1082,Z1082⟩,⟨(R u103 Z2022 103),Z5679,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2750 117),(R Z6614 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4188,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1289,(R Z5191 u124 124),Z1289,Z1289⟩,⟨Z2222,Z5849,Z2222,Z2222⟩,⟨(R u121 Z2935 121),Z6910,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4353 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1553,(R Z5323 u91 91),Z1553,Z1553⟩,⟨(R u103 Z2429 103),(R Z6170 u77 77),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3331,(R (R Z7178 u77 77) u94 94),Z3331,Z3331⟩⟩,⟨⟨Z864,Z4624,Z864,Z864⟩,⟨(R u4 Z1831 4),(R Z5477 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2635,Z6406,Z2635,Z2635⟩,⟨Z3594,(R Z7317 u77 77),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3854,(R Z7633 u94 94),(R u4 Z154 4)⟩,⟨Z1121,(R Z5095 u91 91),Z1121,Z1121⟩,⟨(R Z2054 u39 39),Z5698,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u117 Z2785 117),(R Z6674 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4240 u87 87),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1337 u94 94),(R (R Z5221 u87 87) u91 91),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2242,(R Z5966 u77 77),Z2242,Z2242⟩,⟨(R u57 Z3003 57),(R Z6930 u77 77),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 (R Z700 u77 77) 78),Z4397,(R u78 (R Z700 u77 77) 78),(R u78 (R Z700 u77 77) 78)⟩,⟨(R u96 Z1640 96),(R Z5360 u124 124),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6234 u77 77),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3413,Z7197,Z3413,Z3413⟩⟩,⟨⟨Z915,Z4652,Z915,Z915⟩,⟨Z1865,(R (R Z5496 u91 91) u124 124),Z1865,Z1865⟩,⟨Z2671,Z6470,Z2671,Z2671⟩,⟨Z3677,(R Z7367 u77 77),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3735,(R Z7447 u94 94),(R u1 Z11 1)⟩,⟨(R u4 Z980 4),Z4690,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1945 u46 46),Z5558,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2714 u124 124),(R Z6538 u94 94),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨Z175,Z3886,(R Z7688 u94 94),Z175⟩,⟨Z1186,Z5137,Z1186,Z1186⟩,⟨(R u121 Z2121 121),Z5807,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2881 u64 64),Z6761,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z490 u106 106),Z4291,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1404,(R (R Z5282 u87 87) u124 124),Z1404,Z1404⟩,⟨(R (R Z2318 u46 46) u61 61),Z6046,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6989,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z721 15),Z4491,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1735,(R Z5405 u124 124),Z1735,Z1735⟩,⟨Z2507,(R Z6310 u94 94),Z2507,Z2507⟩,⟨Z3496,(R Z7248 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3782,(R Z7491 u94 94),(R u65 Z29 65)⟩,⟨(R u68 Z1016 68),Z4720,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1974,Z5577,Z1974,Z1974⟩,⟨(R u117 Z2737 117),Z6570,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z262 78),Z4164,Z7788,(R u78 Z262 78)⟩,⟨(R u57 Z1248 57),Z5174,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2191,Z5831,Z2191,Z2191⟩,⟨(R u57 Z2920 57),(R Z6843 u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4334 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1473 u61 61),(R Z5302 u87 87),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2401,Z6122,Z2401,Z2401⟩,⟨Z3256,Z7050,Z3256,Z3256⟩⟩,⟨⟨(R u96 Z804 96),Z4604,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u103 Z1796 103),(R Z5445 u91 91),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2600,Z6358,Z2600,Z2600⟩,⟨Z3559,Z7290,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3823,Z7576,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1091,Z5079,Z1091,Z1091⟩,⟨(R u103 Z2027 103),Z5683,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2754 53),Z6634,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4198 u87 87),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1300,(R Z5200 u87 87),Z1300,Z1300⟩,⟨Z2226,Z5856,Z2226,Z2226⟩,⟨(R u121 Z2939 121),Z6914,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4358 u91 91) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u15 Z1567 15),Z5331,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2439,(R Z6193 u94 94),Z2439,Z2439⟩,⟨Z3351,(R Z7183 u77 77),Z3351,Z3351⟩⟩,⟨⟨Z885,Z4632,Z885,Z885⟩,⟨(R u4 Z1837 4),(R Z5482 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2648,Z6418,Z2648,Z2648⟩,⟨Z3601,(R (R Z7333 u77 77) u94 94),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3861,(R Z7643 u94 94),(R u4 Z158 4)⟩,⟨(R Z1126 u94 94),(R (R Z5099 u91 91) u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u103 Z2061 103),Z5704,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2807 53),Z6680,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z384,(R Z4252 u87 87),Z384,Z384⟩,⟨Z1342,(R Z5228 u87 87),Z1342,Z1342⟩,⟨Z2249,Z5982,Z2249,Z2249⟩,⟨(R u57 Z3013 57),Z6938,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4403,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5385,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2485,(R Z6250 u77 77),Z2485,Z2485⟩,⟨Z3420,(R Z7205 u94 94),Z3420,Z3420⟩⟩,⟨⟨Z924,Z4660,Z924,Z924⟩,⟨(R u53 Z1881 53),(R (R Z5503 u91 91) u124 124),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2677,Z6486,Z2677,Z2677⟩,⟨Z3696,(R Z7389 u77 77),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3741,Z7455,(R u1 Z16 1)⟩,⟨(R u4 Z987 4),(R Z4698 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1950 u46 46),Z5562,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2718 u124 124),(R Z6546 u94 94),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4122 u87 87),(R Z7708 u46 46),(R u1 Z186 1)⟩,⟨(R Z1207 u32 32),Z5160,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2128 121),(R Z5815 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 Z2894 128),Z6790,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z509,Z4300,Z509,Z509⟩,⟨(R Z1419 u32 32),(R Z5287 u87 87),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2322,(R Z6061 u94 94),Z2322,Z2322⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R Z7005 u46 46),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩,⟨⟨(R u15 Z725 15),Z4500,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R Z1760 u106 106),Z5411,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6326,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3506,Z7260,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3789,Z7503,(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),(R Z4728 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2008 103),Z5583,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2741 117),Z6582,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z274 78),Z4171,(R Z7819 u46 46),(R u78 Z274 78)⟩,⟨(R u57 Z1254 57),Z5179,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2207,Z5838,Z2207,Z2207⟩,⟨(R u57 Z2927 57),Z6898,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4342 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1497 u77 77) u94 94),(R (R Z5311 u87 87) u124 124),(R (R Z1497 u77 77) u94 94),(R (R Z1497 u77 77) u94 94)⟩,⟨Z2407,Z6134,Z2407,Z2407⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7097 u94 94),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨Z833,(R Z4610 u124 124),Z833,Z833⟩,⟨Z1805,(R Z5449 u91 91),Z1805,Z1805⟩,⟨Z2607,Z6370,Z2607,Z2607⟩,⟨Z3579,(R Z7298 u77 77),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3829,(R Z7588 u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1100,Z5083,Z1100,Z1100⟩,⟨Z2041,Z5688,Z2041,Z2041⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6654,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4220 u87 87),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1311 u58 58),(R (R Z5208 u87 87) u91 91),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2234,(R Z5863 u124 124),Z2234,Z2234⟩,⟨(R u121 Z2943 121),(R Z6920 u77 77),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4368 u91 91),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1571,Z5335,Z1571,Z1571⟩,⟨Z2454,Z6212,Z2454,Z2454⟩,⟨Z3357,Z7189,Z3357,Z3357⟩⟩,⟨⟨Z895,Z4636,Z895,Z895⟩,⟨(R u68 Z1853 68),(R Z5487 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2661,(R Z6434 u46 46),Z2661,Z2661⟩,⟨Z3635,(R Z7350 u77 77),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3874,(R Z7647 u94 94),(R u68 Z163 68)⟩,⟨Z1134,Z5107,Z1134,Z1134⟩,⟨(R u103 Z2066 103),Z5792,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u53 Z2819 53),(R Z6692 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z395 1),Z4259,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1347,(R (R Z5232 u87 87) u124 124),Z1347,Z1347⟩,⟨(R u42 Z2258 42),Z5994,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u121 Z3037 121),(R Z6942 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z709 15),Z4408,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1659,Z5390,Z1659,Z1659⟩,⟨(R u128 Z2490 128),(R Z6270 u77 77),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3441,Z7224,Z3441,Z3441⟩⟩,⟨⟨Z938,(R Z4664 u124 124),Z938,Z938⟩,⟨(R u117 Z1903 117),Z5524,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2681,Z6502,Z2681,Z2681⟩,⟨Z3712,Z7408,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,Z7465,(R u65 Z21 65)⟩,⟨(R u68 Z1002 68),Z4707,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1962,Z5567,Z1962,Z1962⟩,⟨(R u53 Z2725 53),(R Z6552 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4130 u91 91),(R (R Z7750 u46 46) u94 94),(R u65 Z213 65)⟩,⟨(R u96 Z1223 96),Z5165,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u42 Z2145 42),(R Z5820 u124 124),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u128 Z2899 128),Z6803,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4311,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5292 u87 87),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2345 u77 77),Z6078,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7024,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z758,Z4510,Z758,Z758⟩,⟨(R Z1764 u106 106),(R Z5419 u91 91),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6333 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3538,Z7269,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3795,(R Z7512 u94 94),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5061 u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2013 103),Z5674,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2745 117),Z6594,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u15 Z295 15),Z4176,Z7846,(R u15 Z295 15)⟩,⟨(R u121 Z1271 121),(R Z5184 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2215,Z5843,Z2215,Z2215⟩,⟨(R u121 Z2931 121),Z6905,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4347 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u62 Z1507 62),(R Z5319 u91 91),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u15 Z2414 15),(R Z6154 u46 46),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3319,Z7142,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z849 65),Z4618,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1822 4),(R Z5473 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2611,(R Z6386 u46 46),Z2611,Z2611⟩,⟨Z3586,(R (R Z7303 u46 46) u77 77),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3837,(R Z7595 u94 94),(R u4 Z144 4)⟩,⟨Z1108,(R Z5088 u91 91),Z1108,Z1108⟩,⟨Z2047,Z5693,Z2047,Z2047⟩,⟨(R u62 (R u53 Z2762 53) 62),Z6662,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4230 u87 87),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1329,(R (R Z5215 u87 87) u91 91),Z1329,Z1329⟩,⟨Z2238,(R Z5914 u94 94),Z2238,Z2238⟩,⟨Z2999,(R Z6926 u77 77),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z691 78),Z4387,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),Z5354,(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2472,(R Z6218 u46 46),Z2472,Z2472⟩,⟨Z3376,Z7193,Z3376,Z3376⟩⟩,⟨⟨Z908,Z4646,Z908,Z908⟩,⟨(R u68 Z1860 68),(R (R Z5491 u91 91) u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2666,(R Z6453 u94 94),Z2666,Z2666⟩,⟨Z3647,(R (R Z7359 u77 77) u94 94),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3878,(R Z7656 u46 46),(R u68 Z167 68)⟩,⟨Z1146,(R Z5112 u124 124),Z1146,Z1146⟩,⟨Z2082,Z5797,Z2082,Z2082⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6718,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4280,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,(R Z5251 u87 87),Z1358,Z1358⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6014 u46 46),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3072,(R Z6961 u94 94),Z3072,Z3072⟩⟩,⟨⟨(R u15 Z713 15),Z4418,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u65 Z1694 65),Z5396,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u128 Z2494 128),(R (R Z6278 u46 46) u77 77),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3471,Z7229,Z3471,Z3471⟩⟩,⟨⟨(R Z966 u87 87),Z4675,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5528,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2691,(R Z6518 u46 46),Z2691,Z2691⟩,⟨Z3719,Z7425,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3730,Z7439,(R u1 Z8 1)⟩,⟨(R u4 Z973 4),(R Z4682 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1928,Z5554,Z1928,Z1928⟩,⟨Z2704,(R Z6534 u94 94),Z2704,Z2704⟩⟩,⟨⟨(R u68 Z172 68),Z3883,(R Z7678 u46 46),(R u68 Z172 68)⟩,⟨Z1155,Z5132,Z1155,Z1155⟩,⟨(R u57 (R u42 Z2093 42) 57),Z5803,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨Z2865,(R Z6748 u77 77),Z2865,Z2865⟩⟩,⟨⟨(R u78 Z467 78),Z4287,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1394,(R Z5278 u87 87),Z1394,Z1394⟩,⟨(R (R Z2294 u106 106) u124 124),Z6034,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R (R Z3078 u58 58) u64 64),(R Z6978 u46 46),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R u15 Z718 15),Z4483,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u42 Z1720 42),Z5402,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u128 Z2499 128),Z6302,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3491,Z7239,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3776,Z7480,(R u65 Z26 65)⟩,⟨(R u68 Z1012 68),(R Z4712 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1971,Z5573,Z1971,Z1971⟩,⟨(R u53 Z2732 53),(R Z6560 u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z250 u14 14),Z4158,Z7780,(R Z250 u14 14)⟩,⟨(R u57 Z1239 57),Z5171,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),Z5827,(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨Z2904,Z6826,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z548 4),(R Z4322 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1470 u61 61),(R Z5298 u87 87),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u78 Z2383 78),Z6110,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u128 Z3245 128),Z7034,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4596,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R Z1788 u39 39),(R Z5427 u91 91),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2585 u58 58),Z6342,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3547,Z7284,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3803,(R Z7526 u94 94),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1087,(R Z5073 u91 91),Z1087,Z1087⟩,⟨(R u103 Z2024 103),Z5680,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2751 117),Z6618,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4190 u87 87),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1291,(R (R Z5193 u87 87) u91 91),Z1291,Z1291⟩,⟨Z2223,(R Z5851 u124 124),Z2223,Z2223⟩,⟨(R u121 Z2936 121),Z6911,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4354 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1564,(R (R Z5324 u91 91) u124 124),Z1564,Z1564⟩,⟨(R u103 Z2432 103),Z6173,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3337,(R Z7179 u77 77),Z3337,Z3337⟩⟩,⟨⟨Z869,Z4625,Z869,Z869⟩,⟨(R u4 Z1833 4),(R (R Z5478 u91 91) u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2637,(R Z6409 u94 94),Z2637,Z2637⟩,⟨Z3595,(R Z7320 u77 77),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3858,Z7634,(R u4 Z155 4)⟩,⟨(R Z1123 u94 94),(R Z5096 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2056,(R Z5699 u124 124),Z2056,Z2056⟩,⟨(R u117 Z2786 117),(R Z6676 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4242 u87 87) u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1338,(R Z5223 u87 87),Z1338,Z1338⟩,⟨(R u42 Z2243 42),Z5970,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u57 Z3010 57),Z6934,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R u78 (R Z701 u77 77) 78) u94 94),Z4398,(R (R u78 (R Z701 u77 77) 78) u94 94),(R (R u78 (R Z701 u77 77) 78) u94 94)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5362,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2481,(R Z6236 u77 77),Z2481,Z2481⟩,⟨Z3415,(R Z7198 u46 46),Z3415,Z3415⟩⟩,⟨⟨Z916,Z4654,Z916,Z916⟩,⟨Z1871,(R Z5498 u91 91),Z1871,Z1871⟩,⟨Z2673,Z6474,Z2673,Z2673⟩,⟨Z3690,(R Z7368 u77 77),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3737,(R Z7448 u94 94),(R u1 Z12 1)⟩,⟨(R u4 Z982 4),Z4691,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1946 u46 46),Z5559,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2715,(R Z6541 u94 94),Z2715,Z2715⟩⟩,⟨⟨(R u1 Z176 1),Z3926,(R Z7689 u94 94),(R u1 Z176 1)⟩,⟨Z1192,Z5157,Z1192,Z1192⟩,⟨(R u121 Z2123 121),(R Z5808 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2883 u64 64),(R Z6764 u77 77),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z493,Z4294,Z493,Z493⟩,⟨Z1410,(R Z5284 u87 87),Z1410,Z1410⟩,⟨(R (R Z2319 u46 46) u61 61),Z6050,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R Z6992 u94 94),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z722 15),Z4496,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1739,Z5407,Z1739,Z1739⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6314,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3498,(R Z7252 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3784,Z7492,(R u65 Z30 65)⟩,⟨Z1023,(R Z4725 u124 124),Z1023,Z1023⟩,⟨Z1975,(R Z5578 u124 124),Z1975,Z1975⟩,⟨(R u117 Z2738 117),Z6578,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4166,Z7789,(R u78 Z263 78)⟩,⟨(R u57 Z1250 57),(R Z5175 u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2194,(R Z5832 u124 124),Z2194,Z2194⟩,⟨(R u57 Z2921 57),Z6853,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4336 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1484,(R Z5306 u87 87),Z1484,Z1484⟩,⟨Z2402,Z6126,Z2402,Z2402⟩,⟨Z3263,(R Z7063 u77 77),Z3263,Z3263⟩⟩,⟨⟨(R u1 Z814 1),Z4606,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1799,(R Z5446 u91 91),Z1799,Z1799⟩,⟨Z2601,(R Z6361 u94 94),Z2601,Z2601⟩,⟨Z3566,(R Z7295 u77 77),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3826,(R Z7578 u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1093,Z5080,Z1093,Z1093⟩,⟨(R u103 Z2028 103),(R Z5684 u124 124),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z6638 u46 46),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4199 u87 87),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1302,(R Z5201 u87 87),Z1302,Z1302⟩,⟨Z2230,(R Z5857 u124 124),Z2230,Z2230⟩,⟨(R u121 Z2940 121),Z6915,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z595,(R (R Z4359 u91 91) u124 124),Z595,Z595⟩,⟨Z1568,Z5332,Z1568,Z1568⟩,⟨(R u103 Z2441 103),(R Z6194 u94 94),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3352,(R (R Z7184 u46 46) u77 77),Z3352,Z3352⟩⟩,⟨⟨Z887,Z4633,Z887,Z887⟩,⟨(R u4 Z1838 4),(R Z5483 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2649,Z6422,Z2649,Z2649⟩,⟨Z3603,(R Z7334 u77 77),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3866,(R Z7644 u94 94),(R u68 Z160 68)⟩,⟨(R Z1127 u94 94),(R Z5101 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u103 Z2062 103),(R Z5706 u124 124),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2808 53),Z6682,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z387,(R Z4254 u91 91),Z387,Z387⟩,⟨Z1343,(R Z5229 u87 87),Z1343,Z1343⟩,⟨(R u42 Z2253 42),Z5986,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u57 Z3014 57),Z6939,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z706 15),Z4405,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5386,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u128 Z2486 128),(R (R Z6253 u77 77) u94 94),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3422,Z7212,Z3422,Z3422⟩⟩,⟨⟨Z928,(R Z4661 u124 124),Z928,Z928⟩,⟨(R u53 Z1888 53),(R Z5505 u91 91),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2678,(R Z6493 u94 94),Z2678,Z2678⟩,⟨Z3707,(R (R Z7392 u46 46) u77 77),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,Z7456,(R u1 Z17 1)⟩,⟨(R u4 Z989 4),(R Z4700 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1954,(R Z5563 u124 124),Z1954,Z1954⟩,⟨(R u53 Z2721 53),(R Z6548 u94 94),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4126,(R Z7723 u46 46),(R u65 Z202 65)⟩,⟨(R Z1208 u32 32),Z5161,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2131 u106 106),Z5817,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2895,Z6797,Z2895,Z2895⟩⟩,⟨⟨(R u15 Z512 15),(R Z4302 u124 124),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1420 u32 32),(R Z5288 u87 87),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2323,(R Z6062 u94 94),Z2323,Z2323⟩,⟨Z3211,Z7006,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z728 15),(R Z4502 u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1761,(R Z5412 u124 124),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6328,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3531,(R Z7261 u46 46),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3792,Z7507,(R u65 Z34 65)⟩,⟨(R u117 Z1056 117),(R Z5057 u87 87),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 Z2009 103),(R Z5585 u124 124),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2742 117),Z6584,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z277,Z4172,(R Z7833 u46 46),Z277⟩,⟨Z1256,(R Z5180 u124 124),Z1256,Z1256⟩,⟨Z2210,Z5839,Z2210,Z2210⟩,⟨(R u57 Z2928 57),(R Z6901 u77 77),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4344 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1498 u77 77) u94 94),(R Z5313 u91 91),(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨(R u15 Z2408 15),Z6138,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u128 (R u96 Z3310 96) 128),(R Z7108 u94 94),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4611 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z1808 103),(R Z5450 u91 91),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2608,Z6374,Z2608,Z2608⟩,⟨Z3581,(R Z7300 u77 77),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3830,(R Z7589 u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1101,Z5084,Z1101,Z1101⟩,⟨Z2044,Z5689,Z2044,Z2044⟩,⟨(R u53 Z2759 53),Z6656,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4222 u87 87),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1316,(R (R Z5210 u87 87) u91 91),Z1316,Z1316⟩,⟨Z2235,Z5865,Z2235,Z2235⟩,⟨(R u121 Z2944 121),(R Z6921 u77 77),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z618,Z4375,Z618,Z618⟩,⟨(R u15 Z1572 15),Z5336,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2459,Z6213,Z2459,Z2459⟩,⟨Z3359,Z7190,Z3359,Z3359⟩⟩,⟨⟨Z899,(R Z4638 u124 124),Z899,Z899⟩,⟨(R u68 Z1854 68),(R Z5488 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2662,Z6440,Z2662,Z2662⟩,⟨Z3641,(R (R Z7353 u77 77) u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3875,(R (R Z7648 u46 46) u94 94),(R u68 Z164 68)⟩,⟨Z1135,Z5108,Z1135,Z1135⟩,⟨Z2067,(R Z5793 u124 124),Z2067,Z2067⟩,⟨(R u53 Z2821 53),(R Z6694 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z396 1),Z4266,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1349,(R Z5234 u87 87),Z1349,Z1349⟩,⟨Z2259,Z5998,Z2259,Z2259⟩,⟨(R u121 Z3039 121),Z6943,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4410 u124 124),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u1 Z1663 1),Z5392,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2491,(R Z6272 u77 77),Z2491,Z2491⟩,⟨Z3465,Z7225,Z3465,Z3465⟩⟩,⟨⟨Z940,Z4670,Z940,Z940⟩,⟨(R u117 Z1905 117),Z5525,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2684,Z6506,Z2684,Z2684⟩,⟨Z3713,Z7420,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,Z7471,(R u65 Z22 65)⟩,⟨(R u68 Z1004 68),Z4708,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1963,Z5568,Z1963,Z1963⟩,⟨(R u53 Z2726 53),(R (R Z6553 u46 46) u94 94),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4131 u91 91),(R Z7754 u94 94),(R u65 Z214 65)⟩,⟨(R u96 Z1226 96),Z5166,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u42 Z2151 42),Z5822,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u128 Z2900 128),Z6809,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R Z543 u91 91),Z4312,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1447,(R Z5293 u87 87),Z1447,Z1447⟩,⟨(R Z2346 u77 77),Z6081,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7027 u46 46),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z765 15),Z4511,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1765,(R Z5422 u91 91),Z1765,Z1765⟩,⟨Z2560,(R Z6334 u46 46),Z2560,Z2560⟩,⟨Z3539,Z7275,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3797,Z7517,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5065 u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2014 103),Z5675,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2747 117),Z6602,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4178 u124 124),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u121 Z1279 121),Z5186,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2217,(R Z5844 u124 124),Z2217,Z2217⟩,⟨(R u121 Z2932 121),Z6906,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4348 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u62 Z1509 62),(R Z5320 u91 91),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u15 Z2417 15),Z6158,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3321,(R Z7173 u77 77),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z851 65),Z4619,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1825 4),(R Z5474 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2613,Z6390,Z2613,Z2613⟩,⟨Z3589,(R Z7304 u77 77),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3839,Z7600,(R u4 Z145 4)⟩,⟨Z1114,(R Z5090 u91 91),Z1114,Z1114⟩,⟨(R Z2051 u39 39),Z5694,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u117 Z2780 117),Z6664,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4234 u87 87),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1330,(R (R Z5216 u87 87) u91 91),Z1330,Z1330⟩,⟨Z2239,Z5954,Z2239,Z2239⟩,⟨(R u57 Z3000 57),(R Z6927 u77 77),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z693 78),Z4390,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u96 Z1637 96),Z5355,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6222,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3380,Z7194,Z3380,Z3380⟩⟩,⟨⟨Z911,Z4647,Z911,Z911⟩,⟨(R u68 Z1862 68),(R Z5493 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2667,(R Z6454 u94 94),Z2667,Z2667⟩,⟨Z3649,(R Z7364 u77 77),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3879,Z7657,(R u68 Z168 68)⟩,⟨Z1150,Z5114,Z1150,Z1150⟩,⟨Z2083,Z5798,Z2083,Z2083⟩,⟨(R u117 Z2843 117),(R Z6721 u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4282,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1363,(R Z5252 u87 87),Z1363,Z1363⟩,⟨(R Z2290 u106 106),Z6018,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3073 u58 58) u64 64),Z6962,(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u15 Z714 15),Z4419,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u65 Z1700 65),Z5397,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2495,(R Z6284 u77 77),Z2495,Z2495⟩,⟨Z3472,Z7232,Z3472,Z3472⟩⟩,⟨⟨(R Z967 u91 91),Z4676,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5529 u124 124),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2692,Z6522,Z2692,Z2692⟩,⟨Z3722,Z7428,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3732,Z7441,(R u1 Z9 1)⟩,⟨(R u4 Z976 4),(R Z4683 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1936,Z5555,Z1936,Z1936⟩,⟨Z2705,(R Z6536 u94 94),Z2705,Z2705⟩⟩,⟨⟨(R u68 Z173 68),Z3884,Z7679,(R u68 Z173 68)⟩,⟨Z1182,Z5134,Z1182,Z1182⟩,⟨(R u57 Z2095 57),(R Z5804 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2878,Z6749,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z472 78),Z4288,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1398,(R Z5279 u87 87),Z1398,Z1398⟩,⟨Z2295,(R Z6038 u77 77),Z2295,Z2295⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6979,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z719 15),Z4484,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u42 Z1726 42),Z5403,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u128 Z2500 128),Z6306,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3493,Z7243,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3778,(R Z7483 u46 46),(R u65 Z27 65)⟩,⟨(R u68 Z1013 68),Z4718,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1972,(R Z5574 u124 124),Z1972,Z1972⟩,⟨(R u53 Z2735 53),(R Z6561 u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z251,Z4159,Z7782,Z251⟩,⟨(R u57 Z1242 57),Z5172,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),Z5828,(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨(R u128 Z2905 128),(R Z6839 u94 94),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4323 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1471 u61 61),(R Z5299 u87 87),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u78 Z2389 78),Z6114,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u128 Z3246 128),Z7042,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u78 Z799 78),Z4599,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1789,(R (R Z5428 u91 91) u124 124),Z1789,Z1789⟩,⟨Z2598,Z6350,Z2598,Z2598⟩,⟨Z3550,Z7285,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z88,Z3806,Z7567,Z88⟩,⟨Z1088,Z5074,Z1088,Z1088⟩,⟨(R u103 Z2025 103),Z5681,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2752 117),Z6622,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4194 u87 87) u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1293,(R Z5194 u87 87),Z1293,Z1293⟩,⟨Z2224,Z5853,Z2224,Z2224⟩,⟨(R u121 Z2937 121),Z6912,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4355 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u15 Z1565 15),(R Z5326 u91 91),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u103 Z2435 103),Z6174,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3339,(R Z7181 u77 77),Z3339,Z3339⟩⟩,⟨⟨Z875,Z4627,Z875,Z875⟩,⟨(R u4 Z1834 4),(R Z5480 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2639,(R Z6410 u94 94),Z2639,Z2639⟩,⟨Z3596,(R (R Z7322 u77 77) u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3859,Z7635,(R u4 Z156 4)⟩,⟨(R Z1124 u94 94),(R Z5097 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u103 Z2058 103),Z5701,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2789 117),Z6677,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4244 u87 87) u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1339 u94 94),(R Z5226 u87 87),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u42 Z2245 42),Z5974,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u57 Z3011 57),Z6935,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R u78 (R Z702 u77 77) 78) u94 94),Z4399,(R (R u78 (R Z702 u77 77) 78) u94 94),(R (R u78 (R Z702 u77 77) 78) u94 94)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5382,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u128 Z2483 128),(R Z6242 u77 77),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3417,Z7199,Z3417,Z3417⟩⟩,⟨⟨Z917,Z4656,Z917,Z917⟩,⟨(R u53 Z1877 53),(R (R Z5500 u91 91) u124 124),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2674,(R Z6478 u46 46),Z2674,Z2674⟩,⟨Z3691,(R Z7385 u77 77),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3738,(R Z7450 u94 94),(R u1 Z14 1)⟩,⟨(R u4 Z984 4),Z4692,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1948 u46 46),Z5560,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2716 u124 124),(R Z6542 u94 94),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u1 Z180 1),Z3938,(R Z7692 u94 94),(R u1 Z180 1)⟩,⟨(R Z1203 u32 32),Z5158,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2125 121),(R Z5811 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2885 u64 64),(R Z6776 u77 77),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u15 Z500 15),Z4295,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R Z1415 u32 32),(R Z5285 u87 87),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6054,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z7003,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z723 15),Z4498,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1741,Z5408,Z1741,Z1741⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6318,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3500,(R Z7254 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3786,Z7501,(R u65 Z31 65)⟩,⟨(R u53 Z1027 53),(R Z4726 u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1976,Z5580,Z1976,Z1976⟩,⟨(R u117 Z2739 117),Z6580,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z268 78),Z4167,(R Z7791 u46 46),(R u78 Z268 78)⟩,⟨(R u57 Z1251 57),Z5177,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2196,Z5834,Z2196,Z2196⟩,⟨(R u57 Z2922 57),Z6895,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4338 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1495 u94 94),(R (R Z5307 u87 87) u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2404,(R Z6129 u94 94),Z2404,Z2404⟩,⟨(R u128 Z3298 128),(R Z7065 u77 77),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R u1 Z817 1),Z4608,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u103 Z1802 103),(R Z5447 u91 91),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2602,(R Z6362 u94 94),Z2602,Z2602⟩,⟨Z3575,(R Z7296 u77 77),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3827,Z7579,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1098,Z5081,Z1098,Z1098⟩,⟨(R u103 Z2029 103),Z5686,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2756 53),Z6646,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4206 u87 87),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1305,(R (R Z5205 u87 87) u124 124),Z1305,Z1305⟩,⟨Z2232,Z5859,Z2232,Z2232⟩,⟨(R u121 Z2941 121),(R Z6917 u77 77),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z612 15),(R (R Z4360 u91 91) u124 124),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u15 Z1569 15),Z5333,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u103 Z2444 103),Z6202,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3353,(R Z7185 u77 77),Z3353,Z3353⟩⟩,⟨⟨Z888,Z4634,Z888,Z888⟩,⟨(R u68 Z1848 68),(R Z5484 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2658,Z6426,Z2658,Z2658⟩,⟨Z3613,(R Z7340 u77 77),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3868,(R Z7645 u94 94),(R u68 Z161 68)⟩,⟨(R Z1128 u94 94),Z5103,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u103 Z2064 103),Z5789,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u53 Z2810 53),(R Z6689 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4257,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1344,(R Z5230 u87 87),Z1344,Z1344⟩,⟨(R u42 Z2254 42),(R Z5989 u94 94),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u57 Z3015 57),Z6940,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z707 15),Z4406,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5387 u124 124),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2487,(R (R Z6254 u77 77) u94 94),Z2487,Z2487⟩,⟨Z3424,(R Z7217 u94 94),Z3424,Z3424⟩⟩,⟨⟨Z930,(R Z4662 u124 124),Z930,Z930⟩,⟨(R u53 Z1891 53),(R (R Z5507 u91 91) u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2679,(R Z6494 u94 94),Z2679,Z2679⟩,⟨Z3708,(R Z7395 u77 77),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,(R Z7457 u46 46),(R u1 Z18 1)⟩,⟨(R u4 Z990 4),Z4705,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1959,Z5565,Z1959,Z1959⟩,⟨(R u53 Z2722 53),(R Z6549 u94 94),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4127,(R Z7736 u94 94),(R u65 Z207 65)⟩,⟨(R u96 Z1219 96),(R Z5162 u124 124),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u42 Z2138 42),Z5818,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z2897,Z6800,Z2897,Z2897⟩⟩,⟨⟨Z517,(R Z4304 u124 124),Z517,Z517⟩,⟨(R u96 Z1431 96),(R (R Z5289 u87 87) u124 124),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2342,Z6070,Z2342,Z2342⟩,⟨(R (R Z3232 u61 61) u64 64),Z7007,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4504 u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1762 u106 106),Z5414,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6330,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3534,Z7262,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3793,Z7509,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z5058 u87 87) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u103 Z2010 103),Z5672,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2743 117),(R Z6585 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z281,Z4174,(R Z7837 u46 46),Z281⟩,⟨(R u121 Z1268 121),Z5182,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2212,(R Z5840 u124 124),Z2212,Z2212⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),Z6902,(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4345 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1499 u77 77),(R Z5315 u91 91),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u15 Z2411 15),Z6146,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u128 (R (R Z3311 u124 124) u126 126) 128),(R Z7124 u46 46),(R u128 (R (R Z3311 u124 124) u126 126) 128),(R u128 (R (R Z3311 u124 124) u126 126) 128)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4612 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1815,(R (R Z5451 u91 91) u124 124),Z1815,Z1815⟩,⟨Z2609,Z6378,Z2609,Z2609⟩,⟨Z3583,(R Z7301 u77 77),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3833,(R Z7592 u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1103,(R Z5085 u124 124),Z1103,Z1103⟩,⟨Z2045,(R Z5690 u124 124),Z2045,Z2045⟩,⟨(R u53 Z2760 53),(R Z6658 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4226 u87 87),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1317,(R (R Z5213 u87 87) u91 91),Z1317,Z1317⟩,⟨Z2236,(R Z5867 u124 124),Z2236,Z2236⟩,⟨(R u121 Z2945 121),(R Z6923 u77 77),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z624 u14 14),Z4376,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u15 Z1573 15),(R Z5337 u124 124),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2461,Z6214,Z2461,Z2461⟩,⟨Z3373,Z7191,Z3373,Z3373⟩⟩,⟨⟨Z901,(R Z4640 u124 124),Z901,Z901⟩,⟨(R u68 Z1857 68),(R Z5489 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2663,Z6442,Z2663,Z2663⟩,⟨Z3642,(R (R Z7356 u77 77) u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3876,(R Z7649 u94 94),(R u68 Z165 68)⟩,⟨Z1137,Z5109,Z1137,Z1137⟩,⟨Z2068,Z5795,Z2068,Z2068⟩,⟨(R u117 Z2833 117),Z6702,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z404 1),Z4268,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1351,(R Z5249 u87 87),Z1351,Z1351⟩,⟨Z2267,Z6006,Z2267,Z2267⟩,⟨(R (R Z3050 u91 91) u124 124),Z6944,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4412 u124 124),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u65 Z1689 65),Z5393,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u128 Z2492 128),(R Z6274 u77 77),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3467,Z7227,Z3467,Z3467⟩⟩,⟨⟨Z941,Z4672,Z941,Z941⟩,⟨(R u117 Z1907 117),Z5526,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2689,Z6510,Z2689,Z2689⟩,⟨Z3716,Z7421,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R Z7475 u46 46),(R u65 Z23 65)⟩,⟨(R u68 Z1006 68),(R Z4709 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1965,(R Z5569 u124 124),Z1965,Z1965⟩,⟨(R u53 Z2728 53),(R (R Z6554 u46 46) u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z225 u77 77),Z4134,(R Z7756 u94 94),(R Z225 u77 77)⟩,⟨(R u96 Z1228 96),Z5167,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),Z5823,(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨Z2901,(R Z6819 u94 94),Z2901,Z2901⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4314 u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1450,(R Z5294 u87 87),Z1450,Z1450⟩,⟨(R Z2347 u77 77),Z6082,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R Z3237 u61 61),Z7028,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u15 Z767 15),Z4512,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1773,(R Z5424 u91 91),Z1773,Z1773⟩,⟨Z2576,(R Z6336 u46 46),Z2576,Z2576⟩,⟨Z3540,(R Z7279 u46 46),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3799,Z7520,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1070 u87 87),(R Z5066 u87 87),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u103 Z2016 103),Z5676,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2748 117),Z6606,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4179 u124 124),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R u121 Z1280 121),(R Z5187 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2219,Z5846,Z2219,Z2219⟩,⟨(R u121 Z2933 121),Z6908,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4350 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u62 Z1518 62),(R Z5321 u91 91),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u15 Z2420 15),Z6160,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3323,(R Z7176 u77 77),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z854 65),Z4620,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1827 4),(R Z5475 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2623,Z6394,Z2623,Z2623⟩,⟨Z3591,(R Z7305 u77 77),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3840,Z7603,(R u4 Z146 4)⟩,⟨Z1115,(R Z5093 u91 91),Z1115,Z1115⟩,⟨(R Z2052 u39 39),(R Z5695 u124 124),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2782 117),Z6666,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4236 u87 87),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1335 u94 94),(R (R Z5217 u87 87) u91 91),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2240,Z5958,Z2240,Z2240⟩,⟨(R u57 Z3001 57),(R (R Z6928 u46 46) u77 77),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4394,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 Z1638 96),Z5356,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6224,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3382,Z7195,Z3382,Z3382⟩⟩,⟨⟨Z913,Z4648,Z913,Z913⟩,⟨(R u68 Z1863 68),(R Z5494 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2668,(R Z6456 u94 94),Z2668,Z2668⟩,⟨Z3651,(R Z7365 u77 77),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3880,Z7667,(R u68 Z169 68)⟩,⟨Z1151,Z5129,Z1151,Z1151⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z5799 u124 124),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6722,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R Z436 u77 77),Z4283,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1364,(R (R Z5255 u87 87) u124 124),Z1364,Z1364⟩,⟨(R (R Z2291 u106 106) u124 124),Z6020,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R (R Z3074 u58 58) u64 64),(R Z6972 u94 94),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u15 Z715 15),Z4420,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1706,Z5398,Z1706,Z1706⟩,⟨(R u128 Z2496 128),(R Z6286 u77 77),(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3481,(R Z7234 u46 46),Z3481,Z3481⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),Z4678,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u117 Z1914 117),Z5531,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2693,Z6524,Z2693,Z2693⟩,⟨Z3725,Z7429,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3733,(R Z7444 u94 94),(R u1 Z10 1)⟩,⟨(R u4 Z978 4),Z4689,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1937,(R Z5556 u124 124),Z1937,Z1937⟩,⟨(R Z2713 u124 124),(R Z6537 u94 94),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u68 Z174 68),Z3885,(R Z7682 u46 46),(R u68 Z174 68)⟩,⟨Z1185,(R Z5135 u124 124),Z1185,Z1185⟩,⟨(R u57 Z2097 57),Z5806,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2880 u64 64),Z6753,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z478 78),Z4290,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1403,(R Z5281 u87 87),Z1403,Z1403⟩,⟨(R (R Z2316 u46 46) u61 61),Z6042,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6983,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z720 15),Z4488,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u42 Z1729 42),Z5404,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2502,(R Z6309 u94 94),Z2502,Z2502⟩,⟨Z3495,Z7245,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3780,Z7486,(R u65 Z28 65)⟩,⟨(R u68 Z1015 68),Z4719,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1973,Z5576,Z1973,Z1973⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6562 u94 94),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R Z254 u14 14),Z4160,(R Z7787 u46 46),(R Z254 u14 14)⟩,⟨(R u57 Z1244 57),Z5173,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2189,(R Z5829 u124 124),Z2189,Z2189⟩,⟨Z2908,(R Z6842 u94 94),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z554 4),(R Z4324 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1472 u61 61),(R (R Z5300 u87 87) u124 124),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2395 u106 106) u126 126),Z6118,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u128 Z3247 128),Z7044,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4602,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R Z1790 u39 39),(R Z5430 u91 91),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2599,Z6354,Z2599,Z2599⟩,⟨Z3555,(R Z7287 u46 46),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3809,(R Z7568 u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1090,Z5076,Z1090,Z1090⟩,⟨(R u103 Z2026 103),Z5682,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2753,Z6630,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z341 4),(R Z4197 u87 87),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1299,(R Z5199 u87 87),Z1299,Z1299⟩,⟨Z2225,(R Z5854 u124 124),Z2225,Z2225⟩,⟨(R u121 Z2938 121),(R Z6913 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4356 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1566,Z5328,Z1566,Z1566⟩,⟨(R u103 Z2438 103),Z6176,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3341,(R Z7182 u77 77),Z3341,Z3341⟩⟩,⟨⟨Z882,Z4630,Z882,Z882⟩,⟨(R u4 Z1836 4),(R Z5481 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2647,Z6414,Z2647,Z2647⟩,⟨Z3599,(R Z7323 u77 77),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3860,Z7641,(R u4 Z157 4)⟩,⟨Z1125,(R Z5098 u91 91),Z1125,Z1125⟩,⟨(R u103 Z2059 103),(R Z5702 u124 124),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2806,Z6678,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z379 68),(R Z4250 u87 87),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1340 u94 94),(R Z5227 u87 87),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2248,Z5978,Z2248,Z2248⟩,⟨(R u57 Z3012 57),Z6937,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R u78 (R Z703 u77 77) 78) u94 94),Z4401,(R (R u78 (R Z703 u77 77) 78) u94 94),(R (R u78 (R Z703 u77 77) 78) u94 94)⟩,⟨(R u96 Z1649 96),Z5383,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2484,(R Z6246 u77 77),Z2484,Z2484⟩,⟨Z3418,Z7200,Z3418,Z3418⟩⟩,⟨⟨Z922,Z4658,Z922,Z922⟩,⟨(R u53 Z1879 53),(R Z5502 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2675,Z6482,Z2675,Z2675⟩,⟨Z3692,(R (R Z7388 u46 46) u77 77),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3739,Z7454,(R u1 Z15 1)⟩,⟨(R u4 Z986 4),Z4694,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1949 u46 46),Z5561,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2717 u124 124),(R Z6545 u94 94),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u1 Z182 1),Z3970,Z7702,(R u1 Z182 1)⟩,⟨Z1205,Z5159,Z1205,Z1205⟩,⟨(R u121 Z2126 121),Z5813,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 Z2893 128),(R Z6783 u94 94),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u15 Z506 15),Z4298,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R Z1417 u32 32),(R Z5286 u87 87),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R Z2321 u61 61),Z6058,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),Z7004,(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z724 15),Z4499,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1744,(R Z5409 u124 124),Z1744,Z1744⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6322,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3505,Z7259,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3787,(R Z7502 u94 94),(R u65 Z32 65)⟩,⟨(R u53 Z1032 53),(R Z4727 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z2007 103),(R Z5581 u124 124),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2740 117),Z6581,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z269 78),Z4168,(R Z7808 u46 46),(R u78 Z269 78)⟩,⟨(R u57 Z1253 57),Z5178,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2198,(R Z5836 u124 124),Z2198,Z2198⟩,⟨(R u57 Z2926 57),Z6896,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4340 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1496 u77 77) u94 94),(R Z5309 u87 87),(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨(R u15 Z2405 15),(R Z6130 u94 94),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7079,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4609 u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u103 Z1803 103),(R Z5448 u91 91),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2606,Z6366,Z2606,Z2606⟩,⟨Z3577,(R (R Z7297 u77 77) u94 94),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3828,Z7586,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1099,Z5082,Z1099,Z1099⟩,⟨Z2030,Z5687,Z2030,Z2030⟩,⟨(R u53 Z2757 53),Z6653,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4218 u87 87),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1310 u58 58),(R Z5207 u87 87),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2233,(R Z5861 u124 124),Z2233,Z2233⟩,⟨(R u121 Z2942 121),(R Z6919 u77 77),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4366 u91 91),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u15 Z1570 15),Z5334,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R Z2450 u79 79),Z6210,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3355,(R Z7186 u77 77),Z3355,Z3355⟩⟩,⟨⟨Z892,Z4635,Z892,Z892⟩,⟨(R u68 Z1851 68),(R (R Z5485 u91 91) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2660,Z6430,Z2660,Z2660⟩,⟨Z3620,(R Z7344 u77 77),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3873,(R Z7646 u94 94),(R u68 Z162 68)⟩,⟨Z1130,Z5106,Z1130,Z1130⟩,⟨(R u103 Z2065 103),Z5790,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u53 Z2817 53),(R Z6690 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4258,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1346,(R Z5231 u87 87),Z1346,Z1346⟩,⟨(R u42 Z2256 42),(R Z5990 u94 94),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u121 Z3036 121),Z6941,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z708 15),Z4407,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5389,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u128 Z2488 128),(R Z6262 u77 77),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3427,Z7218,Z3427,Z3427⟩⟩,⟨⟨Z935,(R Z4663 u124 124),Z935,Z935⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5523,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2680,Z6501,Z2680,Z2680⟩,⟨Z3710,(R Z7401 u94 94),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,Z7458,(R u65 Z20 65)⟩,⟨(R u68 Z999 68),Z4706,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1961,Z5566,Z1961,Z1961⟩,⟨(R u53 Z2724 53),(R Z6550 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4129 u91 91),(R Z7738 u94 94),(R u65 Z208 65)⟩,⟨(R u96 Z1222 96),Z5164,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u42 Z2140 42),Z5819,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z2898,Z6801,Z2898,Z2898⟩⟩,⟨⟨Z523,Z4310,Z523,Z523⟩,⟨(R u96 Z1432 96),(R Z5291 u87 87),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2344 u77 77),Z6074,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7023 u46 46),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z731 15),Z4509,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1763 u106 106),(R Z5416 u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6332,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3536,Z7263,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3794,Z7510,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5059 u87 87),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 Z2012 103),Z5673,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2744 117),Z6592,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u15 Z289 15),Z4175,(R Z7843 u46 46),(R u15 Z289 15)⟩,⟨(R u121 Z1270 121),Z5183,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2213,Z5842,Z2213,Z2213⟩,⟨(R u121 Z2930 121),Z6904,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4346 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1505,(R Z5318 u91 91),Z1505,Z1505⟩,⟨Z2413,Z6150,Z2413,Z2413⟩,⟨Z3317,(R Z7132 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z845 65),Z4617,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,(R Z5453 u91 91),Z1818,Z1818⟩,⟨Z2610,Z6382,Z2610,Z2610⟩,⟨Z3585,(R Z7302 u77 77),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3835,(R (R Z7593 u46 46) u94 94),(R u4 Z143 4)⟩,⟨Z1105,Z5087,Z1105,Z1105⟩,⟨Z2046,Z5692,Z2046,Z2046⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z6660 u46 46),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4228 u87 87),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1328,(R (R Z5214 u87 87) u91 91),Z1328,Z1328⟩,⟨Z2237,(R Z5870 u124 124),Z2237,Z2237⟩,⟨(R u121 Z2981 121),(R Z6925 u77 77),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4385,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 Z1583 96),Z5339,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2463,(R Z6217 u46 46),Z2463,Z2463⟩,⟨Z3375,(R Z7192 u94 94),Z3375,Z3375⟩⟩,⟨⟨Z905,Z4645,Z905,Z905⟩,⟨(R u68 Z1859 68),(R Z5490 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2665,Z6450,Z2665,Z2665⟩,⟨Z3644,(R (R Z7357 u77 77) u94 94),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3877,(R Z7650 u94 94),(R u68 Z166 68)⟩,⟨Z1141,Z5110,Z1141,Z1141⟩,⟨Z2072,Z5796,Z2072,Z2072⟩,⟨(R u117 Z2834 117),Z6717,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4278,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1353,(R Z5250 u87 87),Z1353,Z1353⟩,⟨Z2275,Z6010,Z2275,Z2275⟩,⟨Z3060,(R Z6949 u94 94),Z3060,Z3060⟩⟩,⟨⟨(R u15 Z712 15),Z4417,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u65 Z1692 65),(R Z5394 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2493,(R Z6276 u77 77),Z2493,Z2493⟩,⟨Z3470,(R Z7228 u94 94),Z3470,Z3470⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),Z4674,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5527,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2690,Z6514,Z2690,Z2690⟩,⟨Z3718,(R Z7424 u94 94),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,Z7476,(R u65 Z24 65)⟩,⟨(R u68 Z1008 68),(R Z4710 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1968,Z5571,Z1968,Z1968⟩,⟨(R u53 Z2729 53),(R Z6557 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z228,Z4135,(R Z7760 u94 94),Z228⟩,⟨(R Z1231 u87 87),Z5168,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),Z5824,(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨(R u128 Z2902 128),Z6820,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4316 u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1453,(R (R Z5295 u87 87) u124 124),Z1453,Z1453⟩,⟨Z2376,(R Z6086 u46 46),Z2376,Z2376⟩,⟨(R u128 Z3243 128),Z7029,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4590,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1779,(R Z5425 u91 91),Z1779,Z1779⟩,⟨(R Z2581 u58 58),Z6338,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3543,Z7280,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3800,(R Z7522 u94 94),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1076,(R Z5067 u87 87),Z1076,Z1076⟩,⟨(R u103 Z2021 103),(R Z5677 u124 124),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2749 117),Z6610,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z334,Z4186,Z334,Z334⟩,⟨Z1288,Z5189,Z1288,Z1288⟩,⟨Z2220,(R Z5847 u124 124),Z2220,Z2220⟩,⟨(R u121 Z2934 121),Z6909,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4352 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5322 u91 91),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2428,Z6162,Z2428,Z2428⟩,⟨Z3325,(R Z7177 u77 77),Z3325,Z3325⟩⟩,⟨⟨Z859,Z4622,Z859,Z859⟩,⟨(R u4 Z1828 4),(R Z5476 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2634,Z6402,Z2634,Z2634⟩,⟨Z3593,(R (R Z7310 u77 77) u94 94),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3841,(R Z7619 u46 46),(R u4 Z153 4)⟩,⟨Z1118,(R Z5094 u91 91),Z1118,Z1118⟩,⟨(R Z2053 u39 39),Z5697,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2783 117),(R Z6673 u46 46),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4238 u87 87),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1336 u94 94),(R (R (R Z5219 u87 87) u91 91) u124 124),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2241,Z5962,Z2241,Z2241⟩,⟨(R u57 Z3002 57),(R Z6929 u77 77),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R u78 (R Z699 u77 77) 78) u94 94),Z4396,(R (R u78 (R Z699 u77 77) 78) u94 94),(R (R u78 (R Z699 u77 77) 78) u94 94)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5359,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6226,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3412,Z7196,Z3412,Z3412⟩⟩,⟨⟨Z914,Z4650,Z914,Z914⟩,⟨(R u68 Z1864 68),(R Z5495 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2669,Z6462,Z2669,Z2669⟩,⟨Z3675,(R (R Z7366 u46 46) u77 77),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3881,Z7673,(R u68 Z170 68)⟩,⟨Z1153,Z5130,Z1153,Z1153⟩,⟨(R u57 (R u42 Z2089 42) 57),Z5801,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6728,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z440,Z4284,Z440,Z440⟩,⟨Z1366,(R Z5257 u87 87),Z1366,Z1366⟩,⟨(R (R Z2292 u106 106) u124 124),Z6022,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R (R Z3075 u58 58) u64 64),Z6973,(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u15 Z716 15),Z4478,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1712,Z5399,Z1712,Z1712⟩,⟨(R u128 Z2497 128),Z6294,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3488,Z7235,Z3488,Z3488⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),Z4679,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u117 Z1917 117),Z5551,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2695,Z6526,Z2695,Z2695⟩,⟨Z3727,(R Z7430 u46 46),Z3727,Z3727⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33333 ok33333)
