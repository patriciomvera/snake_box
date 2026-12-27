import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s36906 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457393) (lf 999902481302142996) (lf 90117)) (node (lf 11476967587) (lf 1035923578652311596) (lf 882809992380973104) (lf 11476967587)) (node (lf 14564270277) (lf 139646433460300) (lf 14564270277) (lf 14564270277)) (node (lf 7449927727) (lf 1022435875957178438) (lf 7449927727) (lf 7449927727))) (node (node (lf 1646737) (lf 95666571755566) (lf 1153022669743390742) (lf 1646737)) (node (lf 3959808043) (lf 139646433460268) (lf 891820491110137924) (lf 3959808043)) (node (lf 7583965257) (lf 1022425976460066828) (lf 7583965257) (lf 7583965257)) (node (lf 8389566517) (lf 6789122472035066576908) (lf 8389566517) (lf 8389566517))) (node (node (lf 7674638256168252850316) (lf 139646432886789) (lf 1153011675298037792) (lf 7674638256168252850316)) (node (lf 3557187603) (lf 837768495059386420) (lf 3557187603) (lf 3557187603)) (node (lf 6376087631) (lf 124807187480602) (lf 6376087631) (lf 6376087631)) (node (lf 3293453) (lf 1153002877996924942) (lf 3293453) (lf 3293453))) (node (node (lf 50031738707979) (lf 113258624155726) (lf 1153022670682914852) (lf 50031738707979)) (node (lf 12685107381) (lf 1035953265466703926) (lf 12685107381) (lf 12685107381)) (node (lf 13282128667113555558440) (lf 140754334040102) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3424579) (lf 1153043559927758862) (lf 3424579) (lf 3424579)))) (node (node (node (lf 1204359) (lf 3441021) (lf 8560262109091584475156) (lf 1204359)) (node (lf 1026913085091496068) (lf 117653515976748) (lf 1153035865627951152) (lf 1026913085091496068)) (node (lf 13893197963) (lf 1144027563506499662) (lf 13893197963) (lf 13893197963)) (node (lf 62129722695729) (lf 1130525566756962392) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11476787339) (lf 1080959575597105159) (lf 8560172038198548529174) (lf 11476787339)) (node (lf 11068532859376786292748) (lf 95665833558062) (lf 1153035867104346182) (lf 11068532859376786292748)) (node (lf 1761491) (lf 1022418280012775438) (lf 1761491) (lf 1761491)) (node (lf 140753059381432) (lf 8560036924712169029644) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 7748434236364146507923) (lf 1035930177937129530) (lf 846777895753285664) (lf 7748434236364146507923)) (node (lf 11363716797751741530148) (lf 8855401024664405458996) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6376005665) (lf 124807187529760) (lf 6376005665) (lf 6376005665)) (node (lf 3277079) (lf 6125039686479826386958) (lf 3277079) (lf 3277079))) (node (node (lf 1269909) (lf 117656804884566) (lf 1153035864822644772) (lf 1269909)) (node (lf 13624713411) (lf 102262903504954) (lf 13624713411) (lf 13624713411)) (node (lf 16175145129) (lf 140752723509296) (lf 16175145129) (lf 16175145129)) (node (lf 3359055) (lf 855768601528057876) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1220741) (lf 98964972404780) (lf 7231844335302459260950) (lf 1220741)) (node (lf 8486285992611741450374) (lf 6040420396) (lf 8191237175415384080440) (lf 8486285992611741450374)) (node (lf 52232104501263) (lf 125352647884890) (lf 52232104501263) (lf 52232104501263)) (node (lf 141303419347153) (lf 1152999579327774732) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 9961593089371192508422) (lf 98965106933812) (lf 855774099488931866) (lf 9961593089371192508422)) (node (lf 105015240155279) (lf 1144009971320061998) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232641372183) (lf 138001326964756) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720444884832141406) (lf 104466222252044) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 10256777027746147745798) (lf 113258757996620) (lf 7674728328156437577760) (lf 10256777027746147745798)) (node (lf 31339772698647) (lf 927843783054671926) (lf 31339772698647) (lf 31339772698647)) (node (lf 64328208785445) (lf 140752723378208) (lf 64328208785445) (lf 64328208785445)) (node (lf 3391789) (lf 7674593210272011567118) (lf 3391789) (lf 3391789))) (node (node (lf 10805797007) (lf 1035953267681312868) (lf 104466222465062) (lf 10805797007)) (node (lf 98530627489893313900199942) (lf 102262903619642) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941707) (lf 138001864163396) (lf 1941707) (lf 1941707)) (node (lf 3391835) (lf 1153009475469443092) (lf 3391835) (lf 3391835)))) (node (node (node (lf 598033) (lf 125353251864620) (lf 855775198732140566) (lf 598033)) (node (lf 11879653543) (lf 117656066375724) (lf 1044942878306795588) (lf 11879653543)) (node (lf 131405532684431) (lf 124805710831654) (lf 131405532684431) (lf 131405532684431)) (node (lf 958515) (lf 5903633720499123699724) (lf 958515) (lf 958515))) (node (node (lf 2214731789) (lf 113258623778870) (lf 1044939577490210842) (lf 2214731789)) (node (lf 3288703017) (lf 1026916380874407982) (lf 3288703017) (lf 3288703017)) (node (lf 5973401625) (lf 1022408384944848918) (lf 5973401625) (lf 5973401625)) (node (lf 3293443) (lf 8191291194421656813580) (lf 3293443) (lf 3293443))) (node (node (lf 3825475609) (lf 8926494796) (lf 855775199671664676) (lf 3825475609)) (node (lf 32439015923739) (lf 113255738097718) (lf 32439015923739) (lf 32439015923739)) (node (lf 108203214782563297027211302) (lf 1022413883576811558) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522871) (lf 882808890587643918) (lf 3522871) (lf 3522871))) (node (node (lf 14966841495) (lf 131950321827952) (lf 1153049059096592422) (lf 14966841495)) (node (lf 1646665) (lf 117653784674380) (lf 1646665) (lf 1646665)) (node (lf 7584194605) (lf 124809469476958) (lf 7584194605) (lf 7584194605)) (node (lf 3408231) (lf 7231916391796985692180) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548871) (lf 3359091) (lf 891817189756682260) (lf 548871)) (node (lf 12013887651) (lf 98959670804524) (lf 999903582692818992) (lf 12013887651)) (node (lf 15638143177) (lf 963883578277150798) (lf 15638143177) (lf 15638143177)) (node (lf 16175194343) (lf 140752723689542) (lf 16175194343) (lf 16175194343))) (node (node (lf 7379454317793767374980) (lf 927837189676056622) (lf 972880883672088598) (lf 7379454317793767374980)) (node (lf 11745452195) (lf 810743596478529582) (lf 936857586895552582) (lf 11745452195)) (node (lf 132505178595473) (lf 1022439170599796748) (lf 132505178595473) (lf 132505178595473)) (node (lf 8523800631) (lf 7969714092754625363980) (lf 8523800631) (lf 8523800631))) (node (node (lf 3422724115) (lf 102259682131973) (lf 7305658338692754096160) (lf 3422724115)) (node (lf 3959840803) (lf 98962086920244) (lf 3959840803) (lf 3959840803)) (node (lf 8523604047) (lf 1022431474957811738) (lf 8523604047) (lf 8523604047)) (node (lf 3244303) (lf 6493929531958414721038) (lf 3244303) (lf 3244303))) (node (node (lf 1269907) (lf 117656670388310) (lf 140750106165284) (lf 1269907)) (node (lf 17114325179) (lf 1080990361923141686) (lf 17114325179) (lf 17114325179)) (node (lf 15638257893) (lf 138001327194160) (lf 15638257893) (lf 15638257893)) (node (lf 3260741) (lf 6124994653782087483412) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335435) (lf 3359103) (lf 1153049057888632852) (lf 1335435)) (node (lf 1368103) (lf 131948911968300) (lf 1153043562209460272) (lf 1368103)) (node (lf 44535388872717) (lf 117656066408534) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510795824) (lf 1130531064717836382) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7453250302387237781643) (lf 95665833492487) (lf 1153035863883120662) (lf 7453250302387237781643)) (node (lf 26941189349415) (lf 837765194242801710) (lf 8191327260602071187536) (lf 26941189349415)) (node (lf 14430134419) (lf 936826794463068174) (lf 14430134419) (lf 14430134419)) (node (lf 1007707) (lf 7231916387398939181068) (lf 1007707) (lf 1007707))) (node (node (lf 10182836929063844724740) (lf 1080966174210916410) (lf 8560118000500578123808) (lf 10182836929063844724740)) (node (lf 101716973740181) (lf 1035926877187555380) (lf 101716973740181) (lf 101716973740181)) (node (lf 193520355377184) (lf 1022424878290599968) (lf 193520355377184) (lf 193520355377184)) (node (lf 3195163) (lf 7231844330904412749838) (lf 3195163) (lf 3195163))) (node (node (lf 10805747853) (lf 125353386082394) (lf 1153049058962374692) (lf 10805747853)) (node (lf 1613893) (lf 8486430117691059191866) (lf 1613893) (lf 1613893)) (node (lf 893003) (lf 1022424879901212728) (lf 893003) (lf 893003)) (node (lf 3490127) (lf 8559982885914686996500) (lf 3490127) (lf 3490127)))) (node (node (node (lf 122887) (lf 102263641554988) (lf 8191075027137100775446) (lf 122887)) (node (lf 1384489) (lf 8322121772) (lf 8560226100085774745656) (lf 1384489)) (node (lf 100949364644899552838074382) (lf 131949717749850) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 141303419314353) (lf 6051198665889813790732) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 13892722831) (lf 1035926879268028468) (lf 7969786158045244817434) (lf 13892722831)) (node (lf 105015105904783) (lf 927837189072076846) (lf 105015105904783) (lf 105015105904783)) (node (lf 122610110881991) (lf 1022425976996937748) (lf 122610110881991) (lf 122610110881991)) (node (lf 141304358887615) (lf 140750105968652) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 118207768879251) (lf 117656804573260) (lf 7969885240535582031904) (lf 118207768879251)) (node (lf 93696104703966975552176150) (lf 1080966172666970166) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 130307766132933) (lf 1022418281489170468) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359023) (lf 7231916388498450808846) (lf 3359023) (lf 3359023))) (node (node (lf 12819112087) (lf 125353386279012) (lf 882809991709884454) (lf 12819112087)) (node (lf 118211393167559) (lf 8855473085556978401338) (lf 118211393167559) (lf 118211393167559)) (node (lf 1958091) (lf 138003206340696) (lf 1958091) (lf 1958091)) (node (lf 3539291) (lf 7231862348601457147924) (lf 3539291) (lf 3539291)))) (node (node (node (lf 79791760605869320014184452) (lf 131950321729580) (lf 6789194535126662774806) (lf 79791760605869320014184452)) (node (lf 12416524453) (lf 131948912263212) (lf 999907981544636486) (lf 12416524453)) (node (lf 8781650092566125297806) (lf 1022401787203895308) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 811091) (lf 855766401967898636) (lf 811091) (lf 811091))) (node (node (lf 5436088337) (lf 8926216246) (lf 1153035864151556122) (lf 5436088337)) (node (lf 132503030849705) (lf 1080959576402952238) (lf 132503030849705) (lf 132503030849705)) (node (lf 14564384969) (lf 138001326981142) (lf 14564384969) (lf 14564384969)) (node (lf 3547567) (lf 1153040261258608652) (lf 3547567) (lf 3547567))) (node (node (lf 10805780631) (lf 139646903238732) (lf 1153012775078117412) (lf 10805780631)) (node (lf 105016045559987) (lf 1144027563506122806) (lf 105016045559987) (lf 105016045559987)) (node (lf 1071984270166999238) (lf 138001461329958) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3359035) (lf 1044938477173276686) (lf 3359035) (lf 3359035))) (node (node (lf 999903581619568790) (lf 1144046255204073479) (lf 7674674293757002055728) (lf 999903581619568790)) (node (lf 7047028807) (lf 117656066375756) (lf 7047028807) (lf 7047028807)) (node (lf 8389501005) (lf 17181925566) (lf 8389501005) (lf 8389501005)) (node (lf 3211625) (lf 8191147083631627206676) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 286739) (lf 3539315) (lf 7969876226739257507860) (lf 286739)) (node (lf 55528894341157) (lf 963869282075574316) (lf 7969876242132420296752) (lf 55528894341157)) (node (lf 5167996995) (lf 113258019897422) (lf 5167996995) (lf 5167996995)) (node (lf 17114718439) (lf 999913473130086480) (lf 17114718439) (lf 17114718439))) (node (node (lf 2885787659) (lf 963865986829303854) (lf 882809990636142614) (lf 2885787659)) (node (lf 12550758539) (lf 9371756733043346669614) (lf 140751985426520) (lf 12550758539)) (node (lf 131955422773392) (lf 140754333827084) (lf 131955422773392) (lf 131955422773392)) (node (lf 17248887001) (lf 855774098549407756) (lf 17248887001) (lf 17248887001))) (node (node (lf 10403094675) (lf 927843786880041018) (lf 6789194540624220913696) (lf 10403094675)) (node (lf 12148170899) (lf 1144013269854945332) (lf 12148170899) (lf 12148170899)) (node (lf 69825364418639) (lf 1044959918455324698) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195157) (lf 7674521152677973508110) (lf 3195157) (lf 3195157))) (node (node (lf 12550627467) (lf 1035945571099918422) (lf 1044939578161299492) (lf 12550627467)) (node (lf 21475295280) (lf 1144046255204073526) (lf 21475295280) (lf 21475295280)) (node (lf 15638257865) (lf 1022425978875985968) (lf 15638257865) (lf 15638257865)) (node (lf 3211591) (lf 855766402504769556) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597603) (lf 3473791) (lf 6789095455934860443670) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 963872580610506796) (lf 999902483718062136) (lf 88858040197222780681601030)) (node (lf 12249124496039062568972) (lf 9371972927815693402198) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507192074449) (lf 140754334580840) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9887797105876965343236) (lf 98964972421172) (lf 8560289131788860375062) (lf 9887797105876965343236)) (node (lf 11142328842871013457958) (lf 837765196524503086) (lf 1153043564893814872) (lf 11142328842871013457958)) (node (lf 1777861) (lf 140752723230734) (lf 1777861) (lf 1777861)) (node (lf 1711436586065756268) (lf 8560081960708442816524) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1220755) (lf 102263642095674) (lf 972880884343177248) (lf 1220755)) (node (lf 103916265447573) (lf 8855464075059188760628) (lf 103916265447573) (lf 103916265447573)) (node (lf 1876195) (lf 1022431475360464928) (lf 1876195) (lf 1876195)) (node (lf 3195173) (lf 1153009475066789902) (lf 3195173) (lf 3195173))) (node (node (lf 1319053) (lf 131950455947354) (lf 7674638259462424887334) (lf 1319053)) (node (lf 11953940561512800755716) (lf 963872580879171642) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 909355) (lf 1022439173552586808) (lf 909355) (lf 909355)) (node (lf 3260753) (lf 6493974571253223391252) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1171591) (lf 113258623778860) (lf 846766899965755414) (lf 1171591)) (node (lf 7046766631) (lf 1026933971449659436) (lf 108864403374150) (lf 7046766631)) (node (lf 122609573945543) (lf 9371981942711529554020) (lf 122609573945543) (lf 122609573945543)) (node (lf 9445818464107210014896) (lf 855765302456254476) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 113811198697611) (lf 98964972994612) (lf 7674674281662374150170) (lf 113811198697611)) (node (lf 8781442908838841073806) (lf 8486466139891008454702) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609976533143) (lf 1022439171136667668) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153061709118423230) (lf 999903580276899852) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1253401) (lf 125351037075463) (lf 8560226086891635212320) (lf 1253401)) (node (lf 31339772813353) (lf 117653516156982) (lf 31339772813353) (lf 31339772813353)) (node (lf 1062977070778040484) (lf 1022425978070679588) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3375413) (lf 8191147080333092323342) (lf 3375413) (lf 3375413))) (node (node (lf 14966841505) (lf 1144039658738401380) (lf 140750240399398) (lf 14966841505)) (node (lf 127007486173379) (lf 9372026955618059157562) (lf 127007486173379) (lf 127007486173379)) (node (lf 2056395) (lf 17181728956) (lf 2056395) (lf 2056395)) (node (lf 3440993) (lf 1153011674492731412) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1384583) (lf 8926494764) (lf 7674638250666331865110) (lf 1384583)) (node (lf 15637881001) (lf 1080989262411497516) (lf 1044949475376562256) (lf 15637881001)) (node (lf 5436465229) (lf 1022408384273760268) (lf 5436465229) (lf 5436465229)) (node (lf 2056419) (lf 8559964867118130970636) (lf 2056419) (lf 2056419))) (node (node (lf 11879456911) (lf 126452897726518) (lf 1153049058291286042) (lf 11879456911)) (node (lf 1080961229026295952) (lf 927840484519755828) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 52232909840411) (lf 1130517865746268182) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 5903624714399380570126) (lf 3227913) (lf 3227913))) (node (node (lf 12416393365) (lf 113255738097669) (lf 7969786163542802956324) (lf 12416393365)) (node (lf 105015911276715) (lf 1080981565829988406) (lf 105015911276715) (lf 105015911276715)) (node (lf 1071983720075411622) (lf 936839988602601510) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3506491) (lf 1153029266276384782) (lf 3506491) (lf 3506491))) (node (node (lf 1318945) (lf 810743593928343596) (lf 104466222546992) (lf 1318945)) (node (lf 5973352521) (lf 8322236492) (lf 5973352521) (lf 5973352521)) (node (lf 16108069092) (lf 1022435875822960708) (lf 16108069092) (lf 16108069092)) (node (lf 3359083) (lf 7231952420594004721684) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 7969930269934786052116) (lf 1204357)) (node (lf 88255274414894044227608580) (lf 98964368425004) (lf 1153030368069730352) (lf 88255274414894044227608580)) (node (lf 5302214667) (lf 9371972923417646891086) (lf 5302214667) (lf 5302214667)) (node (lf 17114718383) (lf 1130531063778312272) (lf 17114718383) (lf 17114718383))) (node (node (lf 9597722763) (lf 1026916381612605486) (lf 1044939577221775382) (lf 9597722763)) (node (lf 26941055082509) (lf 95663551856686) (lf 7969930296323065118788) (lf 26941055082509)) (node (lf 6107619411) (lf 1022407284896333838) (lf 6107619411) (lf 6107619411)) (node (lf 17181769944) (lf 8560027917512914272268) (lf 17181769944) (lf 17181769944))) (node (node (lf 12013723795) (lf 1026922978548154426) (lf 7674638256163890004000) (lf 12013723795)) (node (lf 1482805) (lf 927840487606960180) (lf 1482805) (lf 1482805)) (node (lf 17114587343) (lf 1022408385615937568) (lf 17114587343) (lf 17114587343)) (node (lf 3326229) (lf 5903651735997144842254) (lf 3326229) (lf 3326229))) (node (node (lf 12684894363) (lf 1080981567373705302) (lf 7969885242734605287460) (lf 12684894363)) (node (lf 1597507) (lf 102260621803578) (lf 1597507) (lf 1597507)) (node (lf 132506789388457) (lf 1022439173015715888) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391821) (lf 8559964871516177481748) (lf 3391821) (lf 3391821)))) (node (node (node (lf 172037) (lf 131950455947269) (lf 1153006177068728342) (lf 172037)) (node (lf 127004935774371) (lf 102262903357484) (lf 999903583229689912) (lf 127004935774371)) (node (lf 52232238784583) (lf 9372026971011221946454) (lf 52232238784583) (lf 52232238784583)) (node (lf 132507191877809) (lf 6493893502061884063756) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 79174300680324) (lf 98964972601396) (lf 6789122479731647971354) (lf 79174300680324)) (node (lf 105015240155307) (lf 95663552036910) (lf 105015240155307) (lf 105015240155307)) (node (lf 1761367) (lf 1022408384810631188) (lf 1761367) (lf 1761367)) (node (lf 1711436586065756268) (lf 7674674273965792755724) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1482901) (lf 1144016568994218042) (lf 936853186835775520) (lf 1482901)) (node (lf 846777897163571348) (lf 9371981916323250487348) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1876069) (lf 1022439171941974048) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 8560027918612425900046) (lf 3162407) (lf 3162407))) (node (node (lf 1548437) (lf 9060712538) (lf 855785095410679846) (lf 1548437)) (node (lf 1026930679425286276) (lf 9371909862027747311674) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 109412288176133264657432618) (lf 140754334187576) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3211609) (lf 7231844334202947633172) (lf 3211609) (lf 3211609)))) (node (node (node (lf 139271) (lf 117656804573228) (lf 8191093041535610290198) (lf 139271)) (node (lf 3825606697) (lf 117653784674348) (lf 127556101046376) (lf 3825606697)) (node (lf 122609439695047) (lf 1080990362728530022) (lf 122609439695047) (lf 122609439695047)) (node (lf 9445818463007429755056) (lf 7969660049559096819724) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1140973581) (lf 102263507337270) (lf 936852086921494554) (lf 1140973581)) (node (lf 1450033) (lf 1035923578652672046) (lf 1450033) (lf 1450033)) (node (lf 999917878962077846) (lf 140754333892628) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 17249059056) (lf 7674737324360576057356) (lf 17249059056) (lf 17249059056))) (node (node (lf 5972893719) (lf 131950321729612) (lf 8560289137286418513952) (lf 5972893719)) (node (lf 12416622761) (lf 131948912148534) (lf 12416622761) (lf 12416622761)) (node (lf 1892455) (lf 1130525563267301412) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 7231952417295469838350) (lf 3359031) (lf 3359031))) (node (node (lf 14966546575) (lf 126452897906790) (lf 1153030367398641702) (lf 14966546575)) (node (lf 8486430125394151096454) (lf 1026933971449659468) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941613) (lf 114361960783952) (lf 1941613) (lf 1941613)) (node (lf 3539297) (lf 1153012774004375572) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1384581) (lf 139646432804871) (lf 1153018271696814102) (lf 1384581)) (node (lf 3020251171) (lf 126452159529004) (lf 140751985410136) (lf 3020251171)) (node (lf 5436448841) (lf 124807187365900) (lf 5436448841) (lf 5436448841)) (node (lf 1859763) (lf 6789095450437302304780) (lf 1859763) (lf 1859763))) (node (node (lf 14026940557) (lf 8321941509) (lf 846766900636844064) (lf 14026940557)) (node (lf 1466419) (lf 98964368441396) (lf 1466419) (lf 1466419)) (node (lf 12765696388194831515674) (lf 1044959918186889238) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178765) (lf 7231790287708884205582) (lf 3178765) (lf 3178765))) (node (node (lf 14564139161) (lf 1026933973798649934) (lf 855785095276462116) (lf 14564139161)) (node (lf 9224227824150620029082) (lf 126450683035702) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 57731273498665) (lf 1022439172344627238) (lf 57731273498665) (lf 57731273498665)) (node (lf 3408193) (lf 8560226076996030562318) (lf 3408193) (lf 3408193))) (node (node (lf 1319057) (lf 927837185984806956) (lf 972880885416919088) (lf 1319057)) (node (lf 14027399367) (lf 1144039658134208588) (lf 14027399367) (lf 14027399367)) (node (lf 7584211023) (lf 140752723673156) (lf 7584211023) (lf 7584211023)) (node (lf 3285391) (lf 104466222317588) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 90119) (lf 3482023) (lf 1044938477575929876) (lf 90119)) (node (lf 12013838499) (lf 1080959575597105196) (lf 891817191635730480) (lf 12013838499)) (node (lf 15638012101) (lf 963883575995449422) (lf 15638012101) (lf 15638012101)) (node (lf 8523735119) (lf 1022439174492110918) (lf 8523735119) (lf 8523735119))) (node (node (lf 1384601) (lf 837765197128482862) (lf 104466222333974) (lf 1384601)) (node (lf 3154468875) (lf 810743594062610478) (lf 936856487383924804) (lf 3154468875)) (node (lf 7583965201) (lf 1022431474018287628) (lf 7583965201) (lf 7583965201)) (node (lf 7852564533) (lf 846764700271378444) (lf 7852564533) (lf 7852564533))) (node (node (lf 1204243) (lf 139646903238710) (lf 6494001599448057430048) (lf 1204243)) (node (lf 3959873587) (lf 9371783757939645825076) (lf 3959873587) (lf 3959873587)) (node (lf 8523604059) (lf 138001327013914) (lf 8523604059) (lf 8523604059)) (node (lf 3326221) (lf 5682272792713718054926) (lf 3326221) (lf 3326221))) (node (node (lf 1270046982567772170) (lf 113258758373454) (lf 104466222448676) (lf 1270046982567772170)) (node (lf 12685099188) (lf 1080989262411497526) (lf 12685099188) (lf 12685099188)) (node (lf 13282160193960348811304) (lf 1022418282294476848) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3178821) (lf 1153049057485979662) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335431) (lf 3473789) (lf 1153040261795479572) (lf 1335431)) (node (lf 8412526037914533249156) (lf 6040240172) (lf 8191327243009885143088) (lf 8412526037914533249156)) (node (lf 113263322349706) (lf 1026938369496268886) (lf 113263322349706) (lf 113263322349706)) (node (lf 62129454063665) (lf 1044959922616074328) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13624270987) (lf 1080959577141149742) (lf 8191246163922941165590) (lf 13624270987)) (node (lf 11068532857727317475340) (lf 1144009971319881774) (lf 8191327255104513048646) (lf 11068532857727317475340)) (node (lf 1728707) (lf 124807187382286) (lf 1728707) (lf 1728707)) (node (lf 2056315) (lf 6789194529629104635916) (lf 2056315) (lf 2056315))) (node (node (lf 1220629) (lf 1080966172666970117) (lf 855785095008026656) (lf 1220629)) (node (lf 11363716797751741530132) (lf 963869284625989684) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 5973352481) (lf 138001327063072) (lf 5973352481) (lf 5973352481)) (node (lf 3293463) (lf 6493974567954688507918) (lf 3293463) (lf 3293463))) (node (node (lf 12684845197) (lf 1144031962022789206) (lf 8560262117887677497380) (lf 12684845197)) (node (lf 13624729795) (lf 1144016568389828666) (lf 13624729795) (lf 13624729795)) (node (lf 8855486620552901755048) (lf 140754334122032) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3408207) (lf 7231817312605183361044) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1351813) (lf 8925921324) (lf 7305631311597431685142) (lf 1351813)) (node (lf 1035920284480454790) (lf 125351037075500) (lf 8560172056890246201400) (lf 1035920284480454790)) (node (lf 100949364644900102929465414) (lf 1144039658134208602) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 141303419347121) (lf 5534689831825006821388) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 81605370723237347941498886) (lf 1026919680013271092) (lf 8560036932408750424090) (lf 81605370723237347941498886)) (node (lf 131403519221903) (lf 7896134300734210031662) (lf 131403519221903) (lf 131403519221903)) (node (lf 103367511432038939215151174) (lf 124807321649172) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1720444884832075870) (lf 936852085981970444) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 84023517546404981246148614) (lf 117653516156933) (lf 8560172043696106668064) (lf 84023517546404981246148614)) (node (lf 11437233557518980268054) (lf 963872580610506806) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 107598678076773038304280644) (lf 140754333990944) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440941) (lf 1153012773601722382) (lf 3440941) (lf 3440941))) (node (node (lf 12819112091) (lf 1080989263820882020) (lf 936852087726800934) (lf 12819112091)) (node (lf 98531217785703672605851654) (lf 1144016568389943354) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941675) (lf 124808529936464) (lf 1941675) (lf 1941675)) (node (lf 3440987) (lf 6493992585651732906004) (lf 3440987) (lf 3440987)))) (node (node (node (lf 335897) (lf 125351036813319) (lf 7305658333195195957270) (lf 335897)) (node (lf 12416524455) (lf 1144031961552699436) (lf 140750643232836) (lf 12416524455)) (node (lf 8781650092566125297862) (lf 1022395190134030348) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974947) (lf 6051207673089068548108) (lf 974947) (lf 974947))) (node (node (lf 3288473613) (lf 113258757996598) (lf 140750240301082) (lf 3288473613)) (node (lf 7583703085) (lf 9371972905825460846638) (lf 7583703085) (lf 7583703085)) (node (lf 1549287205854838808) (lf 1130494776001740822) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3416479) (lf 8560226075896518934540) (lf 3416479) (lf 3416479))) (node (node (lf 5972959257) (lf 8322121735) (lf 7305658340891777351716) (lf 5972959257)) (node (lf 1414197357163462698) (lf 1026933971449659446) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 131407277777095) (lf 1022418281623388198) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178809) (lf 936852086116188174) (lf 3178809) (lf 3178809))) (node (node (lf 14966841487) (lf 131949717749767) (lf 846777896827027504) (lf 14966841487)) (node (lf 4899528773) (lf 1026938369496236108) (lf 4899528773) (lf 4899528773)) (node (lf 8389501029) (lf 138003609010270) (lf 8389501029) (lf 8389501029)) (node (lf 3424615) (lf 7305703368091958116372) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 155659) (lf 3391859) (lf 936853186030469140) (lf 155659)) (node (lf 8338730055520019054755) (lf 837768490630152236) (lf 1044939578966605872) (lf 8338730055520019054755)) (node (lf 8560262142083443769540) (lf 9371909873022863589454) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 17114734831) (lf 140754334302278) (lf 17114734831) (lf 17114734831))) (node (node (lf 1138699) (lf 927837185984806919) (lf 999902481436360726) (lf 1138699)) (node (lf 12550791339) (lf 8412526041208705155118) (lf 140750777466950) (lf 12550791339)) (node (lf 131955422773448) (lf 1130525561656688652) (lf 131955422773448) (lf 131955422773448)) (node (lf 7986798679) (lf 8560009903114404757516) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570207763) (lf 102263507484730) (lf 7674593220167616217120) (lf 5570207763)) (node (lf 3959840787) (lf 1026919677798481972) (lf 3959840787) (lf 3959840787)) (node (lf 52232909938767) (lf 1022435873004388378) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260687) (lf 6789077437138304417806) (lf 3260687) (lf 3260687))) (node (node (lf 1269899) (lf 117656804606038) (lf 882809991575666724) (lf 1269899)) (node (lf 17114325167) (lf 126452159529014) (lf 17114325167) (lf 17114325167)) (node (lf 128108608659625) (lf 104465416609840) (lf 128108608659625) (lf 128108608659625)) (node (lf 3293509) (lf 6493929535256949604372) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597579) (lf 3383707) (lf 5903651740395191353366) (lf 1597579)) (node (lf 30239724216359) (lf 8321941548) (lf 1153049059767681072) (lf 30239724216359)) (node (lf 12249124497688531386436) (lf 1144031961552732246) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13577312605488242360368) (lf 140752723886174) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1155085) (lf 95666572329006) (lf 8191327228716233981974) (lf 1155085)) (node (lf 26941189349391) (lf 8412553062806469427246) (lf 1153040265822011472) (lf 26941189349391)) (node (lf 1777875) (lf 1022431474152505358) (lf 1777875) (lf 1777875)) (node (lf 1007675) (lf 7305703363693911605260) (lf 1007675) (lf 1007675))) (node (node (lf 1243022085866012676) (lf 102262903357445) (lf 1153022670414479392) (lf 1243022085866012676)) (node (lf 103915996995749) (lf 1080962874132348980) (lf 103915996995749) (lf 103915996995749)) (node (lf 193519952724000) (lf 1130511269347491872) (lf 193519952724000) (lf 193519952724000)) (node (lf 3244315) (lf 7674566188674247294990) (lf 3244315) (lf 3244315))) (node (node (lf 12684894357) (lf 126452763508826) (lf 6789194543922755797030) (lf 12684894357)) (node (lf 11953832472922519257092) (lf 8855364999165921312826) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 892971) (lf 1022425979412856888) (lf 892971) (lf 892971)) (node (lf 3178833) (lf 1153006176934510612) (lf 3178833) (lf 3178833)))) (node (node (node (lf 188423) (lf 8926101548) (lf 8560009908611962896406) (lf 188423)) (node (lf 2751782949) (lf 139646433067052) (lf 1153035866164822072) (lf 2751782949)) (node (lf 114912858300615) (lf 1144046255204073562) (lf 114912858300615) (lf 114912858300615)) (node (lf 132506789224625) (lf 6493920523659648335884) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 113811198713999) (lf 1035926879402246196) (lf 8191147086930162090010) (lf 113811198713999)) (node (lf 105015105872015) (lf 9371873826633658515502) (lf 105015105872015) (lf 105015105872015)) (node (lf 122610110881943) (lf 1022431474555158548) (lf 122610110881943) (lf 122610110881943)) (node (lf 141304358756543) (lf 882809989965053964) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14429659287) (lf 8926216268) (lf 8560181050895361425440) (lf 14429659287)) (node (lf 11437512780695877238806) (lf 102262903357494) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 130307766132901) (lf 124807187562532) (lf 130307766132901) (lf 130307766132901)) (node (lf 3408175) (lf 7305703364793423233038) (lf 3408175) (lf 3408175))) (node (node (lf 14966595735) (lf 1144039658134208517) (lf 891817190964641830) (lf 14966595735)) (node (lf 127007486189767) (lf 1035930177198932026) (lf 127007486189767) (lf 127007486189767)) (node (lf 1958059) (lf 124809469460574) (lf 1958059) (lf 1958059)) (node (lf 3318163) (lf 7305649324896429572116) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1106053) (lf 131948911886343) (lf 846773497035620374) (lf 1106053)) (node (lf 15637749925) (lf 8322236460) (lf 140750777450566) (lf 15637749925)) (node (lf 8781650092566125265038) (lf 1022405085738827788) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 811059) (lf 7231799293808627335180) (lf 811059) (lf 811059))) (node (node (lf 5436219409) (lf 9060433974) (lf 8560262112390119358490) (lf 5436219409)) (node (lf 132503030849681) (lf 9372026949020989390894) (lf 132503030849681) (lf 132503030849681)) (node (lf 14564384921) (lf 1022424877619511318) (lf 14564384921) (lf 14564384921)) (node (lf 3383707) (lf 1153043559793541132) (lf 3383707) (lf 3383707))) (node (node (lf 12416393367) (lf 139646433067015) (lf 6789194542823244169252) (lf 12416393367)) (node (lf 105016045559979) (lf 117653784674358) (lf 105016045559979) (lf 105016045559979)) (node (lf 1071984270166999206) (lf 1022424878693253158) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3391803) (lf 140750105985038) (lf 3391803) (lf 3391803))) (node (node (lf 999903581619568782) (lf 1144046255808168048) (lf 8191183127821809025072) (lf 999903581619568782)) (node (lf 5436416069) (lf 1144031961552699468) (lf 5436416069) (lf 5436416069)) (node (lf 8389500973) (lf 1022425980218163268) (lf 8389500973) (lf 8389500973)) (node (lf 3228009) (lf 8560081965106489327636) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 548883) (lf 3252619) (lf 1153029266679037972) (lf 548883)) (node (lf 88253503491431971867082756) (lf 98962086723628) (lf 8560172052492199690288) (lf 88253503491431971867082756)) (node (lf 6107537483) (lf 1144027563506221134) (lf 6107537483) (lf 6107537483)) (node (lf 16040911055) (lf 1022439175163199568) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033271307) (lf 95666437832750) (lf 891817189890899990) (lf 5033271307)) (node (lf 837765199679471754) (lf 837765192095285294) (lf 140752388079710) (lf 837765199679471754)) (node (lf 1080978823360086160) (lf 1022398488803180558) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 17248886969) (lf 7231862344203410636812) (lf 17248886969) (lf 17248886969))) (node (node (lf 12013707411) (lf 963872583899070522) (lf 846773497706709024) (lf 12013707411)) (node (lf 12550824099) (lf 927840485325258804) (lf 12550824099) (lf 12550824099)) (node (lf 140202699579599) (lf 140752723329050) (lf 140202699579599) (lf 140202699579599)) (node (lf 3227925) (lf 8191029986742780477454) (lf 3227925) (lf 3227925))) (node (node (lf 12550627475) (lf 1080981565829988357) (lf 140750240383012) (lf 12550627475)) (node (lf 21475295264) (lf 139646433460278) (lf 21475295264) (lf 21475295264)) (node (lf 15638257833) (lf 936845486160740400) (lf 15638257833) (lf 15638257833)) (node (lf 3260743) (lf 7231799298206673846292) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 855768601662275606) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 102260621656108) (lf 1044938479991849016) (lf 88859811084653856798556166)) (node (lf 12249124497688531337228) (lf 1035945570361720918) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 132507192074417) (lf 5534662810227242549260) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 81000834017446539126980612) (lf 98965106638900) (lf 1153043560464629782) (lf 81000834017446539126980612)) (node (lf 11142328842871013457934) (lf 9371783754641110941742) (lf 1153049062854688862) (lf 11142328842871013457934)) (node (lf 1777813) (lf 140754333843470) (lf 1777813) (lf 1777813)) (node (lf 1711436586065756268) (lf 1153018271025725452) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12147925139) (lf 1144016568389681157) (lf 999902482107449376) (lf 12147925139)) (node (lf 101716973625493) (lf 1026919679409291316) (lf 101716973625493) (lf 101716973625493)) (node (lf 1892579) (lf 1130517866417356832) (lf 1892579) (lf 1892579)) (node (lf 3227941) (lf 6493992582353198022670) (lf 3227941) (lf 3227941))) (node (node (lf 1548449) (lf 8322236421) (lf 7969786164642314584102) (lf 1548449)) (node (lf 13490495683) (lf 8486466146488078221370) (lf 13490495683) (lf 13490495683)) (node (lf 811083) (lf 1130525564609478712) (lf 811083) (lf 811083)) (node (lf 3424599) (lf 6789122476433113088020) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1237127) (lf 113258757996588) (lf 855774099220496406) (lf 1237127)) (node (lf 3288670245) (lf 1080977167783411756) (lf 114361961513040) (lf 3288670245)) (node (lf 114912858267791) (lf 1080989263216902244) (lf 114912858267791) (lf 114912858267791)) (node (lf 8892402629997261095088) (lf 7231790286609372577804) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 13892968591) (lf 98965107212340) (lf 8560117997202043240474) (lf 13892968591)) (node (lf 8781505959783715651726) (lf 8855401021365870575662) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 999917878962176198) (lf 1130525562193559572) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 9445881521099197104318) (lf 1044939576550686732) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1677910037) (lf 125353386082380) (lf 1153035864554209312) (lf 1677910037)) (node (lf 3825655849) (lf 6040420406) (lf 3825655849) (lf 3825655849)) (node (lf 8707908163813707907236) (lf 936838889090973732) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3424565) (lf 8560081961807954444302) (lf 3424565) (lf 3424565))) (node (node (lf 12819062935) (lf 1080990363332509798) (lf 7305793449980110340134) (lf 12819062935)) (node (lf 127008023044291) (lf 1144016568390221882) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056363) (lf 17181409403) (lf 2056363) (lf 2056363)) (node (lf 3473761) (lf 6494001592850987663380) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1646727) (lf 9060712492) (lf 7969786155846221561878) (lf 1646727)) (node (lf 8560118009301034123428) (lf 125352647884844) (lf 140751448539216) (lf 8560118009301034123428)) (node (lf 62127843434573) (lf 792710506875322380) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056403) (lf 5903651734897633214476) (lf 2056403) (lf 2056403))) (node (node (lf 14026940559) (lf 131950321729590) (lf 6125057710773940551712) (lf 14026940559)) (node (lf 131953275027600) (lf 963869282075590708) (lf 131953275027600) (lf 131953275027600)) (node (lf 12765696389844703002698) (lf 1022435872735952918) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3260681) (lf 6493920524759159963662) (lf 3260681) (lf 3260681))) (node (node (lf 14563877013) (lf 113258623877198) (lf 8191147092427720228900) (lf 14563877013)) (node (lf 105015911211163) (lf 117656066375734) (lf 105015911211163) (lf 105015911211163)) (node (lf 1908841) (lf 1022431475763118118) (lf 1908841) (lf 1908841)) (node (lf 3522875) (lf 7674737325460087685134) (lf 3522875) (lf 3522875))) (node (node (lf 270361) (lf 95661135872044) (lf 882808892869345328) (lf 270361)) (node (lf 7047094345) (lf 139646433181772) (lf 7047094345) (lf 7047094345)) (node (lf 1957999) (lf 1022439174357893188) (lf 1957999) (lf 1957999)) (node (lf 3391851) (lf 7674674278363839266836) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 8191291198819703324692) (lf 1335429)) (node (lf 125906229436579) (lf 1144013269854748716) (lf 7969930285327948841008) (lf 125906229436579)) (node (lf 6107521091) (lf 8855473096552094679118) (lf 6107521091) (lf 6107521091)) (node (lf 16040714415) (lf 140752723771472) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476770955) (lf 1035923580733145134) (lf 140750240268310) (lf 11476770955)) (node (lf 59926403915789) (lf 1026916379263418414) (lf 1153035866970128452) (lf 59926403915789)) (node (lf 5839151171) (lf 1022408384407977998) (lf 5839151171) (lf 5839151171)) (node (lf 17181769912) (lf 1153011673955860492) (lf 17181769912) (lf 17181769912))) (node (node (lf 14161207443) (lf 1035930175722176517) (lf 7969786161343779700768) (lf 14161207443)) (node (lf 31339638464533) (lf 9371873829932193398836) (lf 31339638464533) (lf 31339638464533)) (node (lf 139652943757518) (lf 1022413883174158368) (lf 139652943757518) (lf 139652943757518)) (node (lf 3162391) (lf 6493947546356924235790) (lf 3162391) (lf 3162391))) (node (node (lf 1319067) (lf 117656066375685) (lf 7969930278730879074340) (lf 1319067)) (node (lf 4765294659) (lf 1026922976333365306) (lf 4765294659) (lf 4765294659)) (node (lf 15638241481) (lf 1130525564072607792) (lf 15638241481) (lf 15638241481)) (node (lf 3440973) (lf 1153003977911222292) (lf 3440973) (lf 3440973)))) (node (node (node (lf 303109) (lf 95666437472300) (lf 6125039690877872898070) (lf 303109)) (node (lf 127005338443943) (lf 1144016568389681196) (lf 1044939579503476792) (lf 127005338443943)) (node (lf 44535523106831) (lf 1144031961553010774) (lf 44535523106831) (lf 44535523106831)) (node (lf 141303419347177) (lf 6789041407241773760524) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1171471) (lf 927840488210939956) (lf 8560009910810986151962) (lf 1171471)) (node (lf 97318524510351) (lf 1026916379263598638) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232775721031) (lf 1022413882368851988) (lf 52232775721031) (lf 52232775721031)) (node (lf 2089087) (lf 8191183108030599725068) (lf 2089087) (lf 2089087))) (node (node (lf 1237015) (lf 113254932774917) (lf 999903581619077152) (lf 1237015)) (node (lf 828761849185206420) (lf 1080962874937835572) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 59930430971941) (lf 1130525562998865952) (lf 59930430971941) (lf 59930430971941)) (node (lf 3227943) (lf 1153011674090078222) (lf 3227943) (lf 3227943))) (node (node (lf 1548429) (lf 139646903238746) (lf 7231952430489609371686) (lf 1548429)) (node (lf 1630279) (lf 1026922976333479994) (lf 1630279) (lf 1630279)) (node (lf 1958125) (lf 15235268796) (lf 1958125) (lf 1958125)) (node (lf 3277145) (lf 7674566191972782178324) (lf 3277145) (lf 3277145)))) (node (node (node (lf 204807) (lf 8926216236) (lf 8560027923010472411158) (lf 204807)) (node (lf 7046832169) (lf 1026938369496236076) (lf 17181425852) (lf 7046832169)) (node (lf 113813078204559) (lf 1144040757646032998) (lf 113813078204559) (lf 113813078204559)) (node (lf 974965) (lf 8559955859918876213260) (lf 974965) (lf 974965))) (node (node (lf 2214731791) (lf 102263641554998) (lf 999902481704796186) (lf 2214731791)) (node (lf 3288719405) (lf 1080959575597465646) (lf 3288719405) (lf 3288719405)) (node (lf 999917328870719638) (lf 1022405086409916438) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3162371) (lf 7969885229540465754124) (lf 3162371) (lf 3162371))) (node (node (lf 2214797333) (lf 131948912148487) (lf 1153043561135718432) (lf 2214797333)) (node (lf 12416622745) (lf 8322121782) (lf 12416622745) (lf 12416622745)) (node (lf 57731273252903) (lf 1044959919126413348) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408183) (lf 8560117990604973473806) (lf 3408183) (lf 3408183))) (node (node (lf 14966841499) (lf 1144040758115811430) (lf 1153035864956862502) (lf 14966841499)) (node (lf 8486466154191170060422) (lf 1080977167783411788) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194661) (lf 124808529952848) (lf 7584194661) (lf 7584194661)) (node (lf 3375461) (lf 6789194534027151147028) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1646725) (lf 139647037456428) (lf 7231952421693516349462) (lf 1646725)) (node (lf 3959791659) (lf 1144040757645852716) (lf 1044957171957956702) (lf 3959791659)) (node (lf 62127843418185) (lf 138001326899212) (lf 62127843418185) (lf 62127843418185)) (node (lf 1728691) (lf 1153006176397639692) (lf 1728691) (lf 1728691))) (node (node (lf 11879587985) (lf 8926494774) (lf 855774099891585056) (lf 11879587985)) (node (lf 3691421747) (lf 1144013269854765108) (lf 3691421747) (lf 3691421747)) (node (lf 104576584825607806998102042) (lf 140754333909014) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3195149) (lf 7969660050658608447502) (lf 3195149) (lf 3195149))) (node (node (lf 7969822190145161576596) (lf 1035941173053407310) (lf 7305739405685070168100) (lf 7969822190145161576596)) (node (lf 9224227824150619963546) (lf 131948912263222) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 62129454243913) (lf 1130525563401519142) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473729) (lf 1153035863346249742) (lf 3473729) (lf 3473729))) (node (node (lf 1335331) (lf 963865983540641836) (lf 999902483181191216) (lf 1335331)) (node (lf 14564270279) (lf 126452159529036) (lf 14564270279) (lf 14564270279)) (node (lf 7584210991) (lf 140754334285892) (lf 7584210991) (lf 7584210991)) (node (lf 3375473) (lf 882808890990297108) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 155655) (lf 3506545) (lf 140750106034196) (lf 155655)) (node (lf 11476983971) (lf 95665833492524) (lf 936853187909517360) (lf 11476983971)) (node (lf 14564335817) (lf 8412679181188222074958) (lf 14564335817) (lf 14564335817)) (node (lf 8523735087) (lf 1130525565549002822) (lf 8523735087) (lf 8523735087))) (node (node (lf 1646745) (lf 837765197262700590) (lf 891816090379272214) (lf 1646745)) (node (lf 3959775267) (lf 6862999539014284247086) (lf 972885284402954308) (lf 3959775267)) (node (lf 101553901283135817486237712) (lf 1130517865075179532) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523800679) (lf 7231844329804901122060) (lf 8523800679) (lf 8523800679))) (node (node (lf 1543675923) (lf 139646432886791) (lf 6789149504627947126816) (lf 1543675923)) (node (lf 3691405347) (lf 927840484519936052) (lf 3691405347) (lf 3691405347)) (node (lf 6376054863) (lf 1022424877887946778) (lf 6376054863) (lf 6376054863)) (node (lf 3162383) (lf 5903633721598635327502) (lf 3162383) (lf 3162383))) (node (node (lf 1270064574753816586) (lf 1144027563506122757) (lf 936852087592583204) (lf 1270064574753816586)) (node (lf 12819325103) (lf 125352647884854) (lf 12819325103) (lf 12819325103)) (node (lf 13282160193960214593576) (lf 103365904982064) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3195205) (lf 5903633724897170210836) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597575) (lf 3506557) (lf 8560289130689348747284) (lf 1597575)) (node (lf 1026919682161262724) (lf 125351036895276) (lf 8560262124484747264048) (lf 1026919682161262724)) (node (lf 44535388921869) (lf 1035945568885227606) (lf 44535388921869) (lf 44535388921869)) (node (lf 13577312605488510992464) (lf 140752723837016) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11476885643) (lf 95665833492485) (lf 1153030366324899862) (lf 11476885643)) (node (lf 11068532859376786243596) (lf 7600896323561772761134) (lf 1153040265150922822) (lf 11068532859376786243596)) (node (lf 1728659) (lf 1022424877082640398) (lf 1728659) (lf 1728659)) (node (lf 1024123) (lf 846773496364531724) (lf 1024123) (lf 1024123))) (node (node (lf 10182836929063844724740) (lf 1080966174076698682) (lf 7231952427191074488352) (lf 10182836929063844724740)) (node (lf 103916265447603) (lf 9371909858729212428340) (lf 103916265447603) (lf 103916265447603)) (node (lf 193520355442768) (lf 124807321747488) (lf 193520355442768) (lf 193520355442768)) (node (lf 3326231) (lf 6789122473134578204686) (lf 3326231) (lf 3326231))) (node (node (lf 1269901) (lf 1144031962157006934) (lf 1153040262869221412) (lf 1269901)) (node (lf 14161600707) (lf 7896134307331279798330) (lf 14161600707) (lf 14161600707)) (node (lf 909421) (lf 124807187726392) (lf 909421) (lf 909421)) (node (lf 3440975) (lf 7305604288900155785236) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1613957) (lf 9060139052) (lf 7674566193072293806102) (lf 1613957)) (node (lf 1035923583082487942) (lf 126450682921004) (lf 1153030368606601272) (lf 1035923583082487942)) (node (lf 100949364581849158054887438) (lf 1080990361923141722) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 132507057660081) (lf 5682263784414951669772) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 9961593105863934074886) (lf 1026919677798285319) (lf 846773497304055834) (lf 9961593105863934074886)) (node (lf 105015105904807) (lf 927837186790375470) (lf 105015105904807) (lf 105015105904807)) (node (lf 103367511432038389123694614) (lf 1022424877485293588) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14093884496544902529118) (lf 999902480765272076) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10256777044238889312262) (lf 117656670355532) (lf 1153029267484344352) (lf 10256777044238889312262)) (node (lf 11437512781245968695334) (lf 102260621656118) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 107598678076773038304280612) (lf 1022408385884373028) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457325) (lf 6789194530728616263694) (lf 3457325) (lf 3457325))) (node (node (lf 14966595739) (lf 1080989262411497479) (lf 1044938478783889446) (lf 14966595739)) (node (lf 98531217821732469624815622) (lf 1026922977944174650) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958115) (lf 138002669469776) (lf 1958115) (lf 1958115)) (node (lf 3473755) (lf 6789140490831622602772) (lf 3473755) (lf 3473755)))) (node (node (node (lf 598041) (lf 126452763508780) (lf 8191102048734865047574) (lf 598041)) (node (lf 15637749927) (lf 125351037190188) (lf 936857586761334854) (lf 15637749927)) (node (lf 8191291231262545068174) (lf 1022398488668962828) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 974931) (lf 6493929530858903093260) (lf 974931) (lf 974931))) (node (node (lf 5435957261) (lf 117656670355510) (lf 1153029267081691162) (lf 5435957261)) (node (lf 7583703081) (lf 8855473078959908634670) (lf 7583703081) (lf 7583703081)) (node (lf 14564384969) (lf 1022413882503069718) (lf 14564384969) (lf 14564384969)) (node (lf 3482023) (lf 1153035863212032012) (lf 3482023) (lf 3482023))) (node (node (lf 5973155865) (lf 9060712524) (lf 7674593222366639472676) (lf 5973155865)) (node (lf 1414197357163462682) (lf 1080977167783411766) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 128108608413863) (lf 124807187578918) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211577) (lf 972880883135217678) (lf 3211577) (lf 3211577))) (node (node (lf 855771900466610318) (lf 131950456045680) (lf 855785096081768496) (lf 855771900466610318)) (node (lf 5436416071) (lf 1035945568885194828) (lf 5436416071) (lf 5436416071)) (node (lf 7315693645) (lf 127558584090728) (lf 7315693645) (lf 7315693645)) (node (lf 3457383) (lf 7674638249566820237332) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 286731) (lf 3424627) (lf 1044939577087557652) (lf 286731)) (node (lf 1351717) (lf 98961147199532) (lf 140750240481328) (lf 1351717)) (node (lf 1663051) (lf 1026933971449757774) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 1022435876628267088) (lf 16175194319) (lf 16175194319))) (node (node (lf 1006739467) (lf 927837189810274350) (lf 1044938477710147606) (lf 1006739467)) (node (lf 11745452171) (lf 8855247898978539700270) (lf 1044949475510779984) (lf 11745452171)) (node (lf 114912791167120) (lf 1044959917515800588) (lf 114912791167120) (lf 114912791167120)) (node (lf 7986798647) (lf 1153009474932572172) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812127763) (lf 102259682131975) (lf 8191102054232423186464) (lf 1812127763)) (node (lf 12550840499) (lf 1080962874132234292) (lf 12550840499) (lf 12550840499)) (node (lf 69825364451415) (lf 1022439171539320858) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326223) (lf 7231799294908138962958) (lf 3326223) (lf 3326223))) (node (node (lf 1532059) (lf 1026938371845161046) (lf 891817190830424100) (lf 1532059)) (node (lf 139650796044462) (lf 1144040757645852726) (lf 139650796044462) (lf 139650796044462)) (node (lf 16175145191) (lf 124807321878576) (lf 16175145191) (lf 16175145191)) (node (lf 3342661) (lf 6789077440436839301140) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335443) (lf 3408255) (lf 6051225692985136201750) (lf 1335443)) (node (lf 30239724199971) (lf 139646432886828) (lf 104466222612536) (lf 30239724199971)) (node (lf 12248998395249496195084) (lf 8486529212276024311894) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13577312604388730732592) (lf 140754334498910) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 42334217674763) (lf 1144009971790233646) (lf 8560262110191096102934) (lf 42334217674763)) (node (lf 26941189316623) (lf 8486340039101441851438) (lf 1153043564356943952) (lf 26941189316623)) (node (lf 14564352197) (lf 1130525561790906382) (lf 14564352197) (lf 14564352197)) (node (lf 2089211) (lf 7674638245168773726220) (lf 2089211) (lf 2089211))) (node (node (lf 1243022086067363844) (lf 102263507877946) (lf 104466222415904) (lf 1243022086067363844)) (node (lf 103915996995733) (lf 98964368736308) (lf 103915996995733) (lf 103915996995733)) (node (lf 827491) (lf 1022425977802244128) (lf 827491) (lf 827491)) (node (lf 3277083) (lf 7969714093854136991758) (lf 3277083) (lf 3277083))) (node (node (lf 1319061) (lf 126452897726554) (lf 846773498109362214) (lf 1319061)) (node (lf 97926681079912863791333380) (lf 927843786141843514) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909411) (lf 1022431476971077688) (lf 909411) (lf 909411)) (node (lf 3211601) (lf 6051252713483388846100) (lf 3211601) (lf 3211601)))) (node (node (node (lf 319495) (lf 5100634119) (lf 1153009475603660822) (lf 319495)) (node (lf 3288670247) (lf 963883575726948396) (lf 1153043562746331192) (lf 3288670247)) (node (lf 122609573945547) (lf 139646433460314) (lf 122609573945547) (lf 122609573945547)) (node (lf 141303419117745) (lf 6789068428839538032652) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 11745222795) (lf 1080962875541815348) (lf 8560081968405024210970) (lf 11745222795)) (node (lf 7010555477762724118670) (lf 963865983809404974) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311441649815) (lf 1130517865612050452) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153061709118554334) (lf 891817189219811340) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 14429642899) (lf 9060433996) (lf 1153030366995988512) (lf 14429642899)) (node (lf 1515577) (lf 1144016568389681206) (lf 1515577) (lf 1515577)) (node (lf 128108474179749) (lf 138001327095844) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440943) (lf 7674638246268285353998) (lf 3440943) (lf 3440943))) (node (node (lf 12819112079) (lf 1144039658604183652) (lf 936853187238428710) (lf 12819112079)) (node (lf 127008023060679) (lf 9371981919621785370682) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859787) (lf 138003608993886) (lf 1859787) (lf 1859787)) (node (lf 3375457) (lf 7674584206371291693076) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1187975) (lf 131950455947308) (lf 855780696290361366) (lf 1187975)) (node (lf 12416589993) (lf 139646433181740) (lf 972891881338503248) (lf 12416589993)) (node (lf 8781650092016033906830) (lf 1130491476795719692) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 679987) (lf 7674521151578461880332) (lf 679987) (lf 679987))) (node (node (lf 9731956877) (lf 125353251864630) (lf 1153040262198132762) (lf 9731956877)) (node (lf 97318457376912) (lf 1144009971320455214) (lf 97318457376912) (lf 97318457376912)) (node (lf 1777865) (lf 1022425977131155478) (lf 1777865) (lf 1777865)) (node (lf 3178761) (lf 1153049057351761932) (lf 3178761) (lf 3178761))) (node (node (lf 14563877015) (lf 139647037456460) (lf 846773497975144484) (lf 14563877015)) (node (lf 105016045559963) (lf 1026938369496236086) (lf 105016045559963) (lf 105016045559963)) (node (lf 8781695141208057757862) (lf 1022425978204897318) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3440955) (lf 1044939576684904462) (lf 3440955) (lf 3440955))) (node (node (lf 999903581619536014) (lf 139646903238780) (lf 8560118009296671146032) (lf 999903581619536014)) (node (lf 5973286981) (lf 125351037190220) (lf 5973286981) (lf 5973286981)) (node (lf 7315497005) (lf 1022431477776384068) (lf 7315497005) (lf 7315497005)) (node (lf 3260777) (lf 1153018271562596372) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 8191246162823429537812) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 1026919677798285356) (lf 1153029268558086192) (lf 88255274378863047984037892)) (node (lf 5302214723) (lf 8486529207877977800782) (lf 5302214723) (lf 5302214723)) (node (lf 16040911023) (lf 1130525566220091472) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812062219) (lf 95666572050478) (lf 936853186164686870) (lf 1812062219)) (node (lf 26941055131661) (lf 95662612332590) (lf 140753059168360) (lf 26941055131661)) (node (lf 131955422724240) (lf 1022399588314824718) (lf 131955422724240) (lf 131955422724240)) (node (lf 17248755897) (lf 7674584201973245181964) (lf 17248755897) (lf 17248755897))) (node (node (lf 14161191059) (lf 102263507599418) (lf 7231916398394055458848) (lf 14161191059)) (node (lf 12550824083) (lf 8412643138097551884340) (lf 12550824083) (lf 12550824083)) (node (lf 14967038159) (lf 140754333941786) (lf 14967038159) (lf 14967038159)) (node (lf 3277077) (lf 8559964868217642598414) (lf 3277077) (lf 3277077))) (node (node (lf 12550627467) (lf 1080981567239487574) (lf 7674728330355460833316) (lf 12550627467)) (node (lf 21475229728) (lf 927843783054819386) (lf 21475229728) (lf 21475229728)) (node (lf 16175145189) (lf 1022431476434206768) (lf 16175145189) (lf 16175145189)) (node (lf 3342663) (lf 7674521155976508391444) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1089541) (lf 3539327) (lf 7674539171474529533974) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 1026922976333217836) (lf 140750106329144) (lf 88859811120682653817520134)) (node (lf 1695823) (lf 9371981935014948159574) (lf 1695823) (lf 1695823)) (node (lf 141303419363537) (lf 5903597691702104670220) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 9887797121270329483268) (lf 837768495663366196) (lf 6125039693076896153626) (lf 9887797121270329483268)) (node (lf 11142328842320922066958) (lf 927837185985052718) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1613973) (lf 1022405086275698708) (lf 1613973) (lf 1613973)) (node (lf 208915598884980) (lf 846777894411108364) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 12147957909) (lf 1144016568860000314) (lf 1044938478381236256) (lf 12147957909)) (node (lf 103915996881045) (lf 9371972909123995729972) (lf 103915996881045) (lf 103915996881045)) (node (lf 1859779) (lf 1022435873407041568) (lf 1859779) (lf 1859779)) (node (lf 3260709) (lf 6789140487533087719438) (lf 3260709) (lf 3260709))) (node (node (lf 12684796045) (lf 8926494810) (lf 8560081975002093977638) (lf 12684796045)) (node (lf 15369543875) (lf 8855401027962940342330) (lf 15369543875) (lf 15369543875)) (node (lf 811051) (lf 1044959920468590648) (lf 811051) (lf 811051)) (node (lf 3473751) (lf 846764700808249364) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1368199) (lf 117656670355500) (lf 7231862349700968775702) (lf 1368199)) (node (lf 3825541157) (lf 113258019799084) (lf 118760008024152) (lf 3825541157)) (node (lf 122609573945487) (lf 9372026978707803340900) (lf 122609573945487) (lf 122609573945487)) (node (lf 9445818464107209818288) (lf 7305577262904345001996) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 7600842263877932630150) (lf 1144013270325116980) (lf 1153022670011826202) (lf 7600842263877932630150)) (node (lf 8781505959783715618958) (lf 963865986091106350) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 999917878962176150) (lf 1044959918052671508) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1148555359906676926) (lf 140750240186380) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 2214797335) (lf 126452763508812) (lf 8560262115688654241824) (lf 2214797335)) (node (lf 3825655833) (lf 125351037075510) (lf 3825655833) (lf 3825655833)) (node (lf 1044961022799544484) (lf 1022431475628900388) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3473717) (lf 1153018271159943182) (lf 3473717) (lf 3473717))) (node (node (lf 14966546583) (lf 1080990363466727526) (lf 1153029267886997542) (lf 14966546583)) (node (lf 127008023109831) (lf 963883575726948428) (lf 127008023109831) (lf 127008023109831)) (node (lf 1663147) (lf 17181925564) (lf 1663147) (lf 1663147)) (node (lf 3490145) (lf 855775198597922836) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1187973) (lf 139646432804869) (lf 8191147084731138834454) (lf 1187973)) (node (lf 1400875) (lf 1144039658134208556) (lf 999917877149286488) (lf 1400875)) (node (lf 7583965263) (lf 1022413881831981068) (lf 7583965263) (lf 7583965263)) (node (lf 2056371) (lf 6125012663782550487052) (lf 2056371) (lf 2056371))) (node (node (lf 10805715085) (lf 131948911968263) (lf 6493992592248802672672) (lf 10805715085)) (node (lf 1080961229026295952) (lf 98962086740020) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12765696389844703002650) (lf 1022439171270885398) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3293449) (lf 6789068429939049660430) (lf 3293449) (lf 3293449))) (node (node (lf 12416458905) (lf 113258758094926) (lf 8560081973902582349860) (lf 12416458905)) (node (lf 102816351084699) (lf 1144031961552699446) (lf 102816351084699) (lf 102816351084699)) (node (lf 62129454243941) (lf 1130517866820010022) (lf 62129454243941) (lf 62129454243941)) (node (lf 3350935) (lf 7969885230639977381902) (lf 3350935) (lf 3350935))) (node (node (lf 270353) (lf 837765192095219756) (lf 891816092124102704) (lf 270353)) (node (lf 7047159881) (lf 1035953265466703948) (lf 7047159881) (lf 7047159881)) (node (lf 7584211047) (lf 1130525565414785092) (lf 7584211047) (lf 7584211047)) (node (lf 3441003) (lf 8560117993903508357140) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 8560226080294565445652) (lf 1597573)) (node (lf 125906229469349) (lf 5100716076) (lf 8191291214212866113584) (lf 125906229469349)) (node (lf 6107521035) (lf 1035941172315209806) (lf 6107521035) (lf 6107521035)) (node (lf 1974385) (lf 140754334384208) (lf 1974385) (lf 1974385))) (node (node (lf 13624254603) (lf 1035923580867362862) (lf 7674728322658879438870) (lf 13624254603)) (node (lf 11068262641749675245580) (lf 1035923578652377134) (lf 1153043563551637572) (lf 11068262641749675245580)) (node (lf 6107586627) (lf 1130494775464869902) (lf 6107586627) (lf 6107586627)) (node (lf 17181638840) (lf 6494001588452941152268) (lf 17181638840) (lf 17181638840))) (node (node (lf 12013756563) (lf 1035930177802911802) (lf 8560081971703559094304) (lf 12013756563)) (node (lf 64324987297813) (lf 963869282344288308) (lf 64324987297813) (lf 64324987297813)) (node (lf 6376071249) (lf 1022418281220735008) (lf 6376071249) (lf 6376071249)) (node (lf 3211543) (lf 1153006176531857422) (lf 3211543) (lf 3211543))) (node (node (lf 10403094669) (lf 117656670666838) (lf 8191291207615796346916) (lf 10403094669)) (node (lf 97322144410151951708749891) (lf 1035930175722324026) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15638241449) (lf 1044959919931719728) (lf 15638241449) (lf 15638241449)) (node (lf 3457357) (lf 6493947549655459119124) (lf 3457357) (lf 3457357)))) (node (node (node (lf 565253) (lf 95660598984711) (lf 6493974572352735019030) (lf 565253)) (node (lf 127005338427555) (lf 113254932774956) (lf 140750240546872) (lf 127005338427555)) (node (lf 52232238784527) (lf 1035953265466703962) (lf 52232238784527) (lf 52232238784527)) (node (lf 132507057856721) (lf 855762003921321996) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 43433863553039) (lf 927840488345157684) (lf 1153009475872096282) (lf 43433863553039)) (node (lf 105015240155303) (lf 1080959575597350958) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232775720983) (lf 1022418280415428628) (lf 52232775720983) (lf 52232775720983)) (node (lf 14093884496544902529118) (lf 8560117989505461846028) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 47832447000599) (lf 113258623778892) (lf 140750240350240) (lf 47832447000599)) (node (lf 846776247694688404) (lf 1144013269855338548) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 64328477483045) (lf 1044959918857977888) (lf 64328477483045) (lf 64328477483045)) (node (lf 3309863) (lf 6494001589552452780046) (lf 3309863) (lf 3309863))) (node (node (lf 846764701211852940) (lf 139647037456474) (lf 8560118003799113007142) (lf 846764701211852940)) (node (lf 47834058006599) (lf 1035930175722438714) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941731) (lf 16845881532) (lf 1941731) (lf 1941731)) (node (lf 3342681) (lf 7969714097152671875092) (lf 3342681) (lf 3342681)))) (node (node (node (lf 204817) (lf 9060433964) (lf 6494001593950499291158) (lf 204817)) (node (lf 7046897705) (lf 1035945568885194796) (lf 936856487249707076) (lf 7046897705)) (node (lf 131406606491847) (lf 1144046255204171888) (lf 131406606491847) (lf 131406606491847)) (node (lf 958563) (lf 1153002877862707212) (lf 958563) (lf 958563))) (node (node (lf 3288473615) (lf 8926101558) (lf 140750106083354) (lf 3288473615)) (node (lf 62125695688749) (lf 95665833852974) (lf 62125695688749) (lf 62125695688749)) (node (lf 1777753) (lf 1130491477466808342) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 1153030365653811212) (lf 3227907) (lf 3227907))) (node (node (lf 3825410069) (lf 131950455947340) (lf 1153049058693939232) (lf 3825410069)) (node (lf 101716906541208) (lf 139646433067062) (lf 101716906541208) (lf 101716906541208)) (node (lf 108203214782563847118798918) (lf 140752723410980) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424567) (lf 1153022669206519822) (lf 3424567) (lf 3424567))) (node (node (lf 12819030159) (lf 1144040758250029158) (lf 8560262118987189125158) (lf 12819030159)) (node (lf 8486466157489772093574) (lf 113258019799116) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8389533805) (lf 138002669486160) (lf 8389533805) (lf 8389533805)) (node (lf 3424613) (lf 846773496901402644) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1253521) (lf 810743599364210734) (lf 7674674279463350894614) (lf 1253521)) (node (lf 3020251147) (lf 131949717749804) (lf 140752388063326) (lf 3020251147)) (node (lf 7583965261) (lf 124807321583628) (lf 7583965261) (lf 7583965261)) (node (lf 137454121795762) (lf 6125039685380314759180) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 14027071633) (lf 8321941511) (lf 7674584212968361459744) (lf 14027071633)) (node (lf 3959857203) (lf 837768491838160948) (lf 3959857203) (lf 3959857203)) (node (lf 1826911) (lf 1022405086678351898) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 8191020979543525720078) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 1080977169192976462) (lf 7674674287159932289060) (lf 1269787)) (node (lf 9224218816401005428890) (lf 8322236470) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 62129454227529) (lf 1044959919260631078) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522881) (lf 8191327224318187470862) (lf 3522881) (lf 3522881))) (node (node (lf 2617548835) (lf 95663551791148) (lf 1044938479454978096) (lf 2617548835)) (node (lf 15638012103) (lf 131949717749836) (lf 15638012103) (lf 15638012103)) (node (lf 8523735143) (lf 1022431477910601798) (lf 8523735143) (lf 8523735143)) (node (lf 3408241) (lf 936852086518841364) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 286727) (lf 3539313) (lf 882809990501924884) (lf 286727)) (node (lf 12013854883) (lf 1144009971319816236) (lf 972881984928546864) (lf 12013854883)) (node (lf 15638077641) (lf 8855401038958056620110) (lf 15638077641) (lf 15638077641)) (node (lf 7449731119) (lf 1044959921408114758) (lf 7449731119) (lf 7449731119))) (node (node (lf 1646761) (lf 95666437718062) (lf 936852086653059094) (lf 1646761)) (node (lf 3959775243) (lf 810743595539005486) (lf 140750643249220) (lf 3959775243)) (node (lf 132505178595529) (lf 1022435872064864268) (lf 132505178595529) (lf 132505178595529)) (node (lf 8523800663) (lf 7674566187574735667212) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812111379) (lf 139647037456438) (lf 7231871362397781671968) (lf 1812111379)) (node (lf 3691405331) (lf 963869282075770932) (lf 3691405331) (lf 3691405331)) (node (lf 8523604055) (lf 1022425977399590938) (lf 8523604055) (lf 8523604055)) (node (lf 3211535) (lf 6124994650483552600078) (lf 3211535) (lf 3211535))) (node (node (lf 10404369013426299748362) (lf 1144027564110495822) (lf 999902482375884836) (lf 10404369013426299748362)) (node (lf 140200551866543) (lf 1144039658134208566) (lf 140200551866543) (lf 140200551866543)) (node (lf 132506789404901) (lf 124807187660848) (lf 132506789404901) (lf 132506789404901)) (node (lf 3227973) (lf 6051207677487115059220) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1204363) (lf 3539325) (lf 1153043560330412052) (lf 1204363)) (node (lf 1026919682362613892) (lf 126450682740780) (lf 1153040263674527792) (lf 1026919682362613892)) (node (lf 42336231399437) (lf 1080981565830021206) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577312605488510992432) (lf 140754334449752) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13624369291) (lf 95666438111278) (lf 8191291199919214952470) (lf 13624369291)) (node (lf 1433647) (lf 7896044228741662457902) (lf 1153043563685855302) (lf 1433647)) (node (lf 14430134467) (lf 1022425976594284558) (lf 14430134467) (lf 14430134467)) (node (lf 1040507) (lf 855780695619272716) (lf 1040507) (lf 1040507))) (node (node (lf 1243006692703223812) (lf 1080966172666970119) (lf 7674674284960909033504) (lf 1243006692703223812)) (node (lf 101716973740197) (lf 1026919677798596660) (lf 101716973740197) (lf 101716973740197)) (node (lf 193520355442720) (lf 138001461280800) (lf 193520355442720) (lf 193520355442720)) (node (lf 3162395) (lf 846764700405596174) (lf 3162395) (lf 3162395))) (node (node (lf 1548443) (lf 125353251864666) (lf 1153043561404153892) (lf 1548443)) (node (lf 8338874188302428700867) (lf 927843783860142138) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 893027) (lf 124807321944120) (lf 893027) (lf 893027)) (node (lf 3457359) (lf 7674539170375017906196) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1105927) (lf 102263507337260) (lf 7969714098252183502870) (lf 1105927)) (node (lf 1035923583015338118) (lf 131948912148524) (lf 8191291218610912624696) (lf 1035923583015338118)) (node (lf 100949364644900102929465358) (lf 126452159529050) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419314385) (lf 5903624713299868942348) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 11745239183) (lf 1026919680147488820) (lf 7674638252865355120666) (lf 11745239183)) (node (lf 96218744414351) (lf 8855364992568851546158) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441748119) (lf 1130511268542185492) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304358887647) (lf 1044938477039058956) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10268893331) (lf 117653516156935) (lf 7674737335355692335136) (lf 10268893331)) (node (lf 11437512781245968695318) (lf 1035930175722176566) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 107598678076771388835266596) (lf 1022413883442593828) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522861) (lf 846773496498749454) (lf 3522861) (lf 3522861))) (node (node (lf 10805764239) (lf 125353252061284) (lf 140750106181670) (lf 10805764239)) (node (lf 98531217821735768226848774) (lf 9371972912422530613306) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2056431) (lf 124809066807384) (lf 2056431) (lf 2056431)) (node (lf 3490139) (lf 855774099086278676) (lf 3490139) (lf 3490139)))) (node (node (node (lf 598057) (lf 131948911886341) (lf 8560036930209727168534) (lf 598057)) (node (lf 11879653541) (lf 126450683035692) (lf 972886383780364358) (lf 11879653541)) (node (lf 8781587041621250719886) (lf 1022399588180606988) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974899) (lf 6789077436038792790028) (lf 974899) (lf 974899))) (node (node (lf 3288604689) (lf 117656804573238) (lf 8560226083593100328986) (lf 3288604689)) (node (lf 7583703057) (lf 1035923580129165358) (lf 7583703057) (lf 7583703057)) (node (lf 1777879) (lf 124807187447830) (lf 1777879) (lf 1777879)) (node (lf 3514795) (lf 8560262104693537964044) (lf 3514795) (lf 3514795))) (node (node (lf 10268893333) (lf 139646433067013) (lf 7969741127546529169444) (lf 10268893333)) (node (lf 1414197357163397146) (lf 113258019799094) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 131407143297191) (lf 124807321796646) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309881) (lf 999902480899489806) (lf 3309881) (lf 3309881))) (node (node (lf 999887088542466190) (lf 1144046255673950320) (lf 7231952435987167510576) (lf 999887088542466190)) (node (lf 5973286983) (lf 1080981565829988428) (lf 5973286983) (lf 5973286983)) (node (lf 7315693613) (lf 17181728958) (lf 7315693613) (lf 7315693613)) (node (lf 3539303) (lf 7969786154746709934100) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 548875) (lf 3506547) (lf 140750240251924) (lf 548875)) (node (lf 29140078338083) (lf 927840484519739436) (lf 7674728336952530599984) (lf 29140078338083)) (node (lf 5302231115) (lf 1080977167783510094) (lf 5302231115) (lf 5302231115)) (node (lf 16175194287) (lf 1130522267685158992) (lf 16175194287) (lf 16175194287))) (node (node (lf 1812045835) (lf 963865986695086126) (lf 140750106050582) (lf 1812045835)) (node (lf 12550758563) (lf 810743598760230958) (lf 140751448555600) (lf 12550758563)) (node (lf 1080978823360086160) (lf 140752723214348) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 7986667575) (lf 6789140486433576091660) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 102263641702458) (lf 8560036935707285307424) (lf 10134659219)) (node (lf 12148170915) (lf 98964368621620) (lf 12148170915) (lf 12148170915)) (node (lf 69825364451407) (lf 1130525562596212762) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178773) (lf 7305586271203111387150) (lf 3178773) (lf 3178773))) (node (node (lf 12550627475) (lf 1035945570965700694) (lf 936853187104210980) (lf 12550627475)) (node (lf 3825606689) (lf 131949717749814) (lf 3825606689) (lf 3825606689)) (node (lf 132506789404841) (lf 1022424879364341808) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162439) (lf 846759203250028564) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597587) (lf 3441023) (lf 6493947550754970746902) (lf 1597587)) (node (lf 56628540203047) (lf 102259682132012) (lf 936852088934760504) (lf 56628540203047)) (node (lf 12249124497688531386380) (lf 1026938371106963542) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 141303419363561) (lf 140753059471464) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9887652990688889487364) (lf 1144009971924451374) (lf 1153040261929697302) (lf 9887652990688889487364)) (node (lf 61026184060943) (lf 8855274920576303972398) (lf 1153049061915164752) (lf 61026184060943)) (node (lf 1728709) (lf 1044959917650018318) (lf 1728709) (lf 1728709)) (node (lf 2056379) (lf 7969786150348663422988) (lf 2056379) (lf 2056379))) (node (node (lf 12147925139) (lf 102262903357447) (lf 936852087324147744) (lf 12147925139)) (node (lf 103916265447589) (lf 1144013269855060020) (lf 103916265447589) (lf 103916265447589)) (node (lf 843875) (lf 1130512368859136032) (lf 843875) (lf 843875)) (node (lf 3178789) (lf 8560009904213916385294) (lf 3178789) (lf 3178789))) (node (node (lf 12684894349) (lf 131950321729626) (lf 855780697364103206) (lf 12684894349)) (node (lf 11953940559313576148996) (lf 9371873833230728282170) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 909387) (lf 1130517868027969592) (lf 909387) (lf 909387)) (node (lf 3244369) (lf 6125039689778361270292) (lf 3244369) (lf 3244369)))) (node (node (node (lf 581639) (lf 9060319276) (lf 6789140491931134230550) (lf 581639)) (node (lf 3825541159) (lf 113255738097708) (lf 107764891746372) (lf 3825541159)) (node (lf 114912858300559) (lf 1035953266943115364) (lf 114912858300559) (lf 114912858300559)) (node (lf 9445818464107210014928) (lf 846758103201513484) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 13892706443) (lf 1080962875676033076) (lf 1153018271965249562) (lf 13892706443)) (node (lf 8781505959783715651750) (lf 8412679163596036030510) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 118211661586583) (lf 1022435872601735188) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153061709118554302) (lf 936853185493598220) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 963853893275631750) (lf 125353251864652) (lf 7969930276531855818784) (lf 963853893275631750)) (node (lf 3825655861) (lf 113254932774966) (lf 3825655861) (lf 3825655861)) (node (lf 1062977070778040516) (lf 1022424878559035428) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3457327) (lf 7969786151448175050766) (lf 3457327) (lf 3457327))) (node (node (lf 14966595727) (lf 1144039658134208519) (lf 1044939578295517222) (lf 14966595727)) (node (lf 118211393151171) (lf 1080966173472718906) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859755) (lf 127558584074344) (lf 1859755) (lf 1859755)) (node (lf 3408225) (lf 8560027921910960783380) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1253511) (lf 8321859589) (lf 7231916392896497319958) (lf 1253511)) (node (lf 15637815465) (lf 1035953265466703916) (lf 999913479102775376) (lf 15637815465)) (node (lf 1712209) (lf 1022407284762116108) (lf 1712209) (lf 1712209)) (node (lf 111830139851395718072385586) (lf 8191029985643268849676) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805715087) (lf 126452763508790) (lf 1153043560733065242) (lf 10805715087)) (node (lf 131953275027624) (lf 837768490630168628) (lf 131953275027624) (lf 131953275027624)) (node (lf 1777817) (lf 1022431474689376278) (lf 1777817) (lf 1777817)) (node (lf 3211529) (lf 5534689832924518449166) (lf 3211529) (lf 3211529))) (node (node (lf 10805780629) (lf 963883579015348302) (lf 7674638258362913259556) (lf 10805780629)) (node (lf 103916399648939) (lf 1035945568885194806) (lf 103916399648939) (lf 103916399648939)) (node (lf 1044962122311188646) (lf 1130512369261789222) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3473723) (lf 140750240202766) (lf 3473723) (lf 3473723))) (node (node (lf 999903581216882830) (lf 139647037456508) (lf 1153022671488221232) (lf 999903581216882830)) (node (lf 7047028805) (lf 131948912263244) (lf 7047028805) (lf 7047028805)) (node (lf 16175177957) (lf 1130517868833275972) (lf 16175177957) (lf 16175177957)) (node (lf 3309929) (lf 846777894947979284) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1153030366190682132) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 1080962874132037676) (lf 7674737344151785357360) (lf 88255274414891845003001860)) (node (lf 6107553867) (lf 1026933973060452430) (lf 6107553867) (lf 6107553867)) (node (lf 17114718415) (lf 1044959922079203408) (lf 17114718415) (lf 17114718415))) (node (node (lf 2885902347) (lf 1026916381478387758) (lf 999903580947988502) (lf 2885902347)) (node (lf 24741897609229) (lf 963865983540707374) (lf 8560181070686570725444) (lf 24741897609229)) (node (lf 1728595) (lf 1022405085873045518) (lf 1728595) (lf 1728595)) (node (lf 15638143161) (lf 7969732107153134878732) (lf 15638143161) (lf 15638143161))) (node (node (lf 10403111059) (lf 102263641817146) (lf 7305703374689027883040) (lf 10403111059)) (node (lf 837768498751226002) (lf 8855364995867386429492) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 17114587351) (lf 1022407286104293408) (lf 17114587351) (lf 17114587351)) (node (lf 3293461) (lf 1153003977508569102) (lf 3293461) (lf 3293461))) (node (node (lf 10805797013) (lf 1080981565829988359) (lf 1153029267752779812) (lf 10805797013)) (node (lf 175925618933792) (lf 963872580610654266) (lf 175925618933792) (lf 175925618933792)) (node (lf 132506789388489) (lf 936845487771353136) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375437) (lf 7969669061156398088212) (lf 3375437) (lf 3375437)))) (node (node (node (lf 106501) (lf 113258757996549) (lf 8559982887014198624278) (lf 106501)) (node (lf 96218610196643) (lf 1035930175722176556) (lf 936853188446388280) (lf 96218610196643)) (node (lf 44535523139599) (lf 1080981566635507798) (lf 44535523139599) (lf 44535523139599)) (node (lf 141303419363505) (lf 6124958620587021942796) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 9731940491) (lf 837768495797583924) (lf 6493974574551758274586) (lf 9731940491)) (node (lf 97318524510375) (lf 963865983540887598) (lf 97318524510375) (lf 97318524510375)) (node (lf 118761350267028) (lf 1130491477332590612) (lf 118761350267028) (lf 118761350267028)) (node (lf 208915598884972) (lf 7231952416195958210572) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 1253525) (lf 1144016568389681159) (lf 140750106132512) (lf 1253525)) (node (lf 846777897163571364) (lf 1035926878664048692) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1859747) (lf 1130522264463933472) (lf 1859747) (lf 1859747)) (node (lf 3309861) (lf 7969732108252646506510) (lf 3309861) (lf 3309861))) (node (node (lf 1220749) (lf 8322236423) (lf 1153018272770555942) (lf 1220749)) (node (lf 15369576645) (lf 963872583160873018) (lf 15369576645) (lf 15369576645)) (node (lf 614443) (lf 140752723574840) (lf 614443) (lf 614443)) (node (lf 3178841) (lf 855771900062990356) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1630343) (lf 117653515894791) (lf 7674584207470803320854) (lf 1630343)) (node (lf 7046766629) (lf 1144027563506122796) (lf 122058542907486) (lf 7046766629)) (node (lf 131405666967695) (lf 1144039658134405220) (lf 131405666967695) (lf 131405666967695)) (node (lf 9445818464106941382832) (lf 7674512144379207122956) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1187857) (lf 1144013270459334708) (lf 104466222366746) (lf 1187857)) (node (lf 8781505959233624260750) (lf 9371909855430677545006) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 972895731106496662) (lf 140752723279892) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17249067249) (lf 1153029266142167052) (lf 17249067249) (lf 17249067249))) (node (node (lf 3825410071) (lf 126452897726540) (lf 1153040262600785952) (lf 3825410071)) (node (lf 11511025036863824265240) (lf 126450682921014) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1062975421309026468) (lf 1022435873675477028) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3522869) (lf 846777894545326094) (lf 3522869) (lf 3522869))) (node (node (lf 12819062927) (lf 126452763689062) (lf 7969885243834116915238) (lf 12819062927)) (node (lf 7896134315035445444742) (lf 113255738097740) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9224444023323630321834) (lf 124807724646468) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3514795) (lf 8560036929110215540756) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1253509) (lf 139646903238700) (lf 8560081966206000955414) (lf 1253509)) (node (lf 3154485291) (lf 1080990361923141676) (lf 1044953873423073368) (lf 3154485291)) (node (lf 5436465169) (lf 1022418279878557708) (lf 5436465169) (lf 5436465169)) (node (lf 1859795) (lf 6493947545257412608012) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 131950455947318) (lf 6789140497428692369440) (lf 11879456909)) (node (lf 131953274978448) (lf 1035926877187260468) (lf 131953274978448) (lf 131953274978448)) (node (lf 12765696389844702937114) (lf 1130525562327777302) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3326217) (lf 846758103335731214) (lf 3326217) (lf 3326217))) (node (node (lf 14563942553) (lf 1026933973664432206) (lf 1153018272636338212) (lf 14563942553)) (node (lf 9224227824150620029098) (lf 125351037190198) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 57731273498697) (lf 1022435873809694758) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375425) (lf 1153030365788028942) (lf 3375425) (lf 3375425))) (node (node (lf 1319065) (lf 95662612267052) (lf 936852088397889584) (lf 1319065)) (node (lf 13490512069) (lf 125352647884876) (lf 13490512069) (lf 13490512069)) (node (lf 8523751535) (lf 1044959921273897028) (lf 8523751535) (lf 8523751535)) (node (lf 3457387) (lf 1153022669609173012) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 1153035863748902932) (lf 1138823)) (node (lf 810740302977712260) (lf 113254932594732) (lf 8560226095687728234544) (lf 810740302977712260)) (node (lf 13893198019) (lf 1080977168588996686) (lf 13893198019) (lf 13893198019)) (node (lf 62129856913457) (lf 1022439175700070488) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10403045515) (lf 1080959577006932014) (lf 8191237156723686408214) (lf 10403045515)) (node (lf 11068532859376786292772) (lf 1080959575597170734) (lf 8191291226307494019142) (lf 11068532859376786292772)) (node (lf 6107586579) (lf 1022413881966198798) (lf 6107586579) (lf 6107586579)) (node (lf 15571026104) (lf 7674593209172499939340) (lf 15571026104) (lf 15571026104))) (node (node (lf 14161240211) (lf 1035930175722176519) (lf 1153018272367902752) (lf 14161240211)) (node (lf 11363446580124630417428) (lf 8412679166894570913844) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 6376071201) (lf 1130504672277626912) (lf 6376071201) (lf 6376071201)) (node (lf 3227927) (lf 6051252710184853962766) (lf 3227927) (lf 3227927))) (node (node (lf 12684845205) (lf 117656066375687) (lf 8560226089090658467876) (lf 12684845205)) (node (lf 13356277955) (lf 1080966172667117626) (lf 13356277955) (lf 13356277955)) (node (lf 16175145161) (lf 140749300326448) (lf 16175145161) (lf 16175145161)) (node (lf 3490125) (lf 846761402273316884) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1155205) (lf 95666571690028) (lf 6789122477532624715798) (lf 1155205)) (node (lf 783718705347707014) (lf 117653516156972) (lf 7674728341350577111096) (lf 783718705347707014)) (node (lf 52232104534087) (lf 1080989262411497562) (lf 52232104534087) (lf 52232104534087)) (node (lf 132507057856689) (lf 7674485122781442850828) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9961448974183116652550) (lf 963869285229969460) (lf 6493992588950267789338) (lf 9961448974183116652550)) (node (lf 97318524477583) (lf 95665833738286) (lf 97318524477583) (lf 97318524477583)) (node (lf 48934106488855) (lf 124807187431444) (lf 48934106488855) (lf 48934106488855)) (node (lf 1720444884832141422) (lf 1153022669072302092) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10256632912558071889926) (lf 113254932774919) (lf 7305793446681575456800) (lf 10256632912558071889926)) (node (lf 846777897163456660) (lf 102259682132022) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 57731139018789) (lf 1130531060557086752) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375405) (lf 7305658328797149446158) (lf 3375405) (lf 3375405))) (node (node (lf 10805797015) (lf 1035953267547095140) (lf 1153022670817132582) (lf 10805797015)) (node (lf 56630687948871) (lf 1080966172667232314) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056429) (lf 124807724630084) (lf 2056429) (lf 2056429)) (node (lf 3359067) (lf 8560009907512451268628) (lf 3359067) (lf 3359067)))) (node (node (node (lf 335889) (lf 125351036813317) (lf 6789149499130388987926) (lf 335889)) (node (lf 11342766245) (lf 1080981565829988396) (lf 999906882033008708) (lf 11342766245)) (node (lf 122609439662223) (lf 124805308178464) (lf 122609439662223) (lf 122609439662223)) (node (lf 958547) (lf 5682272791614206427148) (lf 958547) (lf 958547))) (node (node (lf 5435957263) (lf 9060319286) (lf 891817190159335450) (lf 5435957263)) (node (lf 7583703087) (lf 1144009971320176686) (lf 7583703087) (lf 7583703087)) (node (lf 5973401673) (lf 1022407285433204758) (lf 5973401673) (lf 5973401673)) (node (lf 3260675) (lf 7969930265536739541004) (lf 3260675) (lf 3260675))) (node (node (lf 5972893717) (lf 8322121733) (lf 6789149506826970382372) (lf 5972893717)) (node (lf 1531963) (lf 963883575726948406) (lf 1531963) (lf 1531963)) (node (lf 108203214782563847118798886) (lf 140754334023716) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473719) (lf 104466222268430) (lf 3473719) (lf 3473719))) (node (node (lf 14966513807) (lf 131949717749765) (lf 1153043561538371622) (lf 14966513807)) (node (lf 8486466157489704943750) (lf 1144027563506122828) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584194637) (lf 138003206357080) (lf 7584194637) (lf 7584194637)) (node (lf 3457381) (lf 855780696156143636) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1384593) (lf 95666437537838) (lf 8560117995003019984918) (lf 1384593)) (node (lf 3154468899) (lf 1144046255204073516) (lf 140753059151976) (lf 3154468899)) (node (lf 5436448785) (lf 1022424876948422668) (lf 5436448785) (lf 5436448785)) (node (lf 8389566565) (lf 6493974566855176880140) (lf 8389566565) (lf 8389566565))) (node (node (lf 14027202705) (lf 9060712502) (lf 8560027928508030550048) (lf 14027202705)) (node (lf 3557187619) (lf 837768492777685044) (lf 3557187619) (lf 3557187619)) (node (lf 6376087639) (lf 1022408385213284378) (lf 6376087639) (lf 6376087639)) (node (lf 3260685) (lf 8559955861018387841038) (lf 3260685) (lf 3260685))) (node (node (lf 50031738707987) (lf 1080977169327194190) (lf 8560118002699601379364) (lf 50031738707987)) (node (lf 9224227823600260169882) (lf 139646433181750) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 62129454227497) (lf 140752723427366) (lf 62129454227497) (lf 62129454227497)) (node (lf 3547567) (lf 1153040261392826382) (lf 3547567) (lf 3547567))) (node (node (lf 11208532131) (lf 1026916379263352876) (lf 140750106263600) (lf 11208532131)) (node (lf 14027399365) (lf 1144046255204073548) (lf 14027399365) (lf 14027399365)) (node (lf 7449927759) (lf 1130517868967493702) (lf 7449927759) (lf 7449927759)) (node (lf 3441009) (lf 972880883537870868) (lf 3441009) (lf 3441009)))))))
set_option maxRecDepth 524288 in
private def p36906 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x85c384873390261cca9f6c9cd13a202229f1c6af27c60e0a60bc0f3011127266f485c70d461ab462b8c410d5e4fb434e869b0ae616842cf858d189e305c32a89c9138e13bc617c08905d60e3260bc6850bfa27244e393ef182e12245fb80890a06104c27586c5185e20b49bc93c2a7df1a142fe852f0a1e1b1441888030fca4eec2738c2ea7db37a43568c571392271c62085c727da1954328846f0ae609c42cf858d0d2e313c9f880890912305c28793ef03c238b29f8c6af06b60e0a9f7c6ad18ae1a142fe852f18821a8c339850f082e1b1441888030f4e1f9422193bb0776135c61753ed9392271c16c826d27da192c07f8699080a4f9a9f6c34d0d5a315c62085c70c9e163462785fd0d864fae9608390a7d320c49e793baa7cf05e404453e58a1e30229f1c6710b2a1a6c1978550a7c309ec1b353df8c1e0b4a9eec25304254e26356861927114f6e3b9877f0f914f6635686110d9d4bd629492f50f7d1b0e35485030d851ece40a87b28fe717e423985b90fe6110a3d4c7d70f514f5e0bc826d01fe02229eac77f0ee54f4e20284d8a7a31d7c9e7c8030fc91d3e2dc874f0edd4f3616d82b2a7970f542b453c990521da49e3c6a70d7e199c1b153c5a5f2206a9a0c6ab26814f0e24c84ff09e54f0640f87cea77f206c3d0c82b0f414d1e2979346a77b1a142fe86bca7770efc2ae53718f824dc29dcc2db07294ede20180888e4f205c3935331a66201a23f9c7f3103e1e8a3b3c7cb0ecd1bae375873ea76b17dc35e53b38fee16e29d8c60b0d994ebe30782ce8d831a9434386c08dc71b8c40e53ad88e618a29afc6a9082617a49af53ab8cfe1ae29d4c28b0bad4e9e0698468a74b1abc1c386190da94e8e41587bea6e31aa427b84f50b5e4dc29d0c6a70d854e7e30186c2a73b1a942f582db0d6e0e54980c81d103e1de23eac6890d811f063528829105a1bac371881b0f824c02373c6e70fa94e2e2f5938b0d794e6e25184a500651d2635783890da90bce99d874885df0bcc03f82eea7331efc37587fb0c5108de11b82d6a72f18149cac6a70d121afa9c9c421083e00ca9c8c6a70d624d3c9c7c6a70d0a17f435f45618a5e15829c6c5330c260f542b8538ba69e1ada9c4c3870d9d4e1e132825f0aa14e16299853704811fc63df87f109e619a42dc53838dd61fc42dc53818b72206c41587f08f8f1b9c3e3537f8bd24df628786a726f61ac440d86eb0f7e20a43be537b8a1e105c30186a70cb6197c35e849109e54de640f87c0892312443e0537790521bac3fd937585c6189a9b9d34d105d4dc633286bca6df14d429b8032a6db1a1c28886bc8f3b200c3ce536b88de11a29b4c62726cf207440f87fca6cb4afc3fd53638942135a9b0c4130d4e4d7e41686e30f8220a4375881b0d62197c27953598a664d629aec5f726b71a9c35f53598b8215429abc2e30c514d561038246a6a7034c145838505a54d4614582d2a69f4cec41446e58d4e1b929a6c8150fc54d2e14082b0a69309dc16e82b0a58b4b142dc5347877e15823dac7e510061ed29a2c0f705e91b9613b86e4a68716e43e2874f90061fda372c6c510621b943a782db05614d0618183628d7b1a9c35e533f89e610bc3df882b0f2d4cf63df933b9056206a99cc8030e9d4cde3a7880310614cd611f861504854cce02a823f0c2a4c22998c7f90de54cbe1cf83d8a65b010c12f81ff0445045602a8261057a08fa089c115022619f28a7c30d06ed451e8a3914907ca453a995d32b2222097488e532b84b2096c8945329a65245541f9914ea6530fd41f89150a28f0f9c1f89146a64f01040b88088a64b15941fe931aa64714cc2b385d6a29707fc110513fa642450c1f5915088b311648a583e3228511661f483ef227d0e8e22c83a307ad4c861f983ef22814c7e22c92b88003003c00083aaa1e743cc887824b21fd43ce128825721e54c6e02a931aa1eb096c12b90f4a63b01541318088a637090c01883daa6330fe42288492a62f191c24a531580ae0ff40445313a2ba188c8a953118a664c3e356867ca61b0cf41ae530b865e0d72398c8190e614c1e02a9306a613097c02a81ff04854c1e121801b01114c1602a826104891e3e40b878e8d731bac40d86b8a6071a943b487710dd61b9c40d87c7260313d427b865f0b521ae297fc6a70d121b1297ec4070111169e2d386b910361bac3b4880906c616d433745a78b4e16ac3378363101a20543b652fb8c3611b297cc82b0ed14bde9708524a5eb20ac3e644918dc620b2245c48b01021242979c471081e10ba978c3cf00654bbe9278ec10852494a968c52d0d06179c96852ed861a0cf2975c1e90582079a974c5310a9d4b9e38f88130e114b9635386c08efb1a9c30184170d7a199427946e98dd21df2971c4010d314b8695f87cca5bf1adc2d58362a5bb1a042f586b2a5b71a9c96d52d58d4e4b54375881b259a1dac371882d25b71b04361865b0b4a1aca966c3650cc24b3296cc82d25af207c3b552d58d4e1da441483650cce1b02969c2fd06c54b461088546a59f11c429252cd86ce16ac35952cb8d4e1efc3e086eb0dc6206c41686b10b4a1af2964c6a70c0a09dc35f92c78b7220b4962c81f0fe54b0e16d860507221afc960c777257f20ac41452bd8bd61ada95dc13906714ae61d183dea56f141420783bf08854ad603e808305ed) (ReplayFast.packedGroup 6 0x1f49fe541d9c3a50546a185231c4d506e0b58088a8330af41205415a80a382c34e47b78f6e1c6e40b871aa8034f3c3e2537d8d5a5052705c175280136062e385e30ba2014402b84671b021a5c9be8e0b2831202e40f880b0cdd382e70e8e0b087632caa0cc67300a6015c26b896f1c4e12fc705537d80a633ea6c0c5d100a2171c02b846700a61ab49be8cfb1b020d046dc4d8180aa36029bec8eb11c64df44835413897e25ba6b7c3970ed62fd42d0857327ea192c6b7941328321a7433f85e30a5a1a8c3399327096e0ea42a186b18fba205441086b08de71bcc03454199c4e368c33985d30b8e014c028805500ae33ec6598d8105a2382c26b9417855a12fc448471190321c42a09d3f5072e2fd43b58d6f0c9615cc06b80f901fa03cca0954158a36353470254138cfe178c29686a31b46389c6a18c911966058c01b808d00921ac441188030fbe15142a1825305320fb4a08c069015e502e37d86ee9adf192c34b8d6f01fa36e4a078da29adf1a5c32585a12815327602a805100a632746718d6f1af61304220896ea81736e46d1940b011205dca07c38f1a85502e2e380510ba6015416880531b72368c67d8cb31b020d041568880a81304140a04d4d8d5a35349fcc4ff0a02140c6054d4d8d5a30be6018c13985614146094c038a0e1424601476b97ea16342d08573072e4fd435686a30ba6171c3b586551a9a1a74a048c2f28161a74356848927f130be34e8c2f0912502e2778088985f1a742738c2ea81314b40288055137227bc4ec82d10bfa1a1445588ff045e140ca07855ea7e31a143468b929c630bf41818af89bd30d1c4178d69902a1d726a6cbf50d2e1dac2c685a1072e4fd46a68d6900de05c40b594091c62090c01885390ce64fc26a6c5c70ed6195424480f300da2fd434b858d0b424fd46f486730ba6171ca0482d1048600c41ec940b09a63532a05c6ad0ce6078426b851aa7e30ee425b4d698ba6171c044931d00a20b446b453e58d064cb640a880d0cdd1c1640b87049c6319cc2e985c705a20b3c0f180d309aa35367168c2f8d5a30bc6268c210a1630ea617cc2f27ca30a2617c50d0a2230423b5cbf50b1a16842b9839727ea192c617869d265a38c403e835b02d614e417682271a9a37a4160876a9a9b1abc1c18a791a9a2cda3b5c52d0d4619cc2e885c70d5e502ca06876b27e1502e34285fd09ae502c26a540fa6e61b12a06c6850bfa11a4233940b89fa0eec36293730ab94fc6357838316463534530476b8d0a17f428386c5106220b4401881f0fca1dac9dd8bad14aa2d9c9f4c27b268138c62d0858d0d3a4cb432585730a5a1a8c33985d10b8e502417593f101124c54160805313b2135c23385fd0d0a38c49f489a0a8131ab4357838d1bd135a635686af071a27644558d6911fd500e9e7876ea65b500c3568aed18b627bc9968b92a8071ab44f786af0a720bac0448a8106b60e0c1138b3d1a9b08446a64c2f97ea192c2c685a10ae60e5c29693f50d5a17442e384dd185e31344f78c5b280613f427384ef1876146c044849901e20bac2338aed077618043dac68b09861ed42ae54038d5a31342e885c71c5a140427f8c211876118c23484eb01e24c529f4c6c527d2260a37dc8190df538c627e8e310a1a143c4d08c09011203c42344e3189fa26e461480890a2203c42348c10985f2fd432585a127ea17442e38e31137230bc27e85090a0e3044614846909d603c40444e3197ea1a5c325858d0b4215cc1cb85390a5a4fd435185d10b8e38c4a0284ef1a864ff6a018dd4985f4fd41cb853917ea38b42d086970c96163435686750d5e37a4273851b27fa0f6c0188c2f02e6088419d940787063752a02c177280303ec04453fd8ba2171c231846703c637a2718c50300a2015c4ec84670bfa1a144c186c51062200c3f293bb09ce26825fac39727ea19c42e386510c9e1a6c5fa826d01fe50047188089263a015c2b593fd13b138c602180451c62357c29f8dfaa8030b6433f85e30d360d34351839126021aca9fece311b02156c7054d69845e35a29fac5c70b3e193c9f1c4050d310e5e1cb8dd497eb1a640bc869a872f2fd41cb869b27c6171c6dc93fd280219549fa94039c3a1a6c2c6859f0b421a7435685d10b8e148471684e70966146ca018089262a014423354038cea17442e386af00da03c4233838307b60cec0188220a803192c1c78da2a7ff140c61153fd872e4fee277869ca7f3139c28d8e2c935326a44d38088a65b08bc35686af071a4cb29fbc069042a4fbe39886eea65b09146b449c9a5ae1d6a1cbd3ef0b1a167c9f186af072e27246d1864b27ea0e0c1ad832f1abe092c6c0931d05d64c124e4c24d04a636046af832f26590e5e9f786970b3e4f8c1cb89c917eb06cc6a149c99b46039c71381630372336401c8e270ce612dc02283b9073e382c0d3804f07ce345403481070de71bcc09387f90e290e5e9f193ef0c961a5c7138e1d05b216341a6839713911ebe37888130f5d0e5e3518bf50bd21adc40e881f0ef2148c1cb4bf58d5a2fd45fc93eb271d4fd670e8045007e37ec6488429129d4fbe2e386510c9e03fc9f78e30a7e70c641ae53ef84da1abc1c182ed06320cbc6af825727de37a29f8c5d30b8e4c74044805105ad4fbe15382c1057a32cc6c081fd27de06ec64853ef809200dc04680d9017e)) (q (ReplayFast.packedGroup 6 0x45841178955238e0e04461516191da19fca1648e1a86a01ac03c801b047e50a4022876b22c24ec4305851911c150de181868d0932169aa01c3030932472634785a691c301d403c807b05da123432a47f18d4a23b447788e911c223642f1867f0c02105c14087f0a2c301ac03c801b047e010c0228903115a27344ed838d126a14b4300868d045e47248b082810a7e4d04a01855ea86b50bca19c38923a550c602080430b7222c2a17c041008616e446a4373857201143b5806b003601e411f9429237e0dca960d2c1072546fe03b831900f20d748df53c98e4e060a8dfc06b00f2006c11f8681237e225c9e4889aa37f1a04352942d0d120d3c96191bf045e2192a16c8ed11de4f262f1939086e701ac03c801b047e50a4022876b072e0dcc8dd93b103a2474a8ddc077063201e41ae806b003608fc48188ad139a1f7e4ed82fb069e14b4300868d045e46ec1a285730ec2157c3bf87e686e701ac03c801b047e50a403b831906ba0ae41cb83732792240c1c688ad0fbe276a9e4d3b10f6a1464035807b003a0f6c03b831900f20d749e4887f1136223c444834f077e49129e4c6810d4a1ad440d93c9105623bc48e876928570a049a046b58d4a1ad29e4c82110362054415875d0ed24b4c46c868d045e508a969c28125a50dce03c80450ed601d41cb82ed27924ec430591d30caa005c00e837306d650aa1b9c041007e005c00e81bd06e650ae2eb844d08454f269e489cca85316348b154278bd64e444df54258b1a182432853c980ea01e41768043115a21dc16d821122ed4cee24c850d09e94a16359933b2791493e9279258a5034a5429f92868f4f200c3d3524f8a7e493a8dcc50d0d791ae635c87688dcb209c374839085730ae433b86790dca15cc022876b138e0104021887111f61504468833b0d2e12da2a0c2110a8142461089424901b0c5c33e47f7861a0be449687e38d560a041b147df845e0d3c8dc46c5906a4e3a21fd3d128450ae602182b923261b943f188fb0b1a0e14438892d27d21dcc3bf8835087e275a361c041008616e61868381067915062f3852d0d060bec1a7854506421f7c401875485731f8c438860f0dca16344eb80450ed6271c03b80750082010c03c807b072e084446888fb260e0ae42a0833b061a24b49f487730efe20d421f86cf271e27b22a0c87111f61a342b9852d069a1a5c2a082cf0d9e0a2c4f6892d0d4e17f418193e90ede1db43b98803102a1dfc3f2875d106a35bc1a386c5077604ec27e84c109b226722a0c871070a24b49f487730efe20d421fc9b5071627b42fe86c285731b942c689d7008a1dac4e387e310e2084446888fb0d1a179c30785730a5a010402183970c96150419d830d125a1aac13d93e90ede1dcc401877f0fca1fdc41a82b90d9e27b42fe86c51ade16e427e83bb081a10fc2318980857321c447d860f0571150603b807b11f6179c4eb85730a5a010400c806b003a01141a68697101a150425b84a1133a0f6c0a782b9250a4a0425f9090901b23ec10888d10d1a179c29682b90d9e27b435385fd284e24b418193e90ede1db43b98803102a1dfc3f2875d101a20d46b783470cde1b141dd84c10276125c26b899ca84f0a2c1c0914e85730ae41c2838b0bae24b44f6840d0d5609ec9f485fd0e9d5096341852d0bce0b6c13b8545053e1f763ee88150e851f8e372858d13ae229c3008573008a1dac4e3852d11f61a34117855f0fc620543a688710f7f0b6c3df542385f60d3c1a254218b961952a0ac67b096d502e99c876ea7fb08446a546e58dca010c6ae86e5008a1dac4e38df90a7e38ba9fac24b1af94756a058068816b01a4a0580b4a3a7182c36751bb808601148af91bd0a7e46ea8b1c6090ad51ed628b93b08dcb01143b589c7072e1b944f693b10c161a6436784dd0f69360697c87768f6b13f4296806b00360074021804500f201ec28b8519071626d44ce898107ae229c11f88fb0932181c2b489d7077e08bc3da91630a7e474a5fac041008a12dc26e852492ab14b4021804522d2157c29f91d48f7f09dc15846e58dca2604306864f08de1a64273899d12aa13744b089b50d4e104c24c84f30f7e20ac3e6852492ab140c4da46e58a1210d4372860f0c9e01d403d848c8dcb01d403c88710dca275c30482ed0ca11b9634288a70c0623ec11786e48ed714c43b547f58fc620543d2476b8b2a153a351c07500f20bb21cbd3f5072e2fd43b587f50d4600fc0228d8112c11fd63b58bf50b1a0e5c2f1867f0fea00fc02286ad12aa36044b44955807e01146c0939112a91fd61cb876b17ea4fd4351c64b0b1a15cc29686ad0d4619cc35793fd0bca50544da89ed125a275c438841304f61a142fe85b90fea1fdc40a88030fc61f142ae83bb082601d424693c3133a1454a0ec4e709a5505602080450d5a1a8c339867f096e139ca0a887710b6219442a84130a061a1496593c2a82b00fc0218d5ea80f200c3ef4d5f9b46357c14c8c90a7fb25a44aa89611096252c34285fd27f91fc635c87f0a7fb140c9c54d819c3a37ec2148c909adf17f42ae46f190261bc403447af8f5e01a23b5d3f517ea16842e38d6f0caa0e5c3b58d81282a15cc29c86a30cea350ca0e869727fa02240b986b1280d4fbe03493ef04251ac633f85e30a5a0cec10686b10a89507e3ee88151041501e3579406a7fb) (q (ReplayFast.packedGroup 6 0x2fe02480be8187012406140c180920302062c049018908ce0268232846b013411a4231809a08c2096c03902590ec601e83b0843300ec10c412b807204aa093c039024d0f0e02783c2878b013c1e243c1809e0f021e3c04f078d1d0640f87408f33207c3cc46f590561bd23acc82b0eb100563fc80148f131fe43c447358ff21cd237fc7f90dfd1f5e3fc87ec8e171fe438547b18ff21ec23c9c7f90f251b7640986dc8f0f204c3f5477f90261e1a39dc8130e751c7e409871e8e27204c38947618efe1d823abc77f0ead1d1e3bf87468f3f1f5c3cf47cb90064eca3c6c80310010e7640a839c8ea720543a947758eea1e323dec7750f791e563ba87948f0b1f2c3f7473d8f961cf239bc7cb0e6d1e0640c87848e53206439446db902e1b6a39cc8170e7119be408866e8def203c33746f5901219ba1cec781073901a637b80688ddf1bd403446ed8dde01a236fc6ed00d1005636f80148dc31b8400a46dd8dba00529cfc6a7273d0d8e355836286cb1aac1b246b78d4a1ada27bc6a909ed13ee35484fa89e71aa427944f58d5213d227cc6a909f1151629685448a8f14b42a351d38d5a474a8b1c53322c54ec635693b0a6ab01549aa533384be4cca99ac05526694e1e2989386a65f015c99753538c364d4a9b6c60326d9453e357914ea63f015c98f43a380ae0e8a8a5c25f22954c961329324847f015411f424180aa0902121c0550485091e02a824687b7015c1ed43df80ae0f7a1ecc05707b10f5e02b83d687bb015c1ee52b980ae4ae2368c6ad0da11b3e35686ce8da71ab436946cd8d5a1b3236ac6ad0da9091602a82448443010c110437f8d5e0dfa105c53704150e9e29a83a681ab014406a45718a6615c20a7c053029d02e601f80b88aa314c42a845558a6215522b7c5330add15b6299856c8ad714cc2b545698a6615a210fc043043d089e02182268447010c1114225808608921dcc04507710dde357837686f31abc1bc437b8d5e0dea1bec6af06f94b7635292dc8aa714c42a945578a62155aa16c6a528594f2e35293ca931f010c4c7476b8bde1daa9c2c05527091b6e36d8014a88b028c2eb412580d2049438886eea8870d0483c51e1a3c2188c8ed5441a8820b7c1718a04a8832ba416d8a7ca87f0f6c29a83a50cf950f633e8121286550ee2e78291051e19f4a1bc4a7095200caa1ad13724e6148c93c54338b9e1734054936ea86346b48f1834120d545ee89b9235071e47fa8afc34f0a8208448bd855b22bd157e2fe855ea85f014402a82d0a85b1aa43558bc0a85314c42a8869b04d2406aa13c5950d31500e2f38211053d4f2e35486a718994f0630685330b1a4f2a940d2812757015c26c53898a5a14bc62752e3881e11c4223524da49a0e3c8ad4f6f9ede0ab48e8454fa5c6153a942c4e70d394a0626c84d5074a0f628dfc4a1096d46ee28485031821460621080cf015145860b6816b0d39406e34c869b202b05e41ae4efd895e19f24d5c4eb09b1263e0388023044525de80d8efd08764052414c60d091219523b9c60d0b3e121c32746c58ee61dfc36247f18a5e180434687f0903b4f0440e47f1845e157a3b4c6050dd71a9494246bf8dd61da235cc67f0bc61ace35286b286e714cca1442b986e6183c15c86a5008a1dac1cb87f10d7220a448c886104f623b434493410ee61dfc41a938f0d7e26fc30185330b1a15aca1289770c9e15a415b844b264520a615c86b906e61fc4022876b0bc619fc4c786a50bc619fc359881b10561da402180452722464c414858d2501263e35286b3103620ac3b480450ed64e444148533135520a68b0886527d2247235cc2b906e61fc41cb86b90716474a3aec8150eba0d1a35cc6a5008a1dac49a89cd10ee240c2f1867f0d724fa23f8c6c305720dcc3f89389285e1a94022876b118619fc2f186b3103620ac414807700f20d7434d938f0b1a23223f8c3190fe2263c1c18dd0931f1fc429982b90d020c641b980450ed601dc03c938906ba46023f8c31900ee01e43f8838306ba263a4aac7550e8b200c3a247f185720c641b9807700f20d748dd8077063201e41ae80450ed61fc4476834f24791fc61b9938900ee0c6403c835d057201143b589550d3616343f8495580ee0c6403c835d12a946ee1c38681008a1dac4d59181a3022734a138860a3031fc44aa49ab8c1e16342b582bd28491fc634085e32722010c43287f12859263e02080432312401418d923492ab010c48188770fe30d3c108918086e70ae4022876b072e0dcc4aa8de700d601e49c28533071a4ec43da851909fa1fc444b88ed137e08bc6bf47f180d601e49c285330d4a19fc6bf87f110fe220c44d888f286e224a3f8c6a50fe208bc48e89ab2806263a4aac37323762554361887c92ab01ac03c93850a6650c44aa8d7f045e0e0446449558a6635944aa822f119146ee1b98533057201143b58397237e01143b58533286646ea470c04100861f9665f8d4b063636921b9c2b9008a1dac1cb837311c21f9435d806b003601e411f838d28524744a1a86050d4a4584344822f0d7e26fc41485e3275550e630686508fcb2384022876b00d6006c03c823f285201ac03c801b047e1f94a1ac897113623be2f1867f27211f96352804100861f9446488ef061a1a2419d834d258621924aac04100864bb23f2d38f1062200c3f286850c0a) (ReplayFast.packedGroup 6 0x15d49fb44eb85c60b7cacd40b5ab2e563416f9449267e200c05a915322b64c4c23a851d111222348ab84090d2e13ac04440b5ab2e563417182e705ca0b7c36685c528924cfca4781f32b3a1cbc956927d08ea11f4240888b016a06ec775472f89721ab4290851f24e64aac0bc872e9007565cac682e305be1b342e29449267e12e4a4786ad00fa566c0f9959d2b324ab4939851f25561cbe3f691a1048a0d748ed831906620c940fe867d1006407c263872f21521c6c40c559d871e492c290924cab37454caccc47513f1565e99f95958c3a122aac9c08700fe124a9f1c40727c5563699f861d09165124ac494492b1a564688f958f836647faac6d5892452562e2909220ab131874177558781fe124cac2c08705e9560e2ee95818d021acaabfc78d0ef555f612a803b0096055c998557b82be041425f8142895b12b433e557982a604140939573018155de0769538aaeb022c06155738e261c22ab8c54d077155be08e867caadb0414093556b89ce0f6a380c06500c2019c10987370e2e1c04ab4c129001602baab1c06500c200340089562aacf13340a755658dfa02baab1c0af2ac353ec093555f820e049a059d5530165557640c955b8e3a55663888126aaaf01940338217025a555639b8716aa930234aa455538df61c1aaa8c1292a1a0502aa7c07d0919553604680c2aa930304aa48706aa9704340c281410e3e1caaaa4c6fb01614f1e95f92f9278d551e9ad9545a5b20d8a978d4372a3a134c0a692f0aa87099c111554182720ce419e953f84d20882a9ec2fb069e0c82a9dc1552a4e0434384871f02814ede02293b6998f00e401e8cc699c701340258ce2aa73026405c553781a60e32a9ad3c527d154ce2818accaa6349d49368521226154be9cd84b6aa0f541c1c846678cce0d8aa96cdcd0a3a3712a95c10d027d54a606e80db2231549e04a80c0aa4b03a406f8f22a4230fc41f592109f9300e401e803b1f91548e30282810dd554861f88e169c0338046bb855b1c45547e37787850b095476a1b84d4aa3719ec26a5519824200caa8bc28105654c2e1fb930aaa2b07f410955138d022c9a9ffd3ff1861544634494c6a5c34e849708528aa1f04a4a86c7110e39542e30286bcaa131d4c19155078e821de2a82c47117cd540e4008a68a9a70a2ca69550184ae4cc2a7fc37b0b961b3aa7ec0af29f71bfc38a54f985fa0d92a7bc28b06fd53d699894f48f6f1edc27154f58f76138aa79c68725c953c62f486b6a9df19942d784f2a9db0d3c17d8346a9d720cc41292daa9d3196c35954e7975611c45cf54e589ba521aa71c20d0752155aa70c61307aa15a2a6fc2110d061512a6ec6052741536e1088320a98317a4a6054d98bc617ac53854d78bd253563e388250d6d534e1c0914ea9a32c342388b16a9730e04a5c54cf882e181c22454cd8cbe511aa65c6110ae153269c985d6a98f1acca62d34f25c916ce2d984f2a98708bc15854c18bd6291aa5fd3730fe152f6346822f0fe24f469e88344a97714bc346932ca9730c341bc533b8c0e4ceaa5bc139096d52d6148837aa96715cc2b554b181760b4aa57c6f5103552b63788708a95708bc8e854a986060d92337c7570cdd529e1318244a94b186436754a382de12daa50c2db0721527e03e8494a93b0c3419c549b8e221bb2a4cc30d0cf91ebe3d78484a92f19fc3595495851e524e148939aa92305d4044548f8c221b32a46c5eb0d654b2e96584f30b5216bc359934f0d79522e95f84f30b5e1af2a44c6990ad213741dd84c2a90f15cc34c54858ae60eec2b4456f8b1215baa3ec7c709e915be2b4856f0b7618549c3947d047d520e9a786b2a90318542b4547f8406087aa3ec1ff0aa151ee1cf83d6a7bb511c23893dd104951e635993c506c951de30883fb081215a2a3ad153229a10ec7985473894219f2a38c265047d51be0b8835ca8db1dfc1d8546ba6f213caa34c3ab0eea01a2a33c3fb07fa1a62a32d157229a12fc826454f8b36153aa31c28b05ad1bde3e386f6a8c309c42d1545f87020df2a2ed2b528b709b41ae54598dde1cf4118545785a60b541448242a8ab130c3d987c2a8a70a2c1bb5451a49a48a2a27d09b097e4a42275c4eb0d39513626e86a0a897104c40454498c321b32a23c5e90d65506699e86b4993b11c464e540d8bd24f0ca04d33d0d654f863d387c4a7bb1b9c29253c389324eee20984f2a76709bc2d1538b882e13ca9b0c41309ed4d262f49390a67f185c36647a58f4a1ecc261533b84ee1f2a232c5c908c94c2e1cf83daa5bf1a9ca0640b5806e02d2358c6a50d611fce20787f2a5a71aa499f52cd8d4a4e2a2d3c6a50b4d4b0e35292dea57b1a9496652b78d4e4b0a2a7c5310a9d382e34593ba9adf17749b0477d8a1e1df264ec5ff256d157e297855e9057015c64e481f8d564b4a40cc04b2811205e2978d6e8f6b1ab43da481580aa5062409c26d1c152046353933a901f1aac9f048098d524f0a401c03b27b9200635292bc8ff305ac1ae47ef8bf64d2211bc289046d1f5635387d48fdb09a498547eb81ee0bda1b3c6ab06cd150e29685428abb14bc2ae42158076085210bc03b042d084e01d8212875b00f41d643ab807a0eaa1d7c03d075d02ce01b80b2815f00dc05740b1806e02c20a1c04b028505060258140828b012c0a2413f809604fa094c0390251)))) (q (q (ReplayFast.packedGroup 6 0x36c65556538c4634c2b28c15f1a69593e0a9963f820a04fab1dc78d0f894fd6b1d8df707d6385a6add63f27ea356ab26c0110425333e0b1815b199d592e38a8126ac930384b23c08f015d550e29885372a85591607580dd1955590e0e782d6ac83370c2918dc6ac7f095c1288d44ac7b00f401d8d4eac770fcc1f78deca7df07f49f75639886a580ab1bd6370dd9320e07080e9190555a637886ed0dfa1c44ab456378e2204b2b1ac0db2c671bc438480c0ac6300e401e8cc4997317142e6846319723342b17c715025158b61999600ac57385c2918e22ac53026406a4d9dac5236741268d7cac53096c1288d60ac2b0fecb0a4e1f9c3e383428f8e129c3f148c2908e1eac4f333c2918cca99ab1c840a04cb98a6633546658cbb1972188c6648c1b8872156c60d562581b24cc2b00c5310a6e5802b11c53f1a5158860aa8140ac3f05acb0ec6770a6614d426b84d508a20f62b0dc0c908d1586627f84f5893213d2b0bc7850ddd5856299853509920f6ab09d2d706c510fe34687f1045e10fa712ce251c36148c6a0561187fe0ee2b07cd5b19aa0c6c6da560d87fe5812b05c5310a6601cc03885a2ac1336d41c78d9cac0f352429f8da8ac0b03e424a560381f21232b00c269044557fe341853f064157f66a08db7071e3682afdc27106b957e6203864b01fe124aafbd3e91b020e52afac50717615136025944d1e2d57ce2dd85c305a551366598cb1009e01347bb8f43289a159434c869b099a568aaf6c207062d51360268f43009e3ddc6598cb1289a090c0168207099e57b40a7556782da559aa26c04f1eee021c041944d1efe13341ed802f029d51360268f4304c60994a2655f1894212940a755ef8f121eea267c4cf0cf957b60428083263557ae1318242abd307fc10f4a8b8d0219fc545437786260a3c1bb55e78ae251c42b455e58aae09ac97455e39d8a461c14c91faabc3014c02881eeabbf160c3c28716ab8b09a4113542586e65094aef82612b89577e304858d0c9d5776385872cabb71a1c24c92ca8cdf084433746598932575a32bc6590b76195a705c52f1c15576699e84f8abaf1acc99e938aabab185c28c8748aba752349b393748deb0bec34786f4aba30f5426951b98d0e46e2ae7c6e30d6557362078442ab9715cc31255c9a7aa20d49ad55c784ce0bb2ae2c0ff05d9570e171829ea6eb17849ba55c18b0e1824327466faa7a0bec33755bf88060ee2adec27b2a8d56ee09d8346a9ab53549c555b99b020e42a71c79d0e8a10aca71829e8f3f1e7c40255b785c60e42adac5f70bbe56ce23e8624ab6309ec1b155af83fe08faa49c67b2b1a524c1be53778ae64ddc9ad55ad8a9a12daad5c407092556a695f935a9adf17dc2818d6f0d79569e188812f06711f9e3f38761069556962d082b901115476245849501e611b20a4c02d004e0524a8e55a382d656860a7870d8236046433e400b8026002c21d80c107821e54386559f820a04a2acec5710b455636189828f06f915ee1f1839b024e15ec1d5548f81c200dc0ad812d0e2a1bfc998800301614abe0708037009604143794725880e1254318c63d0c62175a235c7950e491196232846a9007013c02590a28e5f184436a40b58a464ac2059c0b3016a187499f94490916456c30e92ad0a464ac439782ef24511f4e1d587750e051cbe3978697249902d605a87d305be4cfca2484ea8fa702cc30e87d308ea200ca2492ae90071f4c21a80b5291e18741ee8803092603fc079921908823d52401c7d308ea187491092a108823dec40182ee8fa718743e9847d28925634acbc2ef2441563699f848aa55f020404382f5223e488428f8405244d2b0e07f84948fa702cc30e87d31586148428f94492b1a4abc0408087080a0bd4910558d85de489a957d33f255e488407c8492a55f03dcace4ac3a23e03dca24959c8fa702cc30e87d303ea120c88f8e8d22a603647988803267e561a3e9c61d15861f4a877c13f002208c2561d44905dd200e30c82c10da51f4e059861d1d66447c290851f2442489c20295491eaa03cc99f8492816702d4acb933f28921b443e980fb01de523c04083dd100611f423a80f501ae070c56190ef24523bac1718f81012a02cca934ac3816a4cfca2487d301f613ac16f958e90074ab47bd922125420b7c2208ac30982072485447d38d9a17cc3689597100613740e181c9039a4abcac687d31ef5567617a826d27a709bc34d47d3a1d2025485481f1036206cc0d6852b1dca407c3e981530f1a4f4c282959b8a02552a9e9c0d901824f4c38385df0df618a4accc2e3015d563623a848308fa06c40d98f6b27a74f4caa48e7aa7a7549c04a87070df602c476452afa55a43bc7c08475090611f4a9380950e0e1bec0588eeb035e49f2401d449267e565c30e93d310064abc16f92ad27ef11d423e8ab4a7a70bd4136826f0d414abeacb9449267e02d440182df09d5478637e80b091170ff41ee4803a452489c28e92208af71dd438c44eb89d613fc2828ac489d72b342808ac2816b187499f86d1016a13ac07e81c909260fe49e944ebab1a0b8c16f9449267e13ac95689f90a0227f2275d58d05c60b7ca24933f2b3102d6ac682e305ce0b9416f9449267e523cacb80b509d607ccace826304e209a48f0857b0e5f4ab431192b28af7013429092af234207f4500803b0af6) (ReplayFast.packedGroup 6 0x3d1c20396d1011247e40b4829b029247d214dd06b0e32088e3de96d68293008400c802f08a60f5c0e78148830f3a940818fdd024e1c5437f870f0e4e1c6cabd822322da00e4ad6802700420064016802f1b0a361c6c486f307c25b84b5a968507da0f9c8f991f507724e6c2a4870d0cfa41ac08e90c52daa023c8d680af03fa0a6c14b8015082210aca71879b0ede0e7424d849d02864d040c356b59fba55ec08195ad0de6049c387871b23f25acc1f08d871b120f8c1f591f523ee5b44386911320d61a5cb5a56e18206049c38a86ff1b0e3624058808f218a55be08f956eadb71024b6d56df81ca5b0aabdc02d2af55b3e02786f2aaf7013c02691f52daa46b2111c2232ab35b3483547839b0e362433e42239fba361c6c4878323ea088c8f9957b02a60fb48fc8019020600bc1f591f72d2647ec1fe96d12226556498a955b2d9d55661f591f700c2054c07980f91e8e3a9404695590e0e1c7406085052c415b460bb80fd2d455b3e0bb911302f25ad6081813b2c4204fc25c9325286155ee016957b043d56ae06b86f2aaf73f743c191f502a6012c01c95ad004e006418c83112b3e0ce438a933101ae4c5405c81751d4a0384889552f804e008400c802d2a5d088e0138021003200b42a6939b2d6a088a3c1cfdd005e56acabd91f90f0647ccab8c4032ae11e0e0a98103005a0e6cb68959f0632088c29c83af2d9e1e0ab68c1030e1e5b3e38d9676aaf756acabd8fdd005a1024b6791f32d625b7cb6856b18276008400c802d01ae02240bc81772862444c11f80db2d615b7e29c839b02a6012c01c95ad00d21dd41d755ab87ce0f8c8fc96cf23e555ee7ee8153009600e4ad6957b23f21024b6791f3073656ac26091fb2dbe01a43ba96e10a720ebab70c02d2da35b4411156df8042006406b808902ee444c07080e901b63a948fb8f4708aa580aad5c39b0812012cad68103004200640a187210f264cc41e080d7086a02240bb911301d247dcad5864723fd5b7623583c4ada30c440138021003200b46c38d89273619f2b67c02d0a9a088c1888697067155ee0a98103005a55ec38e87112da247cc2a696cf04455b46abd871d0e22054cb68959f0a720c6411155ad9b0e362408995aca5cf4b9c09f56d187365b44abd56db82ee03d2ad6d5ad2db60c4419c56db805a56b48f1825522da093c8d682490446090cad691e304ba16248fe55adab5a47f412b916d005a092410f802d2b5a47f412b916d00420064013939b1b0e3624b4e56d9aa7247e2ad6c021003200b4013939b0492361c6c481311fba5b648fa96d5235a092c8b6969d0d2e56b411156d9ad9a41ac34b91f9097e1a5c8fc806700c6040c3dcc4e32ab21ee2b6bc4bf09c55b562b28242ada7049c7ee56d18e3a1e041d756cf863204a2b58d6b11e8d5b366c38d890e195b2e12191acad93039421480b0ad8f023c05856c58a2659fab5fc3e507815aee1388088ad6712c48f95539aa725acc8fd81d123e158fe0a9955b2c7d5acea9c96bb218a5afc835810d035a06c47ee8ea502a6023c093870f0e361c9c40c81850a1647c40e696b31e8d5b0e0d88ea4ad83098c1ae56bfaa7205dc6c38d892b415af606c8429087a5522b5dc19b2a715ade04680d901815ace06c9578ad630b2c8f856a78b2a17bc3285539a2265a9c25984b11fba47cca9c96b123ee0facb59869523fd5ace8f196b322f65adcb5d86f304ba1a448fe56bb820604140a7906aad6f361c6c4804b2b4241aab59c16d02f241ac8f1804b020a1bcc093870f0e360d4cb1f56b1a22654e42598fdd096247cc25596a72d665ac4835804b020a049c387871b2c7e049c38880391b0e3624b5b86970d2a47f41f786f30492095c8b6969d20355ade8f1917b06a61a4437683ef23f95ace8899539096247cc2598fdd09565a9c6c38d89005e040c093870f0e0a1c6cb5991fb2d2647d402783e30de65adcb1f96b98e1a41aab5bc2491b0e36241a991e302f20d74b5ac3110cf95ace01784051b0e3624386906b1032141426091f507ae114c7a395270182431404681a51d4954e606b80e101b63a94a9c8f46ad6305b40a756a782a25a9ab57c6d723a55ab634b869122f55aae1fd83d6ad5310d422991f5073613041e056a782b605547ee906b021e053a369c6170da55a96389812cac73036c38496392a4d5a8e00c802101115a861018316ad3f005c00f8088ad3b0c9c33e569b880a5a6607e848cad2f0e841dc5695880a0f641b98492ad27101422884c907ad4c5e2039316ad230c9c111568f873e4c2c1eb968d8c2615aab45c15b2abd026e04d809d0bad5a2612f95e8ad0f10ec06046f380721bcab42c03902be0fc437956838942136a07ac03f01ea022222bc44f08ae175ab40c405092959fe30b86d4acfb0e2c11f53c784f64f1ab3dc513267d116e344834f27d64d6a161c45b08c2175a15dc2bb0586175ab3cc70f024d59de25f8140aceb03e404e80b8ace7041c152c31b02510a7614e85ab054959c602683e90ab61bbc39e8234acdf00ec0ac804b07ea5402b36c3dd07be020401580d4acd7117c1eb5669849607f410b566784e209a42a856658942139c25b566381420aec06a52fd81fe4bf2b30c03d07da4cc2b2fc095017d59766c3838f1b49596e04f936eacb312fc06d953a9a17342c2918d08acaf36b42908db0acab)) (q (ReplayFast.packedGroup 6 0x4be41b156cf8a1e13dab66c5a50b56551ab65c5170e5d4f9e13693e6ad87099c17b55ef82b20e6c25f83af2bde138a263c4c7029d5ae61fc845107b95ad6016814ead67012c0ac86f0ad634ba4110566381e20354b319444ad5b145426c56a98c1a194cb4ac5c108d15a4e30d8466acf30594378477f807a1dfc37880090755558e2e585d508d91c06ab18700acd70c6c096563f855a597a97ec26f25f958e605380a50bad56b607e8494ab370c3c019557b80620882aacc0ff091954ee079848caa7317a4209842a93930c0c1a589c906c5526636b93b0a8631abca4c53db8c320e2c3675367861e0c449c952e78322063c9b752a9881e10aa951c2e3291a478e9b38628a35b0b7c31351138a6a14cc33b84d31efb0fe41ec42d5aa4e043497342cd85aa172c1664d898bf60aca3c1cf7d255210ec9514719820a58fa2c7c1532ad9044e2f78550804f55646c38d89004e054c0898fdc823f585c2c04027804e12e408f96d8854b0f5cb4683da828f0234152411f823e009c25e91fb097e47d40178147010e12e41eb845123ee0fc4b358f47086a1c64025813b2b5a040ca9387090e3e1bc409f803b22da09a412f9430804f051c081858f2226009c8fc8159235a478c134827122da47f48f887831fba0504390966f039a06a47a380d91d491e0e01391f902b21e0a013c02723c646b60ab858f2226040c0a0871d0e2206b4b6942a581b202c2013c58f22260a9409d810323e2070c0e681d11e8e009c8d68140804f009c01680190042051c03f9539286e431404a8263005e1c8438581b11d4a036426d80c1086a5a52152d1f7054a46b60a991ac854b0a948d6c1311fb940561cd96be854b163c88996df0096206438e87210e2200e4ad69331028e040c1f991fd04d609c48b682a523c51e0e081955c8b1f163c08fd0c5023e04743c1479b87de4cc22c7c1032c421c7439087110f261e6c7a3901523ee163c030953b27b646b48f9553b828e01fc043848ca9c707f411853db88aa5aa48fd458fa02a47dc025815502065884390879b1e8e1c743888147010e56b401791ad23e600f499883e307de47d48fe845307b2163cac951ad896a5a2c7ee50158096055408196210e4256b4074852323f25acc6c2c03d07d64cc23cdc0db2a7610d408196210e421c2c0a3807f010e00bc3cd91fb202a47d41eb84c923f2148c6c2501580fe021c14d8d85891a47da3e9c39b07c60eaa3cdc09501b60554acd953a828f04c40a3439d87f6022214dc0952d0d0526047803701d2055402586df0dda148438d87270df604fc0a0818503065924058849927d24f6c9dd4147ab5a040c01080191fba05248fe839d053647e41fa87d30f36051c0b48d8523ee03f404483f92d9e47d26c2c7d3028e05a43cd814923fa0a6c8fc83f5073a3f74ad68103004200643798127009e0124001871523ea3d1c37f80ef01120fdc8f996c92d85051e14d91f92226051c29191f6828f1f4c08b81bd1fba1f4c3cd814923fa0a6c8fc83f5073a56b40818021003203e4379804f23ea0fe40a380888f3736148fa80d70fa605248fe829b23f20fd41ce8fdd0206008400c879b011205a488980db0f723d1c25d81df23f51e6e80a8d8523ea05248fe829b23f20fd41ce8fdd020600b41ff91f3073659e43c791ad0f360f128d6c29b23f21f4c6c291f5097647ec0ef8f4701b6072c8895015a3ee03a407296c3222536163e9814d053647e40178d852226148c06d91f71e8e0fe422983d69b0b00bc3e98d8523f6035c14d91f902d25a8c1fc851d23ed361626887188fa705248fe829b23f20fd41ce8fdd2b5a040c017906b00961bcc3e984b9097a12fc8fd91f50e331c641fc91f701d2037c88981cf1e8d1f4e1fa87b88f3715642ad96ca8e330f5c228966b23ee037c7a3429b829247f43cd91f707e60a6c88980e90e3247d41fd839d1fba00e4ad6802f0fa60f5c21a901520d6045c8628d851e8e0124a569526a02b03a4ad6810300961bca3e9c4c90fa53616889845f0fa714848fd479b8e3247d41fd829b0292009c0108019005e5a4c3cd80f308a602241ec80d502da18542b582cb031207a23cdc29b0e3247d41ce814923fa444c7a380db00923f741fd879b218a444c06d80491fba00e4ad681bd096258e48f983ef0de11e6ead681031b0e362408e86f307de12b48f94719873a05248fe8fdd2b5a040c02783e90f3647dc202871920d605b4ad596a28e333f743cd91f7080a0e740818021003200b438c80d72d62022409f81790e3a478c388812906320c6c10f916c8e333f740a491fd07d2013c1ce80392b5a1c623cdc14923fa0fa4027829b22260e747ee95ad020603a437947198dbe1c6c081813f009e56b40a491fd07d20e747ee803926621c54081812906320d3c80a91e285370e740a491fd1fba0a6c8fb96cd20d6012cb6f83f32b5a040c379449b811e5b22208c08f01ca4754b64439d9fba054caac429b880a5b420c3c4290fa65b220a4cfdd004205240c3815b02be444cb6d91f8830f0524010818723f25b6cb564187853647cc20181492af63f74ad68103005e061cb4291f72c1a16541dc4187830e052214dcfdd0206049c38a81492af656b4b30818783ea06c488941499fba361c6c4814902a65ae20a4cea51fba040c0108019024e061c06b806101c2039406c911323ee) (q (ReplayFast.packedGroup 6 0x58d602496348f3f1e7cc0cc413085d605e0ad86f2b02b028c1d05813a7aa4fa2c08c4050919603e1028246a5f7034c97d52a988e24aa2c06c7cf0a49602e2fc84750c4960262fa8624aaa30414aa85807a5ae1f8a9d6c5df275960162ea97dab007140c6245801a83e1acabffc39f0771590e0e89642affb032408057fb8c1a119abfcc66927755fde23a8628afeb11f42ef8628afe717dc31257f18bbe2922ae6c4712b995dfe304977ea9931834a6457ef8a06531a1a5c04d00960d2a3f4c7310fd15fb628a95d0afd71aac13d85e10f955fa620992c897b311d423e8bd8960b11f458257e78a124e7abedc61b2fb55f9699784d6afc70fd437857e1a65e12dabefc5d505a15f7628193baafb7034c16857d98a3e0e4a967c509259d5f5e1ea84daaf170c0cbc557d58d7e0a822b6c6090ad95f4e1dd8442afa3062c06681ea82cf059c0a757cfad9a520abe6c363278a1acabe5c5c905a15b5e2fb96d6af931d4c19043d387a615c2be3c37b0b965df2be2c5dd0d655f0e2978601268552be29694af0d715f06029805103c95426a848820af7f09ecae457bd881e5216312948508855eee03f80c728ad16ce410881b265a4e8c2d957b9859a0994a2b57b782d6053abdac40709195ece14097a4ae2f103cb8b57b184ca09123eec5db05ba537c3ee9402aa8f18141409546af5f0b7431357ad89fa4b92bd5c0d30c364e9c2ea82d2af534be43ed57a7890e0222bd2c607081e4e0aba1c4172e855e8e2f792e8af4317f42b0476984f617ac3b4579f8bb61f2abced767011158fe06e963eaf37080c33e57998c065ccabcbc32b0cf95e5696b85b52589530e13b82db29855bb62f596ecaf274c04a50579187aa184caf3578f8c0a520abc6c0d305995e2eb6696ecaf1317849ab57878c0a4d6aa83c6052b52206aa07d6f305b6541a0f6c1ed03d2027c06a4db9a81e36e29d4c60f27515cce2f59482ae5b0ff426c44a98a5e105cb9644a789aa136433986770952129c02b9732af0b1ab430c93a8ab0b0204ac257838a2e1b42bc0c6cb06fd5dfe2c38652aefb145c3a45733ae66175aa29c30d0702514abbdc1e52ef31b2c0f35737820a054cb9b5771aee22882bbbc38b2eeb1464b3f577387a6579abb8d76113e5514e1c39452aedf18442b4570f85be5c3abb6c46f08c95d8630c9760aed71464397576985be5da2bb0c5172ec15da62fd8628aecf01140218556aecb0e24bad57638c325d861c586d4a7330b7c2fd9398ab7317aca4682db04ee56e4411575faaee06f2baec6b50eae209abadc18d29715d6652582db15815d5e16c8652a3931a9418191c8aeab4be42da5753861a50eca2f45b58b6a19ac1b146f98db61be2ba8c5732e9d1e063c087acae9f0d3434f43ad8a7e0eb2a2fc30d28bd5d361f986f0ae970e141bd5749869e56daba3c30d28d55d169e2948cae87181c3e55735aa4e0584b9a5741869e0c8ab9fc05500ae15c2b9ec08704815cee53482db15b55ce618694f6ab6f523498095b6ae6f543c09f573587e652b2b93c52f2e4d1b8639e86e0901b00bc018880cae670a34144803286cf0a041b35731a79e382ab97c5e70a855cb62ff9382ae5713e42db8366ae530e3c89a55b98e8a0a82a59d5b92dd11fbe2fd93390f1a1fbca599374ae4f1a2c9965725a6721e341588627296708a4a59572385020b7cadc8362ae4318442b5571f88d210343e5571d884a18a2b8dc5df0bb62fdaa69c38529a55c66041807d05d95c5e2f687caae2b09b417643a18742108a9d6c5f927595c4e1c3828b06f553de1c394f6ae231e34314570f8bf6189ab83c5890ad5453e1c2914e95d72bacb838a7e823f0fcc08f43d380ae0f4c019570d84c60902b85c26f05ed2bae17182db15d55c2607f82f6ae0f0b7c5035705a70e090ab81c5e105415c0607882f6abcb155caf2821ea74f186c9d3546b85160e141bf51b9a3721264286946b10595bfe9c187fa8ebf0d1415893390ebd5bf62b98626a29f0a2c8a756fb8d124afc97c935b0b624d02b7cc5e30cfe15128d6c5fb23595bdeac68220adeb17dc171845aade70b6c13b9402ade30d3c91656ef85021ae49e29340addb1acc40d92f90d124d042d89482ada3206c2d896d08e8f1d1c4135483a9064d6ab75d581278a207ab74c2fd2b6156962cf95a4a5e3145497852df8a5e4b7a963c6a7258d5b5e2ee96d68f73057c3dc567184a259c2b73c5330cf9535628094d4a8771abca1d543f80ae50fa3f9c5df0fe54b4e20992d2ab931a24ae455ef87ce57ba951c5dd254546b62ee91ac829304340a455f58a0657d2005c0df00154abe0aa92aeadcb1844af356e38bee4e52263c16d098d59ae0ae966aace70574b39429b81be0a6ab43c0df2d0d5a3e1fb968eacef0564b3b56c382b6049aaa4c0d92a9154be07b96c2826704cca97569184d25a42a8ac24b2a29382e2ff8e0aab8317bcae0554d81b25532b70c267044154a606f9528aa4b03aca9254c18bba5302a6cc5dd29b1157e342855e9033054c40c48178d0a205a40ac261102956be12f95aea89b0124a26562981da58a2a3dc3f728f50e5e2df8396a66707fc999532f87ee4cba8a5c04322955b7e30d80d305ad5726ae49340a58f14bc963938eadb70b7cb6a56d985be1b94ac1559b8622566ab6bd48327295b56adc881eada707e40fb8088ada3) (ReplayFast.packedGroup 6 0x10249d9565b822e596ac4ac4090b4536366d38d8d071e3492c49c40509251f7613b87dcb123170c2e58650982f101460b51a7a34e48a414c8eeab11f44047468299223d623616f920cb11748848d082991dc95a562dd9694b1130b6c171889eb10f5424359588589ce1a62c41c33106b9620664e87f51c1552c63fe87a30bf24eb497182d9296161fe2cf85a1011161c67bd84412541603695692a708763e021e9c3d312615db6bb6862487a7245c48783d300ae014426e980d08ca2444c1cc50108e2130ac06c3d309ba11bc26184ff12261f46250987089874f74c0643d389ba13f426189111262245c4878d6f07a6185c3e8893887a7130c4888931122e243c27e80550042007c035802326be53c440d93a32786244c28983d3127253369de891aa7bb4de437194cd27751f462f9860d0d7a60e449444c389fa137449893dd0cbe196c2739881122614943e887cd0f664afc261936d077e61fac40c471121d61fe49c987d12354f7627e84dd27ba243ac3ec6112e7d61ee30685c1089a193ac3cc3fb080a118ac3bc58d0ad13a7e74f8eb904c608fa008c1290022085ac3ac5070a06309a9e6c277279961ce3449422b0e3014c02b84dab0df25fc4be8032a7731a049dc439d80ae0e72c36c22f268e1f8496b942aa803105c4049401268d1afe40f86bf2de51f9e35494d50cd25d0a2b0c7e70ac1618e3009862b0d7181437552c78bfa09ec2f692c68893105cc1193e1089161a61fc83daafaf198435953478d164d1abcfc53307aa184cbeb867d0ae21c34af657558842033c236541f8a5a5e7a9c0c0f105e90d8624c86ab2e4e0d84254466b8d561acc411881b2eaa611a331c52d0bc64e0435c45a78cd21974331866b0b4d151ea0f8546886703e498b442d886616a421658679046501c263549784f61bae37594970cc25512a4bd35b0cb61baa2f2c5e5292d61963e388330f924f543335863a85608bca0582b0b0c356bc11f8263066d617e1358220ab530c4c147837ea7730d3cc1f53018c0a4ee498087770cb656a2c2ec29920a5616e14c8c6aa68f17fc9a356cf882e5b3abe7c66d0cca197cb68d6cd2f9e5b4435958598086010419d4c13831a517a36ed3f91825016e38986dd00b604a2c2bc4ff0a0a3042877c04d21dd2f2e2f1847117954c06a469301277161561fe83d8a67714b499d57b38d565eca159c5fb3086012415955598c9e55643285851b0a214a2c29d2150a7e45dac28c81d0d71613e3068462a9174e8ca45533b8bce4ceac26d34f2741612e13b92c4b0934e3c48d54eb8f8e53aa333d3a125ca16c4333584785025d0ac22c6e70ee1493e9279182aa1f04140a9950eafd714b4bf588230d710bce2fb93a085670a0416f86b905e60acac21c2df0bf61a942ed852d05021ae4411881b104e4ce43c687cb25f21ba49a595172ed25c3c1b38391072a094406f84370afa549c0b094acb08311d4bb45731ae621f12bc5c6892f1560febc9948cae37013c026971ab07b0f3c26d575788de5d5a9e4d3c90e1d2e7620b8b9cb077208c3c691ac8a9f182c2a75617ac2e160ac1cc47d25ed60de23196bb87f60f6aa04c6e3288d4f5e0d684b69adf17a4332865b28124eea5e6d35f29d64b943e386652fb9153e2f785952d4e509c2a7864f27ae1a6a5e5c67f0d6620742944bc981f60bda5ded4fb0b1d2ece21d90a89753101cb5d4b9d8c0646e25a3c519267d28de17193ac9243141c34393b492372f2c48d881b1241246e5ce891b17664e8ca258bbc92372f2c5ce891b179a145ca4c8a369237246c9bf8bbc92372d1c5e5891b179228dc5e68689173a35bc5de491b9752145448d94991799246e5a386891796246c9ad882d0dc62482c1ac209062d606637186b6af4f128427384d4ad5b0d3cb6c4a37946e2e72556c65f0d6528de5e49761155a0b7c48d85df08fa18a43fe86e3179624864008a369237246c5e485f70bf62f34bb08aac9237246c5568605179a247e28b949892372ef448d817d2ec22f342d78b470923140c27b84910fa9246ebb08bcd0c062ea428a85f3168e247c124892108de246a490c2e901a611a4b5485d504ca5f6a48fd761179a180c5d4851501a6248448e891f03ce5ab41e497a703f20222bd3c0d30a2a079c0bb84a109a95ab628a96ad08ca10140bb84890111247ebb08bcd0c062ea40698515123a24840a5891f08ca1224bd3491f829a052cbb08bcd0c062ea428a80d3124224742f983c9123e022423482eb0ba217542e693932fb6081c267491faec22f343018ba907922d1c0a5891d124211bc24480890492246ebb08bcd0d122e742d785a5123e246c5de850325ca20c441688330f3a4de4373981908564eec27b85290a4a038404783ed093e058c9e486dea7df034c23350ef84964fba39dc71f0e7643bac19c08d017d60c6200804500a203c49f3412582be041c092582f831a51aa37bc6a92896126437b582d802a1cb40c1574b85160634ba5582b82720cf2c14c34d304d5f2696e82112f922082c13c381304b04e4a4e58238932142c9c55821adf2507ea0f86b8b03f0fb41f89538b03b1e343b7581b820a1bcaba2d74527d15e8620987caa39312648e444a98d5212a29d4c6af2751576e28195da80170f94005577f8bde5dfab8dc6852f41537e2ee971a898f179ca6f411b8236131ab48c2032d21))))) (q (q (q (ReplayFast.packedGroup 6 0x5d145034cc987f655aa630d8a92e152386299853709e3099412140bf855e36ec1988da509e202fc63088e1105131861988c611b4a13c446a882898c319e42e7837d1b4a13c4c2c92e6817f31846648ce7066214c4299853703a607240ee8d01313e34846518095102a036c6b280bf0e121ccc6708b35167a2c0caa1867f1a965d14a8a4ce18cf214c429b96e1066d332663083311b4a19e429885330a6e0d046b282432612099419b8d4b1b9e286c59a8b3d160614f4ba24c6186620d3c6d244f180a60154700436d99c233e42ad8cec855f14cc29b82a7048e0abc1c68d67045e316c2998537054e091c157838d1ace14c41178c512dde3322157c2af06da6274278822f0a6614c462886790b9e0df41988381167229ec4edc34f04223522278c6790b9e0db41be82af05b214cc29b82a7048e0cc42988d63069e0e0450d8b39166a2cf413b8601056262cc3a5436d8a6614dc153824709e2359c1b68d6489e30a9c29988af045e276c97342af855e14cc11783310b9e13c46c1834f18262ce2278c533045e0b6c53d42af8a6614dc15382471ace35846b2836d0a6614dc153824719fe31841988d630a620e3c16d8d19039a074464d8d7905560abc53a8a6d09e2198c5404e0199ce0d046b24cc9923608bc55946dd810a021c1ae4331ac020cc4b0586dd0cf214cc6648c5b09626154042808707fe0fdc70096230a46354425a81b32619588eb118dfc9aa335446965855866214c429a83b8999314c429a8331199210041dc4cc98dba1a6419885310a6a3324b0fc3f707715486a9083f507e63832a90d5211c45332636c8cc92c3e0b641a685330a621b94628561f86621b742e285bd2eba194a664d60b0dba380466486d92c3e582c36e96010662171433c85bd2eba194cb11826d3106021425a930d03666152c41c045102661562918d50aebb14c429a9610ac47385c2ad8d729aa334642ad8d3c99930cc429885351992021c1dc4cc9866214c429a83b92c02354401d960b1ada013436e8e0707ea356c1988679010a0ffc1ae8dfd063212d49868cc90376069c6408d0701ca0492b0fc3310a6214d403983b8ac3b076c16b560184d2519e29b853104411fa62f185478cfe151a198c7e906623156197960086631fa41a6853118aa2e1ca33812306622cd417d8c570d025d741914e0987de0fd46f84c558fd231547178e090fd2315471791138cee62e2717c17131053156717960b1a8a5874715855b0a662e3436e85bd18aa17141368651069a19dc62d85e30cfe1a541ac84b71672048c889561d8b8a16f436e8c5504da194c03c8071010e1fa4299853528ce0f6422998a0ac1714cc29b95ea9c5737ac29f8d509c131b742de8c550b8a1944c4e864f01fe09b49f18531319e05e471593ec8fd338bc62a861d0b9e19e4298946702e258b43f4835d0492098c0d0837d316a36fc6a585850d0214fc5c38a752e8a2f1a3f4ce09319516166df8d4b1aca0fbc29f96690fd21612a33d8cf1c13315436e85c50b7a1a5470484050c9d38260bc8e2f18aa1b742e285bd0a6614dc29a86950c9e194413680ff04865a8cb4f82b900660e744ee8d7f0ab63822717c6dd1c5e1a54a33553fa5ce51aaa33c6dd1b9e19dcc4c48af920e277411788ae98ab14dc298953f0db23152a30c26d2e11444e17d98869c5738bc6fc853f1ab9315662a85330a6e09b412186dd0b9a14c429a8e2f1bf235746bf853f0d3231445c3822f0ab62b8c70494672c3e0f64b0a93a69c4b06a469e4c558dba14c47178df91aba368429f8c5505c629d2414c5cf0cf2588a36ed1130d261a5c299853704e2090c41485c50b9e0b3c33b96df30aa57e4712964309a61b72414d1130d261a5c299853704e2090c2e285cf1052167c715864b05a25f6c0f181dd25021b72715d1130d261a5c2e68e2503a24e9cc6886dc9053444c34986970a6614dc13882430b8a17342e785312c16518403d93e31c4a590c9d388290dbb1b7471551138d26379c34b82710b9e0e348898c1306b9444e33b85310a6a02140b883b9096d20a634986970a6216f429998d11c4a101cb0e946102d60784325987f1052444ac68c67703a2072426a57a9898e5ea4b7458cf8cee12dac66cc791b7e10a46e158cb8cee52dac64cc6b1a360a6468b58c78372627ac2dc38f30b6345ac62c2650481630e33c838303560ceac5ac531316a2cf2c60c531318262d6c5a8d4ab18314c496e881b1a964be410896e9178d36ae6d5838f1b22156c6b04dab9ac6156c6d558bf9a8e14fc6c758bd8a6614d426683daac2f0974b1e81a902c2351402698bd1aaa3544074855b2c2d62f629f81fd1bda37ac07496709a8b351429f8d6ab1774b9c1bf561f8a6227444e680ff04da19e4338853307f24fb49f3961f287d62e634a84b68dcb1b9435c58b7a91a1d1cb795623a5ce0df20d4d6231a2d065e0d4819728655906b208d20b16b315c1088a80b00360042a158b38dc61ae2c58c2fd064162be03d8073315b19dc33c8671035a066ca1e58ab8cee19e433881c9038650f2c54c5310a66629e040807f0b4562962fa95d2b0ab14cc29a9854ac13582469e58a389fe310ac50c19f026206d4a19589b8cf2626ac4fd65d1a41627629885372dc1594e69e96531a35626e09c833aa8070bf4341827b0422500c4aa8320b13306e425b58978d3a) (ReplayFast.packedGroup 6 0x235c1fd83fd0d3d235e01c81451bda065c4828da902ba4cc40248ca5009e37ac299853507b262f422f8df10a3a37ca0cbc3e107e20f9467c8df0828b24146d4815d024619e40cb8d05020e051418c833b025262743878d8f0e0a235c65285312c7e452c6b548d7920a048c33c8145067662746c78da9071e35220a2c9051b52051469488d7032e34146308ca5012a276a630cdf91992375a4edc1451a52065c6828107120a36a40ae8c6102521c3c38280db2cbe0a9c06084351bf21934ac34145920a36a40ae89db028a04bc6b549db9ac6353c0cb8d05020e24146d4815d18c204a438a86ff1b1e276c63f8d67853233b26b1c5310a6e0892676c08f01c602ba630c9051b5214c429b8b8d863608946a74197832e066c6944197920a36a42998537071e37e46eb8d8f0c9a20546b58197054e0bba482cdf90246444a480c08d015d1d8e388968a8e73041c48042339bda037c0728ca52aee31fa118c04d04a21bb20a2cd67313a08c46fb8d4f03fa093c1a685330a6a08cc043869f18c20d5c3b1871b0e7208d42ad8deb07b662f425c814519d508ce07d8197054e0bb2118c0fb032e0a9c1378df90c920bd20cbc231046605840ab8d2919d6014c08781c7032d08ce5c68233120a093cc4e804d1a9e58f40fe945884672414127804d0a6214dc1a08ceb1bae359c0ee81d31a52329468296e102c208ccb2f963d2959241612785310a660f846fc8d6319d60d044828d6319d6019403083e11bee4fd41f480ff0c9a37ac249843508a63294062873b0e1108ce06d81dd194908c66768d29313a08c41a08ceb198a353c0fe815d2c62093c0268b8d1bf2358c36f8739046616146fb855b1bd635e41fc83fb1bda148c6f84d798a6614d41ed98bd09a237c428f8df29ac714c429983e11ac624146fb4d6387c238241f48cf9b17a37aa676d89d1ace08c6662815d049e353c0fe831b04621ce43b1835698c30c64aa18cf91a9d2e366308d8f19da34a46b18ca501b22e326b3c34119d607246eb4d6399da352669481cd1bad33e66df831b03563312676c0db01d2375c6fc8ca51bda3326160864d05dd318607380e31a522e3663f89db835e36fa482c26f0c92168a480c15b0251235e1c78d8e9053093c1a082308af3062c9b745778d061a04539433581b6039c64f41978082065a198c05100aa0b5a157c4e70d3d02fe29880bf170e2e4c15785771ac615cc33f83312bfa14cc5c689070d3a05dc4ed8b91314a28b2157c5771ba202fc5c9857706621a6c2bb82af0c9615cc29880bf170e19fc2f1989d025e0b6448089050662379c6db8d5d1afe1ae470d825503fa208c41394070dd2150c1ca83eb02c203a4377873d04620a9c19a838c8aef14c405f8b87172615dc2b985790d72208ca0396f9041a0cc433c8a2d0b0a131c57d833b0356631a2c2c64918c115e62bb80bf0a622e1c19886790a6e28b4c2f833711ad15de6768577017e240c4838829017e2e4c2988b870bc619fc35988270dd2209437383310a662e3434f84dd0aea2e442bc8cf909625974097989d145a63042c24577817e14cc5c68531170e33b42ba8b9117260cc434f84dd1206241c2e286770cf219c42de85350d72209441386e70dd233e42bb9309313a36ac32983fb07b262f40dc81bb034e114ca1e4577817e14cc5c68531170e33b42ba8b9106621a7c26e8b930d72209437388270dd233e40f885770c9a12c40dd8a2d2c0e616cc5f4577817e14cc5c68531170e15d45c883310d3e137435c88250dce209c3748cf903e215dc2e285bd0a6a194c16c812f0dca12c4664961699f317142de852b2eae0e52676c0bf172602fc2988b871b9e1ae441194072df208340dc8531170e0cc433c960f0d622bea19ac3810669276e2e285bd0caa03f4ad248d7a7fa2bea19aca2d04222bea157c3310a6214ccc4b869a825f14cc29b8261048502fe29882af017e04bc4ed8ced066219e41c08cf9069e235c19a4cf98a620abc05f812f13b633b419883851b4d33b616c8ae315da1b941a783811521276e05f812f13b60e0a670c67f2e89276ec4e8331313504be05f83310b8a19dc2e786790a6e14d4670942f13b633e40978d4919da359c16881d7019a077401981310241359e198853326122384c61960899db276c67085cf0b8a50bc33c8331066b33e46b3412f8662276c09785c5017e14c42de85731ac60cd434f84dd0db2194c2378ced07022cd435c88250dce14aa6b3c6792a7d33b619a8ce1070a33b219ac0bf19c2276c33c8331066a33e6c2c88d4866b06e41c183310cf20cd419d4ced83e20cc46c643358b9e1714a1786770cf214cc29b8535066904be4ed8b3d13da173c2e28ce1285e02fc33b86790a6614dc29a812f066b4c2419a82d1059e03340ee81d72a3104be05f89db167a27b42e785c519c250bc1988679067606d40cf812f286603349b749db866214c429b831919da315c11289db150133b667c8ced06620d3c6da4cf999da0cc46708cf90d3e0bec1a78da71ace1ae441087532bfe12c46d44d678a620e145e34d6386621a6a676cce10ae635241c28cec9ac3619c35c4111808214dc29a809f022200ca6a4c5c50b9e0b3c4708de499f30d7c676c319070602fa673c27b2f99338615780bf19c20e04503853115c60cc429b822513b62a42670c2af15da14c4571867f1566)) (q (ReplayFast.packedGroup 6 0x32bc2028057032e325402e8ca1025e326c1a098ad002614c4021878b11d9017625c817700ba035c136932719264fccaa8446b825e11ac60a4c2d80260ea429f8d452c0e0d0466f4c1582121a6c326968088d709b42028c150c9a11aa60ac5c50b9a173c24982f52c864bea235c46b19611e2e29f8c9888d716f402882b927cd06a6202833501c6036408880d7192e346c0d48455092619346a041a99a16044408488d71aa234f46968cdb00260ea433b85310a6634e426d84c1185a62740d443c580260ea4c674335822231ac0d98c788223018400980e101b60cd43c58c8318c6042446b8c8d18e2342c640839b0ab63054633811118d204346328c6f078a11acb104c6f9a16320425f84b3190d31963c580e1182a319c0308c8301b6318c19a88d718e204246468d0b1902156c63a80130736014406b86790a66319463e84bf190e10149f3989d18ee0cec637831b06822bda088c0131a1632041cd811103b2319464484c118fb5b7440c4c75802614c42998043137e14fc6374c158f16038406d8c6303ba31f23c5c78b18ea30523c5c78b066a042434f8b818d32270632694608f17036c63a8d19194e004c19a8109195e14dc29896e1193214fc01f80d70a6610143c58c95025e326c2ad89c127ce32841a08b808f17101400980db18ea3464653839b066a042465785370a625b8464c853f007e018406b805302da02241308c9b0ab634943c583ae9a4b018402f87850b01346619a80db18ea0fe4b02864d1961342e2298d0a9a2f004c1d48e2b0ab63512685c5330a6a3df263ac09901ae02e2084c40702110cd619a957718e933ce323849299df0384b458129a9f65b1a009c1290962004a667c3e5266113461f49330802704a4675869f09a2004c71182512c1635da3dec5310a6e3674b708d5a802713443de825102525d740098ccf0a4635ca667d60b0d3d317e29885370442351a3dec1292eba58ac00944d18f7a04a4bae9521002614cc70f8c5f190e333c98584d1096a33cc9579626999f1a7c62f87bd190e04a4bae95211a0a004c094975d1c3e383407484b5199e589c9578cfd19e607546854c5f802604a4bae87bd1c1a03a434f95210a6214d425a8ccf2c4e0ee41fb8d0519fa069468547bd802607d400985230d3e04a4bae952118be34140b18d17007201a43de8cef09c5345e00981292eba12d4b134d05ac163312677c01302c604a4bae8dfd009e12ec25f8e1319de07546848cfd096a332a62fcc5f025133f608386f299f309c49db4c7581ce038463a4cc5809e01346b64ca384924e146ad4c1581d25952601c1e308c515e61f480e30fd1004e60a81290026066c0d881ad00a201142e285cf0a6e14d42bc8033039a071c0e791810daa300c6f04013982a004c0d98ca2982b04a40098c970a6214d4adf975d096a34f469883f3196a55dc63580e5198a30540ae815f1a3a60c469a4c15982a345c46b8d19009a34f412b803b0dda1c4467c955f19f933e60eb8d24998b34c4abb8c6b01ca32d469e83f3182a345c12b803b00a201142e285bd2ca6194cc64886b198a596c3f48cda998b21ac6358cb519fa591c37e86f10962594260ad601182931fe37f87ba971b19dc33c81c7038204822bcc0510cee19e42bc81c70241042e9f3869a802704a4009810b025233142998435265e2e3463f80bb0a6214d40d883b9039662ba662d75d025120560a99550821714cc21a932f1a5a10ec0854013825214c429a8013102a587c6964815825214c429a9611102915e60c48578902b04a429885352b7e06b40d880bb102a037c02480450a6214d41dc8073010e10040cd81b3198a50ca664c6ff015d317e29885352c3d205629885352c3e37f2009c1290026042c0d68ceb2eba385c1f483bb1bb6332c2e685c50176119c299853718be2054b11853312f601140d898aa98bf385c02480bb1b2a591412d87e9039233ba60ac4b10d3d1fa60a9981a821314c4299810887870f9cb3c410baeba34c2084c64b2765004e664812908de17341dd85c50176119c67585310a6614dc29a83b9010e004c0848c14802714c429a812908de17341dd85c50176119c66483b9010e12d465a84b119d634f469a8c5f01be0124299853700263074084c2431aa1004e0af803907ca19fc35c87e91042095cb4280690026042c084879507865c9cb5f4ceb8a6214d4adf4cc98252173405d80df009201142e785310a6e14d40d884b1033606cc0d680a9077201cc04384030066331608185310a6614dc1108cbf198a355cb4282431ab533166e38dcf04ae5a12652c2570de5300e05f86770a664cbc26d93f9180531fe709843b1c05318633f85e330012e3621e84411bf9276eaa980ae920b0fecc5e4129825233140dc8dbe91c31934561423383be135a088c0510221065e299853530d1051637d9646825304a44828da904b209546c7989d1a9d04a60a289051b5205740cb8ceb020a276c094823311c1276e4828da90a6214dc18c8b8c91c304140258ded120a36a40ae80390a6614d438787150e364cc41f093f507ca37ac1ed84b902860d044708d6a832f24146d481970e2a276c6a796731a0a069c6df49db920a36a40ae81970e2a048c33c8d6306320ce40948107034e34120cbc1450466065a46bc261057e4e120cbc1451bda065c4828da902ba00e4998804f1bd6) (q (ReplayFast.packedGroup 6 0x223cbc388312672224c15848ddad4a1bf2449c22906e6275c11788fa911f1bac34488fa90c31bac438484b8dd6006445346eb80322184375881b257e221c9cb88dc8dd7218437585dd0bee1ae444788310f1a00640218045110e253c2aa85732f5e212a447c04500821bacbe296650cb62622430c6eb0bee2184490801900820114b32888f272e2392430c47d0bba00640218045106220b43c686e30c4a18a42f285730aaa225c16e88608ed31a1c60a46eb80321bac44f8605121601040229665135e2652375c8030dd631a44858019008201143b4889312b6319a3b4c76910c21ae440d92bf272e210a3b4c6eb18d21da463192dd10364afc9cb88ec8ed309dc302890b0d4e1ae433188231036501c95f93972b72109c96888b08dd7006440186c30dd620ec44b88830cfe5bb443f46eb9216200c36185e90c0a1da4430891904ee1baa3b4c90b0d8617a433f87692a46211a3b4c67f0a5a17a43b488d90d125fa448a4c698cfe1a046314c67acca223a632c60930ed242e4258c650082010c2dc890b0bd609ecc358019110d31964ac88b9100600643408c65112e523410888210ea654f443f4c658d02200cc5b894e98c7200c4614c158a0e1af24dfc0450ed60dcc4df4bf5a76a2f2e9a797c497030b8c9f596e293934fac9d049b58bee189a4d3c58d203523a628198652fb9216e2fb9374803323a442d80450082599400c804311da23ec47285550ed615cc46e88f3128a17dc49088310f1a56ca42dc8e910b6269c4da89c913862e0446180190d862464b7d881b10012e0600c85eb25ba1a0441093911ad226fc4f4d87304520dca4e4c019008a0104b3280430aaa1dac2c4899512b2274c2fe89af92a226ba4dac045138e1dac4f0485b90b600644da96e3138b20b44ddc6e3100126d62f085f70d12010c02289c726ee155242dc0190bee0114020966510aa212c4a8885a934f0114430876b10d11fa602587e8934717dc9ba93652dc525ce2c6869891d323a44b9499da6f24eea4b9c9730d7223ea4b9c973105a1ae44da8045008259944ce9379289625824b9c019008a0104b328972931317dc4c486bc92e725cc4c4c5070a0626224b9c7d5003123a64748973008a0104b32898900321a2440d92bf0a064b924b9c0190d12206c95f89698a0e4b92474c0450082599440d93a311ca2374a2588e890cb21a41b988648aa717bc2a9495b8a1a50324a8c4132371252e765853f1da5200e02180450bde155a00cc01912d200644dd801913da006402280412cca268c2bdd4d7289501ae29693e48033186402080452cca0e2cbbb97632d5e13f400c81f100d626744da898113c2258423a82b5a5ea512a035c075008a13f400c81cf03e201dc035804300f2200c4b989af129617e423a8bcb0af6269c16982b50aa9006602280412cca00644ce89b5130227844b0944b0f8a1e3451b8870803301d403d8493003a0114020966507ae25144018973135e17e423a80190af7170cbb3885b134e19fc9514019935e11d427e807700820064022814f2272402c84a9283251207cc082857b303252c2401c4fd008a0104b328802928b17642f185dd2ece270a47ac49929a9200e401893d128a2564450c49910d71774a6a48038bd2104c35b881b104a4e8c37393c309e6265424b8802909b177435b480388fa2fd23c8c429028d1b1612b863d87de4aba2cbc47d2441159e2f58ce688d7023406c89db3065118636296e8857f015402885d50b920b5a15ac2f7040b17bc2cb979c8143028440182050bde0afc15a90a7009a419405082050bde452c82c846b1cde10a44268951053214fc83a863f21610ad60269065014208142f7914b20b211ac737880307f2191431e97ff20ea42c484f82990a7e218a102c0491e26200c102846121620ad42b3446188c211ac7378b8101420124789804d20ca09942a4854b213e4164214884d05324e0483a456788d639bc4ad8429213e12c48558523211606cc824446188d639bc02690651006452c2b3905921620ad44e2895b0a7e1184bff909e8acf09941fe85650b4511ae02495771e2511861fc83f7214e10a484f42bfa13e09161fb97fe840b429c079846a81430124789804d20ca1e440248f13014203cc85380ed1cde03c483a807f009a419440182452b5e159c2b290592162194c14c82b510d502860248f13009a41944018cf719ea2e0401582c3040a028411f42b5857e188c83a40a19006013483280a10aca42c467b80491e262e0401583d519ea0b0c13a846108a6429c13090750ca6188c450899711ea1a3c15a89e90e92272449342b58092013430282b5266e1af2050c803009a41945c08cf700923c4c0158cf5301e0b0a015c0d5005600a405080a326465cf41ec4b8180923c4c02690650f230b2c84b478b83260c54a3542bf8c3a013483280491e260afc130938088d70fe4229848e866b00dc0249624825f591464f80df1b29017602e8111025e06ec690412f836201760888013075219dc19a80e300ba04bc9eb8d1a825f11ac097805d02122e02235c12f0212017434f41a99afa0d046da412f825e0cd202ec33500ba04be07281111a62036465581cd1bb501760d4969b0026017419a80e301b2327c6858d9107363394030843508aa366426083c10f221c442c784b31975017619a80d901ae06a42358d0b0212) (ReplayFast.packedGroup 6 0xfc476d470b802e2ea21e0c70b0f26030400783c08feb0e6c1f183ae82e3098c0b8832906b91f7e1f5803d01d2058437646eb806e036436f46c389425072351c55d0fea110a331c0170d321a7413894908bb7034c30d838528c5136e00b861b07aa15c497d9755047a4e4ca1b814d09b516e620288e08aaf0384b63448f87d60fcc94b4445807200dc723431d8bf21e343d384732f790bc689e838f24790ae60aa81611e150ace1f683aa855300eca80410b86220cf2068c159028102a614680d1015101e63b893d50f8e209c27c80778b521ada03ac28b059d011600b808927ce4f4a021c01701fe4bf408540418bde16542a8403f87ae0a941ed856308d100d600b8053283500762669567005e0f6a00dc27b2faa50aa00cc03d08520faca344017808200640218045002e220c43f801b112e155c2aa85ef006a20ec44f93e90b121dbc44d878d0bea224a00dc0410032005c441887f003a19fcba2883a802f01dc00b861d007e01d400c801b00f2526411f88430a2e1464432885530da214200bc077006a00741408945002e1ada03bc03f0082211a01fc07700321a8c16d801d00ea010400d80790552246433f86e5047e236415989250bf6574c2b99721007d0ace03c8019003608fc03a96af0dae52640f09443236d0aa603b827705b6007400c801b00f20aa400b86b9138608fc476888f137d005e00b881b104e4be4374836307220be41a69858855309dc00e85eb002e0aa4adb86b3069a206cc2c92f905f20d8a154c01d0bd619843f1807ba7aa209c35b407780ee010c02285570bde0b6c00e85eb008224942fd889330321ff203bc043008a155c2f7801d00ee01ecba288f280f7010c02285550ae6155c2f786610fc61dbc2c493cf11e61fc44e94077808601142aa857305b601dc00e407580820074375801900860114456893510ee0b6c03a89cd100615544f3857300ef17ec44995d30ffa1984c034075803a01043758935003222b4b77890280831b0c00b4035803262244728868803b005c02080430b7200d449688fb00f2006400d823f114e1bac4f6888f13ae5c842c48373003a278201ac019114e0b6c438401d8032229c16f861d003201d403c82f50dd627b44e385db0c3a006400d807900f600d42d186112bce15cc00c88a70dd627b400e970f0ffa4b5c03b8693168d01de00c88a7002e1fdcc2c401d80820074022807b2cca0f5a01ac8fb00f2006400d823f114e1bac4f6972113ae15d411791b4802f005c4b0801700ee24f415c89590032221c2ee80352b06208c3c69840848360ecac1403f923a15d448c401780ee006400b8889057225f42fd89810bd200d4ac182df10461e3423e8628802f005c00c82b9113e17e401a88a70d0211cc951883a802f090423880750572006403c82f100f601dc247801701aa00d401f831d05ba0aa414c82b31c7d0c762f6827700ea0ae400c807905e2181c207807b00ee123c01a80410086365c7f2916f1b260c7496297170ffa208c31486b313c1090615c8869048221c2159c019008200fc00d80431cae3a54756831b055a3a7a154c2b913c217a401a868100ea01ec03b848f0566010c6a9944710365ecc4928389231d09062ef80350d4a1a0435984730bbe181c207807500f60ae403b848f0566005c00c80d5003601e4411881b0f4e1e3431486250ae6198c2228ca907765e94bb782a904823d02331c4730bbe006400d807905560ab4bd2823f1ae101de03b82b38dd60ae44f389ed003222b401a958310461e348d6857300860114159855513990ace3758019115a27b4ac188230e8a5bcc43b4077856601dc15c88e4856701dc15c8019311221a203bc0350572006403b807500f20bd415988a713c20d7447d834f23ca0e24b6d892c856700d415985dd2b06209c3748391069e185c00c85190e9221fcb7588d8856700d434082b905660ae401a834f11e50ace1c887792812256201ac01910fa1bac46a8663116201e400d823f0c2e0ae446682df11a200d4aea88b50566223c46197071191198e15c88cd003221f416f807500f20bd437588d50082011403d88bb092611d49109665117e14142a9d21d0d96481215cc5530fbe2344352801910fa1bac46a80450ed61b5c2c688c30572232433f863f0c0222e4420827705b656e433184272429154e3ef8553003221f437588d50dae1a8c42082db2455154e37587df11aa006443e8043008a15cc2a988c30dae1a8c42082db30a5154e02180450aa5242e04694108fbf011402096650ed61bac00c807700ea006c00e807900f608fc1ae837307b6242c48a89030fbe4fb248ac0790dae406c2b980790032006c11f80450ed6187448a9091137e10fc476491580f2006400d823f108610fc432490b80f2006400d823f06e601143b58043112e21fc44d915f1075239600c988905be20ea447c28130c5218634194da909708bc9a346eb91ca218400c8075008601e437582f5111e45da375c6eb10c2278416f884a91cb1bac43089e110960b7c44786eb1216234447288709217006403a807910c20bd442586eb13c2623435d86c30719239644786eb10c2278442586050d4e006403a803f008a01e413b85e104220bc44e392151d66367c44987fd12c2109c962489380860114bb385550bb25bf2447c8610d761b62430c6eb1096218413b860505b6)))) (q (q (ReplayFast.packedGroup 6 0x4be427c817d060216b45dc480b89422004531477f8bd2128424b868105f61dfc9fc880b186a52ec41086b290170bec18c8613110630c42c497070d3e155413195e88eff0bec34085b3288d1af63bf84a105fe19ec35e8beb187617a432d880b15ae60bc5dc86b310364be4b748a6290b707ac0f781f7029d202e3bf84a105fe12ac35e8b750d1a30d42578bf7069e30c4a078a628eff1a3c17f8b9305fe1a3c5bf84ff1ade2d7235ec2ff09421dfc35e8c2b0d1e2dfa3bfcc3b0d1e2e4a35ec4a105fe1af45f5868f16b91af632d82ff0942125ca238d6f137e206c27f817d164a26941808bb925f22dd42d6d3e914c50bfe25082ff101616b435e8687160e216c58e46bd8b5a0bfc40584af09421af458e8b090a0e17a43bf8b270cfe531a3bfc5e90ed62cac490981910591af624b82ff101616b4281877f0cfe1af424b948b103612bc585876b109a2c3235ec49705fe140ca45881b29e116b617f93cb095612bc250849718ea16b434286870d7a140c6b78be517ee2f8a35ecc2517ee308a2d6c6810efe31dc2838bcb18fa511c410881b257e1af42d6932d05f62dec3b58b7698fb2fb43b58bee97972f2c4904c778d021dfc5f08c23288e1dac40d8c27257e4d7263ac2ff094219ec24b8c750d121a1c5b586b910364e8cbee8b5098eb1ae440d92bf0d021dfc44182fd18ea141c2f18681298d31d663a8bb097ef1dac2c48c80948717f44be480b85fe128424b880b0cb61a243438b51288e206c9d197dd16d5216e2818d6e90170bfc405885b095e12845218bf7298a1ae44008a650ed629a25fbc4a10a0e57d44c58c7c948725f42d286b710364afcb7d92e50a0e2daa42dc4af092e140ca45877f103619fc400885b26be291c3b58a4290b720043ea8a250ed628a2405c2ff1016140c2ee84972916204640d86b690170bfc255935d0bee177430e88310f1a1b6434c85730c4a11f442d8a4085ff1284641880b17e22fa46468c770f8e20440be8809083a106ca79882d25ae20bc257876b17ee1a1c4b282ff161e2d6c1808c9597424fa45244301870223ca17fc95f12c64f2c24b806b05fe0bf4180982c99270bf40354c8d892e12842558c8310162fc45f4868729161fec5fe85f70db21a642b993751491320e28385031851202e24b84a10956202c64193bb190f1f1c4e34c839852312434385df08fa4ed4418878d2fe615cc640c6d90d31202e24b84a1279631dc3e397dd185253cc41684af0ed6310453592d7094230a434389b9092e2df440593e9165a2f0463ec8fb182531de250883329e620cc3ea8b7298eb0634a359787159931c69ad92d929f1016e197821e800f0a64b2440058012001c002800300b65592637c337061e08fa634c0d92c8d319e01b80e32661318e2ef878d2e3a1f2a60bc0e52d8d305696087d486fb0df4ac68679062a24b25e6c10d03092ea6298867c93db271c281947c93cf209c37488230f1a0b7c8d697510721278628189c725ca4e843e394ee93af039c36f49d383d254dc0f349cd87f2114ca9d43658cda0d924e3c50310660bcc41289c7139a274c9cf92e52742196c2d286b313862e3a4e9c503106653ca4e6c50310661f524e3c50310661f542818833274220cc41285030b4a271ca7492e4938f140c41993bd1715270e5b993c116cd26fe20995d9288d256e0fc81e6912f1224b0d4867813602e2370c26f04c2458a2d3c3951b02207a21bc40709290d9e02686e1112d0ac62d382810d4a17742fd82df0d6e208c40d882726721e343e592f90dd2362415897692e1e0d9c1ca839101be10dc128973488631aa4bd042a3806e00ec01e85e90d6e208c3ce8745086216dc151895b10cd26be2ca864e932b572c34c495b806e00f44ad4989806e00ec171829c930309a41ae497da6b620b496b86e30d6a19849614961afbe5a4a4adc47d085925661a09736929f038c12691d519d91e9634583bf0bfe142c20b84990f4a110a00bc017182d251600b98aa927b005cc3f4935802e5b4a1cec0170739153e00b854e925b005ca644925802e5dca253c017094d247600b97529233005c9b34915802e566a481c01727cd23ee00b949491e7005ca4948ed802e4bc2472c017286d238600b943a91b3005ca1e48d5802e5012409c0171025234600b9392919b005c9cd48c9802e4dba461c017263922fe00b93148067005c0194089802e022245cc22f117122d614c88b488473b2414c9188814f029c21148bb831a0e24be348b9a68e4dcc9b6480b8a5a1a0c17d880a8cb313fc32c405b8072016a43bc04f10ed0f0e02783c28893142c22448b5807643ba458c503179922b63549846914f1a04be448838cfe220a26dc51509b5227e34098b09137054cacf40a9884202a200ec3fb0039225e12594e29127036cb2f488981b260ca443c5ef1485028602580a091071a94a5745b38d5216ca43fc6a92e8521f62f095c28eff140c9654019802e10241379404801f10a43bf86fd0162000c007801890ef03a466748718852155a434c153020a13041e08cd490cb1b8c96b82fd2b0216ac1b14855802e173cc5d485180ae014c2739362908f01b400f80b8908716ec2e08466908312fc3c1483ba14610ec8534803a8964f8464e403f802e015c1eb9393007d1fde04a80db0e1e1c1439395270a0206123c9c7931dbe0f9c76c479387ca) (ReplayFast.packedGroup 6 0x31ec04480f501de322c2348cad006e02341ee80490dbe4df4382968698f71ab42e985c70d5e0144010942f071a066c42d482b8d5a17442e380fb0db2192434f81751186204c1b9805300a2015c234937d1a9a20ac7108e2919ee156c25f8990838313b40e08cfb0b8e1a4434a8e291b6631ec660805300aa015cb9f8cf71af638142ad834111e1330646a8df698f733ec0e08de30d5a1abc36c8df705d20e320e0c17719f637246f986ad0ba2171c532846308d24e9cc3c805701de07040e3808918f61b646fb86e1261531ee12486ad0db237dc370930519c606b40d881b3198e31ec6608dc119d2340c0a9841099f737cc6e486ad0ba2171c716851d14ca389c231846930f205dc25984b100ae03bc0e081c719b237ec66380891a2a33ec124804b02a610440d88c909b9306cca9684e71b9137de35685c70b7e1b6434886529be706cc6e24df19c3a350c2908e2c88230fac2084167821e059a69bcd3b0a3a34da6f6c0e50dbe1bc438286fd2d6e11c40584deb809a01247904de7809e01348844de59bca379c12d824d2379379e6f291ab04a247b26f2c24f04ba09648da4de184a209748824ddba21e093c8944dd787d602340c3479b84ba1e6a6dfc25d2e9936eea5a80329b6b0ed40194dab811e023478c4da79f5e44348848da7220d2ef65de80ae9b5305743794da787c621a622088689b3f01fc1ae46cd8d9a07443674d97874e24526c7d80d087a10e47bb4d819c8210ec76e4d7f9e0210ec80b4423884647fa16acff71e023eac7cd8fd902ae0b523d0c5df050217ec16f8d508f33140420987fd0ff61e643d0842f08d6111a6bec6ab050217ecb7f97688cd317ac13b86a5082e181c33487cb0f8a208c9c5865f291919a6334865d2bad35e623a85f9082e110c9df97c49aef0ffc24a4d738d36166c2ce80889ae31264a2a98229adb09ec2f597d706c535ae069861b0716515a2a7c6d70a9d358e34093488e1705d407e870a9aaf4f543f14d53a97e4e5a272c4a109ca12da6a8c6a908fa104c31487fd26f25fe496249698d0e25a200bc051002d21a606c88689a9f0ffc5614d498402087a6a3c5cd0b8a119a052c09f014a0b4a008c15d063600426a2cd4507de12c49004d45a55e06847ef4cf3807255a23cac54d2af655c2203c40719e51c0e3ca87029a7b15348a54d35820a5882696c3d728f6128c25b4d29897e04143dc4c6fab5e09946374243840e090a51ad43f146a0f6a692c15d02c23e1268ccf0f1dde3c3402783e319f9342e75d8429248d33d617e830315f5339e946918f0a7e4a0a66fccdf19cb140c2838a5899bf29b427f8a6296df1a24342868716dd336e0f281e901a6146a66ac52321d12f0e5dc84ff1785333e07880889963038c07380dd1d0e073c71f42d586820b52657d01f1f82148c8114cab9956395c0748e46995703940708fba8f3f177c23e879f2b6932a602a82650111080e10182249943599412286c2963b140c2838b1c99372cbc27f8b24816b02d495646f78d1e1bda64cc53f110d325ea738c8d88fa11d45ca4c81a19e43a431190f09687034caf94b4196862d04c408b3e98fb3dec4448ee4985f148428f92aa94eb5cb434c43318b8616ec1984a73807a00ec01b8e92868b1a241a24a71820e04148194a6fa32243ec8bc918b231e3a4482990c107de09740a44a65a7f230ba51ac02f00620c5a50ac50114ad27fe5a682fb1605279e2d4865f09e5221e5328a7310be29d44e387c70a0627fc51a937102fa279c50a830d110e517a4f3c85f14ea2784416868113cd28964e387c72fb927fe4ff8a2494b71a04bc54a51861e088210ac2152aaa163a4ffca7310be26fc53a488787020a3caa0485f94ca27fc52d888714e61b5ca6c885f0932535428c8a5093ff145c42f4887910e4f6c4ff488790be299428b88871449279e37186b490c70bf41b1485fa93229c442f8a3510c6296c9d289ff14e6536427389e70d6d2076294881d0d6d218e532949914e6536424c94d514a2217caea8a3490bf52645388a7310be218c158976313fd221e1538a5b18fa0e2451a8b4714a261b45378c8114e25094443857b14e5320642f8863056229ca63ec2a723a629c4177988c98ef4cbc2694c758752004a612c07d06b9064e18a819306f1308e106834d066d2fde53f847d14952f962ef847d0c592f2e5e5823e87670ecc27684b69797098c132869a937f1a2418196fb2d9a2042248c413092123ce042949e901706ec0d98e8d228a10a48a9430184d609c419d42ff89120bac06588430ca901ae17f88f318020c04405944b0f924f540358bd317264fa45404995869a0cea490c67f281923ce17f830100d6202c4798801103615ec97c8ba327d22d72479c57b1495202e03582ff0d7b31345f98bc30bd21adc40d92f916fe4fa453645ad8bbe11f4c04406b86021af417f84ab095e125c2d689ef180223ec626944b0f8a1e343e18b93279601ac6098b3c80d70bec0358c5717ee1dac62d8c5d0db211f42fa85df13291dfe2f693568b5b0bfc33d85ad137a2dfc47d8a6d0efe304c597477f8d020d3cc1f982f15bd16b618082ff0b5a15ec4b645ad86020bfc33d88fb305e304c2bd8b5d15822c449dc8a4a89f306cc0cd88f286030bfc2508b7505fe12846158beb0826269461d86bd279612ac25784970efe2c94405881b2746)) (q (ReplayFast.packedGroup 6 0x4b438a933118ce037471a4cf78c3a122c28c86d899e3057c0a9904699d305540b18f9699a73bfc0468e5a998f03747984cc1a89a039c660815b0fd233f481c4cc19f563e6c81190172cb23c02642c61d091604e421c806b0c2e58141fc95772cea14642364c7b8072039c0ad96350fd23464781497185c60b7c41f4199827218740cc862312e231ec0d992bb0cf60f349174c7b92e206643118139063231ec6d68daf1fe6449c0ad812d0e2a1bfc91781a70376434475c869f000e12acbcb917c98f725c40cc825b02720c6430e8c7b0916321421a8cc7034e33048958ff71d7e43540ad80390e721c3c38a87050dfe1344b24924505ba2734aa68f5c9983321430e88f304b60c6436c86ad0d3e139c25884ab2d0201fc0798cd30072338cbcb8cdd0aaa33040ad812d0e220b8c443857d0fd21bb40248f0a99c714dc2de86792d620cea66ec6ad2b41334e65e8e4d1fe25e5c7e28555199b14fc664c299110d331e30e8c7b12e21a7cb4080f305c60b7c75a846b1ead130e27f84c289a3013c2684cc1a24a2c7481f4cad87ea04b4679871500063322642c0e701c63a024b8c1990c4604e418c861d12e2057409687150dfe32140cd81b103664aec33d83cd05c63b0c67690d89937188c9394c8592e20e3c0cc825b0c4632146988d330d3e12c425582e7264219f43f4831106ae4112642c97102ba0c6409687150dfe0e3c0cc861d18f632140d38c9b1d1a42f407182e32c8d326e0ae8319025a1c5437f825b0c3a1b6434f86ad09625a0417182e701e6322c6d580ae991731ac4158c6c990b187463d8971071e0664ad3861d091610d40ae8319025a1c3c382825b0d3e0d5c258968105be0b9c63680f32a9a3c9a63dc139037610e433d92ba98db39847428b1d87de1fa24c2c117029d25c61c781990c4604e430e897103664aec33d8ffd079b03f41e6497184b6188c30e8fbb196e32d434f84ed096212acb4096051f7219f406b80f31c8e11141f783111de20d5c024808d1f0a055c37688978df656621e6c4951aee0f3239dd5a706ad066609c831903321cec44b91291fea056c09687150dfe0b8c0d390d319da06ec75e48978e76066409c889705c60e3c7df858f0e2a1bfc0d390bb19da06ec745489783320b64b04838f209634fc415c69f09de139cad0478f8a3e409436590288e7748cc0cc9728899b1c443ef4439ac0a58341e6c405096d0d5e34f84ef037f139c0a74199836606fc0cc8139067e56bc0d883570596400c2c787150dfe0b8c1738ec712023da21abc139033640342c781c38e2a1bfc1718ed319da43820dfc199036604e4846816900aa569c19f814f04be4c24ad781f929020f340444199827206fc0cc8ff5237a163c38787052476070c0e690d32c7e3d6a0ccc1bf05b2379418c81570872163c38b876705c60b9c0cc81af86820d5a0ccd1c5035e066475090c3011e2ef221cc1bf02ae0b646f281391fae0d0417182df05ce400c0d781991cb63ea404780af0e761bf20dfc139037e3e640e4900c837f0c6421c831902ba04b43878705037e419c2669098837f07240df45bfaae604aa266c1c3039a40dcb1f8f14837f473c0e381bf1eda58fc870443985c60b9c91981af03323af48699647020e070637e8713025505967df87e9209503d60e080f502ca147c29089711c1d059607a81c11c2a334c29184b31c4103d60e080f51be2059421c8e150a461a5471044398a3e148434a8e0e82cb070407a8df10ba2171c0b284390a42353423493a7019237140dd81a70a42147c70781230cea1abc0de8df705da0e0c133833a887307040ad8e150a4638846e681bb034e322c68781072ac221c42588df482cb07040b284b9087238542918e21099a33dc082815b2ab910e625c815b0a3e148470784cd19e234d4082955a8383059407a8df11a6634dc44b878f0381088e58e8c9a838334ec69985d10b8e20ac0e08cdd099a35343488469096244fc695800f2aee31b20e0c82b1a6607041f5822283831fa42598cb682df2064a86858e82cb059407a8df102de34cc6ff81c10872261463d85bf190a1a546d74c8584ba1a4470c4c7b81c232140dd8dc4930b056c4b8c4b3199916fe02786ad0d5e1bbc3c286d91bee1a4430e8e190b06156c6ee8d75057a0e3221cc039006e33340db8c8483830f8c2588dee82df05942e885c708c61ab40b78a65097203d46f885211a5e10e40e0878f105616fc44bc6951a3e057465b81b91a4520ae34886951a7e097468f45bf887214842df478f81ca31b40dd8d228b7f0f9402786df0f1e4054111c4b11a55070635689710a0626120b7c16501ea37c469d8e151c0a013c1f286951b6605843488e2904ba03a425984b119a637d467e800f1a1e069464541658ba2171c23180f50ce6134c6a68d3b1c2a148c71040f58ce617442e38df31b92070407a80730102021404383e127ae0fdc9db846326fa15a46a6804f1c4238a40cd81b1035a343c6458cd3020e03940af86f304ae09446ac93091af503d66e48cfb038220ac35686730ba2171c2df86d90ca616342d080f514ca118c44b930b294622fa07accfb0d5a1b642e38dc9038220ac2df86530b4216343498df30ce617447108d9b1b660fc4075825902ca03d40b4816f014233dc66984b700724c2c034846304464df207acd9b1b66096407585d10b8e) (q (ReplayFast.packedGroup 6 0x46a241ec0030c3a066404e8621034e326c0cc81a70c3a027493f862182d604e436c86ad0c4206f419287bb029e51cc63a96648f7704cc63a870c8f1f407429190208c4305ac4c281d309425b14a5b81d52d9631da04ec003013a06ec173cc9b24fd0276001819902721874310862304b606ec04e84f9208a4ca41738fba89f313e47fe409d8db21ab404e46218006066409c861d03761b64356878f013b014c0b58621094252dc1d48013261e5a7428b84d307ee0e7c12289150aa202dc04e80990b76230c2349721265d1e3e02c873326520b940b24733a4e2148c93b462182d6053c18881330752004c2ba42e785ce1fa227cc25b01ce49b46979086888b015468c405981ce03ac8a8400380b206cc00141c3825a226c0af90ae838304b444d815f215904962be8cf28007111409c819900b2000c34a81251f820cbc16c83190382457412d8f3122023a34c4780dd011a02bc37e87130e66593409541258c3a000c202812501e61252092c1250632056c09687150dfe00e422280e703320164aca80030d2a0cbc0d384b10386096ca26933107de439476b8007232d13961718886824b11140cc80592b2a000c0bc8695086a0cbc09c812501ce3f447808e5d011a276a222c1bb00b1070e0ad812d0e1e1c140738435116907060bc812586b2005a03ec3590111000eaca819900b20cbc09c83190376139406b80f300fa049422281c119e2334c096825b0e1e1c5438281a7190a000c6d58cfb07ea3a220e0c4451f0a3eb47de8e471f7e3bc4025825705320fd40ac890a824b01f4aca84e501e6035c03f813900b206ec21a8199064a0cbc18c81250072056c096870f0e2a1c443828735034e070c500825b289a1bb41fa857d0381070e18c815b025a1c5430e86d9107a1554a6f81c303ce096c30b815b007210d423782d90c3a13f422886cb0ad2515ca2086b7104a1b9c29283f518f6000c99841c38c3a1b6418c977902b6070c09641c185c60b7c10c80c51e6d049603e959509ca03cc06b807f0c3a04e402c81bb086a0664192832f08de331c31081a70f1e1b6441e861714e604943dd845103cd04961fa83ef202101f627280f301ae01f430e813900b206ec0cc8325065e0c6427c8039196e069c42f81c104b6513485e915707ea04920e0d0bb21fe3a2c7978107053207046344cb789f200e427280f301ae01f430e813900b206ecaca843503320c94197831902b604b438a86ff034e217c65b825b289a4cc41fa8ee9234a001c8764cb7863228060ad812d0e1e1c1445ac2df018a3e0a27cc4e500fa066402c8325027213e465b8cb528e6568227cc4e501e6035c03e861d027201640dd9595086a0664192832f034e13e43c7885f907a04ccb32814e907b5d742ba478f84b63eac72e90231fa2513401b800702c60fd48ea45758db21ab477e44f99f52396c7e78eff000e554ca9344e58c3a01640dd8199065e0c642728cf707f215d43c78cf119a604b438a82e709f11e3e2ba9595027233dc1ff84b700d6185c30e805903320cbc2aa85f10cee19cc0d381bb14e60f84272831901ce056c09687150f1e115422b86d505920b8c16f82e5107a4cc23c7c51903cd15d60cc8059065e33dc1ff8555027206ec2ba8fad1c8e3efc6668fb88aeb33dc1fc813907fe12dc035976f2b2a185c30e805903320cbc2aa85f129be19dc33981a7037629cc1f0808709ca10d423787bb08aa115c36a82c910be1e3c2ba82e305be28023c7c78f20411eee674976f0632331c12d8cc103ce187407382d909fa1b2ca2b94a728821adc41286e70a4a22d402596b326621bf43dd84e3097e3e9472a80071f9522d67218f87116a3e2267bc61d0929334e74580e30c3d139609c816b092a0ffc09984e5029d331e0738e5b1f9e3bfc66989db8532276cb5b4c85886a03047968f052cde3c7a0a1c1050285187e87f904b1d16094c14c87010fd113e6678803904b613448a48d2f2085016609c861d0916016407e83cd1aee125433d806b00e6021c1fc833d09f250b4106976f0c2e0b6430e85191ad65dd40e6846d2882170420692e910be60842ba86b90c3e246c41197eb283e0a04500485f85c6217a050c04901421c2438286f10dd600f472940a1aa4e5adc72240598c3a066409c8319190a06f402c84050962125406b80f30d2a331c80280a1226a096c8268b1d2289028601c815b24fe04b412d8715289a4cc41f7926280b3321430e848b02720c6402c80a119ee343ca5b8d7701ae03cc68184451f8234ac6914d0fa67e01aa681c0e7200a00e40ad812d0e2a49fc12d944d26620fd493c4cf780b204e464281bd198f074c92d40a180b204e4642861d09160c6422a8451014233dc2228fc1226a331c6954cf781ce401401c815b025a1c5493f825b289a134499883f52549028609c81d50379016609c8c85037a1874245843511e60c6467b86d91a06343c0eb80a1088a347c691825b1a56018402c8cfa9a57096c6958f2d1e0a34be1fa87e89a57096c0248cfb07ea44c2691d15922aa412c25e88149a3f11147238fbf1f0a3ef477880e3011a096c025815907ea58ca050c31901ce0b8c16f82e51a3e00e40ad812d0e1e1c5438280c51ed202847b24d1f9dee11ac72740a187ea147c05093309a33245401981ff0679343e30e848b19ee59fc36c4d0383a65b144c24cfb99e2) (ReplayFast.packedGroup 6 0x4f6a04dc06b013502de28d8a650f1d02ae201839f048a16241ec409b800602a434b94b719d6026c3568efd064a04945a3861d091650d204dc09b10a2049405480030d2e52dc6758549075204e4138857305b21e5419e80ab037a108c0be832b18c2221c1da8490815702a41ad800304e21a5ca5b840310a202241d48573015602dc48a83b505c6221c6308a4914d61e7c540409b824a02a40018697296e33ac2a4861d013616b23c7d2a7204e42cc95892ad07ca34a22d6c3a9058d152616c813906320cbc19281bb034e3bf466c8d431922357c68a80e70e72023ca7e409b8d2e52dc1ad8271075215cc16c81390f2a0cf404d81bd084605f41958c61110e0ed441e849183162452195ca49145629ac2488a80813704e43ca810b029e0cf433a819919d6100c0d295770656168c1da809b0c36146c0f3432b8806162430a82452d2e56742eb82c524b502a62a484ab0f1e06ccc1381250c3a02a42d68b4709160b7c9fb832a889b0b8c16f89f885e711f423a8a3c81531e3c0018549081204942b982d90272187425881bb034e13bc94293db1b7222d4188814f19b60b8c41e80a91ae610dc04488870656164c5fb8ce505e6493441681e30a361b8c30d89190d724b7c53c40a9818e04040f3848b08a211340548d96916b102418096e71752168a42fd78d2a6e5a4a04dc867013601b448a4799949629b4a068a628f1f217c3c78549000604e419f826b081225c449a478f824a4f6c09292850f1e186c28d8a6524f91e3e092861d0006152409c833f081209ac16c92bb061e13bc3cc85a30a9a4a1442f83cd036207e449a839d00a250bca2b85d503a25a4c532878e90bf049442cc2d922f51e66135858904411e3e94e92a71f024ab4775839b1bad1ac630a973e8b5b0e3417845718c2a5cfc1e8891927dd1526092869c8657492c1c79152824b000c3498124858758e448a412580061a4409241998a9217c2092c1250c3a1ccc356819906561c0425082c328820b8c16f89f713fa15ec4fd42c3824a066419587330d5a000c30e81390e02128425284a30cee09ac2b982d90c321d3c171883d0ae2088444382010d620b441618a4914d629e453085ad2c76512a2b8c54b04361e3c01942c38b2216242b885f1058634b23a7d14b0b124c220ccc7330d5a609ca1680030ae604e430e833b0cf219eca5b83a908060b1c30c81990b261674a6f96970be2175c13a82e3110e14b46308a39149229ac5158a7908264d042fa874e858f1874a2085dd0d6e208c3ce82e305be27dc4fe847d2a71066630e812502720cec33d8003296e100c1d481b30cf21ccc356819905b2186442c82452d2e168c2f885710bae0b1c3cc81012eee122a3ccd4df054e15cc98b969305c6221c6308a4914d6295423e980b0bf21e6242cc67905b216242a483b504861e3c48a885105c620f642c884f10e615ec42e478f851a511416847338c3a1b6230fc1bd02f60754bb1419980061a4c0cc41a3816e245202cc69100b106660dd812580061a4400180598272001e19f92bb0cf609ac3ca94b680070b6409c83190332000c02c8007190204940d18623203e3b9408380e302561c5437f8c9b2c8e0cbcc4541a386323bb481480e3020e04ac38a86ff2c8e0a648d4832f24fd001e0038003033204e430e81a30c4604940d982e70d2a421c7fe926d0b1e1c5408281530096096c1fa87b90fd2319c25e8cb11dc107062f888668347001c0cc805902720c6430e81a301d604940d9869505ce400c0e087150dfe187c84682e50fd11c06a5b8c750cf90b9e36c86ad06b21a540ba82e70f7652dc0a781f903960864361461f87e211ec7738c1721d50b9e0ba95f08433015c1fb808883470164001819902720c64873901d020e04ac38a86ff024a3b8c071964724e20a64197919e824b06c400340598336001e001819905b204e418c800700b24c4c07381251902068c0de832f0962217c311825b203e3b9494d988b02b6187a0d1c00300b20b640928c812626039c0cc81390632068c311825b203e1ce438787150e0a1cd4173832f23421c0485487e90afa0b8c10c470185be224c94781dd1ef50b9e00180591936068e0dd927e824b000c02c931301ce066416c81390632068c173862304b6407c772815b025a1c5439a9273065e4684c458219000a049230fc00507de33ca173d31306320b9c197861e8347000c02c81a305cd187e0738eed2052056c17182e5000a33cc38091a889f3090c984833c813b09a419e4059800e1a540cc40078006066416c81390632027441e80072626016419781a71902217c311825b203e3b9485492ab07ea4aba02cd31324fe188c12d901f25560fd445a4007907a0274001819902720c6427c81bd065e0c9400393290e66016430f8fbe800f187418c80e70f1e188c12d890b02b604b438a86ff000e1fa41fa952107de15d494c40079cda415c00390349217096c0738fa71cae40647ca8fcd006e0fd4b5986fd000d1e3e3c781c10e2a1bfc48585231dce43ac00391a29217439c7718007233d13e641e809d000604e40d384f9265244d4399c62304b641147438fbb01c61fa227cc7330c4613e245ac0e70fd2421a41ec09d0006066416c813906321874310931301ce20f40de8c81065e217c311825b203e3b94955988b02b632b242fceed20521ce438a86ff000e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11ec0ec81d720da482c8fd879f0a4247a223dca01020211ea015c139000612c405181251402061c2cb84ab034e00aa2cbcfe51fd6392c7ed880b1fc100ae0c383190c3a056c09687150dfe165c0158eb31902023c91096c9242900ae0288319030e056c09687170ece280436c8df709ce13b4277802b19c6022466e867d163a379453991e920e206bc8d84b1d861e031c11f4a73861e0c640ad812d0e2e1d9c3888a01018e08fc5379077236a06bc8f64a6f80720fcc3f4823120b900ae27784e7049200ac6ca921f241e33741f782cb8fd241c2015c24900fe13bc27684e700a20c640ad812d0e2a00e443b8a6f2f2e19f416582730aaa0c3c2f882472dca00ac06783d1122929be29a853307b63642165c24919ba5e5c13982cb20da20f49054597830e2804080847b1d6632042cb8cee88f7187436c84e709da13bc23d82491bca18b602a808888f70c640ad812d0e2a1bfc388862d0e76051c19a847b11bb487c1f7920e8fbf1c3c38287911126431a39dcc9f19ba331a316cea31d5a38e475480490fbd061e5009119222a44fc8888fb12656237473f41258146000c0dd91ff03760694abb861d0db21cecbbd40a3830e1a5c30e818701461fac09282f72e0218b453781390d2a4012537c31902b604b438a8a6f0e1e1c1430e869505de0a9c4448f6a94df035c34a8c91096212ac09c8a6f067a627433e4a6f864e513476b8eed1dca3a6c12b8d848c5b061c0928695226d061e30e80a30fd604e409282f701ae5c0417782a709620c6495d95a7067e19d418782210a72061c348900514de056c096870f0e0a18b47644a6fa2563a348a98f3102ba252e3c8812c8c5b18b463e48dd82ba003a0c3c357030e0aec3158e4f1ffa0af477a8ef905823bfa15ec47508fa55220c3c357054e061c15e862d11b9242e12e8b1c91bb056c096870f0e0a22247b1462d82b604b43c8815b025a1c543c4848108fa0ec47b042bd9d86056c096870f0e0a0a9c23a8ec1018a0af45fb4187a27e18b40c388dd0f224544822890b224d23762c7812d1a4a40fa3c8c70f0e2a1c1437f8c772a99061e7458e8104ba322a092c61d01465c043f582ef0272069c0928695034e0a9c258813914e61a540d384b106321e44083812b0e1e1c5438286ff14de061a3c8d0bd0f22056c46e41258c3a5c043f582ef054e12c40928691129629ce7d58fc1203e397478090131126554c438494b8d220a9c18c894b02b604b438787150e0a1bfc537c79111263dec7b888711c811e468748e7b1e3a1e44872494b8d220c64746912b228a454c85e808f02ba2374b64412589620492405c161058309741f7800e85773eec89f8fb31f0a391c7df8fb9052f055c6564125824a1a6a0c3ce8d1016305c8a9412599c61874b8092b50db2139c66e8d18814709bc136869b0c3a12c413782670aaa17c409c8125061e0c4433c82f90cea3f2465281a703760984136824900e20bbc18c86d906ae139cb9086191a320b0415d86d50146246495c84fd00660e6414b8cab1f6e18ac0c38fa71c8a3e8c240800e852f137468f8a73020e056c09687150dfe1c3c39381f514de252c04796472d8e060c14b847d06c66114292494b9d9e252c5ec4a7382b604b438a8a7301c234ae87084d121bd347e22c8de71a3e041c891815d0de6120c88589592089347e81590b512b242e268cc61d2ef61b620c3ce51011e402c8038481030d345623e8cee9a075dd436c4cfb9c963abc7328d291d5533de85f90cd205e59bc8644ce58dfe02c423e921f22de41c4b37921a99a747a483889592361331e7a68f53107a3c22660ce4b1d66399474e869512b23a8a2b8d21f20e2486c2b89216996f03640728f4c921709743f4406781b20124658890b0e2a31ec0318067243e0aa48b74cb18b1e04b40af90728b7f39dc71c8e4b1d5a3aac08380950b7e5a1a656c25d001d3296133826d067d326e642890b1e7a3c244ac8f4492171c5401b80d918f6242a642c58f025a05748344c7b8e1e1c5438286ff2d6e31de239814698eb0d6434f4c6998ce392a485d07102a6242a633ce391d623ab473280df10792fde71b8e3b12b238ca539ce5f1cea256473c4a01940203840748eac940339fc07291188217042c79180d91cfd276e4ed8a0101ca037c71a4a019d0e036479549db81c203a406d8e3e85ab35fc16a490ba43e134490b48b59eaa3acc06d808d018210d4245485fa232447481e883d87e61fa23cfc25d1a8a3a9a3c7c10507e63292316c0391e4a3cac7828f2f02ba012c44d825d07e6526a315c16102aa3e322d6d5292a4a3d322cdd11b1e4639fc7d8903d223a43d41fa80d90fd115c61fa8d28824b099c136833a813b04e404e92ba8217038406d8e3881533fb483c8eb3177a02347aa409b8c5a16943154003813602a4001869704e215cc09c861d0366042ca208971024a12dc33d833d041a6084272859b12690496054810b12e2026c0018271080624d2085c0a900061a5c092813902160cae25b93db00d5042e04d81b30152000c34b835b04e2049416c81390c3a33ac20184af0f2a50c41e6833d02160cac42889348657053c9ed840306561624adf82450ae202da2a4c2e305be27f2195c61d261607e46bb9307016e601442f409b8136000c09285730c3a0caca2085dd0d6e2d1c411878d30161132195c09b024a) (ReplayFast.packedGroup 6 0x6940f2879b03d506661ad835906221b2c0f380532f6e1b0c10c839f0345016602c869e816f015c1cf8245122a00cc10d833c816b30bc05a40818e2e09b430e8bc90e2e09b430e97010e2e1874a30861d05de066405b82890102000409c8319054e124419584af19d619f2248cd43192233640ad8cb312963872161c5232521066604080010d3102de14480810e2e000409c861d0cf60c9418794b7037a1a641ad82ef016e014c4c281d503161b0c47680aa816f187413686750cf24f6c17b819900da02dc055839f0c360b0a05bc67b09ae02dc48c9692854b100c122959c85131c5c136861d0fd5020638b826d0c3a5184b80861d0272124439a871710160cbc36c86ad00021c04252835b0942053c257869301020a2409c8fff0a463ff2144c9db2652391c7dd8ef11f7a3efc7c28fb9011a0564061c4292d92003c37e857f28d9020630e82ef0c3a04e4248873513b61c5c405832f0db21ab40008701094a0d6c250814f095e128c349826d06320a9c43b815b025a1c3c382828905ee02041528d2d088a10d404580c31eca148c7b1428985121864bb784f907160b5a43bc289054e276c25084a509460c649948cf1025a1c3c38a87050dfe21dc17b8081054a34b445a8445086a55d479548b5854a34b422284350116030c71a96c91e5121de678861906325dbc27c8deb05ae1e7c36588768513170c14496b090ef348c1288e7d1e42369c81d480b8c3a04e424886d90d5a1c5c0008701094a0d6c250814f04da0cf40d397012ef51d9e0248f048e6b06eca97833c89231c5c30e826d2e0204e400087170c3a0c9433d94b71a9e12447da8ffd0272000430e871704da1fac2918e59057a3bea248c61d09220bba2bec61d27ee325c23e847517b2610c5ee44918c3a1c5c13686d90d26000433d94b70fd6353c4ed8621064e0c9409c8319054e1244122976f09f21d9c0ad812d0e1e1c142be873510e23de4c198ee28e6b148c40588b5049647722bec15b025a1c3c38280390e6a21dc402857d0f2622247bc48778e2a148c43b8f750f223b6a248c61d0e2e09b4000867b296e1fac1928139037a0ed417b806d092122d674b87911e6d21c612b825122c9202e12b825122cd1cd60ad812d0e1e1c1438a80390e6a20143c988891ef213447b948058fd21e7c0248f108e6b1cd4291887723ae59a48cc4767a65243cc6f58cf10f3d1c5e30e81390ece06cc38b479f807258da3b3c0010d3a000409c861d0db21a7c3b392bb067e19eca5b84030a9a34f49d9824529951d9e000861d0db21a7c13782ef0c324ad4b8081a70d5a1d9c36a81e50f761e6e28b814e8ecf187436c838b05dd0ae668d8fb1223a5a7487a885e852f3ec4881911d04a2217a095c15d02b6054c81f40a99bc2376a000c61d02561a540008405092a03cc06b8ac3027212ac1e688f30872000c2738297037a26146d18da101525a7421142978c3a04ac34a8001080a2b0c2558003064a368c6d0867c825718740008405092a0c6409c8003096212ac1e68ac301ae03cc095829711e610e42738767034e569c0a782b9190a3fb215cc61d0e1e1c1415c47678ae61874202849501e62b0c23784dd0632447c7aa809b219e201437385251fda1cee08387f70e710ae645a911e852f48ac88f91ef242a3fb4a26825d02b600f41f796368257101424a80f301ae01fc2458435158604e425583cd11e610e425883190db21a44273812b037a26147528fdd006e321438787150e0a5adc79182b91e123d4c7a28f4900961e6a095c6ad0632069c6718cdd2f2e00ac0958c851fd63ec47ed8fe10c563bcc12e83ef014104ae38787150e0a5adc7848f531e8a3ccc7a483ef2af900ae7518e4b1d623aa44858e6480030a5c34b8767052e1a54015819b036212c4001813906323fb47598c81020e04ac38a86ff0f1200049104297805606cc001876723fe1d9c01581b325760c3cad381b10962000c09c869109ce13b41ab88710d220c643cf839d067e088429c8296873b3f9490f920f23d2242c838429786321a443cf839d1fd6392c7ed8fe11f160fcc14b439d8c3a0c64348879f0db20cfc0bb8c850e2a1e24405839d01de29cc53795af054e1e4439d825d1ea529be0ae8c850e22379453791fc94e73ac412e8c66873b05dc1ce808900a201546608de519351e7e0bb80d701121e7c02a8cc090e3187434886d9067e0c6403f824904be33043cf887119a63f92438c8711fd63f6c7f08f8b07e6055c007487182ee0c64642871518f61bfc39d81cf039a59fcbb180d501165b24900479f81ca47da3b3c02b036604e430e871781f6329417b447b80a2333a051c0d713b60144044402b80561a5c0158695014612c40018139063211ec9108fed223e056c09687150f121bfc7598001a45648541f9842900025b2223dcfed034a55dc640810702561c3c38292210b5a32047aa84752a4d00ae0518003027200ac3488fed0146000c258802b0d2211ec09c83190e2e056c09687150dfe1d9c95d833f061e09ac11092210a72056c09687150f121a44759879f2429202e75191e70f3f0fac21483b08ecf1a440d39221219e3acc43892148e2f1a4488f447b80060b060dd91fe824b5a7c05c402b814612c40018139024a28040c3859702b600ac0de847b1d6648ac91091ef0582485223dca01030e165c27384ef130a)) (q (ReplayFast.packedGroup 6 0x40018139063248847f68f551d6631ec6584067807e06cc00081390c3a1b64033805302d20b9c95d833f0cf61a7ca5b81f904d64eda033c03f033606c40408001000604e418c861d00ce122c07e8435092a0f841fc851919f6054438496b71de63d3c7848d291e950546389871f19623f9c7ce8f8b1fc63fa40ac810d09760502099c47d182d030e3c98cfa80cf1ab401f81b10366020400080030272001c34980a100ce32ec7f38fe51c963bcc7c58feb07e200dc046804902b2030c7f084af2d3a3f0c12b8dec80cf04e40018081007e06c430e80010366066c003869301420d6418c8cb10e1e1c5438286ff00ce10d4099820d064e317c2ba81512d6e549c73b413399ee549c7a340678632000c040800119621c5437f803f0d5a066c0d88067095e04cc0a8cf4d1c723c6c24d8f48826712bc18c80030102000465887150f121bfc3878705027200fc0d880a103365d94a1681332d6e051c046888918f617e420793ad0bbe02bc6c9984b0ff904ce30e8eaf1d5a31cc6338eb11cee3aa41f88c97053614742bf965f2a4e0ec414087f280cf000c040803f0366019c7a340a180be32dc634406786b20d6c01f8139033606c4040800100060c64a5b8701064e07e410c80670b7d001e09c80070d3d00fe0a880a10c3a00fc24584350102000400181390632070c0358439244e3fb47aa8eb302be04cc09641c3886a0c64913911f1fda3d540af812d0e1e1c1406d80b32a4e075486741518142187401f848b086a0204000800302720c640a880a10c3a00fc9f1960482a33fb47aa8eb3038604ce387810b8e0a5ada050c61d007e23cc000813903da12dc09984a1029e000409c81ed096e128c099861d007e122c21a808100060af434983010216054405081bd1fba0c6401c8cb102b61c3c38a87110e0a0cac0c5844486570cac7a78f491ea63cf41f6823086570124b5b8eaf1d523a7475882512cc1028618c8139021605440d3832f03e60cac6588fe71fc23bcc7f58fc307da095c050432b8e1e1c543828cf72a4e3d3c7848f491ea63ccc02583ed05510c062458139096e01ac30b86770ce606ecb0280f907f2219c2f891f323f241ac8fa85392bdd0af6000813903da12dc035867b05124aea0f6c61d007e0004b0681ed0c42609c30e84af2eba35dc036960d07fe122c479846f0002000c36c86ad0c2e1a7c33e87bb2eea15cc28c977705f20c3c48c814f03a6026ca8e979111da46043ff87fd077609d49a692d70dc60d8c48d85f50aba196c34697c5169507b630e803f1aee01b4bae84af0916000409c86d90d5a19f4187891903da0af418086930db2122c30b8d7700fe0ffc68185192cfa5a3ca8e43019aee01fc19f87950d3d0af630e86d90513069cbbd41ed8a265e9a0a8ce7f1f623c8c81e808d2af100fe0008003010200fc0cc40a59f6240f488d8d29222d00fe0008139007e12dc03584a1094619ec099800301020c640a8869306b6053c0f6833d060206f415e84452b5e4ccc05282a70d960a2439a8fb10f2232c215ec5ad052e0af4908832b1c963f847e98ce91fd60944007432b9962056c38a85231e9e48948d98eaf04a20cd2180c14f034a5dea15ed21b1fca487c8d883f502be094440241ed82a2000401f8133027212dc250835b029e1a4c00180810b5a0c640dd81a7065e166c0f981a324363f948b7921f07ea095c40241a38a4611f47f390c919de3aba0a8c001027200fc25b806b0cf6020400192bb0d3e0cec0dd81a70e9e12dc33d861d0d3e0c0419d84a1026616b418c977b00a6068c0a78fdf03d6340c0428151025a1b1c69687152b3a16fc37f821b065623320d1c6cb029e05440d18fe52232431c7a6873b2439068e39a87171cfd00fe0018081000200fc0ccd227223e148c910403f8102066408080010272187436c803f034607b4349840318de187c65441ed8d3e31d41ad82192ede13e20d1c03f0752004c257861d0db21ab433e830f0332020400080030272068c16681ed0d26100c19f957104d615341cf82b9adca168a0f6c0810c3a000c00084af033200fc0d182cd027206f41d480130db21ab433e830f2862040434f8c7506b6188410c8d0303da062c1d086c70526175c2f883b71fbe02242b882a588fa11d44a041a382721b6436586c903461a4c19f826b0a9a0a920d1c1390d5a16b434f862103460ae201fc3a9002612bc30e86d90d5a19f4187808103320404001800102720c640d383250d3e100c01f826509e232a42b2823f02a20a9c2df8717057a3f947a687df02590af615e85231e9d1e4673f87911e4500fe18c81390006000404084af0332187436c83a90026069c356867d064a1a7c01f81e500a6100c18885ad1fbe07ac28b8d030d8e1e6ca3d808302a256742df812d076a1c5448a86ff0657022c058847d240900fe1d48013095e187436c86ad0cfa0004192869f061e00fc132967c807f187436c86c90d960ea400984af0d5a19f400083250d3e100c0d3830f062202040cc8101000604e418c977b0656020c0a8814b054a0ed401f85bf0e2e068e39a81a324351cd6291852124451c5e7d88f232232124663d812c8657014c0a780890b3a3282144d21b2232068e28f921c833306940dd83a9002612bc000861d0db21ab433e80590332187400081bb0db201641ad83a9002612bc356867d0622) (q (ReplayFast.packedGroup 6 0x3fca045c61d071e58147f240818c3a020404580e72c0a48fc83e924907de096c3f4408bac0a47a2040c61d03765814040406780c6001c27686910d5a000c30e84ab2c0a594c045867c80c712c400386950d22000c03180c301da03a409580670c4641fc921804b020a0fac379824904a63794af4917e80cf03a4356906923ce04cc6c1804b020a0fac25586f30cfa0924a3f406380c6019c1c781bb1fb9019e0dd806680c711bc995913f02ca0544075806282cb3ec43118fbe82a311bc0b2862310bd04ce834916b23da012c3c740ed9fb6188c7fa40c3a222188c894408ba25e0e0c1b4913880cf01a4074862307e609740334081871e47da034d72923f9019e3f4906a80c7120c42f400780061874003806300d2019c25980810d2201a434a84b10b7241f47f99249247e45f43628eb881031a4427684ef00d21a542588081036a16e4917408181ee0264b02907d1fe6492491f887107de07d43f440698d5a12ac04f406780c6001c27784ed09ce1a4425984b10b7215547e4808100ce01a4130847b0512022a034c0030c3a01a4045d27104aa3ff48438ec30c7a4972034c1a700d1019e0b08066810306ec07b8099230a3ff484391c306362562034c2ef070617c49d294f7070e19e4bc283a3212a4a340b091cd1d9e4a241a081fd01c259c2033d0571f9a3a548ca919f0096041407083ef04ba1bca031c0070d2a139c34886ad09ba000c25984ab096216e404f85551f76449c8a890fd22820c6c29f8b0b163e2ccc2618b2680b31bac382954c807f1ab433e9785306a175a003c4ef0d2a13b427386910d5a000c25984ab0962027c003803f00d20924040847b00b2019c2c7806304ae3cd463d8e8e80c73d6c63d8ebc80b3018c12a825d00b23a642488f3880d303a47e480c301160fac0348f8d1cce04ac007406987d603a40aa800f00d1030e0748fc90aaa000c0b080c307d6003c0348e431cc639c418d853f118a1e7a034c04b0fd21bbc0348e5b1c921e143ba853f0b020ebc3fa855907320f6c72a40c38902030c7c98e6b20aa0c6c23e948e818703a43f48e5302923e8c0d38ffa807f000c35684ab0962027c259861d0376069407b8099007e09243de93452d46030a01fc0f7013203a401f808b07d603b47c6905f206204ac0268cfc81db1fa47f7408b9fe2490c41e907a807f03dc04c8fc9007e55dc04540a5809e0134831408b87d60584074808b015202947c38cfd205902a602680491e0d029699887152cd63e3a045c16101d2012c3f486df0e0a11d477b95271f3d00fe076957702c203a47fd87e9007e3c34024879e800f11bc89f800701160294894825721ed022e241846f227e059415d812b18da1fa40544007837603dc00380991f6a04ac04540ed87e64982061c0890cfa5c4c01183168153003c82040a584aa097487f409faa86099cbcd821e8137012c3b3409980aa0984044408b8116448418d90f8811700e4096871109061fa40b28231207502060408ff504ae3f12040c25504ba3f3a033d07f04ae413a02cc25504ba0d4438c905a807f0c6c8284007849218b405440038c3a04e40018001010200fc00380590136071c0cc4059800e00fc30e81c70db21ab4003803f000218743dd8059091603cc4e6843708aa1b0cbdb869e80b30204000800300b2486c88c851f0aa50166003803f0102000400181390632187402c86210116019c0f68fe68117069c04f406780ce057c09687150dfe068c29181331cfd019e88d90c91a2a3aba02cc001000e1ab43dd803f00a203b404c805906b60d64044814f0942019a02cc00103760162003c31900060204000861d027200fc003809b0116066c0d88fed24423acc8678cb101ca1c5437f82e68137122c0798d7708aa343c25b408b800e020400080030331001e01f861d0db2001c24584552cfe073400081390c3a00fc04086d9000e03cc6bb84b709161154b3f81d70cee12541f089cd09b210dcbb788f308de1ab405d800306321a7cabb8cfb014a0d340de87ed0aaa17c422b82750592054437e872b01163f9c28f8fe8811703846588715072233dc3bd877919de5924047810726721e349bc81851b121dfca2585f515a1001e04080030272026c0d98fdd0c3a04e404d803f01de06c4356805101020004001831919621c54003835b06b21a4c0e68089039e340c36a83e12f4e5d8c39785c501aa59b404580c3081612bcb4e81c3243641c46949216838703946724007800206cc00341a3a192148c85b409b8102000c000803f2aee280409c861d0136069c04f83590d2607640eb872f09f20a5c39a91fb0a3e486a04fc139013e1ab402892bb067e1a7c33d830f122a076413594b700ce0e7c1da97630571026e18c80030102000409c803f2aee280415e8cb10e2a1bfc0de809b0d260cbc67b81c303460b9e23e96c68387486c838921f22de057c02583f50551026e50082bd19621c5437f870f0e4e1a7c2b981a30386041cb23808f2d8e060c13d847d20e2026c38c87fd25ae4d0215ecfe71fca07b62918fb08387432485b8523218d068e73f81a31d59019e09c87010766245201fc1390c3a00fc03381c303da0f34245806b03964cfa0f6c067007e06c40408001000604e418c922724423fb47aa8eb302be12420e1c067007e04e430e81c3079a122c5a3806a8387019c01f81b10102) (ReplayFast.packedGroup 6 0x2040e281cf0d961b1c28c81770d2213b4052803f03f21ab4001811900aa4c1c0d5971305a608dc14688cd015200cc013862324b106ae1238537040e12b42aa91f1249e139201fc007013e020436586c70a32145c0bb8691014a13b430e81f90926073c26e800301320bbc17b82d700e2099c11b85c30b9e175414688cd007e04c40d580d705922bdc5788af50f4a2bca0d5c00303465bc408bc47508fa2d3a052c4ed039e071427e81f902ee000c0d583832b52045c14580a505a5045e30e81f9092607c400182ef048e045c06b81bf041a0aec118881d288106fe30e82ef04e624d44b882bd1165045e30e82ef0006068c08b820d02a206fa08bc61d05de09cc49a89710386045a08cc273054a24d208bc47511c5029604c96428103001c0fc809f0c3a1a4427384ed2ec60464052967f2baa0734040987d2e4224d4ad782392d02000c1c1976f30fa14cc30b86ad08d217049ac88d1048a219c09882ab0142045c27242ab8706009c31182c71d8e3da4b5e927a81035a0404040a589da139c34886ad00060294308976f0e920f5c1d280a8814b001c276811909ce1a4404f82ab03620f7430e81f909265d8c0f88003014a07341c484b300ce0ae2050c0a107390296bb1861d03f2124c052925285733ff49329271210e49bc7b18ec307d221a2155c1b3000d08c60df80d720e21c647f241bf83464fdc0df81c3869e47920dfc1b504ee21f43a288232b0604be5b3847316b50466bb19588822f4614938853f24b9027e34880070396072435686d50b8a20aa033c61d0346325c9fb82df0b4d001e34a8006803b00cc46683a6800f001c00e84cb00ce05b4b5a86ad013e14c4ad040a5a7ee0b7c8f8409f80060892033c007003a132c0b38007003a1b2c265816d00a61ab4001861d0a32053c08c870d10aa122c1c18230805b0294033401d800e05b4348801d026206fa00ec4e7000e05b40a78007094a040c0168003022e187415582b92d125c8436486ad03ba00740e184ed0e1a087c04f85cd1b3a01fc236849327ea594c0978cb91b52595a15cc16d0752004c2738cdc855344e415492048557001c0b686ad09ce0ae2154c38f246d019e0338fe5242e0aa48634295852a0aac23542c9a45e3ff418d9184857b3f948f4831b22dd0aee2ee85e12fe1045e003816d0d5a139c08b82b98daa1714ad042898afa013c02691ca83db2b2456a8ae70f4a2b7208bc69103da155427684e7000e05b430e86c919ba053c2e6963d120a04c408b951d27ea118c1448d551a6234246658e171bfa095c08882a9809e0a5e0ad8cfc851314cc29b838b0712091c662857c84631f940d18dc283db139c003816d0d5a0ea400995a08387013c02680491e7d066601c803d006e394a0c3c199030d04ae0958f8502ae3eca0dac47d1439068e23a8b04833f564cb84419981ce28020c3ca0101d6038c7434165807200ec01b8e4882a30b7c9fb4133ae4257b498841219c4a632444340ed87ca123a06bd237212a0d048e640c582422322054c5351019029667384e48137012c054408b840e00ca040c61700d311a4031c465083e0f6a02cc04b014900ae397861928ad003e0ad862a800f000c3488695000e12c401580590c3a018c034800f0101016612d825304b2022c8bf400f8d2a1a4430e800f01360fac1f780c52d0203cc1c78ebd00b23d6a062c38f2491026e30e80d72d0203cc1c78eb71eb2016617182df08d5003e30e809b001e0314b40848b01e610d4076838f1e16012402c815b096618aa076c38f1ccd03161c7907f0c4641f2007c03d0c3a012c0aa87e9001e5a0424580f3086a031402c838f09663bd2062c15500961bc4384838f05be031471d400f8fd20554076800f071e12cc7f940ed871e3ae43118ebc8137187404d80ed20f642840b08623213a5a0424580f3086a3c34024805881db1874025815501ae5a0424580f3086a01641c78f5881af0e3c91f86232485026e1c78eb68103187403184b1005601a43488081013644fc22c83ef091627348258e8b1e5e10d4046957909663efa04dc6910d2a018c258802b0c3a01a4003932b0102035c076903f2096188c8229681091603cc21a809b1e0a01642598d2481db4cac3f480ed02ae12cc7d940ed8fd2012c30e800f01da5a0424580f3086a01642598ef081db12cc7dd40d7810200f430e8e811d1639843118c6d0096055c7438e470de25a04245870901e610d471a95271ce6067c74140818c3a3a148a1862322825a0424580f3086a3ca404680c1112e1c1a02cc08d006e1bc402c86fd05ba02ba034c0d701ce03ac07196811d0d00ae259802a80cf020446e402b8962018c003869509da1a44001861d02a200ac7ed91e720d247b4095858f07de012c38a87e90552022c8b5402b8c3a13b4003806302a212c434a86910006019c01581a71fba41ac3f4806907de47ca015c6910d2a019c27681510d5a06f40768133005612ac1ce968100da03cc46c816506d20e0a0b2d20b20da480431e8fde82a3035c24a8a008267061c7d89115216e40f488e96810256041c02583ef2b5503b623780811402061c015859702c203b2033c08b00cd03b63f4800f20dd018e0db80628187080c11285370cf9022e12495e91bc902061f583f32425019e12a825d22e9018e003869509da1a4430e84b100c6019c040808b2c0a)))) (q (q (ReplayFast.packedGroup 6 0x23169349267097a4212265c52d099522d61718480912f0c0ca5e4877863a1f121b2c3652e5521c6347822f27a24d1a434c4172686608a433c34f256d217e93c908f097a49f218ec5df0639100e1df84028ba3034c5a185d090b308a49a3481f8d721acc2f58886901b0a2c17644a5894a207a402c6812dad1fe63fc81e6854b2034899428f8d360d641524207840e2f2a105c28f0626082a236c67b1009065e2e2819708d921562e085c90c9d16662cc91f0908f234400e483db0f65fea415c7dd27bd2036918838f23f5202e1278259236d201647d837e8feb1b744798d9f09291fce134821e816b02d43f947bd99aa42f205ac0b50f791fce05a91568b33493c8c18cc91d8108162cc820487fb0804b70406380c60ff4b5440638c1a11a4b54858d00c5024eb4480928fdb038c06e8e3c8fd705640af8f908fbf190c36c443781fe192c21b47dd8b86172c32947bda2b614748a947bb86ae5774a934795ad2e1e521fec3fd08c91e96afa8bc28f375a246a496de8f2b09142df40939a920b42048c09301221f2a3c9cb6f25c9126e2f5849a8f2328145158d5314f11e3eadf96110ca51e1624c89ec8eeb1aac6494767b14e10da3a7c5dd0bee525a39dc5fd0e2f17aca4b4701a5ae1b8c6b6407d86b601f2379c93d0d311bae042954e81f318d407c46c984b64cc207cc64101f2219a362d37b2bb50c7e18f820d00811a8e643944a8ca303ccc08462b8c6a18aa31ec31b05322832315c6410bad188695392b30ab6477a30fc2452efe4cba2e8c60f2f7219422dfc60d08d916ee20484050cad16b600983ef07c6381a2d3c013191234e46688d0d1c2610a467745a3974e26fc5b0459d9b320e3c6d8459b80a2015c23245978d0a290a1b7c31506de24b22bfc60b2ef915f61c282ee8aeb0ba417580888ae34d3c4f0455da782246a2a9c3892f05153635b89e70d69144e9cb938f15b113e62ca942880ef5f3c28189e130ca20b427986e300ed139697c87e289971ae42f188ad1045130e9bd86b510364e8c95f877c895f20b44f044a5a5b2542a24dc5e3110d124659c8a910fe22bea078c05101e1123e2fb845a890717749b4884c890317748f1884c88f720641e0872088c70434b10445985be223a22ac1cd1289111667a89fe800b038400243b389460eca17fc60f05fd0e962ee980a823304641d2414382a6050a02dc26900b510fe2fd972480871014021440b8a2a5e7a201c5ff0d450f6e340988687b3617473443cd8b8e174423643a783a60bc6178920c874b17342e28468826704cc1ec43a38a2a11921cec20907190d9e1b385090a062b121b3cadf0a022b2a1abc095179904a607281288143028491c4351a7fe141cc514335a6ba4d944da432f8a6a14cc2e685c5306d0b3e2dd85c3059d0cae16f82e313f5022e02b968d07a2022a18bcd8f30e26032180c0df01d63d52179c1a722f50006000800701650b9e12a824f22d10af62ee91e32f890ae61af8182805b502ca8b4001805a06840004289848a5a5c2334199870645ea000c0010c3a03b628c848a80030af400393db0c3a0bbc003802d01da076c35684ab031a12c40cc84ef0a324f6405281d927b60714204861d020232a400081a7057216741449252857b069401641b5864a0e0a076c02d034a00b40ec82e7000e076c36785c50a324f6c0ea86ad0d3612ac25882bd0cfa5a440c681a700020d344ed861d036a0bbc2118f7b1dca023407642e7838a00b2169c2d324550b7633c867711b10b4e8db855b24310b260fe836680cf0d0491e402d89da1874259802d00ce06f4b0284ef000e03dc93991ff0c46216434b927e858f0d3cb6a40678c3a12cc25583cd005a001c5a381d127b653fc93981f10002019a104d5ed062e082416842bd97521554193826928fd00b60dc802c81ef03dc4238044854b19f434d8325203509ce16f8d88836b4fdc64681a317b20b7ca0182f281e303c402240eda152407c5de8ee4805b00040168389070500b60008007168e4f6c27784ed0d5a1b3c2dd85c5057a0a9402881cf2c52077c06a8089008a00a412484ab096219f4af280c30c3a122c00393d9014a4d5402c802d0ae61a5c15493f7036a068a016c61d0916061c1398c8101da00b2152c0070d9e171427786ad03660a920dacbd90fba11f40da843f14890af600386cf0b764f64000861d00fe0e0c80d95a9314e12c4af242b981125a8c2d18023062e2ea2076c0ed02a20a5c7f642ab8b260222152d5a103c909ce989911e84df090c1684237a3ca41b41a091ae84634c24121833a837f06fc19c420386720c441ab41c186ee064c6dd41bf94a20cfa062c6790cee03120d5c47d15f904ae22c8d1d1b5232d208cd6151a8d045e1308242801f003c09540a587f60f72050d209071e44ea04fc26f2e01001e34a800681032344233403f88fa2a52013c2e305be27c2003c09f000e05dc0f886ad000618740fc808109fa073c36586c70a32145c34880270a6651dcc3e97212ede124c49a809904be51ec11d8555038200fc0d6947b0aaa1874050944130a2139201fc1a327ee045c16f81c2804f001c04086910a321b1c36581f9013e18742768493014a494c003809f010207140e786cb0d8e146434880a5007e07c400180272d120b3403383792b52064c1bd947f0406170c14880711b6a4ba2013c007013e) (ReplayFast.packedGroup 6 0x1246f641118bbe3542084c0390821040e357837c81fb142c6b840ed849e06ba008c255002103161f38d28817f00ec164405d8f020eaa01ec0ff080a240a009c1030026015c02a8053007a19e42988533035a03b434a869103660ce44c787e5118e232c4598d1703520db2021c67f0acd004e01e801301fa173c0628177080a06b40d8805d00860264326989305de1154b6f405d817e00f40d6805d0a6e19e419c85310362089406280ed0d2231da076c05d1ba1031605f803d002603f434e869f0866101c0cd81ad018902fe02e80ed0205004e02e803d0206171433c819b035a06c40098109067262743f28455017e1b546e584e70445042601e84ed1025004e01e81ad036203b429b85310cf20ce411286790672004c1d48d87197e352c63c98cd0c7a3692081c03d00260ea433b93d6817f19c405f40c58b9a173c29b9181119203144768b8d0396065a05fc1cf03960b7202ec1b3007b00f405f8103078a017434881090966015402986790a62627419d87e51166231c6168dce82130f1425983c500ba02fc2dc83c500ba1a4400983a927ea040c05f803d2cca13b427785330a6a5aec2c2989d0fca19e419d8531021215d46908cbf19460444266879e82131b640008b2b16762cc45908a0112422c32081c3c5007a03b634a8dd0817f0f1402e803d0d2a627a02ecdd1007b06e41e2803d00ba02fc08485b90d3502fe2998535078a017427396bb080a17142e68119017e03b436b951c81db173405f81bb18d6069c2998535078a017427396bb02321a442d6803d00260ea4298853701da452c6ce8cc528ce01c403f9811032e033c062803303ba040c0959817198503b608c83c500ba1b642e680bf0376069c34884e7007a004c1d485cf0cf214c419d812107060dfc2ce8a650a22065c0678c68817f04641e2805d09ce02fc36b80ec817f11bc26e80bf09fa14cc97b8792823300f4afe405d807a017434d829702321b5c197976305dd0cbe02e803d0d360a5cc4e86790676046436b81a71381046601e8297078a139c0d381bb0b7a04641978a650b4d046628d81e3023116f633c989d0676173c1bf8382852f14cc29a83c5007a017434d84e72d76004c1d493f50b8a14c42de865318e6069c0dd86550002235c8a58d9d198a31541978cb90b4e0a5c6848cff1a0e306c688429780260ea40838297025531563658d8c91af00f432a81a70b9e19e419d838307120dfa32ac5bd0b8a0174329803d0db21a6a266c15b02c232f202ec3c50d2213340d3805c899b171429885bd0a66627413586553129017601e83c50d220174299853509ce5aec2c280131a82386c6ae8cd71a2636dc12a84cd2ce5017601e83c50d2257f201ec1a7078a1a5c62a81790d2a14cc29a803d2c16139c6ad96bb1a0a16b40dd8c6d0086014c02e88d71a8131b66ad8013075214c4635812111af335c14b8d12807b0f1434b8c550d2a14cc29a84e72d7634140dd960b1ab6004c01e8d411c36335c6898c8f02b610422c2cc6d11ae33121e2cc6f078a1a7c2c2869c98df31ec1e2989e9383173c33c83832f021b624a7c6490db10f161e281a1078a31f40dc81b72c5a253c34989c0929f0f1463e81b72c5a06e434c81092c16253a4e0c9c118ed253e009803d1b8e34046378c791a96361c6b283ed053201344a74c7d878a06e4b204c7b83720f1263bcd87002614c463c8d4b199a373a635c1111a36038c6354c758712146a639c1111a6203ac68d4c6f9a42058c6e34c6d809e01246534c6983ba03124b0c61b12c11256039806d092900fe01f8a9e98cf1c8406847af88761eba161c2c3251d317e2f795e4985f03f498c47bd8f7a43b2615c3f92c05019e8e8806721352f66a328bd8984b09acbd18224982f139c00041c1838206540194bf784e22bda5ecd1471f823cc4826947508f645325e6c25109a12f26c42858d0942599427397e4978707841784bbd9ede48325d4c48d07fe12da2e1c5c3284129ee5038a2d045e29ea5b7c56531892c9e9bc938a963f49ec8c3925f2bc63262156d1c123e20ab47af4a7382ba2c7a4acd53114e6256258fc1571f1d188e2c185812336188c8b84b1dabc207041bd83cf2ac52c1601988e5307910f621e9526846708cc2694af782960d72579c2a7071916463448de927290aae2c882aa95e3098c99a4acd8a0235e2561c4a12fc2134a539c51f0a3a44ba537d665265e1b0a528c3892d5d290e93a84bf2115280659584ff1641068e0d194d093ff01fc612416982d256824f6c15f1f1d1b4e28c8d030da5279e16f839493b709dc482c68d0c0224124dac38d25250ad627f847d056926be4d78bd508fa301a4d7c4752a092616245926e92b349bc29191328b0314fc2c045b3893213fc2d947af87ca1eba4a5c5ef135d24660208c42897712ec26090888b7f072c48c451180a2015c2df450f8a22143c2868c068a23303c2888c26928b0b6c52f4941abf61a6248cc1c708d1242ebc393370f7d10c629786010861241611782fb069e1d7a479cc2b159a4e5c5b548dd8c02530a46cc5eb10d30b6c13b829e86cb142c35485ff06c9216615694ce8b2709ec1408a028797184c1e585910ad108ee11d85930ad509ce1408272889301f434e4365877e14bc24c938b089221a43e280bb04ea4f3c42c82d680f35f3c03c92bd267a0d92468c76f0fc5)) (q (ReplayFast.packedGroup 6 0x118c0328303058e1ce438a822b2696584c3a5422b897210d4115822d266200541f083bd07320f5c90c411b8236101a179c16b2d810b0638487132d1509ae28f92268293563c88f8893029206e48ff41498e1204263898083ab1e0b0488f406582aa54aa01dc065219e00ec1a6819b05e50196032803b069a01fc043958f223e020c7598109245209ac0a442c1ad163fb20a4d11f1eaa1484910848d086a5adc383917b03721d8c7f641098212020c759958f223e019412489cd03be488483c83eb02910426ac7911f01063acc01b803b02c201941a6944d1eaa04243968bc320f104267aa944d22f606e47f68109086a1144aa4847924410426124807f010e1234910810907e6485491582450b164cba041d58f010509ae4e6958a80cb5644043807f049200ec90c8065219e0f1c75982c11eaa038402783c3245609ac8bb83a701c200dc0b081f1069a4cc48bd87152ce61e6a1e1c03b03e20d3412483e922f60bc40dc81dd08450b06070803702c20f0c160922087870f9408c42c1809e123421a95270e121bc41e182c0878f07c4041c03b069a06ec8bd406580ca48640d280832b210e9e1f382c187c61c0c91340839d660b0491481db01050b0683c84c10106075c7aa84412d6e1c2438f8d3503423fb2041c1f100760d34178406580760d34ac783a680770b048f7958f223e09a48bb803b00fe021c04188c3236e0134138922b1d66483403283c7245207840ed81e320f2433c7aa872d07e60fd41f783e92442489c90a92190992117a396c0e1049201fc04386df02921c1491096b7086a12321e3d1ef2b1e447c138922b0a3e489c1e383ef0e0712c490a43c7849247bc138807f010e020c46191b7009a09a48bb803b2b1e447c75980e1241a019499886ed0e2a1cb437d83c7219e074c0d08423a0f21fa47f643c79d66023cb24842303723fb408387392966060a032d11f00ca05540b1815b20f2489c7f681e103a607740879229219e059cab38f5509724864169881d08821c0c1e3481d9d6659240dc84228fcb058cbf1479b83723fb222fc45128f50fae1f883e507d6489c90c921508be1324a3d443d820a55f418d962e86030c0421e478184e222fa3bbc83b1e251d7e7758e8d0a3e3ba23aec6892fdd1d1e11782db04ee1d7a19dd85f06751c9627895eb0d3d0466046803702311c3601883d68db73d0c1a08f168cfb0be43f1466b8bd652343a3829e8c53014c9d5402d805a1f8a2c3d6f312aa218210ec21d008113ee140866b0cba198443f88d0878b161c8b19689022507ae27d817d05c60b7c4fb83c514960e2c16c861d0c52146406997ab2ed635ac0f580872b5918a617182df13ee0f145259761023e290451e849910d6292227dc2e305be27dc1e28a4b2ec2047c1c5861905b218a4517935126a6290405d8a3d093217e4285841709f61f143d38475088d18a61718a1d05c6292415d86b7278a52a21e2c2e30c3a29240018a0d2b06206c95f83c48b571e6cb4482672f1911661a7868108b60e442d295cf0ef109ce344978e823f09cc5f584590b562adc08f8b51147e1a24c1492b68b571c34a698b9684e72fa41398b97147e19f45a8427388b2514c1394459960e2fa4340845917d616ac51f862904e709cc55b462987124e9428c8bd52d5e2f9c4d785f9254516ae5838be90d022e5c08f838b16a25abc2d597c517cd116622c870d172d11665f48b07147e4b74410881b1ad24afc5a887d530e64e5c2848229156e176c5ea427384e61b5c3924273854e2fa408f82730db62c1a139cbe70bf60b7c34082bd2baa26ba08fcbe9172e2adc14089471292250c5a8830326821dbc9ea92f926721e3441a87770eba2f8c9cb8beb0a9e2f9c16f85fb0bba5c8c22c89e704e646b4314835302c2036c08f475d96a22adcb778b968e4b25249ed8ab70e4a5abc2a7838916a22f8c5cb96ef17d11c965a393db156e2f9c24589af05be565a36dc00317cd16ae5f0881b25f250ac55b9341050e0a142d885ab2952209437393a310461e344a3894302fe5d8c9ed977709fa1b5c5ea938b17ce26bc24e980b0a4a120440e86db07ea058c12d89d68e1b2d4451f8be90cfb4fa433cd3d5104e200233bc8270dd2208c3a2829f18460e42338d41909e51956340950925b918f62fc93828c6329a40008a6c8783037c21d83c08b87170c168440988122154c3c44698c1a11a2034c60d00d118ae1df80fc8c2b0d3c45345d7870252722e7c8e50a6115262a4973a8977231425d8a4288071a2c20145cd8eba2082009c0130c6105a600981688b8b004cad1428f80260a3a2dec0130c5503e600980f886df004c1b745ad802656822d3c0132f2d1676009930e8b0b004c496458180264ea229bc0132c7114d600997848a67004cb314531802650c222bc01308ad1446009956e89d3004cb4e44cf8026133a266c01328e512b6009870c88ab004c3924433802612b2208c0130bad101e009867c878b291cb718a1c876b17ac2f48a4a86ff1cbcb628ac286fb0ed41104377ae62608a1b6ce0b15b10ce64df9848865f5e1c9ca8aa083830ddc0e042dd8bde194a164c6810cfe2c2a14bd3471889099609183da847717dcc26884c846309941184225984a087a0d7c2570b0106a6302890a832f20f423240ed82ae03b20bbc4e914e904ae30a823a82434d7c6b793b48233) (q (ReplayFast.packedGroup 6 0x1374c1c896c87870cb41de82d310a24dfc08f43bd85a60ef442889a0877b2e744f743a798ca2762196c85105a6014402b846500a626f4532898b129a1ddc9b6847110664a7c37384bf259d0b4e028805708ca260c4c3897505a621444b742d38d0e141c24c948b1036200442941098c3a01b403882a705be0422120c6030e2d08e62fc97f6845b14049c5422b85de2bac01441d7a8961aa420982772f8506beabb81cd03ae06f20d5c94515a5050e30e8026807f009c016c5192931009e28c822b004e006c6248b8f2baa2f3c574851917fa29f4a2093e9111e1dc462c87c7289630dc1ea86c2804f009caea801b177e2e7c016857b176900b628c95d500362abc5a486ad09421674bd386c305f2050c09d83bb123600ae300822c804f006c013802b28564f5441394f11002291a015c01b16f6575400d802705021ab45ac85e90af653c45b888230942133421881431711009e00d8a9f157a17a435b881b25f2164c9a0401b8a32185c60b82390356006c01680270bba575442688231036209c3ce878d27464be4374803f268252a49f485b10b6e000c54582d30ab200ac196847d08565fd4217862507de0b641728ced0ae61bf4b9082410f0e56bc1a687f5035e188cbec919c865b2ae48e48ab685a700b442688270dd2208c3ce881b27464be401f8003268216c49f4878d0bba0b4c196869f0ae6189423e89f6865b000c1a6839303e20e0c4ac403f807e2a5454c953928960ea454b9665094206e40d695d100062564169c7670fea1a7a11cc519045751241c58d02805b0b7c016402ba9c208e41ea857301925db2013c22b05b21464013838b01a62d0c01593872f19009e11582e305be06ac00d89f305be305c1718003109a206c97c93410b6216dc4fb884d10421d4c411878d0f3a177423e842b0c4a0ea42b985550d3e08341a6889f004d00b62ee86ab005908ae00d81ab0bba1aac28c8617045600b62fd828105a61acc32e8661005a1f8c05d876f0f1a1f2cbb4840d26d50b4e14085fb0d56208c40d93390f1a4be46c497690b6a02ec237971e845706ac00d82d30a325d8c2ee822b182e1a7c2b9884d0906206c2d885f525f24d0454e42d38bba1624120822b869a0e44c0c8778803706ac36982d300360b7c163838b2baa000c115401b8356006c16982df050217ec5b98b7d09fe0c6e0888b5a85a71b4c1c5801b15aa1464aea8add09fe000c1779441070647ea15cc915080d08e6bc8938d07aa0f2c11c862d029626aa00dc51905725d840d595d5086a1ab460b84cd09421b0cbd395d1048a12b425b81b902725a841779441003645b45158b8504222be215ec5df05790ae6bb081ab05de510413582b914562df45508b8b0bc214bc5ad82bd88fa104c6be42b984d61464bb084350037006c5738a050bea17849f495f7182e1dbc39a971080370b1c15c85fb060617849f4801b005a1dbcaa4878d08fa1dfa15cc003143109ae1ea856e846b1a3c2d941ab8da60e2caea8617035608d40018b0084835384000869e846b2ac416f8b4b069e28e41c885e104ee1dec482843f123506ae28c86d307165754001823503562a145498681069e56dc4fa41ab8002177412096ad0356208c4008a0a83571e340d5976884830b7c2fd8aef0d02560c15e88270dd20e541778734846b14643568c172f4e1b0c266813b07760f5417c891b046a2a14549834f2b061a342e642358bea08b457796d92ea20902116c68d045e1582115cb01161e2cec547847d0bbe0a04bb48e31303a0d8a113c7a7063a327448d41fb8bf2103c239844683bf12cc09b89410d3906662f784f882e7140420b8499304619c43e486611aad0526161913c8287102c9c694e1061e51c2041c07101063d747b5814902e63cc40fa814282e706cc7b541499c5e3c020a1c0531e2e055401c80831eba015c7bb80551e86014c78b806f00e20d7418c889b102a1c5425f8bcd1efe1a5c7c140eda88200a2041c05500a63c5c36d80ed028605240418f00829304e40a1805500a61b6c4594143804601c418c814306363c040dc8f6a81db014c78b80571eee12fc7bf80ed09663c02076c0ed0632008c038831b0287087c79d40ed80aa014c36d88b31e2e3d0c07687650e22226c09c8f0082130bd40144083aa1e050a024c855309d00ee2b1845d111500a6ac7911f0052489c0248f550a3e00ea014d58f223e01247aa80292442148401dd22903c64832014d58f00923d5401d801702e605e48f782f11fda01247aa81e3245227340248f5501e6020c83c803b1b4648642608819102a1c8c18c831b0e7a45dcb448227043e35248db880b005207ec1a0823510520b4c153854b08ae0352041c0491eaa563c88f81df2452077401d82f10a3e14840b59227002e4882024c049219e069c8ff4049810604e402440838092483404183892b1e00eca3781988107563c88f920d010641e40be80bb03ce04240868149054e025406d851b086a549c383838d0e520ae2084c17d0176563c04181e70a2e41e40868095223e12e4231871d0e52060c1af920d15e60522041d20d00920784914958f223e12cc1354065865a101a024d58f223e3fb4083804920f2020c3fb922903c24832024cfed020e563c88f809501b60424384872b0182060c02487630e3901260a482810c0e563c083911f02b600e404a80db0092) (ReplayFast.packedGroup 6 0x1e44c1408380f2268202ec05700aa191c2b6404780e201b417a814713aa23dc46788a30d1a0d3c17d86010e8e21b2012c02100da01cc023848d005a0092023c96d13de0f2c4de4025892a0086062804700ba00840848051010601b402b8055003e01c417b80b9005225c4171896110a611ac012406f8d622762012c05700a23604772402193ca27ac010801f00460094037986f098626c2037c59b0a2a166c27e89eb13321a1c4d884992916206c400886c80bb011c062805d00de0cb44bf406f8166145c03785170002015c02981d10a32426c9459413252101be00080b500de0144029851903ca0e2c0cb406f816a01bc02b805100a601c403981a50342076c05182c317b10176062804700ba015c028808302e6015c028831730fa06744ea89290a2e0e2c06b8998833b014402b831706c20b4c23a805725420144041806d00e2145c1c5800105ea00a4a0b92aa832f042444640d7914661b447b405d8712035c0cb819d00de015402980712eb601741ae8971046d06761c480d7032e61f402a89d52956228a0cbc8f7032e0e1c0848880832f23dc06b805d028f25c401440d7857e0cc429a405d80da01c4176404781ae5abc1d38197018a011c4c389bd12da166c27e860d12960e8a023c0d7018a01740238139201d011e02e831901ae0314947805725160f94028808301be01548e8805321360e9c0cb861d00de01b4023807100e600e40a9889b0e2a1ec45e69331090a4a54126824b116200a4c108633129626a202ec0d7018a4a3c02b928b00a2020c06f805523a2014c84d83a7032e1874023802300e20174ae08147201e00e40a9819d0f5e092c10f9192833b22c44d68d631181051e06b80c5251e015c94583e500a2020c0cb861d028e0f0c25a9286828f037c24287ab0f5a1c1437d9527028e438c0ce8ed480bb0094039898f232601741dc928680bb01548e8824b00ae4a2c1f280510106037c029909b07360ef480783c300ba12121e1c429036e3b521dec3e501be1fa21d3c19701ae03144c1805100ae5fec15f88ab11fe01548e88057045e0e9a1b0c0510106015c0298360832f035c062819686c32ecc852419780a2020c02b8173a51e10ec94540d7818a035c02b805109fa0c5c23293b1130e140c4ba40d7832e05cc06b8982824b2764455822f11fd035e06280d702e627bc305894b12ca01bc036807300e204940118221018a035c0b989ef08e221cc036807131160e2c176417380ae31940cb80c5077a182c3da83890716252c0b988e312222234b77897882e70b4c0b9891b11b608bc442417382e614b42f186b906c2208c47588ad110105ce037806d00e201cc4c689a902e622621b0c3030bc61ae433f96ef28f2208440d8891112a0d8444e43bd832e035c0628987077a183c1c2894b10f6241c49c8ce113a10ef606282d300ae319445742d380a2020c02b805523b210ec8ed4197818a035c169805100ae065c2ca832d12da26f41d1c9d110a219fca0689a4865b03145a342d3968e27ba06bc0c500ae01540288c6501ae119418b83d512f620b431086e30b2a25e435c898281af015c63280c500de01b4028807100e6035c0cb859510a20b4c196882d26f21b8c1de935f0d7226a2196d3bd25ca1a1c4c842d392ca255c477895281af1aec1f140c580ae031427e83c301ae1b6463282d303b60fac1f1805700a25fec1d1840d0baa102c4d6894d065a358ca2f88c08817102ca7584f28817199424c92e526be047a1f5c9bd12da0f2e42883ca87ab4ef49cf897a85a703141e180d70db20b4c0e281b300ae319427e83d507c7214428d43d580ae0144bfd83a30baa0dec1ea89dd135a01dc48d43d5865a26f44b683cb8af62692196c6850bfa4ef44be891726be243a169c0570db2319427e97c102fa063416989dd25aa246a169c17d09fa0b4c4de8939260652a448342d3a5aa4ef43e0891681af1b5c06286cb30fa0f0c27e806f00e2145c01380d706ba0cb400189d513620b4c4cc432d800625fa169c3bf0d1617fc20b80472802608c07e87c50f8e138426f87a7279e20942218e0b0d7211d423b82511072547a06bc02701ae23dc47388e3114223aa06bc02730fa015402980d7065a25fc4ba897b12de1a3416983c7ab061a0417d85b2865b0f1c1e5832d08ea26621e5c47513610f1e23a89d4865b11d419643c38786031436c987d13b226e401385171306268440189648787031427e80570dae31944f789d9277a20b49bc83bd90a226844b2944b13710b4e00188bc818b014402b8465018a260c16987d112de0ef44888975078605f4b0c87c90f8e4f5441292bc878720dc0238021003e008c01295e10716223415886d730dd0ef601080510712063442d40c585a6015c02980c5077a14141e184d913150f0ea4c800713610ef616980c5077a26c423a8c1700ae4a7c02880530eee13643c184bf13150ef636b82d2818b1404169805700a20ef40628783000e526402b80532d062662062c2d3077a015c02984dd09b2031436b8998818b015c02880530eee11d494f80c512ee06e493743bd80a2015c029877709720ef423a800110824a7a1ded87d0dae2754196c80312b90b4e169832d077a0f0c362805100ae014c2858777093208b43e287c70f3a209435c896d0bd211c495498392bde4a7a1e1c32d077a0b4c1e189a50c52))))) (q (q (q (ReplayFast.packedGroup 6 0xb8c077416183c2496a0afc1cd24b504fe260816e81f755dc7b54089a26e48d40b080390dda1c4436f871b02da423c082889b211e44dc91a8161069e04fa004d2731d9205d407d8789001249fc3c08089056649aa004c78924e63b2407280470012462418e92792cde423c08ac1c924b500267649273008e09b408a815f001104563c492731d92011c935811508020ace93184290fa50456935826d022a40140afc33328dd045693c92731d92039401b815f179a471c0ff811524b50946b5b8f6a80131e24072900507c20fec1fb927924c6057c21483b1056614e40049661229609448e3431d87c20fec200926b24c60e6c21483ac862f152cc2f41298252557a17fc03106f90bde12d80e70fd1098613683ff01fe00d2028c26100a10bd610688d885db16dc9a08b4e852b103c2fc85df0f3a1e9c3c687cb085e4b8c14a8238833b064c0ce422b84721fec35484170c79051636c822a802b0054b2540ef828a1bb206ac1ef03d203bc06a42dd8d12219a169d1f10d9647ea161c29103220dea016cbcf293213f430582c30a2e2d1c5db8b4b17822eb424c868f1742512c01688030f86246c3d99488859b165416e4227844e5d8a15fc6d727b5089e9ed8227057e0b0e36b8bce857f089c5e082bf2ec22eda15fc2270bbe4f6c36584fd0c32512c3e2803f175a0c741b2891a844f4f6c36b822709fa5d8a113c03f192e089c15f976117690afebb08227174a17e45d893dd0ffa5e245184227a7b618641c5803f0dae1b5427e82270af62e9a113c57b29e22efc1138822832f122403e40cb80e6122406582ff264a170a062c197010a03120efc13903bd00b62b9858d3102246a00dcaa9057e2a9c1618aaf156200b440d92bf2746006c55985030efa4ef42ae8aa485872aa40018a851562006c55985030d022fd43448a92857f27d4558801b1566141c34392cd100216bc40d93a310122aa215cc61d05c6087a016c80113e9006e15c8aa5005a006c557402d857200b455242b995520ae4a4c806f15562ac42f1867f0a2e196455342b9955e11d42fc8aa90a02105c15c85170d860eec5588443159a1e8c32f8b2685732abc5548aa7093221ac55841118bbe11f4bb487fd26f20b7c2fd841302224eec27b827f0506127424f982c855710d42808984852761d462584ff1871014e18680531825092e13d866a846f198432d95bc843f0bbc0144215b05a13da102c16329e9004e00982b88383004c2e7419d8026070201ec0130079065e009844882e7004c3854081802602020a3c013055504960098b048213004c4234103802611b206bc0130409031600986f280fb004c03e40b980260dba059c0130ae90076009801c8147004c0814089802633e2041c0130cc501e600984da8033004c00c404580260112039c013127901c6009893480df004c2a7406d8026161202ec0131239015e009891480ab004c47d405380262382028c01311a9011e00988128067004c4664025802600ca011c0130111008634783c6803f13840f985268027008400f8023004a23fc00988d313b217f49c7882f1ad261cc092804712620154028845b05b20e14166404780460094bdf88728047004c0128021003e008c02e868114b60bf402988f08047008400f801300e200940118057119622dc02388ef118e087c02040578042007c340806f11e200949a488de808f008400f8013004a1aec036805500e6124c36c85db008d007e036805700e6319400f973e80df0094344845900f201bc9ca87d50be6140cb9f89ac80df0d3c17d8681105e20b43a98d690dc654f419194ed28464b7435c806e80f311641a782fb0d121a042fe938f11de5ccc2c8882f0ea635a4a9e8323284601be12981fd042901762cb88ca80a71a14b68401f8c26124a009c01f00ba0084036807100a6004c31c82f6802717242e380250d76008402b805500a201bc00986090c1e18d41c6928b23a24a545de855b113901be01286bb004201b403984930db2186c041802880a7007c03c8025004201b402b805500e201bca1782d905ee192c2b680a300a602e447f405380a621cc03b885c80a71a24028805327d257dc9ea81f1106a5eb40f340a380ba236c02e8931004a0084036805700aa01c442482f71376192c416856d067101be02e802500de24c446d8885272e20b44dd884880df01bc34483032a8e22ac03b889480df23fc03b88ea803f0174012801f00460a4c051893110e623fcbdf85fd00dd028e02e8025014602cc46d80b9908a1cec47840b384ea01740128339105a4b5c4dd93411091028e00f802300ba1ac4149405d80f2517c145807100da203401286bb0042015c02880a32ac613f4059887311560b6ca6e8029106223fc36c805d267223744ec40b380f2517c1458025016620fc44a85eb0ae21ada059c05700f2517c028956309fa10d4038806d101a0e0401280530c0a537441893390166217416d9301279a41ac86281f50f7502ce012805700f2517c028956309fa5374416935f0dc6200442740a380da0084039848c810725c443682db114501e60c6808309fa05f40128079122e4b544dc407989fa01e449887c10faa236a03cc079138e1e143e389a10a2a028a041c17d004a015c029818d01060f4c48b84d90f0a244a041c17d004a020c4dc89bf11d5028eb6780a281071e1442880828147) (ReplayFast.packedGroup 6 0x1acc411878d04720b7cbb888f514450d4e0ec961c8697460c8f882991d810d0608f8a3d13ee291450e88b914950cd636c80ec86632bb45c9884b18b50cb661a8ad7045e2dd207ec43b01f9031627380c4864b09ec47489e10cda5512191cb5d063b14b418e4127820e4f24093431d8d1e1a0c337430b898e0942184c04f0096131213ed12d245a0e3c8f84279aafe528210bc3250d3905b613d86ab0bf211d417197890bc21ff440392d70e825e54374880f06c65c0c207841508320e5418583090df2155a074d2912526147c89e40b182da16b2048c5e105c61a2419a85f72dc620c43c6978907e620d4374882f1ad21d14b7a96d7012226245c083950cc209f413c835506a603a41a586ed0df61cc4058821681cb0d34157409185c617842fb86a713462e04b71868906aa20c441794830e8a1e346b4865d0cc22624b8197890696039463180911b7e4782045c08b0ad10c5e9f492d90fa90c060f58028853b0bbc2a48028842f085c14e42f7a7d64b92172c68b0c550b060f392eb0a650ade03594b6844f089c00d42b38c324d4214dc325080d0496067812484db2b742808ac884bb0dec0c985cb052224940a74259978214045d64251970a094412e8b6d04b2247c5c1425184a22e1a12ecb77170a15ec5aa4259970a097412c8b870a2e2db401f8b6311422dda12ecb8504b22e1c12e803f16c5097612c8b8716ee1404bb18a9b0cd2221a12ccb8504a32ddc4f0882d0dc62004443424f8c5e18ec208424d99be0b6c09442058d5e01b41488024826b08141ad8135293908161028359304904a609485072a65081618686af099a0814a4c830d0d5e057a102c2050046121c0ff4205891207fe28d8c752d5d03fe07f95c6835701cc32b41a58a2a1b0a06ec5dd082e17e428083a508ea08e4c11844708861494294825b01ba0fa4102416182ea26020afc06b080d04fe09f8c0f09fe301a09fc5050a02309a094cadf09fe2b5a08ac6870932522c40d86b70b4a16a48dc40ed85de03b2085c383001103ee24d95070d6d03ae344979881bf0cac0d540b98cea02e206dc6750b59034628a8b1c815f180c4e1408989da13bc011405f8312062c012403b876e035cbd140198d3a006434d40398ce61352004c009007203ec89b403980a20454172885f01d6014493c8115211e0b9425f926b10be12e4004806100be0584802815301be037493991ff08a230bcb5c95f90c3a1564ab695df24fd002608a908f02c240140828153024e014493c8115211e0b9425f926b09720224939851d24fa0fc40b0900502a600e40258dd50e2a4cc40049235087a093c12c825d2312471c8ff927f03fe15945b7803b062e4c7c15b841080130454847804b02c2401401c815300a249e4044927307e21c5499882e5097e49ac25c9435001200a412d824d04d90226044926b07f2036c0688f6b00a249e408a908f02c24014082804b1ba6042c89b82e52d861c6425c84df0e1e1c54a3d83d7302e30ac38286ff0f12498c1cc83531d925adc1d583af011a109c44480af26761deca50410b81b6022493583f92d31036e068811500a249e4847810b24d612fc21a8f6b02c2401406d847a8217014408a908f02c24014228885f02dd036e028927902c2401408a908f09be05ba068c05124f204fc08a885f211e0584802810502a6556c068408980a249e408a908f097e0b92028c115211e042c93e812921ba02249398161200a04140a98521226e049c0b787190e1e1c54260870524d60fec06d92350682496c8e381cd00a20c047b54129821649f404492730a42066c89b410b8216076c92d410b811249cc26e8115211e058480290dd021644dcb45816f0e321c3c34787050e4e04a47b5813f83c6496a094c0e905360d5c07e95268217022493984dd21ba13f408a908f02c240140828153024e1c3c393816f03e206c42938ec90f9e04a40479379084a20240c240eb839e3daa004c1b10011036e08a908f02c240140a980390096011c34b802924fe03ac1f986c881330f941e0408982c24014202808921ba02640f881bd2c0610d4abb8f6b01b60b04a934099a26e04548478161200a04140a981270e1e1c140d88ec92d3610d40af82508113022425c82e48113042c0e28115211e05848029137011200f4014869724fe0bdc1f7813e811305848028115211e1c64202923522f606941a080ff24fe471c0448098834b10dc8bd4089a46a44dc07d8161200a0454847804b04ba0c74044813fa4c60fa4159410b834a3b2493e8115211e0584802810502a604fc93582e5024e2734387850502163daa18ed23502c2401408a908f00960fbc12e808885cb0454847816102de401209fc115211e058409f90048567117c935426da4fe4c948e34161835a06dc0b08115211e44dc0aa804b1d92038425984b524f2498ca1a81a121ba043404782b304da00a4172926b2cee1c7439086fb2cc20b8405742e5ad7211444b9848a84db12cca1a927902c2045484780ff04da12fc935845107f21232136c1a121ba44dc08a908f096649e425a926307da055413642b38342437489b8115211e12cc93c84b524c60fb40aa84b904db1edc231416184da44da08ac115226e058493e851f24f20acc0b68dd50b590ace08a913709ce49e40b0851f24f903ee07080db01f63b22136d27d0a3e12cc93c40ef85ca)) (q (ReplayFast.packedGroup 6 0x46e08d8b1116361794411879d09ce4aa41d481b9282904f61a682af250a253c2c684f1275d046e1a7810f85f2229a082cb2514c62dd430a8c3081730e14307828b18be0f142f797050b0202e4c0a82d681cf30ec08280e715a9041661d810516460c345b986890c0a0a9c1978831267206341c0958d14c2618446e8373186504165b982dd14c1039e5b9818d0f160a2ca359747070a0be4591834f16e6039c3ea939509fa180c42d80d31811039e41788351ad21ba41a2839104520b649d740e388fa11d45ee408d8c9e0ffcaac4061a1361c6480740598c1a121c20480b480a32c5c5468a17165619a459d404f9a164902026c059009a41b484c906120a60f64849855b059a221c53d8a7914ce14f429d875c809b05940268fa11faa3f7c7e38e51201240342ad8299011e0fa452e82cd027a0dba026c10502de054c2c7870f0e2a1c9c37f804d240646347668d6721bd01363eb84c1009e0184026920b235e156c2c1404f9a5613440c1808f1da501363f680e3039e3b42005c5c5146a49647fc90831d8247c4005857924a1012e03e810a801b1a540d98050800b002413e80050d2a4952002c27d000a44b48f8800b1d8200dc00480e702c61a4c92c825b07ea0034171834b2a3e14e4ae2400d84b6039c01b87e50dfa0fd40b1836f19da147c04690d724ae07647af400b809a012c8e082f321050016002912d005209f434a92070a3e47ec09c800b03790016896827d00120014841839b02aa012c00480e7001a0e64109400d9d820d2c8c182530019001689680091d8236f4073827d07320c9c1a5839b000a3fe40878329023649540b1800d009e494426797b682370ca408d400581ce0c640ad800500190c9e13e912d00120e6419383330736084a1ccc25b07310e6e349869524b20fd492a43998d264962199cdbd009e494426785c48427039c18c83331ff2056c3cf400d806e0c641b786ef19e6003439b8ff904260ccc8c1424b8bd6092c434866109ca1cfa1c7c5d52f9508ae2f0822a802b0d3c00a818a86c3140c0eb8077105a53321adc1d7095d030e66f803f01850d561fa83ed18c10cc63e488270a990ace30195cc83ab0cc41668a1306b61b5c53496ad13fa5d841988a130d020d54166835b0dae29a4b5689fd071600fc52788230f1a0e942b985dd047211d43d386bb14b21414318869f13fe1b7424981d507160b6415980bb03f607aa1adc10b27b60e24b57829c86ab5f1440f806f14d10cc6166835514660cc49ed89fd053a5bbc1b0435587020024198c6d706610cf60ef81bc8663000c5344095812a049a17fd3790dc62ab411642858a1a0452135c4750901051e0a3869a847f219410dc82d0cce4f1496d401590c60e4c14281f300290806047812683af4de4371854c83ab0e0c92941c58c224f64349856a83230e04004418f8bda075a04ecb3f174202745d1868903222e6c33f818f038a2e620c7cb9f013a2e8c5d081911736063c35c88ef1036246c95f93c10faa141c08f41c58a062fd20c8cba1032228bc0c7826b023e02745d18507138a1f520c8c09d1746246c517938f105a1b8c4008ba0831f02745d18b950c062e849ca882d0dc62004517409d97322e840c7811f093200fc5ca822d0f8e209404e8b9f00de1ae45cd418f8a2e0274a4c8b9e813b000c5d0861d1212243457e95831046206c41287a70f1a4e8c37380dd004e2e52012c6bd038a2cbc1c0802515be0c3453682db189a17ac60982750cee1ada012cbf3189a17a40e28b2f0516517c0c7819107020c3400498270272027434a92ed056e083417f83a9004a086c2a38c42838b29b40ea88210ea607146268c4b14da1a04ba48b7e838b071453641d5a5ba31320e2cb7f189a1a0417d834f2a7a2184106891883170becba040c394ca0004a4c813e816f36f40618598814f30ec1988c2080272f3c1818b8e80171a5400986d903b6340c36385170d5a07640ed81d5034e04e40c5800b0cf6128c019833d014e080410d85f10821002e24584b728f6002a040cc4917fa30dc60f880318b1004e0ea86950dae004c28d808109ae069c09c84b70312062c05b40818dae004c250851a8027145436b81d903b60d6434a8693038a14441aa801300d6101c1878329047e5a3ca0a4013832e183442180810a6e004a1aac511032e183436b835b0d2a1a4c4158355071e0204009c03100d6004a1c7c0b307ee0ada0e2c19703b6071434a8ddd1a4e148c6ef4197890e065a005cf5f21064954928800b24a50e1e1668a8114c229e445c8a5486fb27fc36e848c86df038ca084315862a009204cc0992112054c7ff409982b227b2005c4bf0132002c63343558c6e190c29b42cd859a0dbc25c8a2b0942288c50e841306aa28a41be8a1f0a0211c4c1c93dd09ba1e8cbb885170c0e5f4c269437d859a0dbc36b967a86ab0d54166ca2306fa28a4516850314560b345108387143e4f0451393bd26be28721c3ca2b26fe28721beca2d0a060df451542cd945a28ac2838a23059a28a41bec12114390b36283868714561b14aed84992916287c33f86810f2e18344438a090ed608742ca83a9076e28744a895390c0a11bc4f982cd05d6022403e869e86df0dbc5148355807e0d521b7ca23144213fc50e8a2b281a19fc1b0c06f110d0d561aa8a1e86bb000c0854355800628ac50486810bba) (q (ReplayFast.packedGroup 6 0x46fc36c81de80cb004c03286d92509019600984e70db262141388af72f4e4d8c28a80aa805709948df401fb10a4a142668a6f065257ea009c011010201941c4835f0066009c09f83310eae02f435b882310361e749d1802b02fa040c298801f132e264c6038b7114be004c59082fb069e197c24f849d0642083cc16811f011e4bca00fc01100661adc40d93a303ae1f3c00f880911ea10745b28a53162e049c17d834f0ca902f6a608010810301940198027027e00440408bb506624f5452f93e916e102060198065004e00442bd8bdb002200cca6088f480cb00cc149801100ca0d6c61c4065806600442bd80330526004408a8bfe806703ac6138b7b017a2efc0408027181e019441193cf00662b6c4258c450c225d940a44033817a2efc040806510464f3c0138c0f01d6309c14593a50c3205242989739032a0d4c0198229047a0a5a0a4c08100ca20843a988230f4e009c60780eb184e2dec59582fb069e29a44308c3f02b62fbc64e8c448103312c05e8bbf01d6309c5bd801102922cac34080811042206c6b492bf30e61b049cb82290a1e176c56d4149989602f45df8b7b01d6309c3478149070a2b6cbc3882d0dc601920a4c0bd2eb62efa08dc75b1ad24b5c41793410b624bfa075c14902361284534815501d614c459540eb8292312c08d8b7b00221a0422c80eb05b24d4c60741558db20a720a4c11b09422decbb0977d0a622b6c3088b2b188a29a42a489da82372efc05ecb7b00ca206c97c93e914d1020600886b30bd22fba032d503002100ae27b84f5082e301a009c011180e53546134011805605545e7811b010212e40a486ad004e145cbb08c1f15d22e3ca15876f0942004c59d80110272400440a908b0392074c0de84e708722562009cc490292009c60f8155179e2e3c040976115d250ac3b68d690ede1e9c009851702360d3cbd386c302760eec16388590685004604084a126722ba43038c49082e046c35489df13c62cec14d85a700ca29f4177944122e63fa49e6933b0f7e47ac008825503fa555c0ae80bd0dd9052662e8155179e046c5c7831714f900ae0a480812d96316427384a101025d84574851702aa134c26a83bb02762e3c009802a8293046c04086d900124a4c27385150366122c0a4415581022e3c08d84b902aa145c62e86d90d121f544178d6902c6534c1c28b3b29da05bc0ef900e82c702040aa851706690556040811b02aa1b641c4976105de510490441558102046c2a99293070a0cd208dcc490236140460f411b804e600c62e4081971e30dc08d815518ba312424c86a90712009c60f818d2eca56a453e8b3b05f60d3c18e8c5301022ba4177944110e2479462c81c515e2056a040c11b02aa317462486a9186e126453e976516760c7462980270c32056c04041558d760cd408d828b070a30dc624850d0d761a3c36c92e5252620bc28d8d690bb608a4a118c131675046e0aa8c5d186e2f3c347850725ca20b496b811a82b716242b7970728f65a242aa4155986e31245e78027183e608c3e493d502374fa453e410f8d0e2dca082c30d066d004638887310021037ea5296af043e0414bc194a52d5e037a082c10f27b25e0c3678617014a000408d8105294a5abc09e8155077e4a2a0aad4ab16c904f6bd894a70d35046e9ec96af2f06043c0008105294a0bbc01482db14ed043e08d869d2f061ab42e2810e82370414bc186cf0c2e5294b5793d92cda0f7c1ee888b00621a84b8695851779043ea27928a820b5e0c08280010d9e185c2f986d109fa5294087847515922b142ee948702361ff422686268237075c564410faf06041400086cf0c2e17cc36884fd294a4f6408785dd02362b14a43862503ae1ff208dd4870bba0e943ff87fd269a0bfc1b6410f95ce2b2456e8417290e100a082c6cf0c2e5294b5793d915ca2b1c56d82e529ca0dda05ccc032ff501b6036818d28d61abca69974b070a56a405c828b020a19ec30781b30372043c2739665048a08cc632872505ad043eb57851b19b65f4405885c50d3e50541d0824e820b0e14b57806d031a534cba5878b036606e40828cdb22c2053a082d285310a2f248b095fa81a7315c5408211167901b6a69818d070a56a4145878b0d5e5dd403693530c7e1f7c174901a812f5d2ca69818d28d60e14ad480b909361a9417c860f0f16025c27e8749004a034c082810f142a04f457d811b166904f604b860f031a51ac27e8749004a0e14ad494d305f25d2c05c878b0d4a034c082810f142a05544108753051604f443085011831034e27e84b90a16126442d80d316d2295c58d831d1831025eba594d3031a51ac1c295a90172126c04b881082ab5d2ca69818d28d60e14ad480b909361ada087c28b0f161abc036935301a614543229694812f5d2ca69818d28d60e14ad480b905f20a2c3c586af2746025cbba806d26a6176c087863f022e53840824097a7465d2ca69818d28d60e14ad480b9012e0afc087c6a5004a12649e18a4b16220c8c5fc4097ae96534c0c6946b070a56a405c82f905160d7c15f8105027a025c1668afb021e2e1a04bc2f9004a04143ac849b012e286c5258d6f07b6054e0b794ec812f00943ac93a305f2046c59a89cf13962fe434093610d664eec1ed88231042199424f849d02de1d143a98349064208a410793af305a0b6404780970541) (ReplayFast.packedGroup 6 0x1a5434985d500160e3416292fb094e5a3451a400b801607a40cb8023032a144407e4023804600cc1b88375001607a2011c14902ba06542088421083e00ec0af400b810201ec0ba88c3010a008c12486932d1a065c02697a7035a06cc0d8800a809b020403d817511860214bc6802304921a4cb46819702c2065434a818d03de03e422984d9031a0d7c08981ad009903f6c1a815e8157070c13f409f820e1c1438d87272a4e593c0a083570d1e03f200cc2b905c600a4055945b02160e143c5818d01564a1434d8019029e027c0f242f38e660d72158c09d127624fc1588ab485df0c2c16642eb8702002418686af0497000c0ca815e847f142411f40d784f60b6c125820d104e1ba440d92f906c60e4417c89948027004c07580d700461544133806485d31ccc00442e596b60d3c58742d7965a0d3c5be42cb80020452008ca510021000630e8000858f187419a40b98172004202cc059002101b60368010811b023400840e781ce004204bc0970021065e0cb8010857f0f1400840ed8c3a03b215dd439002103160628010853b187414e41ff83fe004209ac13500210aae48f8010849f093c0084205840a00420d5c1ab0021004e0098010843b087400840cb81960042154c61d0555051630e814480930124008406980d20042151c46900210896112801085432f2400842999296004214bc97300210a4e2e8801080c7018c00840d781ae0042145c61d0fe90a0e3ee801084ff1e54008427d8b7a004213cc78f002103e607c801084e3187c008419983320042059c0b3002109ae30e857c84cb16ec008409f8c3a027a0cfc61d033d02be05780108147028c008425b8dc20042020c0410021095e4d3801084ab6244008411382260042039c073002108ce632801080df01bc008422ba2c6004210fd49900210856b53801084274f04008420fa84e00420fec76b00210766b57801083af1dcc00841d386e600420e2c3970021070e2ca8010837b163400841a385d600420cac6d70021061e325801082fb192400841718c8e00420b2c6450021058e321801082bb1904008415b8c7600420aac6370021052631a8010827f18bc008412f8c1e0042093c60d00210456305801081d717bc00840df8b42004205ec59f002102b630e84928157187495a40858c9a0042040c489002101ee243801080cb194c008405b8cae0042013c05b00a6009c528806515be014456b857b158101960288075004e01445288a9913fa200440d92bf0faa144c09493c106cd016e0138a5100a2019402d8a9080eb140c1ad4065804e014452886810d6a20843a98065154601d4503406580a21a0435a8821103635a495f938f00c901d6a9e820d00820152032c02713c22a644f48ad880b7016c41686e329e22a1a02dca830faa140c544405595c608445484051940a009c0288a5115d9014656e805115aa0154416937928962afa02ac5070faa2a82028c053151e009c2bf8aed154212e456e834f05f61a2428187d5105e1d4c6b48861068e2b840b7831e804f004400180270002004436c8335057227c440282cc804f0004008802715da2a8c5038051152100ee1898314800300fc1c4803b03660154008807b00ca000417181eb149e15ec52640018022213440d93a310461e3403d82bb00aa00ec00097f500ea16bc527880914990006008884d10364e8c03d805500022ad408f8bd72c3205f4ba3805b034600845a7407580222134411878d0e8a1e7423e97f517ca16c42d7857310fa10ac106853f07520e042aa8251162a30140108c0c80cb004403d848b05760154000835f14aa2b246088bdd18120b8c30c847d30ae126415a818d25a607cc03294f7218e02b4154807502e2049c7f2407b80aa004460b807b00b60b6417181eb010251040c68a6b14c2186403a95a90a02512c43b8724810300440ea884d0546208c40d88250f4e1e349d186e73046215c06e407b88ea004202dc48b01be0154008803b182e1abc0c695a900ca0aa490d869300b606e490f916f03763f941fa82570b8a061c165406581be01540088c1705de4ad43c5974728ba053c34f809f2ef50156b6280aa80a31a04ba4403b8002004401f848b031a5c4c9fb925280030a9c177801105be0002019c055080d00060198389007e0044bb280ab0bf609ac000803b03aa0b345268021141d00ee2fd9207116a148c9ce4033871200fcbb28011006611d40978a55163209dc1a78905294230743bd86110fdd00ce00885fb00662d9c52a8b192f120d3c13c4033802200cc4ff86dd09264812019c0330bf600ec02882cd04ee0c6a028cd8b23ca0d3c50c8277045500ee5be81c3165900ce27e85010e5e2df45358b2d13b6311a013c0030021004e042803a8023004c03280bd004e00cc0088051015601ec5a484fb16c901ee0098065004e02ac02880bd002202045d5807b285502060098065004e02ac02880bd0066004427d892712460202055c5172efa184453781b91175014605e84a1004e145cbb0803300222b1c5018a9f0a020cc4a6a93d50cda4fa400d977d0a62184402884e70d864cbc1a7802a810300440198501082e535435b849f093a208c40d87e7274609fc141821480cb004c0328081094214c427384a1006600441b0807709865fb45d54081972212842988bd100222ffc53f953529e1019600984e700ca)))) (q (q (ReplayFast.packedGroup 6 0x9c00d40e186be042a04ec03d182e0274bb1847d0bba1adc411878d2ed2050caca80030002038427597a7070625640d681c906fd038604e847d028656540018001070649ba04ec47d0286565404e80090d96494a04ec00100060e0a041c2f1033e4a3a003c00301060e0c1ae8007013a0ba4ac48501028611348fc851d2b2a47da04ec08300062134411878d07060ba41ae85dd013a050c07088f5065608e2070d589089a0b4a04ec00301060e0c17495890286145c8fd844d02a20aa2041c001028a140c090803c806f00dc4d989b71782050c0a98c10806f027401b84ff0a02050c6044037813a00f401b8bb70f42027401b8bb716e650b456a803d08fa267c4cd8143071656546048dd900060a5459187550ede1dec3e294f9277606040bf865f093a005201bc03d0826177c07180371542512c30c87c502860e2c5b3836501062e2a01bc03d01c6089c24c84130bbe1a3c23e944b056a1f143e187c927464b4c3ce87a70f664f5437487cd01c210ac184852507da13840a193e908d607ec01b8003163252a41a780ef0721038e01e85df08fa4e64a2540a9a7b62a8204ec09d2ec2050c07195950d5a145c088826d255a491c349800309425e9c36180a90dba05340994111828600f4088976102860b7c01e811f2b2a038c2ef8d7d2b12364a0a9c16d14d5047e207841318210446497892b17820964088409d813a2d2c01f88f911fa2d9c0b682cc813b00f4bb0851702865654001847d069e2c0416b8a8f16320af42808e10807b05640a98c0102c2047c28b821f02b2054c6008161023e145c01e809d2ec205d20b0c15302b230044b1895f02c2000404e814317ba05b4524417580062afc58782e52db505860a9815918020584008809c82c3054c0ac8c01007e054c0ac8c01032a054c5ee8159180212e43568b5b27b62afcc368bfb0466074c0de8207080e1a6425196aa82a705840ac8b5d02c205640bc88270dd2206c9d188211ad21d4c5f98185023e061c5888681069e062c1c8817517be08b4332815282eb0b640ba809d02c205649a99758830f05d4029809c830b05840ac8bf302ea259c4b5881b27465864404841b083a06141828307305906160b0815917e605d404e82350d020bac588417582f2206c97c817482f305840ac83b50d6d05d60b0815916ba4fa45254173a78a56c20b0c161043e01bc0ca8173002214649ed809d169e2d4c54a84cb04a105ce0b08011013a06549ed82ab023e087c27e806f06061a3c0b984990662220c9ea942b157505ce5f696ef15710586000809d0bba050c0b082b12ec2047c5eb84ff0d6e0cc440d93d527460bb440441618bba058432f8681000653545844161af8a208c3c685dd03d608e20acc6bb030a20b43718161031a05cc036815902f205d41c0830d1826563414898610382074c400834082eb061441686e302ea05620bcc185105a1b8c0ac817902eb05d43408801141905e60b9816100da05e4093818d070204d41868c1300ba56342ea98610172074c98581fd2a8105e60bc818582c205cc03680270c0a4e54a6e850316a505e60ac8161031a52e40b9806d004e20c441687450dc605d434082c9141a0bd402041758d6a05620b9c16102b21aec399817502e60b6413585f7036608ec2408521227905d635d82e882e71aec399830082c305d4166809d02ea05640b9816082eb02744df815882e7056404e874f0e7609045ab8b4f0a0e05ca0b0c701043505665ad8159013a05e418b8a4882b305640b08b5b0d120e041728a49256e01b455f4159949205845ad8159013a5efc18b85fd02e905665ad81590faa05e62818bf082b320c499c817902b2453c55f415982c22d6c34488dd02b206a20bccb5b161e292416e8abf02f25d2c04e417982c22d6cbdf831708c205d6301850717f62f740b9c213023d0566114815882c31aec1748b5b2dc620b496b86bb0e66058400c8a4882c30e0464a415983a62fea08ac115032a1b320a4c69303860cea0a0c1e703d2031c1c6413184fa1a8208bc271048a0554009410d871a03a2084cb930a0e2dca07ed85f050503e6add97a6819701e408b4085819602f4059408388ea17e43d3878d2909017e0f481ad00be4a4c948909b097a05bc807405f83d206cc92b81e90e6606c40d681b32f4e29940f781f703f201cc92a87eb00be40cc7348f912132023caaf8a7107ea1c3c3dc872709fe061202fc4bd02de3e8428e810d2016017c229900880bf0564b3b83e7097e1eda01ec2cb0e9100ce0b8869e80470e0c92b4007800e1cca005c023007a00cc040800b00f6017c006808280bf00f40c681e72aee002c01e8081031a079c0678127070a5c5410a95c508a608cca53820b069a5e9c02f86af031a079c0d7836b08ae176401f8385004e02148d38223281e0d42042c2cd19be221c04280e714922a043518a6a810b19fca88879880bf12d40988108809b1d14434403d801600fc01e817313a6061ca9b8127032e0e340e281890412057a01ec00b007e0e3434c8039810201ec0bc803d11860954bed4033870204d2005c69500161abc2e986ad007254dc1c683cd0e660fe404281972fb6098c98d80710ff20f4411e805e8017002c011c0030515002e3498195029202140ae802300160e34a9b8411071e112c13185690486057a005c02300f6065c0ae8149032a) (ReplayFast.packedGroup 6 0x55e007953682ab003c1a84153801e4fe20a8c00f27e105160078a3a8287003c62b4141801e2bea09ec00f154504ce0078bb8825b003c6054121801e30d208fc00f15ad04760078b68822b003c5654111801e2eba083c00f0719040e007851a8203003c5ba40ff801e2d3207bc00f126d03c6007893281df003c5c940ed801e2bb2070c00f187503760078bd281af003c62d40cb801e2a02063c00f1899030e0078b3c8163003c58d40ad801e2ce2054c00f160502960078a1a8143003c503409f801e295a04ec00f14c5026e0078bc68127003c618407f801e2b8a021c00f166900e60078c50803300dc00b80b50002007405e960301be1bacbda8019001e0adc0854019818e00040978215054e02d4b08802f00620884007875f029e05040d395e30031007634c8017801e00040e284e714ca01ac00b81bd00c60a3c93e4017801e000425881fd09da01ac27784e7000e299401b81c5014a010c09780b3002e007402d98112c0619441c1807f01262c7a00ec00f000204bc0398407018e5eec058839d023a050200bc00f09de01ac27680010166005c09784b10966071434d8073080e08c4063830f06220b441c7828d0039005e000812f038a1a5c01c805b04aa101c1ac801704dd0256b4d8ba8810705dc14b928080df1a84afc94508047003c1c680228087003c4da403f811e041c38887290e72060c18c80e08073000434a89ff00b600e4c08402d8082070c3f9869e8023607ca7a400f80020aac0ec8001043e020c1c581e103c6076c021803d0002065401f84ed013a074c052809b09de04e426e811500220c6403786ad005a11e423f809501ee0cf4255829b0b4e003c16a879f025a0b9c38790d51eba027c840409588de0252016c00109ba087c27e85250f9e4b5c3718001032a13b404e81d309ba1ab425594f1080e00b433e81ec813b04f45e5870d046502560d5810100b601fc34b81bb037d010e000819501061a741a686990ae60a5c10f803f00220e2c27e803d012a027402180a101524eeca25865f0cda29742b38c3281530a0401e87c927aa535c9a08b8a81432b9c2bd8ad08087000410f84fd071600440ca803f01060a5c34c85730d3a0d3404a809d00de00f405080a9060602b44fd8ad500862b3a056d44b10061f24c0989f881530e2c0008195015215ec54b40a1912e0b34128818f16be132c5b9409d807a006c48d8b41297a1fc4336899d0fc102560008195007a1a642b98297043e13f404a8ba712362ec420784710805025609c8001032a0a5c04a8c1115ba2df4623986d185102560ea88011036035c97c93e91531020e01f8001043e07fc0ca810a80c700040de81d304ae098c34d402195020b6c5764007800200f400380210d2a609c000806d004e004402684fd00c50086000801100da00840c88003010613f40264083800201b4010803d00060644008802700c60136026803d01060b341288211013a2bd2041c03d000201b401380ad05f6025444385770a5a028404186f706b6298a050c025014229aa056c03d000201b4013809d004a2cb4050c68901f50276041835b0af62c9204ac00100da009c1a78211012a020c62040958d0260fa041c00101ce1a8c069404d807a00040368027009a020c034873f0e8a4e8c3bd882301220d3ca504091807a000440080e728962cb2041c03d110e020c0488a1b1432284c1428a10812315dca9e408380021d443a993a310421ae40738079a89629aa034c5ed10d1013616685ed009a1f14034802527862dd2034c83129b9018e061822306a2084434196f30e861d143a988232a7a53c40844045810e01a412d8062806f06cc004402189ba1abc0008011031a07fc532802105b200dc0b1815501620b040f885270fb21ba41ca40378002008403684ed2e3207fc0c686af00890086000801109da01e4532800103fe1abc01082a501420da40af40218d5e01e401b80b1304e299400081ff00da009c0c693cb06be06b404184070866125c08184a303fa07341eb802104660b6c1668387110e126c296867f0d7209cc40d8a630dea286a041c691304e07fc18981b3036212c40fe8225163d00de532800103fe00dca28407980021a5434b819106fa016a022c04501e216b44ad4037800209940fb81f9091a06aa010d0cb23d63d447f4907502ae0252003c4b103f9000e00081c3008203ac09382bb01fe0a62000c0010286001c39980ed02861ccc001401988d63e02001c1430006001c1ae9353006e006416c8a81091e0b32000c007000600040108b1916ce3084b7a8a5480430084000847505e61ccc00183852e9606cc04186dd13fe02b4947403780322862010c021000e038c56488a9114a05b45024021854e001c1638001800e000401b400780425f1441286e710364afc9d188230f1a1e9c003809d0bba08e417182cd2dc6009443c887501b9008600380210bba197ca6a40218d0219fc003809d004a000c57a96e310621e345098a370121001e04e80070e66008434080030032284a010c09d0e66001c14e809d000e009406597c510364afcb71935d0d0e008403c8b6a81970274003802501965f1440d92bf2dc62d82065c68100062c4a010c5dd2dae4e445bc4007800e177435b881b257e0274174873301de0e04c178019059a5b8c50d8a5700424d4c2ed80cb14c503be04e82f281c7)) (q (ReplayFast.packedGroup 6 0x4f3c263800100da062202bc123001e178c01186b5103620843a98823280e015c26380ad015209ec2548071016206dcbfe4057814a003c011803383160bba018c06b096d005600080150d2606f406f81c30d2215cc018803314d6015c5e085d7070204140d096f680af00040de8c470bfa070c62085e70ae608dc9e387db0a8601261d481848067609c0c283a918c230f4443873b177500c6000803300ea005405e81c30d2215cc0188139030a05241d4867505f200f4b4b8a25049e278432f8275106220b4a0392d706c628e4b978bc48063000400a803103861a440be813f02b6000413c8184806f289401e4033802a1a4cc134015800206f40e18171027e15cc019850300ea4e2401b85fd0d0a4ef4418882d26724f3c96b88170776012400a805700da140c9de8831280e131c5708d5305dd015e03a80450f21005628193bd10624f3c2af971b106a1ba441692d7280e20bc34285fd009e131c00a84a51471013e5e28461110d00563a98683098e28e443782fd18e21dd4b66818102fe127400a85448093286459985e70092011458093e915f1012654792c9279a103420b80bb08ce2c62022c00100d900de03a8b3700ea29e46278541171500ce01b8032802b005405f4037893600dc5948c3d1ac2299a01bc6850bfa520c4779512806700045968c4114d65ea48488bc100da2b72007c001019603bc00780dd27d21dbc3a2879d04f600cc0fe83a9008208340e180eb007a17b4034829f01da0b64097806508de00dc215400f800200cc0fe8041019603bc036818d01da003cad7827703a6035c46e89050e9a030c9a6805d18260e0409a94b9014e4c2c2e585d5017100de20980c6806700cc06580ef006e0d34063804901c2013c06e93e90ee21f1c022404f80020e0409a8105031a304cac683fd01f9012601b834d00660124c1380dc8093031c01b834d0066050c06585e701de4fa43b78771280e1f1c2738139055e06146508573075200f427e85430cbe4eea01bc0370066032c02480dd061a609c1c0835930560634b7b404981de4fa43b887c701c2031c022d44b007900de0008033019603bc25084e70a6252dc06e824527d20c0c11984d70eda035c09d8d6902a20d1a019c0010196050c07780c301a60bec341834f2a7a161c3a880ed25f24fa403680dc805f040c00b40238cfe1a0402140218d12043a00fd3e916f900763718013a9e200f2006c01f039a07240e881ad033607e40fb806b00de004c0af809500d600040d681b3001a4f5c03d84bb200205bc845400d807a06b40d981b1001a0224258804f04923b149378f6714e611e408c4013839a07240e8800103f207dc093801d0026119412293d7008a022200fc06b006e00cc0d6819b036600040fc81f700e600bc9eb800d09da022400f8ca504060cfc12f8021025e5e34167848d00c9007e035802f27ae00040fe81f703f201cc01e81b303624bbcb4d801f0b7202da00fc1f900d600bc9eb808909da003400081fd03ee00cc01b806f035a06cc0a38049003e008a024c00103ee02cc149402f800207dc0fc8073006600dc03781ad096201ec017807107660ffc07a804900ae1b7434f40578336015c12540498002012400b405783ee036c02b81ef019a0082017c0870962020c1dc802f03ee00dc037819b029e017a041c00103ee07e4019803700d601bc0d680eb008208749c382670106057c5d48023025e004a041c033006e01bc0cd81b300be16ac0e38023055a04a203dc2452616086410e82be80df06b400081f903ee01cc27396650d863284089869f04d2086201bc1cb035a00040fc81f700d601bc28a8073310a139cb32803709ad01be0e581cf035a066c0d981b1020610d47af8ff91d82420c86b80d92a4e55cc2c74033835a066c0d9800103f207dc03680272b1a01cc03d8379033a0dec16181930b9600cc0e781cb010601bc081408389ce4d8c1cf9664806706cc000806d00f6066cac6803280f706cc0cd81ad036207440e4807b06be5e9c0af80071d8a026486d8201200101ee0e681c903a2066c0d98001003a0a8cb4a85d5014501be0458007048e1a7cb8a82ac806f2ea408b40338d5e06b40fb803302d209740e380d114dd00ce0cd81b303260b0c000958d00da07bc06a8125000e017a010c1e92f4e00040d981ad00be07e404484b103fa495c00fc12902aa05640c181790d7e47c4652816c803b0074bd380070002137403d807103e200f42378107025614ac3e787cd25ae1b8c95f801f02b2060c40093e90211007e9bc8793004a4f74a2580e0803b017c0058001003a07dc04080730d3d007600c8001010207a40f38177089e1abcbd3975f000e0dac22a8130803312cc0d681e9001600040d081e701e60064350813700e500660008032802f00040e280170032020c0a5801d037a007a00cc01902be064401b8017016a0df4037401982be00dc00b810d002e00dc05a8001003210dc3508165025e1bac046818528b5003e0078020809b003c0264091801e0242086c00f0219042600781088313003c248405f801e017a02ac00f00a9039e00780e681a7003c06940a7801e029a012c00f0049061e007832c830b003c15b4129801e04a20c1c00f0f4905e6007824c82ef003c4e94175801e23ca0b6c00f04450586007844482bf003c5324159801e337a035c00f00d5) (q (ReplayFast.packedGroup 6 0x20bc6b4801b26c60eec00c81d304520d145b380af0025006600384e726c60eec00289c70f52003c8dd8019007a0acc60e401b8006001400791bb25ca20b496b882f1ad2005400382af069a0044718813b068e56c41664019800a17f400384e7138e1ea400791bb00224d8c1dd803d08264b1cae68a548027573401e4011800200140078bc10a062c040018015000e12e45a586890faa20bc27387531ad2508ca768229027605bc11597a726c6062c48d8515265e1a0c0fe804e801f003c00280770026006458980112fcd0066000800500ee001c1098b290e76284a009c001000a003c03b800710ca296c11f882d271e006403b8b60801f001403a800f174e180c00e882d272a2d12007c001000a01d457f80070426246c01e8d630009002e5968a6b08c2311a003c03d001600140038c8300424b94416937925ae003c0098325003d004e01e807914c1003e5e086a3176d002e00186af00160c34125400b8002001c0738045004e0014641802125ca20b43719379001600f4048944b05ba2df2006c229045e074c59b400b94d61a8c01e4007800e002c002800f004e18140068011803a20b2007c00100da001e01e94f110364afc005800512d2001c5d8400b80ea0012003c9bf16d50016000800f000a004404b8007023a04441818013013d001e000800f0022025c0018007002a0abc1a680250a020cc49ea800b29aa1adc33688230f3a005c091813907b602a40a093e90149005eb3283a9255200f2008c003000e0054157834d001e00940028011013e0454bc988008023003c00384a10972140419893d500220b34050942b028a005c29880a4802f0cc43b087570d02062c0b794ed1ade00f2008c00f0cd204f401393e90035002e00785e90079001e0038005001e00940af833127aa002c2bd803c8017040404e93e90265001e0028025007a000400781530af604b404e866900da047a002c0010006003c01e94f1104e1ba400a80250af600140058133000e01b4013809d2e9e5282005c00f0af653c440d92f902024fa404e40058002000c007803d29e2009400a88230f3a17a428a82af09ce0694bd3834d07920024002846f02ba02040cb9539006a05841d496670056008c0a080a52e8a02a2002c0010006002428a97a7034a0f242738015055e049c07a84cd000a019402381b512b1001600081270b82058cb4a85bf036a55dc0ab80048013000428a97a7029a06941e786af099a00ec1898291019e1084102827d2d29000e008800b00ea00040088003001600240e2803d29e2206c95f938f002e06f4031806b051d005e19c8b78802300040018009038a004401784e700ae042a009c6792b610046005801109ce00940018013007a19fc2bd813302025d1404e4013800212c401e81fd0af6024a008c4350006002400881b3034e06e40dd915721da408c77481f5007e023c38380c11efe055c94840118016000c00980250022005c08580010d72206c9d18355001204e40c283a918c215cc3508197036600f40d387bd195e512c0bf87b8802f002c12883030936221c0b986b68023004c008809a8027000409380eb03860a640eb86a10102012a008c0ff01e203dc005867f0d720d544108753002607cc0fa8011015205841a7953d046a1b9412994f48023000400586b910364e8c00981f503e6209c374882326721e7407f80f101ee0a5c0a2891b11ba006c00b82e1002200f200bc00100520e440d1834d018a010c35040138d72209c374881b27460e4c1a6803d250a512c0994011a8960042001c00b00120e040098017004a0004036800309361adc40d93a310464ce41af80e300120e04357803d289600c427e80630066139c94284cd310a2fdca8d40338202027446e8120806300f4a2580092776125c000806d07021abc0318407040e0da48e892930a2a061a00bc00100a9004e000835f00da038c00580090702181403a8013002e13f4a6e8199105a126c37186b30d72544a009c00100ea004c40d92bf272a4e3c006801984262de2006c76902e9002e000805b0066137400680b5002e0164024812701d20064018800b03ba09fc055821504c21a82005c0010102002c350817b00e500660b381a10031012600084dd041e077c6504033809a016c024800f00ba140c5968b7d02160004007806d0066014202ec4e725610136000804d0092017202dc049009a016c28a800100bb039c085405b8002012402ac02f250a62140ef95fb02d60a82026c0490216000400780490a0e12e4017806d00060132024c001038a012402a800900af085c266405589ce0126000802f00aa070c0244055801e320c01780210d3600041a6819705ee0b6402d40498002049c0c880bd00861a5c0cb807d030a03241444043800206f409c82310002049c0e293fb010a16b4083806700c100e61dd8a55056600f2019c2dd14d500560198015001e15cc01c86910092318201cc001002a06f40e18039001e126c35b881b25f2208c99c88870002003c12893e911ba026c04b807e8067000400a800f004a070c01186b510364be4410875310464f3ca0381bd0ae600cc01c8043110e0bbc3f893e92a7a0154036809a8067000400781c300461ad441087531046501c0de80bd01be1a440be81710ae631841d48031024604dc039805700ba00cc052405d801e008c35a8823280e) (ReplayFast.packedGroup 4 0x2000c002800700161abc00a8009001a01b401384e7055e13341a68313005a03ec32d8689307e0b32006c2eb00150026000800700160014029806d004e002457c8a190d1200340d440098002000c0028007001601b40138605001e29ac1668503138e0d3c17d87a90b2204ec00484e700724d8a007c00100060014003800b00da009c302801505b60b745be850301ca2722005c00f000a01d40008007001e002c1098005002228cc5a28801269e0ce2008c9bf16f21cec166400b801e002c0038005027200f445885e929e2208c3ce80170b45003e000800f0016000c00380150a2a12841578139032e328407a84e90081003e00291bb0016001c2738185075200f40078c11175a0c9452a400f800e12e400286032fce11c4418883325c21e743d386e703ea07cc954842d05664b8c96785ed12020f9c63f84e2801700040088003002a003c00380050026084c005801915f22e2c23082cc8033001c07280050a061f544178d690d12001c28a8e3101f1004e008800f000e12e400291bb00262cb45be82d718223054344811b29da180c0f98c712a960a1cae44013800a004c3328036802700040018015000e0abc1a684e7000a271c3d4800f2376004471884b925ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36906 : (runProg 6 (evenMask 217) (s36906,get4 s36906 0) p36906).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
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
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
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
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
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
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h31 h32 h48 h64 h78 h79 h86 h91 h96 h106 h110 h112 h123 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u78 Z2381 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2392 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2393 78) 106) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36906 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3829,(R Z7134 u30 30),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),(R Z5068 u86 86),(R Z7652 u31 31),(R u65 Z843 65)⟩,⟨(R u68 Z1859 68),(R (R Z5707 u102 102) u126 126),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2819 53),Z6634,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4196 u91 91),(R Z7247 u64 64),(R u68 Z170 68)⟩,⟨(R u53 Z1038 53),(R (R Z5192 u86 86) u126 126),(R Z7769 u31 31),(R u53 Z1038 53)⟩,⟨(R u48 Z2047 48),Z6002,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 Z2953 57),Z6782,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z384,(R Z4365 u91 91),(R Z7410 u64 64),Z384⟩,⟨(R u57 Z1245 57),(R Z5338 u126 126),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u48 Z2403 48),(R Z6254 u30 30),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3378,(R Z6900 u64 64),Z3378,Z3378⟩⟩,⟨⟨Z619,(R Z4546 u126 126),(R Z7521 u64 64),Z619⟩,⟨(R u78 Z1532 78),(R Z5494 u91 91),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2690 u60 60),(R Z6448 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3625,(R Z7035 u64 64),Z3625,Z3625⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3876,Z7165,(R u65 Z25 65)⟩,⟨(R Z913 u86 86),(R (R Z5093 u86 86) u91 91),(R Z7677 u64 64),(R Z913 u86 86)⟩,⟨(R u117 Z1913 117),(R Z5752 u126 126),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2872,Z6680,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z213 65),Z4239,Z7270,(R u65 Z213 65)⟩,⟨(R Z1100 u30 30),(R (R Z5220 u91 91) u126 126),(R Z7822 u64 64),(R Z1100 u30 30)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6058,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u124 (R Z3104 u122 122) 124),Z6816,(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨Z436,Z4404,(R Z7434 u30 30),Z436⟩,⟨(R Z1310 u30 30),Z5386,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u48 Z2463 48),(R Z6310 u30 30),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3427,Z6933,Z3427,Z3427⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z4616 u126 126),(R Z7556 u64 64),(R u110 (R u78 Z685 78) 110)⟩,⟨(R u65 Z1692 65),(R (R Z5530 u102 102) u126 126),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u124 Z2710 124),(R Z6490 u64 64),(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3680,(R Z7059 u31 31),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4126 u86 86),Z7194,(R u68 (R u65 Z63 65) 68)⟩,⟨Z966,(R (R (R Z5130 u86 86) u102 102) u109 109),Z7709,Z966⟩,⟨Z1995,(R (R Z5826 u109 109) u126 126),Z1995,Z1995⟩,⟨Z2899,(R Z6730 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R Z303 u15 15),(R Z4284 u109 109),(R Z7311 u31 31),(R Z303 u15 15)⟩,⟨Z1163,(R Z5257 u102 102),Z1163,Z1163⟩,⟨Z2207,(R Z6132 u30 30),Z2207,Z2207⟩,⟨(R (R Z3234 u31 31) u64 64),(R (R Z6839 u30 30) u31 31),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4472 u102 102),Z7462,(R Z515 u15 15)⟩,⟨Z1349,(R Z5420 u91 91),Z1349,Z1349⟩,⟨Z2580,(R Z6346 u64 64),Z2580,Z2580⟩,⟨Z3528,Z6965,Z3528,Z3528⟩⟩,⟨⟨(R u79 Z733 79),Z4676,(R (R Z7588 u30 30) u31 31),(R u79 Z733 79)⟩,⟨Z1787,(R (R Z5564 u109 109) u126 126),Z1787,Z1787⟩,⟨(R u117 Z2740 117),(R Z6540 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3735,(R Z7081 u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4166 u86 86),(R Z7218 u31 31),(R u4 Z154 4)⟩,⟨(R u68 Z1002 68),(R (R Z5163 u86 86) u126 126),(R Z7746 u30 30),(R u68 Z1002 68)⟩,⟨Z2022,Z5903,Z2022,Z2022⟩,⟨(R u57 Z2918 57),Z6749,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4326 u91 91),(R Z7368 u31 31),(R u4 Z345 4)⟩,⟨(R u32 Z1193 32),(R Z5301 u126 126),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u48 Z2249 48),Z6182,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3325,Z6871,Z3325,Z3325⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4506 u102 102) u126 126),(R Z7492 u31 31),(R u4 Z563 4)⟩,⟨Z1464,(R (R Z5456 u91 91) u109 109),Z1464,Z1464⟩,⟨Z2639,Z6402,Z2639,Z2639⟩,⟨Z3579,(R Z6993 u30 30),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z750 79),(R Z4714 u126 126),(R Z7632 u64 64),(R u79 Z750 79)⟩,⟨Z1818,(R (R Z5672 u102 102) u109 109),Z1818,Z1818⟩,⟨(R u53 Z2757 53),(R Z6590 u31 31),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3786,Z7110,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3833,(R Z7138 u31 31),(R u1 Z11 1)⟩,⟨(R u65 Z854 65),(R (R Z5073 u86 86) u91 91),(R Z7657 u31 31),(R u65 Z854 65)⟩,⟨(R u68 Z1864 68),(R Z5723 u126 126),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2833 117),(R Z6650 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z174 68),Z4210,(R Z7252 u30 30),(R u68 Z174 68)⟩,⟨(R u117 Z1062 117),(R Z5200 u109 109),(R Z7776 u31 31),(R u117 Z1062 117)⟩,⟨Z2066,Z6018,Z2066,Z2066⟩,⟨(R u57 Z3012 57),Z6788,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4373 u102 102),Z7416,(R u1 Z395 1)⟩,⟨(R u57 Z1253 57),(R (R Z5355 u102 102) u109 109),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u48 Z2409 48),Z6270,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3385,Z6905,Z3385,Z3385⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z4590 u109 109),(R (R Z7530 u30 30) u64 64),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u79 Z1595 79),(R Z5499 u91 91),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u124 Z2694 124),(R Z6456 u30 30),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3637,Z7040,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,(R Z7172 u64 64),(R u65 Z29 65)⟩,⟨Z917,(R (R Z5098 u86 86) u91 91),(R Z7686 u64 64),Z917⟩,⟨Z1937,(R (R Z5794 u109 109) u126 126),Z1937,Z1937⟩,⟨(R Z2883 u64 64),Z6704,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z225,(R Z4247 u126 126),(R Z7282 u64 64),Z225⟩,⟨Z1130,(R Z5227 u109 109),Z7834,Z1130⟩,⟨(R u121 Z2125 121),Z6077,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6821,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4408,Z7442,(R Z464 u42 42)⟩,⟨Z1317,(R Z5392 u109 109),Z1317,Z1317⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z6318,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3443,Z6938,Z3443,Z3443⟩⟩,⟨⟨(R u78 Z689 78),(R Z4628 u109 109),(R Z7566 u64 64),(R u78 Z689 78)⟩,⟨Z1712,Z5537,Z1712,Z1712⟩,⟨(R u53 Z2724 53),Z6502,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3686,Z7066,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4136 u86 86),Z7199,(R u4 (R u1 Z89 1) 4)⟩,⟨Z970,(R (R (R Z5136 u86 86) u102 102) u126 126),Z7721,Z970⟩,⟨Z2003,(R (R Z5833 u109 109) u126 126),Z2003,Z2003⟩,⟨Z2903,Z6734,Z2903,Z2903⟩⟩,⟨⟨(R u79 Z316 79),Z4294,Z7338,(R u79 Z316 79)⟩,⟨Z1169,(R Z5266 u126 126),Z1169,Z1169⟩,⟨Z2220,Z6142,Z2220,Z2220⟩,⟨Z3246,(R (R Z6847 u30 30) u64 64),Z3246,Z3246⟩⟩,⟨⟨Z523,(R Z4480 u102 102),Z7469,Z523⟩,⟨Z1365,(R Z5427 u91 91),Z1365,Z1365⟩,⟨Z2598,Z6358,Z2598,Z2598⟩,⟨Z3536,Z6974,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z737 79),(R Z4688 u126 126),(R Z7597 u31 31),(R u79 Z737 79)⟩,⟨Z1796,Z5577,Z1796,Z1796⟩,⟨(R u117 Z2744 117),(R Z6552 u30 30),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3741,Z7087,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4174 u86 86),Z7227,(R u4 Z158 4)⟩,⟨(R u68 Z1010 68),(R (R Z5168 u86 86) u109 109),(R Z7751 u30 30),(R u68 Z1010 68)⟩,⟨Z2027,Z5966,Z2027,Z2027⟩,⟨(R u57 Z2926 57),(R Z6755 u31 31),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4338 u91 91) u109 109),(R Z7387 u64 64),(R u4 Z352 4)⟩,⟨Z1215,(R Z5308 u126 126),Z1215,Z1215⟩,⟨(R u124 Z2276 124),(R Z6196 u30 30),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3339,(R Z6877 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u68 Z577 68),(R Z4510 u102 102),(R Z7500 u64 64),(R u68 Z577 68)⟩,⟨Z1474,(R Z5463 u91 91),Z1474,Z1474⟩,⟨(R Z2660 u123 123),(R Z6416 u31 31),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3589,(R Z6999 u30 30),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z754 79),Z4719,Z7637,(R u79 Z754 79)⟩,⟨(R u4 Z1828 4),(R (R Z5678 u102 102) u126 126),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2761 53),(R (R Z6600 u31 31) u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3794,Z7115,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3841,Z7147,(R u1 Z15 1)⟩,⟨Z882,(R Z5079 u86 86),Z7662,Z882⟩,⟨(R u53 Z1877 53),(R (R Z5730 u109 109) u126 126),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2843 117),Z6661,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z181 1),Z4220,(R Z7257 u31 31),(R u1 Z181 1)⟩,⟨(R u117 Z1069 117),Z5207,(R (R Z7790 u31 31) u64 64),(R u117 Z1069 117)⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z6028 u64 64),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u124 Z3095 124),(R Z6797 u31 31),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u65 Z418 65),Z4380,Z7423,(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),(R Z5362 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2418,Z6286,Z2418,Z2418⟩,⟨Z3413,Z6911,Z3413,Z3413⟩⟩,⟨⟨(R u78 Z633 78),Z4604,(R Z7537 u31 31),(R u78 Z633 78)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R Z5505 u91 91),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨(R u124 Z2700 124),Z6466,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3644,(R Z7044 u31 31),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3884,Z7177,(R u65 Z33 65)⟩,⟨Z938,(R Z5106 u86 86),(R Z7694 u30 30),Z938⟩,⟨(R Z1949 u46 46),Z5806,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2891,(R Z6712 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R Z250 u14 14),(R Z4254 u91 91),Z7290,(R Z250 u14 14)⟩,⟨(R Z1151 u31 31),(R Z5233 u126 126),(R Z7847 u64 64),(R Z1151 u31 31)⟩,⟨(R u110 (R u106 Z2173 106) 110),(R Z6098 u64 64),(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6827,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4416 u126 126),(R Z7448 u30 30),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1326,Z5404,Z1326,Z1326⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6326,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3489,(R Z6945 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R Z4636 u109 109),Z7572,(R u110 (R u78 Z693 78) 110)⟩,⟨(R Z1738 u42 42),(R Z5551 u109 109),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2729 53),Z6522,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3692,Z7070,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4146 u86 86),(R Z7205 u30 30),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z980 4),(R Z5142 u86 86),(R (R Z7734 u30 30) u31 31),(R u4 Z980 4)⟩,⟨Z2008,Z5856,Z2008,Z2008⟩,⟨Z2907,(R Z6739 u31 31),Z2907,Z2907⟩⟩,⟨⟨Z323,(R Z4306 u126 126),Z7347,Z323⟩,⟨Z1178,Z5280,Z1178,Z1178⟩,⟨Z2233,Z6158,Z2233,Z2233⟩,⟨(R Z3260 u123 123),(R Z6853 u31 31),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z546,(R Z4491 u102 102),Z7477,Z546⟩,⟨Z1396,(R (R Z5445 u91 91) u102 102),Z1396,Z1396⟩,⟨(R Z2608 u122 122),Z6374,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3563,Z6979,Z3563,Z3563⟩⟩,⟨⟨(R u79 Z741 79),Z4692,(R (R Z7604 u31 31) u64 64),(R u79 Z741 79)⟩,⟨Z1803,Z5583,Z1803,Z1803⟩,⟨(R u117 Z2749 117),(R (R Z6566 u30 30) u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3760,(R Z7094 u64 64),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4182 u86 86) u126 126),Z7232,(R u68 Z162 68)⟩,⟨(R u68 Z1016 68),(R Z5179 u86 86),(R Z7757 u30 30),(R u68 Z1016 68)⟩,⟨(R u48 Z2032 48),Z5978,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u121 Z2939 121),Z6762,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4352 u91 91),(R Z7397 u64 64),(R u68 Z366 68)⟩,⟨(R Z1231 u86 86),(R Z5316 u91 91),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2310,Z6212,Z2310,Z2310⟩,⟨Z3353,Z6886,Z3353,Z3353⟩⟩,⟨⟨(R u68 Z586 68),(R Z4521 u109 109),Z7507,(R u68 Z586 68)⟩,⟨Z1484,(R Z5477 u91 91),Z1484,Z1484⟩,⟨(R Z2665 u123 123),Z6425,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3595,(R Z7015 u64 64),Z3595,Z3595⟩⟩,⟨⟨Z758,(R Z5057 u86 86),(R (R Z7643 u30 30) u31 31),Z758⟩,⟨(R u4 Z1836 4),(R (R (R Z5685 u102 102) u109 109) u126 126),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u126 126),Z6610,(R (R (R Z2805 u86 86) u102 102) u126 126),(R (R (R Z2805 u86 86) u102 102) u126 126)⟩,⟨Z3801,Z7120,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,Z7158,(R u65 Z21 65)⟩,⟨Z890,(R (R Z5086 u86 86) u126 126),(R Z7672 u64 64),Z890⟩,⟨(R u53 Z1887 53),Z5742,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2847 117),Z6668,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4232,(R Z7263 u31 31),(R u65 Z202 65)⟩,⟨Z1088,(R (R Z5214 u91 91) u109 109),Z7803,Z1088⟩,⟨(R u57 Z2095 57),Z6046,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 (R (R Z3099 u122 122) u123 123) 124),Z6804,(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u65 Z427 65),Z4398,Z7428,(R u65 Z427 65)⟩,⟨Z1288,(R Z5371 u126 126),Z1288,Z1288⟩,⟨(R u79 Z2447 79),Z6298,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3420,Z6917,Z3420,Z3420⟩⟩,⟨⟨(R u78 Z681 78),Z4608,Z7547,(R u78 Z681 78)⟩,⟨Z1659,(R (R Z5524 u102 102) u109 109),Z1659,Z1659⟩,⟨Z2705,Z6482,Z2705,Z2705⟩,⟨Z3672,Z7051,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3958,(R Z7187 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z947,(R (R Z5113 u86 86) u126 126),(R Z7702 u31 31),Z947⟩,⟨Z1982,Z5813,Z1982,Z1982⟩,⟨Z2895,Z6719,Z2895,Z2895⟩⟩,⟨⟨(R (R Z277 u86 86) u102 102),(R Z4266 u102 102),Z7296,(R (R Z277 u86 86) u102 102)⟩,⟨Z1157,(R (R Z5250 u102 102) u109 109),Z1157,Z1157⟩,⟨Z2189,Z6118,Z2189,Z2189⟩,⟨(R (R Z3183 u30 30) u46 46),Z6833,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4420,(R Z7455 u31 31),(R u106 (R u78 Z485 78) 106)⟩,⟨(R Z1337 u122 122),Z5411,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2560,Z6338,Z2560,Z2560⟩,⟨Z3498,Z6957,Z3498,Z3498⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R (R Z4644 u109 109) u126 126),(R Z7579 u31 31),(R u110 (R u78 Z697 78) 110)⟩,⟨(R Z1761 u102 102),Z5558,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2736 53),(R Z6532 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3726,Z7074,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4156 u86 86),Z7212,(R u4 Z144 4)⟩,⟨(R u4 Z987 4),(R (R Z5157 u86 86) u109 109),(R (R Z7739 u30 30) u31 31),(R u4 Z987 4)⟩,⟨Z2014,(R Z5864 u126 126),Z2014,Z2014⟩,⟨Z2911,Z6743,Z2911,Z2911⟩⟩,⟨⟨(R u4 Z335 4),(R Z4314 u91 91),(R Z7356 u30 30),(R u4 Z335 4)⟩,⟨Z1182,(R Z5287 u109 109),Z1182,Z1182⟩,⟨(R Z2240 u123 123),(R Z6168 u64 64),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u126 126),Z6863,(R (R (R Z3314 u96 96) u112 112) u126 126),(R (R (R Z3314 u96 96) u112 112) u126 126)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4498 u102 102),Z7486,(R u4 Z555 4)⟩,⟨(R u124 Z1435 124),(R (R Z5450 u91 91) u102 102),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2613,Z6392,Z2613,Z2613⟩,⟨Z3572,Z6984,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z746 79),(R Z4704 u126 126),(R Z7617 u64 64),(R u79 Z746 79)⟩,⟨Z1814,(R Z5657 u102 102),Z1814,Z1814⟩,⟨Z2753,(R Z6577 u31 31),Z2753,Z2753⟩,⟨Z3764,(R Z7106 u64 64),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4187 u86 86),(R Z7237 u64 64),(R u68 Z166 68)⟩,⟨(R u53 Z1030 53),(R (R Z5185 u86 86) u126 126),(R (R Z7762 u30 30) u64 64),(R u53 Z1030 53)⟩,⟨(R u48 Z2041 48),(R Z5990 u30 30),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u121 Z2943 121),Z6768,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4361 u91 91) u126 126),(R Z7401 u30 30),(R u68 Z373 68)⟩,⟨Z1235,(R (R Z5325 u91 91) u126 126),Z1235,Z1235⟩,⟨(R Z2320 u46 46),Z6226,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3372,Z6893,Z3372,Z3372⟩⟩,⟨⟨(R u68 Z592 68),Z4532,(R Z7513 u31 31),(R u68 Z592 68)⟩,⟨Z1496,(R (R Z5483 u91 91) u109 109),Z1496,Z1496⟩,⟨Z2670,Z6438,Z2670,Z2670⟩,⟨Z3615,Z7025,Z3615,Z3615⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z5062 u86 86),(R Z7647 u30 30),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u68 Z1851 68),(R Z5697 u102 102),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2809 53),(R Z6626 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3823,(R (R Z7128 u30 30) u31 31),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R Z7135 u30 30),(R u1 Z8 1)⟩,⟨(R u65 Z845 65),(R Z5069 u86 86),(R Z7653 u31 31),(R u65 Z845 65)⟩,⟨(R u68 Z1860 68),(R Z5717 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2820 53),Z6642,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z171 68),Z4198,(R (R Z7248 u30 30) u31 31),(R u68 Z171 68)⟩,⟨(R u53 Z1039 53),(R Z5193 u91 91),(R Z7770 u31 31),(R u53 Z1039 53)⟩,⟨(R u48 Z2050 48),Z6006,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 Z2955 57),(R Z6783 u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z387,(R Z4366 u91 91),Z7411,Z387⟩,⟨(R u57 Z1248 57),Z5339,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2404 48),(R Z6256 u30 30),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3380,Z6901,Z3380,Z3380⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4548 u126 126),(R (R Z7522 u30 30) u31 31),(R (R Z620 u14 14) u15 15)⟩,⟨(R (R (R Z1548 u86 86) u96 96) u126 126),(R Z5495 u91 91),(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126)⟩,⟨(R Z2691 u60 60),Z6450,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3632,(R Z7036 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3877,(R Z7166 u64 64),(R u65 Z26 65)⟩,⟨Z914,(R (R (R Z5094 u86 86) u91 91) u109 109),Z7679,Z914⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5790 u109 109),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨Z2878,Z6682,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z214 65),Z4240,Z7275,(R u65 Z214 65)⟩,⟨(R Z1101 u30 30),(R Z5221 u91 91),Z7824,(R Z1101 u30 30)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6062 u30 30),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3105,Z6818,Z3105,Z3105⟩⟩,⟨⟨Z440,Z4405,(R Z7435 u31 31),Z440⟩,⟨(R Z1311 u30 30),(R Z5388 u126 126),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u48 Z2472 48),(R Z6312 u30 30),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3428,Z6934,Z3428,Z3428⟩⟩,⟨⟨(R u78 Z686 78),Z4618,Z7559,(R u78 Z686 78)⟩,⟨(R u65 Z1698 65),(R Z5531 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2715,(R Z6492 u64 64),Z2715,Z2715⟩,⟨Z3682,Z7060,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4130 u86 86) u91 91),Z7195,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z967 u91 91),(R (R Z5132 u86 86) u102 102),Z7710,(R Z967 u91 91)⟩,⟨Z1998,(R Z5827 u109 109),Z1998,Z1998⟩,⟨Z2900,Z6731,Z2900,Z2900⟩⟩,⟨⟨Z304,Z4290,Z7330,Z304⟩,⟨Z1165,Z5259,Z1165,Z1165⟩,⟨Z2210,(R Z6134 u31 31),Z2210,Z2210⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z6842 u30 30),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z517,(R Z4477 u102 102),Z7466,Z517⟩,⟨(R Z1362 u31 31),(R Z5422 u91 91),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2581,(R Z6348 u64 64),Z2581,Z2581⟩,⟨Z3530,(R Z6970 u64 64),Z3530,Z3530⟩⟩,⟨⟨(R u79 Z734 79),Z4678,(R Z7591 u30 30),(R u79 Z734 79)⟩,⟨Z1788,(R Z5565 u109 109),Z1788,Z1788⟩,⟨(R u117 Z2741 117),(R Z6546 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3737,Z7083,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4167 u86 86),Z7220,(R u4 Z155 4)⟩,⟨(R u68 Z1004 68),(R Z5164 u86 86),(R (R Z7747 u30 30) u64 64),(R u68 Z1004 68)⟩,⟨Z2024,Z5954,Z2024,Z2024⟩,⟨(R u57 Z2920 57),Z6750,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4328 u91 91),(R (R Z7369 u31 31) u64 64),(R u4 Z346 4)⟩,⟨(R u32 Z1197 32),Z5302,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R Z2266 u42 42) u60 60),Z6184,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3331,Z6872,Z3331,Z3331⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4507 u102 102) u126 126),Z7494,(R u4 Z564 4)⟩,⟨(R (R Z1469 u30 30) u31 31),(R Z5458 u91 91),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2645,Z6406,Z2645,Z2645⟩,⟨Z3581,(R Z6995 u30 30),Z3581,Z3581⟩⟩,⟨⟨(R u79 Z751 79),(R Z4715 u126 126),(R Z7633 u30 30),(R u79 Z751 79)⟩,⟨(R u4 Z1822 4),(R Z5674 u102 102),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2758 53),(R Z6592 u31 31),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3787,Z7111,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3835,(R Z7139 u31 31),(R u1 Z12 1)⟩,⟨Z859,(R Z5074 u86 86),(R Z7658 u31 31),Z859⟩,⟨Z1865,Z5724,Z1865,Z1865⟩,⟨(R u117 Z2834 117),(R Z6652 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z175,Z4211,(R Z7254 u30 30),Z175⟩,⟨(R u117 Z1064 117),Z5202,(R (R Z7781 u31 31) u64 64),(R u117 Z1064 117)⟩,⟨(R (R Z2077 u102 102) u112 112),Z6020,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨(R u57 Z3013 57),Z6791,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4374 u102 102),Z7417,(R u1 Z396 1)⟩,⟨(R u57 Z1254 57),(R Z5357 u102 102),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2412,Z6274,Z2412,Z2412⟩,⟨Z3386,Z6906,Z3386,Z3386⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4592 u109 109),(R Z7531 u31 31),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u79 Z1599 79),(R (R Z5501 u91 91) u126 126),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2696,(R Z6457 u31 31),Z2696,Z2696⟩,⟨Z3639,Z7041,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,Z7173,(R u65 Z30 65)⟩,⟨Z922,(R (R (R Z5100 u86 86) u91 91) u126 126),(R Z7687 u64 64),Z922⟩,⟨(R Z1945 u46 46),(R Z5795 u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2884 u64 64),(R Z6706 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z228,(R Z4248 u126 126),Z7284,Z228⟩,⟨Z1132,Z5229,(R Z7836 u64 64),Z1132⟩,⟨(R u110 (R u106 Z2163 106) 110),Z6078,(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6822,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4413 u126 126),(R Z7443 u64 64),(R (R Z465 u14 14) u42 42)⟩,⟨Z1319,(R Z5393 u109 109),Z1319,Z1319⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),Z6320,(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3445,Z6940,Z3445,Z3445⟩⟩,⟨⟨(R u78 Z690 78),(R Z4630 u109 109),Z7567,(R u78 Z690 78)⟩,⟨(R Z1734 u42 42),Z5538,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2725 53),Z6506,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3689,(R Z7067 u64 64),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4142 u86 86) u102 102),Z7200,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z5137 u86 86) u102 102),(R Z7722 u64 64),(R u4 Z973 4)⟩,⟨Z2004,(R Z5834 u109 109),Z2004,Z2004⟩,⟨Z2904,Z6736,Z2904,Z2904⟩⟩,⟨⟨Z317,Z4296,Z7340,Z317⟩,⟨Z1172,Z5267,Z1172,Z1172⟩,⟨Z2222,Z6146,Z2222,Z2222⟩,⟨Z3247,(R Z6848 u31 31),Z3247,Z3247⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4482 u102 102) u109 109),Z7472,(R u79 Z526 79)⟩,⟨(R Z1367 u31 31),(R (R Z5429 u91 91) u126 126),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2599,(R Z6362 u30 30),Z2599,Z2599⟩,⟨Z3538,Z6975,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z738 79),Z4689,(R Z7598 u31 31),(R u79 Z738 79)⟩,⟨Z1797,(R Z5579 u126 126),Z1797,Z1797⟩,⟨(R u117 Z2745 117),(R Z6558 u30 30),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3756,Z7088,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4175 u86 86),(R Z7228 u30 30),(R u68 Z159 68)⟩,⟨(R u68 Z1012 68),(R (R (R Z5170 u86 86) u109 109) u126 126),(R (R Z7753 u30 30) u64 64),(R u68 Z1012 68)⟩,⟨Z2028,Z5970,Z2028,Z2028⟩,⟨(R u57 Z2927 57),Z6756,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4340 u91 91) u109 109),Z7390,(R u4 Z353 4)⟩,⟨Z1218,Z5309,Z1218,Z1218⟩,⟨(R u124 Z2278 124),Z6202,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3341,(R Z6882 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z580 68),(R Z4511 u102 102),Z7501,(R u68 Z580 68)⟩,⟨Z1475,(R (R Z5473 u91 91) u109 109),Z1475,Z1475⟩,⟨(R Z2661 u123 123),Z6418,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3591,(R (R Z7000 u30 30) u64 64),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z755 79),Z4720,Z7640,(R u79 Z755 79)⟩,⟨(R u4 Z1831 4),(R Z5679 u102 102),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2762 53),Z6602,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3795,Z7116,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R Z7151 u64 64),(R u1 Z16 1)⟩,⟨Z885,(R (R Z5080 u86 86) u109 109),Z7665,Z885⟩,⟨(R u53 Z1879 53),(R Z5731 u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2844 117),Z6662,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4222 u109 109),(R Z7258 u31 31),(R u1 Z182 1)⟩,⟨(R Z1070 u86 86),(R Z5208 u91 91),(R (R Z7795 u31 31) u64 64),(R Z1070 u86 86)⟩,⟨(R Z2081 u112 112),Z6030,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u124 Z3096 124),Z6798,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u65 Z421 65),Z4388,(R Z7424 u30 30),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R Z5365 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2444,(R Z6290 u64 64),Z2444,Z2444⟩,⟨Z3415,Z6914,Z3415,Z3415⟩⟩,⟨⟨(R u79 Z637 79),Z4605,(R (R Z7538 u31 31) u64 64),(R u79 Z637 79)⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R Z5508 u91 91) u126 126),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨(R u124 Z2701 124),Z6469,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3647,Z7045,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R Z7179 u31 31),(R u65 Z34 65)⟩,⟨Z940,(R (R Z5107 u86 86) u109 109),(R Z7695 u30 30),Z940⟩,⟨(R Z1950 u46 46),(R Z5809 u126 126),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2892,Z6714,Z2892,Z2892⟩⟩,⟨⟨Z251,(R Z4256 u91 91),(R Z7291 u64 64),Z251⟩,⟨(R Z1153 u31 31),Z5234,(R Z7852 u64 64),(R Z1153 u31 31)⟩,⟨(R u110 (R u106 Z2175 106) 110),(R Z6100 u64 64),(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6828 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u106 Z476 106),Z4417,(R Z7450 u30 30),(R u106 Z476 106)⟩,⟨Z1328,(R Z5406 u126 126),Z1328,Z1328⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6328,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3491,Z6947,Z3491,Z3491⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R Z4641 u109 109) u126 126),Z7573,(R u110 (R u78 Z694 78) 110)⟩,⟨(R u106 Z1740 106),Z5554,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u53 Z2731 53),Z6524,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3719,Z7071,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4148 u86 86),(R Z7206 u31 31),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z982 4),(R Z5144 u86 86),(R (R Z7735 u30 30) u31 31),(R u4 Z982 4)⟩,⟨Z2010,(R Z5858 u126 126),Z2010,Z2010⟩,⟨Z2908,Z6740,Z2908,Z2908⟩⟩,⟨⟨(R u79 Z327 79),(R Z4308 u126 126),Z7351,(R u79 Z327 79)⟩,⟨Z1179,Z5281,Z1179,Z1179⟩,⟨(R Z2236 u123 123),Z6160,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3261,(R Z6854 u31 31),Z3261,Z3261⟩⟩,⟨⟨(R u4 Z548 4),(R Z4492 u102 102),(R Z7478 u64 64),(R u4 Z548 4)⟩,⟨(R u32 Z1399 32),(R (R (R Z5446 u91 91) u102 102) u109 109),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2609,Z6377,Z2609,Z2609⟩,⟨Z3566,Z6980,Z3566,Z3566⟩⟩,⟨⟨(R u79 Z743 79),Z4694,Z7605,(R u79 Z743 79)⟩,⟨Z1805,(R Z5586 u126 126),Z1805,Z1805⟩,⟨(R u117 Z2750 117),(R (R Z6567 u30 30) u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3761,Z7095,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4184 u86 86) u126 126),Z7233,(R u68 Z163 68)⟩,⟨Z1018,(R (R Z5181 u86 86) u126 126),(R (R Z7758 u30 30) u64 64),Z1018⟩,⟨Z2033,Z5981,Z2033,Z2033⟩,⟨(R u121 Z2940 121),Z6764,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4354 u91 91),Z7398,(R u68 Z367 68)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5318 u91 91),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R Z2316 u46 46),Z6214,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3355,Z6889,Z3355,Z3355⟩⟩,⟨⟨(R u68 Z587 68),(R Z4522 u109 109),Z7509,(R u68 Z587 68)⟩,⟨Z1487,(R (R Z5479 u91 91) u126 126),Z1487,Z1487⟩,⟨Z2666,Z6426,Z2666,Z2666⟩,⟨Z3596,Z7016,Z3596,Z3596⟩⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R (R Z5058 u86 86) u91 91),(R Z7644 u30 30),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u4 Z1837 4),(R (R Z5686 u102 102) u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2806,Z6618,Z2806,Z2806⟩,⟨Z3803,Z7122,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,Z7160,(R u65 Z22 65)⟩,⟨Z899,(R Z5087 u86 86),Z7673,Z899⟩,⟨(R u53 Z1888 53),Z5743,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2848 117),(R Z6670 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4234,(R (R Z7264 u31 31) u64 64),(R u65 Z207 65)⟩,⟨Z1095,(R Z5216 u91 91),(R Z7807 u64 64),Z1095⟩,⟨(R u57 Z2097 57),Z6050,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u124 (R (R Z3100 u122 122) u123 123) 124),(R Z6805 u64 64),(R u124 (R (R Z3100 u122 122) u123 123) 124),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u65 Z428 65),Z4401,Z7429,(R u65 Z428 65)⟩,⟨Z1302,Z5372,Z1302,Z1302⟩,⟨(R (R Z2448 u109 109) u112 112),Z6302,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3422,Z6920,Z3422,Z3422⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z4613 u126 126),Z7552,(R u110 (R u78 Z682 78) 110)⟩,⟨(R u1 Z1663 1),(R Z5526 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u124 Z2706 124),Z6484,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3674,(R Z7052 u64 64),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4122 u86 86),Z7189,(R u4 (R u1 Z38 1) 4)⟩,⟨Z950,(R Z5114 u86 86),(R Z7703 u31 31),Z950⟩,⟨Z1984,(R Z5816 u126 126),Z1984,Z1984⟩,⟨Z2896,Z6720,Z2896,Z2896⟩⟩,⟨⟨Z281,Z4270,Z7305,Z281⟩,⟨Z1158,(R Z5252 u102 102),Z1158,Z1158⟩,⟨Z2194,Z6122,Z2194,Z2194⟩,⟨Z3211,Z6836,Z3211,Z3211⟩⟩,⟨⟨Z493,(R Z4469 u102 102),(R Z7458 u31 31),Z493⟩,⟨(R Z1338 u122 122),(R Z5413 u126 126),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2573,Z6340,Z2573,Z2573⟩,⟨Z3501,(R Z6958 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R Z4646 u109 109),Z7580,(R u110 (R u78 Z698 78) 110)⟩,⟨Z1765,(R Z5560 u109 109),Z1765,Z1765⟩,⟨(R u117 Z2737 117),(R (R Z6534 u30 30) u31 31),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3729,Z7076,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4158 u86 86) u109 109),Z7213,(R u4 Z145 4)⟩,⟨(R u4 Z989 4),(R Z5159 u86 86),(R (R (R Z7740 u30 30) u31 31) u64 64),(R u4 Z989 4)⟩,⟨Z2016,(R Z5868 u126 126),Z2016,Z2016⟩,⟨(R u57 Z2914 57),Z6746,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4316 u91 91),(R Z7359 u30 30),(R u4 Z339 4)⟩,⟨(R u32 Z1184 32),(R Z5288 u109 109),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2241 u123 123),Z6174,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3317,Z6864,Z3317,Z3317⟩⟩,⟨⟨(R u4 Z557 4),(R Z4499 u102 102),(R Z7487 u64 64),(R u4 Z557 4)⟩,⟨(R u124 Z1436 124),(R (R (R Z5452 u91 91) u102 102) u126 126),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2623,Z6394,Z2623,Z2623⟩,⟨Z3574,Z6990,Z3574,Z3574⟩⟩,⟨⟨(R u79 Z747 79),Z4706,(R Z7622 u64 64),(R u79 Z747 79)⟩,⟨Z1815,(R Z5659 u102 102),Z1815,Z1815⟩,⟨(R u53 Z2754 53),(R Z6578 u31 31),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3775,Z7107,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4188 u86 86),Z7240,(R u68 Z167 68)⟩,⟨(R u53 Z1032 53),(R Z5186 u86 86),(R Z7766 u30 30),(R u53 Z1032 53)⟩,⟨Z2042,(R Z5992 u30 30),Z2042,Z2042⟩,⟨(R u121 Z2944 121),(R Z6778 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4362 u91 91) u126 126),(R Z7402 u31 31),(R u68 Z377 68)⟩,⟨(R u57 Z1239 57),(R Z5326 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2321,(R Z6232 u64 64),Z2321,Z2321⟩,⟨Z3373,Z6896,Z3373,Z3373⟩⟩,⟨⟨Z595,Z4536,Z7515,Z595⟩,⟨Z1497,(R (R Z5484 u91 91) u109 109),Z1497,Z1497⟩,⟨Z2672,Z6440,Z2672,Z2672⟩,⟨Z3617,(R Z7026 u64 64),Z3617,Z3617⟩⟩,⟨⟨Z811,(R Z5064 u86 86),(R Z7649 u30 30),Z811⟩,⟨(R u68 Z1853 68),(R (R Z5700 u102 102) u126 126),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2810 53),(R Z6628 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3826,(R Z7129 u30 30),Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3831,(R (R Z7136 u30 30) u64 64),(R u1 Z9 1)⟩,⟨(R u65 Z849 65),(R (R Z5071 u86 86) u126 126),(R Z7654 u31 31),(R u65 Z849 65)⟩,⟨(R u68 Z1862 68),Z5719,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2821 53),Z6644,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z172 68),Z4200,(R Z7250 u30 30),(R u68 Z172 68)⟩,⟨(R u53 Z1041 53),Z5194,(R Z7771 u31 31),(R u53 Z1041 53)⟩,⟨Z2053,Z6008,Z2053,Z2053⟩,⟨(R u57 Z3010 57),Z6785,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4367 u91 91),Z7412,(R u1 Z389 1)⟩,⟨(R u57 Z1250 57),(R Z5352 u102 102),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u48 Z2406 48),Z6262,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3382,Z6902,Z3382,Z3382⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4549,(R Z7525 u30 30),(R (R Z621 u14 14) u15 15)⟩,⟨(R u79 Z1593 79),(R (R Z5497 u91 91) u126 126),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R Z2692 u60 60),(R Z6453 u30 30),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3633,Z7038,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3878,Z7170,(R u65 Z27 65)⟩,⟨(R Z915 u86 86),(R (R Z5096 u86 86) u91 91),Z7680,(R Z915 u86 86)⟩,⟨Z1928,(R Z5791 u109 109),Z1928,Z1928⟩,⟨(R Z2880 u64 64),(R Z6686 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4245 u126 126),(R Z7277 u64 64),(R u65 Z218 65)⟩,⟨(R Z1102 u30 30),Z5224,(R Z7826 u64 64),(R Z1102 u30 30)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6070,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6819 u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4406,Z7436,(R Z461 u14 14)⟩,⟨Z1315,Z5389,Z1315,Z1315⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),(R Z6314 u31 31),(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3430,Z6935,Z3430,Z3430⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z4620,(R Z7560 u64 64),(R u110 (R u78 Z687 78) 110)⟩,⟨(R u65 Z1700 65),Z5533,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2721 53),(R Z6494 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3683,Z7061,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4132 u86 86) u91 91),Z7196,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z968 u91 91),(R (R Z5133 u86 86) u102 102),(R Z7717 u64 64),(R Z968 u91 91)⟩,⟨Z2000,(R Z5828 u109 109),Z2000,Z2000⟩,⟨Z2901,Z6732,Z2901,Z2901⟩⟩,⟨⟨(R Z306 u15 15),Z4291,(R Z7333 u30 30),(R Z306 u15 15)⟩,⟨Z1166,(R Z5260 u109 109),Z1166,Z1166⟩,⟨Z2215,Z6138,Z2215,Z2215⟩,⟨(R Z3237 u31 31),(R Z6845 u30 30),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4478 u102 102),(R Z7467 u64 64),(R Z518 u15 15)⟩,⟨(R Z1363 u31 31),(R (R Z5423 u91 91) u109 109),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2582,Z6350,Z2582,Z2582⟩,⟨Z3531,Z6971,Z3531,Z3531⟩⟩,⟨⟨(R u79 Z735 79),Z4679,(R Z7595 u30 30),(R u79 Z735 79)⟩,⟨Z1789,(R Z5575 u126 126),Z1789,Z1789⟩,⟨(R u117 Z2742 117),(R Z6548 u30 30),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3738,Z7084,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4170 u86 86),Z7224,(R u4 Z156 4)⟩,⟨(R u68 Z1006 68),(R (R Z5166 u86 86) u109 109),(R Z7748 u30 30),(R u68 Z1006 68)⟩,⟨Z2025,Z5958,Z2025,Z2025⟩,⟨(R u57 Z2921 57),Z6752,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4334 u91 91),(R Z7376 u64 64),(R u4 Z347 4)⟩,⟨(R u32 Z1200 32),Z5303,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u106 Z2270 106),Z6186,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3335,(R Z6873 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4508 u102 102) u126 126),Z7495,(R u4 Z566 4)⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z5460 u91 91),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨Z2649,(R Z6410 u30 30),Z2649,Z2649⟩,⟨Z3582,(R Z6996 u30 30),Z3582,Z3582⟩⟩,⟨⟨(R u79 Z752 79),(R Z4716 u126 126),(R Z7634 u31 31),(R u79 Z752 79)⟩,⟨(R u4 Z1825 4),(R Z5675 u102 102),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2759 53),(R Z6594 u31 31),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3789,Z7112,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3837,(R Z7143 u31 31),(R u1 Z13 1)⟩,⟨Z864,(R (R Z5076 u86 86) u102 102),(R (R Z7659 u31 31) u64 64),Z864⟩,⟨Z1871,(R Z5726 u109 109),Z1871,Z1871⟩,⟨(R u117 Z2835 117),Z6654,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4212,(R Z7255 u30 30),(R u1 Z176 1)⟩,⟨(R u117 Z1065 117),Z5204,(R Z7785 u31 31),(R u117 Z1065 117)⟩,⟨(R (R Z2078 u102 102) u112 112),Z6022,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u57 Z3014 57),(R Z6792 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4375 u102 102),Z7420,(R u1 Z398 1)⟩,⟨(R u121 Z1268 121),(R Z5359 u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2413,Z6282,Z2413,Z2413⟩,⟨Z3390,Z6909,Z3390,Z3390⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4600,(R Z7532 u31 31),(R u79 (R u78 Z628 78) 79)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5502 u91 91),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u124 Z2697 124),(R Z6458 u31 31),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3641,Z7042,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,Z7174,(R u65 Z31 65)⟩,⟨Z928,(R (R Z5101 u86 86) u91 91),(R (R Z7688 u30 30) u31 31),Z928⟩,⟨(R Z1946 u46 46),Z5802,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2885 u64 64),(R Z6708 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z238,Z4250,Z7285,Z238⟩,⟨Z1135,Z5230,(R Z7841 u64 64),Z1135⟩,⟨(R u106 Z2164 106),Z6092,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6823,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4414 u126 126),(R (R Z7444 u30 30) u31 31),(R (R Z466 u14 14) u42 42)⟩,⟨Z1320,(R (R Z5395 u109 109) u126 126),Z1320,Z1320⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6322,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3446,Z6941,Z3446,Z3446⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z4632 u109 109),(R Z7568 u30 30),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1735,(R Z5540 u126 126),Z1735,Z1735⟩,⟨(R u53 Z2726 53),Z6510,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3690,Z7068,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4143 u86 86) u102 102),(R Z7201 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z976 4),(R Z5139 u86 86),(R Z7731 u64 64),(R u4 Z976 4)⟩,⟨Z2005,(R (R Z5837 u109 109) u126 126),Z2005,Z2005⟩,⟨Z2905,Z6737,Z2905,Z2905⟩⟩,⟨⟨(R u79 Z321 79),Z4298,Z7341,(R u79 Z321 79)⟩,⟨Z1176,(R Z5277 u109 109),Z1176,Z1176⟩,⟨Z2224,Z6148,Z2224,Z2224⟩,⟨(R Z3258 u123 123),(R Z6849 u31 31),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4484 u102 102) u109 109),(R Z7473 u64 64),(R u79 Z532 79)⟩,⟨Z1394,(R Z5430 u91 91),Z1394,Z1394⟩,⟨Z2602,(R Z6364 u30 30),Z2602,Z2602⟩,⟨Z3539,Z6976,Z3539,Z3539⟩⟩,⟨⟨(R u79 Z739 79),Z4690,(R Z7599 u31 31),(R u79 Z739 79)⟩,⟨Z1799,Z5580,Z1799,Z1799⟩,⟨(R u117 Z2747 117),(R Z6560 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3758,Z7089,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4176 u86 86),(R Z7229 u31 31),(R u68 Z160 68)⟩,⟨(R u68 Z1013 68),(R (R Z5171 u86 86) u109 109),(R Z7754 u30 30),(R u68 Z1013 68)⟩,⟨Z2029,Z5972,Z2029,Z2029⟩,⟨(R u57 Z2928 57),Z6758,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4346 u91 91),(R Z7391 u64 64),(R u68 Z361 68)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5312 u126 126),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u124 (R u106 Z2282 106) 124),Z6206,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨Z3351,(R Z6883 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u68 Z581 68),(R Z4512 u102 102),(R Z7502 u30 30),(R u68 Z581 68)⟩,⟨Z1476,(R Z5475 u91 91),Z1476,Z1476⟩,⟨Z2662,Z6422,Z2662,Z2662⟩,⟨Z3593,(R Z7007 u31 31),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z756 79),(R Z4730 u126 126),Z7641,(R u79 Z756 79)⟩,⟨(R u4 Z1833 4),(R (R Z5681 u102 102) u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2763 53),Z6606,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3797,(R Z7117 u64 64),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,Z7155,(R u1 Z18 1)⟩,⟨Z887,(R Z5082 u86 86),(R Z7666 u64 64),Z887⟩,⟨(R u53 Z1883 53),Z5738,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2845 117),Z6664,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4224 u109 109),(R Z7259 u31 31),(R u1 Z186 1)⟩,⟨Z1079,(R (R Z5210 u91 91) u102 102),(R (R Z7796 u31 31) u64 64),Z1079⟩,⟨(R (R Z2082 u102 102) u112 112),Z6034,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R u124 Z3097 124),Z6800,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4390 u109 109),Z7426,(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),Z5367,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u79 Z2445 79),(R Z6292 u64 64),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3417,Z6915,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z639 79),Z4606,Z7540,(R u79 Z639 79)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R Z5521 u102 102),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨(R u124 Z2703 124),Z6470,(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3651,Z7047,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z35,Z3886,Z7182,Z35⟩,⟨Z941,(R Z5109 u86 86),(R (R Z7696 u30 30) u64 64),Z941⟩,⟨Z1977,Z5810,Z1977,Z1977⟩,⟨Z2893,Z6716,Z2893,Z2893⟩⟩,⟨⟨(R Z254 u14 14),Z4258,Z7294,(R Z254 u14 14)⟩,⟨(R Z1155 u31 31),(R Z5247 u102 102),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u110 (R u106 Z2180 106) 110),Z6110,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z6829 u30 30),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z478 78),Z4418,(R Z7451 u30 30),(R u78 Z478 78)⟩,⟨Z1331,Z5407,Z1331,Z1331⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6330,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3493,Z6948,Z3493,Z3493⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4642 u109 109) u126 126),Z7576,(R u78 Z695 78)⟩,⟨(R u106 Z1746 106),Z5555,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2732 53),Z6526,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3721,(R Z7072 u30 30),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4154 u86 86),Z7207,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z5146 u86 86) u126 126),(R (R Z7736 u30 30) u31 31),(R u4 Z984 4)⟩,⟨Z2012,Z5859,Z2012,Z2012⟩,⟨Z2909,Z6741,Z2909,Z2909⟩⟩,⟨⟨Z330,Z4310,(R Z7352 u64 64),Z330⟩,⟨Z1180,(R Z5283 u126 126),Z1180,Z1180⟩,⟨(R Z2238 u123 123),Z6162,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R Z3263 u123 123),(R (R Z6855 u31 31) u64 64),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4494 u102 102),Z7481,(R u4 Z551 4)⟩,⟨(R u32 Z1400 32),(R (R Z5448 u91 91) u102 102),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2610 u122 122),Z6378,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3568,(R Z6981 u64 64),Z3568,Z3568⟩⟩,⟨⟨(R u79 Z744 79),Z4696,(R Z7611 u64 64),(R u79 Z744 79)⟩,⟨Z1808,(R Z5654 u102 102),Z1808,Z1808⟩,⟨(R u117 Z2751 117),(R (R Z6568 u30 30) u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3762,(R Z7098 u31 31),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4185 u86 86),Z7235,(R u68 Z164 68)⟩,⟨Z1023,(R Z5182 u86 86),(R Z7760 u30 30),Z1023⟩,⟨(R u48 Z2038 48),Z5982,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u121 Z2941 121),Z6766,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4355 u91 91),Z7399,(R u68 Z371 68)⟩,⟨(R Z1233 u96 96),(R (R Z5319 u91 91) u109 109),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2318 u46 46),Z6222,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3357,Z6890,Z3357,Z3357⟩⟩,⟨⟨(R u68 Z589 68),(R Z4524 u109 109),Z7510,(R u68 Z589 68)⟩,⟨Z1490,(R Z5480 u91 91),Z1490,Z1490⟩,⟨Z2667,Z6428,Z2667,Z2667⟩,⟨Z3613,Z7017,Z3613,Z3613⟩⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R Z5059 u86 86),(R Z7645 u30 30),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u4 Z1838 4),(R Z5693 u102 102),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2807 53),Z6620,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3805,Z7126,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,Z7161,(R u65 Z23 65)⟩,⟨Z905,(R (R (R Z5090 u86 86) u91 91) u102 102),Z7675,Z905⟩,⟨(R u53 Z1891 53),(R Z5745 u126 126),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2859,(R Z6672 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z208 65),Z4236,Z7266,(R u65 Z208 65)⟩,⟨(R Z1097 u30 30),(R Z5217 u91 91),(R Z7816 u64 64),(R Z1097 u30 30)⟩,⟨(R u57 Z2100 57),Z6052,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u124 (R (R Z3101 u122 122) u123 123) 124),Z6806,(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u65 Z430 65),Z4402,Z7432,(R u65 Z430 65)⟩,⟨Z1308,(R Z5382 u109 109),Z1308,Z1308⟩,⟨(R u48 Z2459 48),Z6306,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3424,(R Z6931 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z683 78),(R Z4614 u126 126),Z7554,(R u78 Z683 78)⟩,⟨Z1680,(R Z5527 u102 102),Z1680,Z1680⟩,⟨(R u124 Z2707 124),Z6486,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3675,Z7056,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4123 u86 86),Z7190,(R u4 (R u1 Z39 1) 4)⟩,⟨Z956,(R (R Z5127 u86 86) u102 102),(R (R Z7704 u31 31) u64 64),Z956⟩,⟨Z1986,(R Z5823 u109 109),Z1986,Z1986⟩,⟨Z2897,(R Z6722 u31 31),Z2897,Z2897⟩⟩,⟨⟨Z291,Z4272,(R Z7306 u64 64),Z291⟩,⟨Z1160,(R Z5254 u102 102),Z1160,Z1160⟩,⟨Z2196,Z6126,Z2196,Z2196⟩,⟨(R Z3232 u64 64),Z6837,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z503,(R Z4470 u102 102),(R (R Z7460 u31 31) u64 64),Z503⟩,⟨(R Z1339 u122 122),(R Z5417 u126 126),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2575,Z6342,Z2575,Z2575⟩,⟨Z3505,Z6959,Z3505,Z3505⟩⟩,⟨⟨(R u78 Z699 78),(R Z4648 u109 109),Z7586,(R u78 Z699 78)⟩,⟨Z1770,(R Z5561 u109 109),Z1770,Z1770⟩,⟨(R u117 Z2738 117),(R (R Z6536 u30 30) u31 31),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3732,Z7077,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4160 u86 86) u109 109),Z7215,(R u4 Z152 4)⟩,⟨(R u4 Z990 4),(R Z5160 u86 86),(R Z7742 u30 30),(R u4 Z990 4)⟩,⟨Z2020,(R Z5871 u126 126),Z2020,Z2020⟩,⟨(R u57 Z2916 57),(R Z6747 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4322 u91 91) u102 102),(R (R Z7361 u30 30) u64 64),(R u4 Z340 4)⟩,⟨Z1186,(R (R Z5290 u109 109) u126 126),Z1186,Z1186⟩,⟨Z2242,Z6176,Z2242,Z2242⟩,⟨Z3321,(R Z6868 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u4 Z560 4),(R Z4500 u102 102),(R Z7488 u64 64),(R u4 Z560 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5453 u91 91) u102 102),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2634,(R Z6398 u64 64),Z2634,Z2634⟩,⟨Z3575,(R Z6991 u64 64),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z748 79),Z4708,Z7625,(R u79 Z748 79)⟩,⟨Z1816,(R (R Z5661 u102 102) u126 126),Z1816,Z1816⟩,⟨(R u53 Z2755 53),(R Z6580 u31 31),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3778,(R Z7108 u30 30),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4190,Z7242,(R u68 Z168 68)⟩,⟨(R u53 Z1033 53),(R (R Z5188 u86 86) u126 126),(R (R Z7767 u30 30) u64 64),(R u53 Z1033 53)⟩,⟨(R u48 Z2044 48),(R Z5994 u31 31),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z6780,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4363 u91 91) u126 126),Z7405,(R u68 Z378 68)⟩,⟨(R u57 Z1242 57),(R Z5328 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2401,Z6234,Z2401,Z2401⟩,⟨Z3375,Z6898,Z3375,Z3375⟩⟩,⟨⟨Z599,Z4538,Z7516,Z599⟩,⟨Z1498,(R (R (R Z5486 u91 91) u109 109) u126 126),Z1498,Z1498⟩,⟨Z2678,Z6442,Z2678,Z2678⟩,⟨Z3619,Z7028,Z3619,Z3619⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5065 u86 86) u109 109),(R Z7650 u30 30),(R u1 Z814 1)⟩,⟨(R u68 Z1854 68),(R (R Z5703 u102 102) u126 126),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2817 53),Z6630,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3827,(R Z7131 u30 30),Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3832,(R Z7137 u31 31),(R u1 Z10 1)⟩,⟨(R u65 Z851 65),(R Z5072 u86 86),(R Z7655 u31 31),(R u65 Z851 65)⟩,⟨(R u68 Z1863 68),Z5721,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2822 53),Z6646,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4206 u102 102),(R Z7251 u30 30),(R u68 Z173 68)⟩,⟨(R u53 Z1043 53),(R Z5196 u102 102),(R (R Z7775 u31 31) u64 64),(R u53 Z1043 53)⟩,⟨Z2062,Z6010,Z2062,Z2062⟩,⟨(R u57 Z3011 57),Z6787,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4368 u91 91),Z7415,(R u1 Z392 1)⟩,⟨(R u57 Z1251 57),(R Z5354 u102 102),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u48 Z2407 48),Z6266,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3384,Z6904,Z3384,Z3384⟩⟩,⟨⟨(R Z624 u14 14),Z4552,(R Z7528 u30 30),(R Z624 u14 14)⟩,⟨Z1594,(R Z5498 u91 91),Z1594,Z1594⟩,⟨Z2693,(R Z6454 u30 30),Z2693,Z2693⟩,⟨Z3635,Z7039,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3879,(R Z7171 u64 64),(R u65 Z28 65)⟩,⟨(R Z916 u86 86),(R (R Z5097 u86 86) u91 91),(R Z7681 u64 64),(R Z916 u86 86)⟩,⟨Z1931,(R Z5792 u109 109),Z1931,Z1931⟩,⟨(R Z2881 u64 64),(R Z6688 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4246 u126 126),Z7280,(R u65 Z219 65)⟩,⟨Z1129,Z5226,(R Z7831 u64 64),Z1129⟩,⟨(R u121 Z2123 121),Z6074,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6820 u31 31),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4407,Z7438,(R (R Z462 u14 14) u42 42)⟩,⟨Z1316,(R Z5391 u109 109),Z1316,Z1316⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),(R Z6316 u31 31),(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨Z3441,(R Z6936 u30 30),Z3441,Z3441⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R Z4626 u109 109),(R Z7565 u64 64),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1706,(R Z5534 u109 109),Z1706,Z1706⟩,⟨(R u53 Z2722 53),(R Z6498 u31 31),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3684,Z7062,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z88,(R Z4134 u86 86),Z7197,Z88⟩,⟨(R Z969 u91 91),(R (R Z5134 u86 86) u102 102),Z7720,(R Z969 u91 91)⟩,⟨Z2001,(R (R Z5830 u109 109) u126 126),Z2001,Z2001⟩,⟨Z2902,Z6733,Z2902,Z2902⟩⟩,⟨⟨(R u79 Z315 79),Z4292,Z7337,(R u79 Z315 79)⟩,⟨Z1167,Z5264,Z1167,Z1167⟩,⟨Z2219,Z6140,Z2219,Z2219⟩,⟨Z3245,(R Z6846 u30 30),Z3245,Z3245⟩⟩,⟨⟨(R u79 Z520 79),(R Z4479 u102 102),Z7468,(R u79 Z520 79)⟩,⟨(R Z1364 u31 31),(R Z5426 u91 91),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2585,Z6354,Z2585,Z2585⟩,⟨Z3534,(R Z6972 u30 30),Z3534,Z3534⟩⟩,⟨⟨(R u79 Z736 79),(R Z4686 u126 126),(R (R Z7596 u30 30) u64 64),(R u79 Z736 79)⟩,⟨Z1790,Z5576,Z1790,Z1790⟩,⟨(R u117 Z2743 117),(R Z6550 u30 30),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3739,(R Z7086 u31 31),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4173 u86 86),Z7225,(R u4 Z157 4)⟩,⟨(R u68 Z1008 68),(R (R Z5167 u86 86) u109 109),(R Z7749 u30 30),(R u68 Z1008 68)⟩,⟨Z2026,Z5962,Z2026,Z2026⟩,⟨(R u57 Z2922 57),Z6753,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4336 u91 91),Z7386,(R u4 Z351 4)⟩,⟨(R u32 Z1202 32),(R Z5305 u126 126),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u124 (R u106 Z2271 106) 124),(R Z6194 u30 30),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨Z3337,Z6876,Z3337,Z3337⟩⟩,⟨⟨(R u68 Z574 68),(R Z4509 u102 102),Z7496,(R u68 Z574 68)⟩,⟨(R (R Z1471 u30 30) u31 31),(R (R Z5462 u91 91) u126 126),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨Z2658,(R Z6414 u31 31),Z2658,Z2658⟩,⟨Z3586,(R Z6998 u30 30),Z3586,Z3586⟩⟩,⟨⟨(R u79 Z753 79),Z4718,Z7635,(R u79 Z753 79)⟩,⟨(R u4 Z1827 4),(R Z5676 u102 102),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2760 53),(R (R Z6598 u31 31) u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3792,Z7113,Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3840,(R (R Z7144 u31 31) u64 64),(R u1 Z14 1)⟩,⟨Z869,(R Z5077 u86 86),Z7661,Z869⟩,⟨(R u53 Z1874 53),(R Z5728 u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2836 117),Z6656,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4218,(R (R Z7256 u30 30) u64 64),(R u1 Z180 1)⟩,⟨(R u117 Z1067 117),(R Z5206 u126 126),(R (R Z7786 u31 31) u64 64),(R u117 Z1067 117)⟩,⟨(R Z2079 u102 102),(R Z6026 u64 64),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u57 Z3015 57),Z6795,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4376 u102 102),Z7421,(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),(R (R Z5361 u102 102) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2415,Z6284,Z2415,Z2415⟩,⟨Z3412,Z6910,Z3412,Z3412⟩⟩,⟨⟨(R u78 Z631 78),Z4602,(R Z7533 u31 31),(R u78 Z631 78)⟩,⟨(R u32 Z1623 32),(R (R Z5504 u91 91) u126 126),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2699,Z6462,Z2699,Z2699⟩,⟨Z3642,(R Z7043 u30 30),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,Z7176,(R u65 Z32 65)⟩,⟨Z935,(R (R Z5103 u86 86) u102 102),(R Z7691 u30 30),Z935⟩,⟨(R Z1948 u46 46),(R Z5805 u126 126),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2890,(R Z6710 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R Z249 u14 14),Z4252,(R Z7286 u64 64),(R Z249 u14 14)⟩,⟨Z1139,Z5231,(R Z7842 u64 64),Z1139⟩,⟨(R u110 (R u106 Z2167 106) 110),Z6094,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6824,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4415 u126 126),(R Z7447 u30 30),(R u78 Z472 78)⟩,⟨Z1325,(R Z5396 u109 109),Z1325,Z1325⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6324,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3488,Z6944,Z3488,Z3488⟩⟩,⟨⟨(R u78 Z692 78),(R Z4634 u109 109),(R Z7569 u31 31),(R u78 Z692 78)⟩,⟨(R Z1736 u42 42),Z5541,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2728 53),Z6512,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3691,Z7069,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4144 u86 86) u102 102),Z7204,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z5140 u86 86) u109 109),(R (R Z7733 u30 30) u31 31),(R u4 Z978 4)⟩,⟨Z2007,(R Z5855 u126 126),Z2007,Z2007⟩,⟨Z2906,(R Z6738 u30 30),Z2906,Z2906⟩⟩,⟨⟨(R u79 Z322 79),Z4300,(R Z7342 u64 64),(R u79 Z322 79)⟩,⟨Z1177,Z5279,Z1177,Z1177⟩,⟨Z2230,Z6150,Z2230,Z2230⟩,⟨(R Z3259 u123 123),(R Z6850 u31 31),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4490 u102 102),Z7474,(R Z543 u91 91)⟩,⟨(R u32 Z1395 32),(R (R Z5443 u91 91) u102 102),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2607 u122 122),Z6370,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3540,Z6977,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z740 79),Z4691,(R Z7603 u31 31),(R u79 Z740 79)⟩,⟨Z1802,(R Z5582 u126 126),Z1802,Z1802⟩,⟨(R u117 Z2748 117),(R Z6562 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3759,Z7093,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4181 u86 86) u126 126),Z7230,(R u68 Z161 68)⟩,⟨(R u68 Z1015 68),(R Z5178 u86 86),(R Z7756 u30 30),(R u68 Z1015 68)⟩,⟨Z2030,Z5974,Z2030,Z2030⟩,⟨(R u57 Z2929 57),Z6761,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4350 u91 91),(R Z7396 u64 64),(R u68 Z365 68)⟩,⟨(R (R Z1230 u86 86) u96 96),(R Z5313 u91 91),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨(R u124 (R u106 Z2284 106) 124),Z6210,(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨Z3352,Z6884,Z3352,Z3352⟩⟩,⟨⟨(R u68 Z583 68),Z4520,Z7506,(R u68 Z583 68)⟩,⟨Z1478,(R Z5476 u91 91),Z1478,Z1478⟩,⟨(R Z2663 u123 123),Z6424,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3594,(R (R Z7008 u31 31) u64 64),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z757 79),(R Z4732 u126 126),(R Z7642 u64 64),(R u79 Z757 79)⟩,⟨(R u4 Z1834 4),(R (R Z5683 u102 102) u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2780 117),Z6608,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3799,(R Z7118 u30 30),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R Z7157 u64 64),(R u65 Z20 65)⟩,⟨Z888,(R Z5084 u86 86),Z7667,Z888⟩,⟨(R u53 Z1885 53),(R Z5741 u126 126),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2846 117),Z6666,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z192 1),Z4230,(R Z7262 u31 31),(R u1 Z192 1)⟩,⟨Z1082,(R Z5213 u91 91),Z7801,Z1082⟩,⟨Z2083,Z6042,Z2083,Z2083⟩,⟨(R u124 Z3098 124),Z6801,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4392 u109 109),Z7427,(R u65 Z424 65)⟩,⟨(R Z1282 u91 91),Z5369,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u79 Z2446 79),Z6294,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3418,(R Z6916 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R u78 Z679 78),Z4607,(R Z7545 u64 64),(R u78 Z679 78)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5523 u102 102),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2704,Z6471,Z2704,Z2704⟩,⟨Z3671,Z7048,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3930,Z7186,(R u4 (R u1 Z36 1) 4)⟩,⟨Z944,(R Z5110 u86 86),(R Z7699 u31 31),Z944⟩,⟨Z1981,(R Z5812 u126 126),Z1981,Z1981⟩,⟨Z2894,Z6718,Z2894,Z2894⟩⟩,⟨⟨(R u78 Z256 78),Z4260,Z7295,(R u78 Z256 78)⟩,⟨Z1156,(R Z5249 u102 102),Z1156,Z1156⟩,⟨(R (R u106 Z2186 106) u122 122),Z6112,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z6831,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4419,(R (R Z7452 u30 30) u64 64),(R u106 (R u78 Z479 78) 106)⟩,⟨(R Z1336 u122 122),(R Z5410 u126 126),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6332,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3495,Z6954,Z3495,Z3495⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R Z4643 u109 109) u126 126),(R Z7577 u64 64),(R u110 (R u78 Z696 78) 110)⟩,⟨(R u106 Z1752 106),(R Z5557 u126 126),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2735 53),(R Z6530 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3725,(R Z7073 u31 31),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4155 u86 86),Z7209,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z986 4),(R Z5147 u86 86),(R (R Z7738 u30 30) u31 31),(R u4 Z986 4)⟩,⟨Z2013,(R Z5862 u126 126),Z2013,Z2013⟩,⟨Z2910,Z6742,Z2910,Z2910⟩⟩,⟨⟨Z334,Z4312,(R (R Z7353 u30 30) u31 31),Z334⟩,⟨Z1181,Z5284,Z1181,Z1181⟩,⟨(R Z2239 u123 123),(R Z6166 u64 64),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u124 Z3295 124),(R Z6862 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4496 u102 102),(R Z7482 u64 64),(R u4 Z554 4)⟩,⟨(R Z1418 u60 60),(R (R Z5449 u91 91) u102 102),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2611 u122 122),Z6382,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3570,(R Z6982 u30 30),Z3570,Z3570⟩⟩,⟨⟨(R u79 Z745 79),(R Z4702 u126 126),Z7613,(R u79 Z745 79)⟩,⟨Z1813,(R (R Z5655 u102 102) u109 109),Z1813,Z1813⟩,⟨(R u117 Z2752 117),(R Z6570 u31 31),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3763,Z7105,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4186 u86 86),Z7236,(R u68 Z165 68)⟩,⟨(R u53 Z1027 53),(R Z5183 u86 86),(R Z7761 u30 30),(R u53 Z1027 53)⟩,⟨(R u48 Z2039 48),Z5986,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u121 Z2942 121),Z6767,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4356 u91 91),Z7400,(R u68 Z372 68)⟩,⟨(R (R Z1234 u86 86) u96 96),(R Z5322 u91 91),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R Z2319 u46 46),Z6224,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3359,(R Z6891 u30 30),Z3359,Z3359⟩⟩,⟨⟨(R u68 Z590 68),Z4530,(R Z7511 u64 64),(R u68 Z590 68)⟩,⟨Z1495,(R (R Z5482 u91 91) u109 109),Z1495,Z1495⟩,⟨Z2669,Z6430,Z2669,Z2669⟩,⟨Z3614,(R Z7021 u64 64),Z3614,Z3614⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R (R Z5061 u86 86) u102 102),(R Z7646 u30 30),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u68 Z1848 68),(R (R Z5696 u102 102) u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2808 53),Z6622,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3806,(R Z7127 u64 64),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R Z7162 u64 64),(R u65 Z24 65)⟩,⟨(R Z911 u86 86),(R (R Z5091 u86 86) u91 91),Z7676,(R Z911 u86 86)⟩,⟨(R u117 Z1909 117),(R Z5748 u126 126),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2866,Z6678,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z212 65),Z4238,Z7269,(R u65 Z212 65)⟩,⟨(R Z1098 u30 30),(R Z5218 u91 91),Z7820,(R Z1098 u30 30)⟩,⟨(R u57 Z2102 57),Z6054,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),Z6812,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u65 Z431 65),Z4403,(R Z7433 u64 64),(R u65 Z431 65)⟩,⟨(R Z1309 u30 30),Z5384,(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R u48 Z2461 48),Z6308,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3425,Z6932,Z3425,Z3425⟩⟩,⟨⟨(R u78 Z684 78),(R Z4615 u126 126),Z7555,(R u78 Z684 78)⟩,⟨(R u65 Z1689 65),(R Z5528 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u124 Z2709 124),(R Z6489 u64 64),(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3677,(R Z7058 u30 30),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4124 u86 86),Z7191,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z964 u91 91),(R (R Z5129 u86 86) u102 102),Z7706,(R Z964 u91 91)⟩,⟨Z1988,(R Z5824 u109 109),Z1988,Z1988⟩,⟨Z2898,Z6725,Z2898,Z2898⟩⟩,⟨⟨(R Z302 u15 15),Z4278,Z7308,(R Z302 u15 15)⟩,⟨Z1161,(R (R Z5256 u102 102) u126 126),Z1161,Z1161⟩,⟨Z2198,(R Z6130 u30 30),Z2198,Z2198⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z6838 u64 64),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4471 u102 102),Z7461,(R Z514 u15 15)⟩,⟨(R Z1340 u122 122),(R (R Z5419 u91 91) u102 102),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2576,Z6344,Z2576,Z2576⟩,⟨Z3527,Z6964,Z3527,Z3527⟩⟩,⟨⟨(R u79 Z732 79),Z4674,(R Z7587 u64 64),(R u79 Z732 79)⟩,⟨Z1782,(R Z5562 u109 109),Z1782,Z1782⟩,⟨(R u117 Z2739 117),(R Z6538 u30 30),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3733,Z7080,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4165 u86 86),Z7216,(R u4 Z153 4)⟩,⟨(R u68 Z999 68),(R Z5161 u86 86),(R Z7745 u30 30),(R u68 Z999 68)⟩,⟨Z2021,Z5895,Z2021,Z2021⟩,⟨(R u57 Z2917 57),Z6748,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4324 u91 91) u102 102),(R Z7363 u31 31),(R u4 Z341 4)⟩,⟨(R u32 Z1191 32),(R Z5291 u109 109),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u48 Z2247 48),Z6178,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3323,Z6869,Z3323,Z3323⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4505 u102 102) u126 126),Z7490,(R u4 Z561 4)⟩,⟨Z1447,(R Z5455 u91 91),Z1447,Z1447⟩,⟨Z2635,(R Z6400 u64 64),Z2635,Z2635⟩,⟨Z3577,(R (R Z6992 u30 30) u31 31),Z3577,Z3577⟩⟩,⟨⟨(R u79 Z749 79),(R Z4713 u126 126),(R Z7631 u64 64),(R u79 Z749 79)⟩,⟨Z1817,(R Z5662 u102 102),Z1817,Z1817⟩,⟨(R u53 Z2756 53),(R Z6584 u31 31),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3780,(R Z7109 u31 31),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4194 u91 91),Z7246,(R u68 Z169 68)⟩,⟨(R u53 Z1036 53),(R Z5189 u86 86),(R (R Z7768 u30 30) u64 64),(R u53 Z1036 53)⟩,⟨(R u48 Z2045 48),Z5998,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 Z2951 57),Z6781,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4364 u91 91) u126 126),Z7409,(R u68 Z379 68)⟩,⟨(R u57 Z1244 57),(R Z5332 u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u48 Z2402 48),Z6242,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3376,Z6899,Z3376,Z3376⟩⟩,⟨⟨Z618,Z4540,Z7520,Z618⟩,⟨Z1499,(R (R Z5487 u91 91) u109 109),Z1499,Z1499⟩,⟨Z2679,(R Z6446 u64 64),Z2679,Z2679⟩,⟨Z3620,(R Z7030 u64 64),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z840 65),(R Z5067 u86 86),(R (R Z7651 u30 30) u64 64),(R u65 Z840 65)⟩,⟨(R u68 Z1857 68),(R Z5704 u102 102),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2818 53),Z6632,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3828,(R Z7132 u30 30),Z3828,Z3828⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36906 ok36906)
